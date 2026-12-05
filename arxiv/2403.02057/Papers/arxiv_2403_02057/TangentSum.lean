module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Shiguang Feng, Lvzhou Li,
   "Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma",
   arXiv:2403.02057, https://arxiv.org/abs/2403.02057, DOI:
   https://doi.org/10.1007/s11704-025-50626-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02057.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent Product Sum Identity (Lemma 8)

This module proves the trigonometric and algebraic identities for $t(n) = \tan(n\pi / L)$ when
$L$ is odd, culminating in Lemma 8 (`lem:sum_prod`, Eq. `eq:sum_prod_2`) of
Guanzhong Li, Shiguang Feng, and Lvzhou Li (`arXiv:2403.02057`):

## Main results

* `Papers.arxiv_2403_02057.tanTerm_injective`: for odd $L$, the map $n \mapsto \tan(n\pi / L)$
  is injective on `ZMod L`.
* `Papers.arxiv_2403_02057.sum_powersetCard_prod_I_mul_tan`: Vieta's elementary symmetric sum
  $\sum_{|S|=k} \prod_{m \in S} i t(m) = \delta(2 \mid k) \binom{L}{k}$ (Eq. `eq:vieta_dm`).
* `Papers.arxiv_2403_02057.sum_prod_I_mul_tan_eq`: Lemma 8 (`lem:sum_prod`), showing
  $\sum_{j \in \mathbb{Z}/L\mathbb{Z}} \prod_{m \in S} i t(m + j) = \delta(2 \mid |S|) L$
  for any subset $S \subseteq \mathbb{Z}/L\mathbb{Z}$ and odd $L$.
-/

public section

namespace Papers.arxiv_2403_02057

open Polynomial

/-! ### Basic Properties of `tanTerm` for Odd `L` -/

/-- For odd $L$, no integer multiple $n\pi / L$ is an odd multiple of $\pi / 2$. -/
theorem mul_pi_div_odd_ne_odd_pi_div_two {L : ℕ} (hL : Odd L) (n k : ℤ) :
    (n : ℝ) * Real.pi / L ≠ (2 * k + 1) * Real.pi / 2 := by
  intro heq
  have hLpos : (0 : ℝ) < L := by
    rcases hL with ⟨l, rfl⟩
    positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hreal : (2 * n : ℝ) = (2 * k + 1) * (L : ℝ) := by
    have h1 : (n : ℝ) / L = (2 * k + 1) / 2 := by
      have h2 := congrArg (· / Real.pi) heq
      field_simp [hpi] at h2
      field_simp [hLpos.ne']
      linarith
    field_simp [hLpos.ne'] at h1
    linarith
  have hint : 2 * n = (2 * k + 1) * (L : ℤ) := by exact_mod_cast hreal
  rcases hL with ⟨l, rfl⟩
  have hodd : (2 * k + 1) * ((2 * l + 1 : ℕ) : ℤ) =
      2 * (2 * k * (l : ℤ) + k + (l : ℤ)) + 1 := by
    push_cast
    ring
  omega

/-- For odd $L$, $\cos(n\pi / L) \ne 0$ for every $n \in \mathbb{Z}$. -/
theorem cos_int_mul_pi_div_odd_ne_zero {L : ℕ} (hL : Odd L) (n : ℤ) :
    Real.cos ((n : ℝ) * Real.pi / L) ≠ 0 := by
  intro hcos
  rw [Real.cos_eq_zero_iff] at hcos
  rcases hcos with ⟨k, hk⟩
  exact mul_pi_div_odd_ne_odd_pi_div_two hL n k hk

/-- Zero value $t(0) = 0$. -/
@[simp]
theorem tanTerm_zero (L : ℕ) : tanTerm L 0 = 0 := by
  rw [tanTerm_eq_tan]
  simp

/-- Periodicity of `tanTerm`: $t(n \bmod L) = \tan(n\pi / L)$ for all $n \in \mathbb{Z}$. -/
theorem tanTerm_intCast {L : ℕ} [NeZero L] (n : ℤ) :
    tanTerm L (n : ZMod L) = Real.tan ((n : ℝ) * Real.pi / L) := by
  rw [tanTerm_eq_tan]
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hval : ((n : ZMod L).val : ℤ) = n % (L : ℤ) := ZMod.val_intCast n
  have hdiv : (L : ℤ) * (n / (L : ℤ)) + n % (L : ℤ) = n := Int.mul_ediv_add_emod n L
  have hangle : (n : ℝ) * Real.pi / L =
      (((n : ZMod L).val : ℝ) * Real.pi / L) + ((n / (L : ℤ) : ℤ) : ℝ) * Real.pi := by
    have hcast : (n : ℝ) = (L : ℝ) * ((n / (L : ℤ) : ℤ) : ℝ) + ((n : ZMod L).val : ℝ) := by
      rw [← hval] at hdiv
      exact_mod_cast hdiv.symm
    rw [hcast]
    field_simp [hLne]
    ring
  rw [hangle, Real.tan_add_int_mul_pi]

/-- Periodicity of `tanTerm` on natural numbers: $t(n \bmod L) = \tan(n\pi / L)$. -/
theorem tanTerm_natCast {L : ℕ} [NeZero L] (n : ℕ) :
    tanTerm L (n : ZMod L) = Real.tan ((n : ℝ) * Real.pi / L) := by
  simpa using tanTerm_intCast (L := L) (n : ℤ)

/-- Oddness of `tanTerm`: $t(-n) = -t(n)$ on `ZMod L`. -/
theorem tanTerm_neg {L : ℕ} [NeZero L] (n : ZMod L) :
    tanTerm L (-n) = -tanTerm L n := by
  have hneg : (-n : ZMod L) = ((-(n.val : ℤ) : ℤ) : ZMod L) := by simp
  rw [hneg, tanTerm_intCast, tanTerm_eq_tan]
  have : (((-(n.val : ℤ) : ℤ) : ℝ) * Real.pi / L) = -((n.val : ℝ) * Real.pi / L) := by
    push_cast; ring
  rw [this, Real.tan_neg]

/-- Compatibility between `scaledTanZMod` and `scaledTan` on natural numbers. -/
theorem scaledTanZMod_natCast (l : ℕ) (γ : ℝ) (n : ℕ) :
    scaledTanZMod l γ (n : ZMod (2 * l + 1)) = scaledTan l γ n := by
  rw [scaledTanZMod_eq, scaledTan_eq, tanTerm_natCast]
  push_cast
  rfl

/-- Oddness of `scaledTanZMod`: $t_{-n} = -t_n$. -/
theorem scaledTanZMod_neg (l : ℕ) (γ : ℝ) (n : ZMod (2 * l + 1)) :
    scaledTanZMod l γ (-n) = -scaledTanZMod l γ n := by
  rw [scaledTanZMod_eq, scaledTanZMod_eq, tanTerm_neg, mul_neg]

/-- For odd $L$, the map $n \mapsto t(n) = \tan(n\pi/L)$ is injective on `ZMod L`. -/
theorem tanTerm_injective {L : ℕ} (hL : Odd L) : Function.Injective (tanTerm L) := by
  have : NeZero L := ⟨by rcases hL with ⟨l, rfl⟩; omega⟩
  have hLpos : (0 : ℝ) < L := by rcases hL with ⟨l, rfl⟩; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  let center : ZMod L → ℤ := fun n ↦
    if 2 * n.val < L then (n.val : ℤ) else (n.val : ℤ) - L
  have hcenter_cast : ∀ n : ZMod L, (center n : ZMod L) = n := by
    intro n
    dsimp only [center]
    split_ifs <;> simp
  have hcenter_bounds : ∀ n : ZMod L,
      -(Real.pi / 2) < (center n : ℝ) * Real.pi / L ∧
        (center n : ℝ) * Real.pi / L < Real.pi / 2 := by
    intro n
    have hlt : n.val < L := n.val_lt
    rcases hL with ⟨l, rfl⟩
    dsimp only [center]
    split_ifs with h
    · have h1 : (0 : ℝ) ≤ (n.val : ℝ) := Nat.cast_nonneg _
      have h2 : 2 * (n.val : ℝ) < ((2 * l + 1 : ℕ) : ℝ) := by exact_mod_cast h
      have hcast : ((n.val : ℤ) : ℝ) = (n.val : ℝ) := by simp
      rw [hcast]
      constructor
      · have hnn : 0 ≤ (n.val : ℝ) * Real.pi / ((2 * l + 1 : ℕ) : ℝ) := by positivity
        linarith
      · rw [div_lt_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
    · have hge : 2 * l + 1 < 2 * n.val := by omega
      have h1 : ((2 * l + 1 : ℕ) : ℝ) < 2 * (n.val : ℝ) := by exact_mod_cast hge
      have h2 : (n.val : ℝ) < ((2 * l + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      have hcast : (((n.val : ℤ) - ((2 * l + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
          (n.val : ℝ) - ((2 * l + 1 : ℕ) : ℝ) := by simp
      rw [hcast]
      constructor
      · rw [lt_div_iff₀ hLpos]
        nlinarith
      · rw [div_lt_iff₀ hLpos]
        nlinarith
  intro n₁ n₂ hEq
  have htan₁ : tanTerm L n₁ = Real.tan ((center n₁ : ℝ) * Real.pi / L) := by
    conv_lhs => rw [← hcenter_cast n₁]
    exact tanTerm_intCast (center n₁)
  have htan₂ : tanTerm L n₂ = Real.tan ((center n₂ : ℝ) * Real.pi / L) := by
    conv_lhs => rw [← hcenter_cast n₂]
    exact tanTerm_intCast (center n₂)
  rw [htan₁, htan₂] at hEq
  have ha₁ := hcenter_bounds n₁
  have ha₂ := hcenter_bounds n₂
  have hangle : (center n₁ : ℝ) * Real.pi / L = (center n₂ : ℝ) * Real.pi / L := by
    have := congrArg Real.arctan hEq
    rwa [Real.arctan_tan ha₁.1 ha₁.2, Real.arctan_tan ha₂.1 ha₂.2] at this
  have hreal : (center n₁ : ℝ) = (center n₂ : ℝ) := by
    have hmul := congrArg (· * (L : ℝ) / Real.pi) hangle
    field_simp [hLpos.ne', hpi.ne'] at hmul
    exact hmul
  have hint : center n₁ = center n₂ := by exact_mod_cast hreal
  rw [← hcenter_cast n₁, ← hcenter_cast n₂, hint]

/-- For odd $L$, $t(n) = 0$ if and only if $n = 0$ in `ZMod L`. -/
theorem tanTerm_eq_zero_iff {L : ℕ} (hL : Odd L) (n : ZMod L) :
    tanTerm L n = 0 ↔ n = 0 := by
  constructor
  · intro h
    exact tanTerm_injective hL (h.trans (tanTerm_zero L).symm)
  · rintro rfl
    exact tanTerm_zero L

/-- Complex tangent difference identity for `tanTerm`:
$t(a) - t(b) = t(a - b) (1 - (i t(a))(i t(b)))$ (used in the induction step of Lemma 8). -/
theorem tanTerm_sub_eq {L : ℕ} (hL : Odd L) (a b : ZMod L) :
    (tanTerm L a : ℂ) - (tanTerm L b : ℂ) =
      (tanTerm L (a - b) : ℂ) *
        (1 - (Complex.I * (tanTerm L a : ℂ)) * (Complex.I * (tanTerm L b : ℂ))) := by
  have : NeZero L := ⟨by rcases hL with ⟨l, rfl⟩; omega⟩
  set x : ℝ := (a.val : ℝ) * Real.pi / L
  set y : ℝ := (b.val : ℝ) * Real.pi / L
  have hax : ∀ k : ℤ, x ≠ (2 * k + 1) * Real.pi / 2 :=
    fun k ↦ mul_pi_div_odd_ne_odd_pi_div_two hL (a.val : ℤ) k
  have hby : ∀ k : ℤ, y ≠ (2 * k + 1) * Real.pi / 2 :=
    fun k ↦ mul_pi_div_odd_ne_odd_pi_div_two hL (b.val : ℤ) k
  have hcos_x : Real.cos x ≠ 0 := cos_int_mul_pi_div_odd_ne_zero hL a.val
  have hcos_y : Real.cos y ≠ 0 := cos_int_mul_pi_div_odd_ne_zero hL b.val
  have hxy : x - y = (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) * Real.pi / L := by
    simp only [x, y]; push_cast; ring
  have hcos_xy : Real.cos (x - y) ≠ 0 := by
    rw [hxy]
    exact cos_int_mul_pi_div_odd_ne_zero hL ((a.val : ℤ) - (b.val : ℤ))
  have hdenom : 1 + Real.tan x * Real.tan y ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    have : 1 + Real.sin x / Real.cos x * (Real.sin y / Real.cos y) =
        Real.cos (x - y) / (Real.cos x * Real.cos y) := by
      rw [Real.cos_sub]
      field_simp [hcos_x, hcos_y]
    rw [this]
    exact div_ne_zero hcos_xy (mul_ne_zero hcos_x hcos_y)
  have hsub_real : Real.tan x - Real.tan y = Real.tan (x - y) * (1 + Real.tan x * Real.tan y) := by
    have hts := Real.tan_sub' ⟨hax, hby⟩
    rw [hts]
    field_simp [hdenom]
  have htan_ab : tanTerm L (a - b) = Real.tan (x - y) := by
    have hcast : a - b = (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod L) := by simp
    rw [hcast, tanTerm_intCast, ← hxy]
  rw [tanTerm_eq_tan, tanTerm_eq_tan, htan_ab]
  have hC := congrArg Complex.ofReal hsub_real
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one] at hC
  calc (Real.tan x : ℂ) - (Real.tan y : ℂ)
      = (Real.tan (x - y) : ℂ) * (1 + (Real.tan x : ℂ) * (Real.tan y : ℂ)) := hC
    _ = (Real.tan (x - y) : ℂ) *
          (1 - (Complex.I * (Real.tan x : ℂ)) * (Complex.I * (Real.tan y : ℂ))) := by
        ring_nf
        simp [Complex.I_sq]

/-! ### Vieta Elementary Symmetric Sum (Eq. `eq:vieta_dm`) -/

/-- Auxiliary polynomial $P_L(X) = \frac{1}{2}((1 + X)^L - (1 - X)^L)$ whose $L$ distinct roots
for odd $L$ are $\{i \tan(n\pi/L)\}_{n \in \mathbb{Z}/L\mathbb{Z}}$. -/
private noncomputable def oddBinomPoly (L : ℕ) : ℂ[X] :=
  C (2⁻¹ : ℂ) * ((1 + X) ^ L - (1 - X) ^ L)

private theorem oddBinomPoly_coeff (L r : ℕ) :
    (oddBinomPoly L).coeff r = if Odd r then (Nat.choose L r : ℂ) else 0 := by
  unfold oddBinomPoly
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  have h1 : ((1 + X : ℂ[X]) ^ L).coeff r = (Nat.choose L r : ℂ) := by
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
  have h2 : ((1 - X : ℂ[X]) ^ L).coeff r = (-1 : ℂ) ^ r * (Nat.choose L r : ℂ) := by
    have hpow : (1 - X : ℂ[X]) ^ L =
        ∑ k ∈ Finset.range (L + 1), C ((-1 : ℂ) ^ k * (Nat.choose L k : ℂ)) * X ^ k := by
      rw [show (1 - X : ℂ[X]) = (-X) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hpow]
    change (Polynomial.lcoeff ℂ r) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hr : r ≤ L
    · rw [Finset.sum_eq_single r]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro k _ hkr
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
          mul_zero]
      · intro hr'
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hr'
    · push Not at hr
      rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkr : k ≠ r := by
        have := Finset.mem_range.mp hk
        omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
        mul_zero]
  rw [h1, h2]
  by_cases hodd : Odd r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), hodd.neg_one_pow]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    have heven : Even r := Nat.not_odd_iff_even.mp hodd
    rw [heven.neg_one_pow]
    ring

private theorem oddBinomPoly_natDegree {L : ℕ} (hL : Odd L) :
    (oddBinomPoly L).natDegree = L := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [oddBinomPoly_coeff]
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero]
    · rfl
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [oddBinomPoly_coeff]
    simp [hL]

private theorem oddBinomPoly_monic {L : ℕ} (hL : Odd L) :
    (oddBinomPoly L).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, oddBinomPoly_natDegree hL, oddBinomPoly_coeff]
  simp [hL]

private theorem oddBinomPoly_eval_tanTerm {L : ℕ} (hL : Odd L) (n : ZMod L) :
    (oddBinomPoly L).eval (Complex.I * (tanTerm L n : ℂ)) = 0 := by
  have : NeZero L := ⟨by rcases hL with ⟨l, rfl⟩; omega⟩
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  set θ : ℝ := (n.val : ℝ) * Real.pi / L
  have hcos : Real.cos θ ≠ 0 := cos_int_mul_pi_div_odd_ne_zero hL n.val
  have hcosC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have htan : (tanTerm L n : ℂ) = (Real.sin θ : ℂ) / (Real.cos θ : ℂ) := by
    rw [tanTerm_eq_tan, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have hplus : (Real.cos θ : ℂ) * (1 + Complex.I * (tanTerm L n : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [htan, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    field_simp [hcosC]
  have hminus : (Real.cos θ : ℂ) * (1 - Complex.I * (tanTerm L n : ℂ)) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [htan, neg_mul, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    have hcs : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
        ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) = 1 := by
      have hsq : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      linear_combination hsq - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
    have hinv : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)⁻¹ =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I :=
      inv_eq_of_mul_eq_one_right hcs
    rw [hinv]
    field_simp [hcosC]
  have hLθ : (L : ℂ) * (θ : ℂ) = (n.val : ℂ) * (Real.pi : ℂ) := by
    simp only [θ]
    push_cast
    field_simp [hLne]
  have hpow_eq : (1 + Complex.I * (tanTerm L n : ℂ)) ^ L =
      (1 - Complex.I * (tanTerm L n : ℂ)) ^ L := by
    have hp : (Real.cos θ : ℂ) ^ L * (1 + Complex.I * (tanTerm L n : ℂ)) ^ L =
        Complex.exp ((n.val : ℂ) * (Real.pi : ℂ) * Complex.I) := by
      rw [← mul_pow, hplus, ← Complex.exp_nat_mul, ← mul_assoc, hLθ]
    have hm : (Real.cos θ : ℂ) ^ L * (1 - Complex.I * (tanTerm L n : ℂ)) ^ L =
        Complex.exp (-((n.val : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
      rw [← mul_pow, hminus, ← Complex.exp_nat_mul]
      congr 1
      calc (L : ℂ) * (-(θ : ℂ) * Complex.I) = -((L : ℂ) * (θ : ℂ) * Complex.I) := by ring
        _ = -((n.val : ℂ) * (Real.pi : ℂ) * Complex.I) := by rw [hLθ]
    have hexp_eq : Complex.exp ((n.val : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp (-((n.val : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
      rw [Complex.exp_neg, mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← inv_pow]
      simp
    have hmul_eq : (Real.cos θ : ℂ) ^ L * (1 + Complex.I * (tanTerm L n : ℂ)) ^ L =
        (Real.cos θ : ℂ) ^ L * (1 - Complex.I * (tanTerm L n : ℂ)) ^ L := by
      rw [hp, hm, hexp_eq]
    exact mul_left_cancel₀ (pow_ne_zero L hcosC) hmul_eq
  unfold oddBinomPoly
  simp [hpow_eq]

private theorem oddBinomPoly_eq_prod {L : ℕ} [NeZero L] (hL : Odd L) :
    oddBinomPoly L = ∏ n : ZMod L, (X - C (Complex.I * (tanTerm L n : ℂ))) := by
  set r : ZMod L → ℂ := fun n ↦ Complex.I * (tanTerm L n : ℂ)
  have hr_inj : Function.Injective r := by
    intro a b hab
    have h1 : (tanTerm L a : ℂ) = (tanTerm L b : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero hab
    exact tanTerm_injective hL (Complex.ofReal_injective h1)
  set Q : ℂ[X] := ∏ n : ZMod L, (X - C (r n))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun n _ ↦ Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = L := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun n _ ↦ Polynomial.monic_X_sub_C _)]
    simp [ZMod.card]
  have hQ_dvd : Q ∣ oddBinomPoly L := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C hr_inj hab
    · intro n _
      exact Polynomial.dvd_iff_isRoot.mpr (oddBinomPoly_eval_tanTerm hL n)
  rcases hQ_dvd with ⟨R, hR⟩
  have hP_ne : oddBinomPoly L ≠ 0 := (oddBinomPoly_monic hL).ne_zero
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hP_ne hR
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [oddBinomPoly_natDegree hL,
      Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at hdeg
    omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [(oddBinomPoly_monic hL).leadingCoeff, Polynomial.leadingCoeff_mul,
      hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_one : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    have h0 : R.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hR_deg] using hR_lc
    simp [h0]
  rw [hR, hR_one, mul_one]

/-- Vieta's elementary symmetric sum over $\{i \tan(n\pi/L)\}_{n \in \mathbb{Z}/L\mathbb{Z}}$
(`arXiv:2403.02057`, Eq. `eq:vieta_dm`): for odd $L$ and $k \le L$,
$$\sum_{\substack{S \subseteq \mathbb{Z}/L\mathbb{Z} \\ |S| = k}} \prod_{m \in S} i t(m)
  = \delta(2 \mid k) \binom{L}{k}.$$ -/
theorem sum_powersetCard_prod_I_mul_tan {L : ℕ} [NeZero L] (hL : Odd L) {k : ℕ} (hk : k ≤ L) :
    ∑ S ∈ (Finset.univ : Finset (ZMod L)).powersetCard k,
      ∏ m ∈ S, (Complex.I * (tanTerm L m : ℂ)) =
      if Even k then (Nat.choose L k : ℂ) else 0 := by
  have hcard : (Finset.univ : Finset (ZMod L)).card = L := by simp [ZMod.card]
  have hQ : oddBinomPoly L =
      ∏ n : ZMod L, (X + C (-(Complex.I * (tanTerm L n : ℂ)))) := by
    rw [oddBinomPoly_eq_prod hL]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [map_neg, sub_eq_add_neg]
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (L - k)) hQ
  rw [oddBinomPoly_coeff] at hcoeff
  have hle : L - k ≤ (Finset.univ : Finset (ZMod L)).card := by omega
  rw [Finset.prod_X_add_C_coeff Finset.univ (fun n ↦ -(Complex.I * (tanTerm L n : ℂ))) hle]
    at hcoeff
  have hsub : (Finset.univ : Finset (ZMod L)).card - (L - k) = k := by omega
  rw [hsub] at hcoeff
  have hpull :
      ∑ S ∈ (Finset.univ : Finset (ZMod L)).powersetCard k,
        ∏ m ∈ S, -(Complex.I * (tanTerm L m : ℂ)) =
      (-1 : ℂ) ^ k * ∑ S ∈ (Finset.univ : Finset (ZMod L)).powersetCard k,
        ∏ m ∈ S, (Complex.I * (tanTerm L m : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hS).2]
  rw [hpull] at hcoeff
  have hodd_iff : Odd (L - k) ↔ Even k := by
    rcases hL with ⟨l, rfl⟩
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨l - m, by omega⟩
    · rintro ⟨m, hm⟩
      refine ⟨l - m, by omega⟩
  by_cases heven : Even k
  · simp only [heven, ↓reduceIte]
    have hodd : Odd (L - k) := hodd_iff.mpr heven
    simp only [hodd, ↓reduceIte, Nat.choose_symm hk, heven.neg_one_pow, one_mul] at hcoeff
    exact hcoeff.symm
  · simp only [heven, ↓reduceIte]
    have hnotOdd : ¬ Odd (L - k) := mt hodd_iff.mp heven
    simp only [hnotOdd, ↓reduceIte] at hcoeff
    have hne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    exact (mul_eq_zero.mp hcoeff.symm).resolve_left hne

/-! ### Lemma 8 (`lem:sum_prod`): Cyclic Shift Sum of Tangent Products -/

/-- Lemma 8 (`lem:sum_prod`, Eq. `eq:sum_prod_2`) of `arXiv:2403.02057`:
for any odd integer $L$ and any subset $S \subseteq \mathbb{Z}/L\mathbb{Z}$,
$$\sum_{j \in \mathbb{Z}/L\mathbb{Z}} \prod_{m \in S} i t(m + j)
  = \delta(2 \mid |S|)\, L.$$
This directly generalizes the paper's statement for odd $L \ge 3$ and $1 \le |S| \le L$ to all
odd $L$ and all $0 \le |S| \le L$. -/
theorem sum_prod_I_mul_tan_eq {L : ℕ} [NeZero L] (hL : Odd L) (S : Finset (ZMod L)) :
    ∑ j : ZMod L, ∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ)) =
      if Even S.card then (L : ℂ) else 0 := by
  have hcardU : (Finset.univ : Finset (ZMod L)).card = L := by simp [ZMod.card]
  suffices hmain : ∀ d : ℕ, ∀ S : Finset (ZMod L), L - S.card = d →
      ∑ j : ZMod L, ∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ)) =
        if Even S.card then (L : ℂ) else 0 by
    exact hmain (L - S.card) S rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S hd
    have hSle : S.card ≤ L := by
      simpa [hcardU] using Finset.card_le_univ S
    match d with
    | 0 =>
      -- Base case I: |S| = L, so S = univ and m = -j gives t(0) = 0.
      have hScard : S.card = L := by omega
      have hSuniv : S = Finset.univ :=
        Finset.eq_univ_of_card S (by rw [ZMod.card]; exact hScard)
      have hnotEven : ¬ Even S.card := by
        rw [hScard]; exact Nat.not_even_iff_odd.mpr hL
      simp only [hnotEven, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine Finset.prod_eq_zero (i := -j) ?_ ?_
      · rw [hSuniv]; exact Finset.mem_univ _
      · simp
    | 1 =>
      -- Base case II: |S| = L - 1; apply Vieta's formula (Eq. eq:vieta_dm).
      have hScard : S.card = L - 1 := by omega
      have hLge : 1 ≤ L := by rcases hL with ⟨l, rfl⟩; omega
      have hcomp_card : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hcardU]; omega
      rcases Finset.card_eq_one.mp hcomp_card with ⟨a, ha⟩
      have hS_eq : S = Finset.univ.erase a := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx hxa
          rw [hxa] at hx
          have : a ∈ Finset.univ \ S := by rw [ha]; simp
          exact (Finset.mem_sdiff.mp this).2 hx
        · intro hne
          by_contra hx
          have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [ha, Finset.mem_singleton] at this
          exact hne this
      have hsum_eq :
          ∑ j : ZMod L, ∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ)) =
            ∑ T ∈ (Finset.univ : Finset (ZMod L)).powersetCard (L - 1),
              ∏ m ∈ T, (Complex.I * (tanTerm L m : ℂ)) := by
        refine Finset.sum_nbij (fun j ↦ Finset.univ.erase (a + j)) ?_ ?_ ?_ ?_
        · intro j _
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcardU]
        · intro j₁ _ j₂ _ heq
          dsimp only at heq
          have h1 : a + j₁ ∉ Finset.univ.erase (a + j₂) := by
            rw [← heq]; exact Finset.notMem_erase _ _
          have h2 : a + j₁ = a + j₂ := by
            by_contra hne
            exact h1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          exact add_left_cancel h2
        · intro T hT
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
          have hTc : (Finset.univ \ T).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), hcardU, hT.2]; omega
          rcases Finset.card_eq_one.mp hTc with ⟨b, hb⟩
          refine ⟨b - a, Finset.mem_univ _, ?_⟩
          dsimp only
          have hab : a + (b - a) = b := by ring
          rw [hab]
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro hxb
            by_contra hxT
            have : x ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩
            rw [hb, Finset.mem_singleton] at this
            exact hxb this
          · intro hxT hxb
            rw [hxb] at hxT
            have : b ∈ Finset.univ \ T := by rw [hb]; simp
            exact (Finset.mem_sdiff.mp this).2 hxT
        · intro j _
          rw [hS_eq]
          refine Finset.prod_nbij (· + j) ?_ ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_erase] at hm ⊢
            exact ⟨fun heq ↦ hm.1 (add_right_cancel heq), Finset.mem_univ _⟩
          · intro m₁ _ m₂ _ heq
            exact add_right_cancel heq
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_erase] at hy
            refine ⟨y - j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩), ?_⟩
            · intro hya
              apply hy.1
              calc y = (y - j) + j := by ring
                _ = a + j := by rw [hya]
            · ring
          · intro m _; rfl
      rw [hsum_eq, sum_powersetCard_prod_I_mul_tan hL (Nat.sub_le L 1), hScard]
      have hEven : Even (L - 1) := by
        rcases hL with ⟨l, rfl⟩
        exact ⟨l, by omega⟩
      simp only [hEven, ↓reduceIte]
      rw [← Nat.choose_symm (Nat.sub_le L 1)]
      have hsub1 : L - (L - 1) = 1 := by omega
      rw [hsub1, Nat.choose_one_right]
    | d' + 2 =>
      -- Induction step: pick two distinct elements a, b ∉ S and apply the tan difference identity.
      have hcomp_card : 1 < (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hcardU]; omega
      rcases Finset.one_lt_card.mp hcomp_card with ⟨a, ha, b, hb, hab⟩
      have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
      have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
      let S₁ : Finset (ZMod L) := insert a S
      let S₂ : Finset (ZMod L) := insert b S
      let S₁₂ : Finset (ZMod L) := insert b S₁
      have hS₁_card : S₁.card = S.card + 1 := Finset.card_insert_of_notMem haS
      have hS₂_card : S₂.card = S.card + 1 := Finset.card_insert_of_notMem hbS
      have hbS₁ : b ∉ S₁ := by
        simp [S₁, Ne.symm hab, hbS]
      have hS₁₂_card : S₁₂.card = S.card + 2 := by
        rw [Finset.card_insert_of_notMem hbS₁, hS₁_card]
      have hIH₁ := ih (d' + 1) (by omega) S₁ (by omega)
      have hIH₂ := ih (d' + 1) (by omega) S₂ (by omega)
      have hIH₁₂ := ih d' (by omega) S₁₂ (by omega)
      have hdiff_zero :
          (∑ j : ZMod L, ∏ m ∈ S₂, (Complex.I * (tanTerm L (m + j) : ℂ))) -
            (∑ j : ZMod L, ∏ m ∈ S₁, (Complex.I * (tanTerm L (m + j) : ℂ))) = 0 := by
        rw [hIH₂, hIH₁, hS₂_card, hS₁_card, sub_self]
      have hstep :
          (∑ j : ZMod L, ∏ m ∈ S₂, (Complex.I * (tanTerm L (m + j) : ℂ))) -
            (∑ j : ZMod L, ∏ m ∈ S₁, (Complex.I * (tanTerm L (m + j) : ℂ))) =
          (Complex.I * (tanTerm L (b - a) : ℂ)) *
            ((∑ j : ZMod L, ∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ))) -
              (∑ j : ZMod L, ∏ m ∈ S₁₂, (Complex.I * (tanTerm L (m + j) : ℂ)))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hP₂ : ∏ m ∈ S₂, (Complex.I * (tanTerm L (m + j) : ℂ)) =
            (Complex.I * (tanTerm L (b + j) : ℂ)) *
              ∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ)) :=
          Finset.prod_insert hbS
        have hP₁ : ∏ m ∈ S₁, (Complex.I * (tanTerm L (m + j) : ℂ)) =
            (Complex.I * (tanTerm L (a + j) : ℂ)) *
              ∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ)) :=
          Finset.prod_insert haS
        have hP₁₂ : ∏ m ∈ S₁₂, (Complex.I * (tanTerm L (m + j) : ℂ)) =
            (Complex.I * (tanTerm L (b + j) : ℂ)) *
              ((Complex.I * (tanTerm L (a + j) : ℂ)) *
                ∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ))) := by
          rw [Finset.prod_insert hbS₁, Finset.prod_insert haS]
        have htan := tanTerm_sub_eq hL (b + j) (a + j)
        have hba : (b + j) - (a + j) = b - a := by ring
        rw [hba] at htan
        rw [hP₂, hP₁, hP₁₂]
        have hI : Complex.I * ((tanTerm L (b + j) : ℂ) - (tanTerm L (a + j) : ℂ)) =
            (Complex.I * (tanTerm L (b - a) : ℂ)) *
              (1 - (Complex.I * (tanTerm L (b + j) : ℂ)) *
                (Complex.I * (tanTerm L (a + j) : ℂ))) := by
          rw [htan]; ring
        linear_combination (∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ))) * hI
      rw [hdiff_zero] at hstep
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hfactor_ne : Complex.I * (tanTerm L (b - a) : ℂ) ≠ 0 := by
        refine mul_ne_zero Complex.I_ne_zero ?_
        exact Complex.ofReal_ne_zero.mpr (mt (tanTerm_eq_zero_iff hL (b - a)).mp hba_ne)
      have hsub_zero :
          (∑ j : ZMod L, ∏ m ∈ S, (Complex.I * (tanTerm L (m + j) : ℂ))) -
            (∑ j : ZMod L, ∏ m ∈ S₁₂, (Complex.I * (tanTerm L (m + j) : ℂ))) = 0 :=
        (mul_eq_zero.mp hstep.symm).resolve_left hfactor_ne
      rw [sub_eq_zero.mp hsub_zero, hIH₁₂, hS₁₂_card]
      have hparity : Even (S.card + 2) ↔ Even S.card := by simp [Nat.even_add]
      simp [hparity]

end Papers.arxiv_2403_02057
