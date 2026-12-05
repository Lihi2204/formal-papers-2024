module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_1$", arXiv:2401.05677v1, https://arxiv.org/abs/2401.05677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05677.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Recursion Formulae for the Second Discrete Appell Function

Finite-sum recursion formulas, differential recursion relations, and difference-differential
recursion relations for the second discrete Appell function $\mathcal{F}_1^{(2)}$ in the
terminating discrete regime.

## Main declarations

- Finite-sum recursion formulas: `discreteAppell2_rec_a_add`, `discreteAppell2_rec_a_sub`,
  `discreteAppell2_rec_b1_add`, `discreteAppell2_rec_b1_sub`, `discreteAppell2_rec_b2_add`,
  `discreteAppell2_rec_b2_sub`, `discreteAppell2_rec_c_sub`.
- Eight basic differential relations (`discreteAppell2_diffRel_*`) and all 28 first- and
  second-order differential recursion relations (`discreteAppell2_diffRec_*`).
- Eight basic difference-differential relations (`discreteAppell2_diffDiscRel_*`) and all 22
  difference-differential recursion relations (`discreteAppell2_diffDiscRec_*`).

## Source correspondence

Corresponds to Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of Appell function $F_1$*
(`arXiv:2401.05677v1`), `main.tex`, Section 7.3
(`main.tex:903–1002`):
- Finite-sum recursion formulas (`main.tex:905–922`).
- Basic differential relations (`main.tex:926–933`) and 28 differential recursion relations
  (`main.tex:938–965`).
- Basic difference-differential relations (`main.tex:969–976`) and 22 difference-differential
  recursion relations (`main.tex:980–1001`).

## Formalization notes

All identities are proved in the terminating discrete regime (`t = N : ℕ`, `k ≥ 1`) per
`Papers/arxiv_2401_05677/README.md` (`## Formalization Notes`, item 1).
-/

open scoped BigOperators

namespace Papers.arxiv_2401_05677

public section

/-! ### Private algebraic and box-sum helpers -/

private lemma nonNegPole_add_ne_zero {c : ℂ} (hc : NonNegPole c) (d : ℕ) : c + (d : ℂ) ≠ 0 :=
  fun h => nonNegPole_ne_neg_nat hc d (by linear_combination h)

private lemma nonNegPole_ne_zero {c : ℂ} (hc : NonNegPole c) : c ≠ 0 := by
  simpa using nonNegPole_add_ne_zero hc 0

private lemma nonNegPole_sub_nat {c : ℂ} {s r : ℕ}
    (hc : NonNegPole (c - (s : ℂ))) (hr : r ≤ s) : NonNegPole (c - (r : ℂ)) := by
  rw [show c - (r : ℂ) = (c - (s : ℂ)) + ((s - r : ℕ) : ℂ) by rw [Nat.cast_sub hr]; ring]
  exact nonNegPole_add_nat hc (s - r)

private lemma nonNegPole_of_sub_one {c : ℂ} (hc : NonNegPole (c - 1)) : NonNegPole c := by
  have hc' : NonNegPole (c - ((1 : ℕ) : ℂ)) := by simpa using hc
  simpa using nonNegPole_sub_nat hc' (Nat.zero_le 1)

private lemma discreteAppell2_swap (a b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c t k x y = discreteAppell2 a b₂ b₁ c t k y x := by
  rw [discreteAppell2_def, discreteAppell2_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, discreteAppell2Term_def, add_comm n m]; ring

private lemma sum_Icc_eq_sum_range_sub (u : ℂ) (s : ℕ) (g : ℂ → ℂ) :
    ∑ r ∈ Finset.Icc 1 s, g (u - (s : ℂ) + (r : ℂ)) = ∑ r ∈ Finset.range s, g (u - (r : ℂ)) := by
  refine Finset.sum_bij (fun r _ => s - r) ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
  · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨s - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro r hr; simp only [Finset.mem_Icc] at hr; congr 1; rw [Nat.cast_sub hr.2]; ring

private noncomputable def shiftX2Term (a' b₁' b₂ c' : ℂ) (N k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  match p.1 with
  | 0 => 0
  | m + 1 =>
    ((m + 1 : ℕ) : ℂ) * pochhammer a' (m + p.2) * pochhammer b₁' m * pochhammer b₂ p.2 *
      (-1 : ℂ) ^ ((m + 1 + p.2) * k) * pochhammer (-(N : ℂ)) ((m + 1 + p.2) * k) /
      (pochhammer c' (m + p.2) * ((m + 1).factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ (m + 1) * y ^ p.2

private noncomputable def shiftY2Term (a' b₁ b₂' c' : ℂ) (N k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  shiftX2Term a' b₂' b₁ c' N k y x (p.2, p.1)

private lemma mul_discreteAppell2_shiftX (a' b₁' b₂ c' : ℂ) {N k : ℕ} (hk : 0 < k) (x y : ℂ) :
    ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * x) *
      discreteAppell2 a' b₁' b₂ c' ((N : ℂ) - (k : ℂ)) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), shiftX2Term a' b₁' b₂ c' N k x y p := by
  by_cases hlt : N < k
  · rw [pochhammer_neg_nat_eq_zero hlt]; simp only [mul_zero, zero_mul]
    symm; refine Finset.sum_eq_zero fun p _ => ?_
    cases hm : p.1 with
    | zero => simp [shiftX2Term, hm]
    | succ m =>
      have hgt : N < (m + 1 + p.2) * k := lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k (by omega))
      simp [shiftX2Term, hm, pochhammer_neg_nat_eq_zero hgt]
  · have hle : k ≤ N := Nat.le_of_not_lt hlt
    rw [show (N : ℂ) - (k : ℂ) = ((N - k : ℕ) : ℂ) by rw [Nat.cast_sub hle],
      discreteAppell2_eq_finset_sum a' b₁' b₂ c' (Nat.sub_le N k) hk x y,
      Finset.mul_sum, Finset.sum_product, Finset.sum_product]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have hzero : ∑ n ∈ Finset.range (N + 1), shiftX2Term a' b₁' b₂ c' N k x y (0, n) = 0 := by
      simp [shiftX2Term]
    have hlast : ∑ n ∈ Finset.range (N + 1), ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * x) *
        discreteAppell2Term a' b₁' b₂ c' ((N - k : ℕ) : ℂ) k x y (N, n) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      have hgt : N - k < (N + n) * k := by
        have : N + n ≤ (N + n) * k := Nat.le_mul_of_pos_right _ hk; omega
      simp [discreteAppell2Term_def, pochhammer_neg_nat_eq_zero hgt]
    rw [hzero, add_zero, hlast, add_zero]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [discreteAppell2Term_def, shiftX2Term]
    have hpoch : pochhammer (-(N : ℂ)) k * pochhammer (-((N - k : ℕ) : ℂ)) ((m + n) * k) =
        pochhammer (-(N : ℂ)) ((m + 1 + n) * k) := by
      rw [show -((N - k : ℕ) : ℂ) = -(N : ℂ) + (k : ℂ) by rw [Nat.cast_sub hle]; ring,
        show (m + 1 + n) * k = k + (m + n) * k by ring, pochhammer_add]
    have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) = (-1 : ℂ) ^ ((m + 1 + n) * k) := by
      rw [← pow_add]; congr 1; ring
    have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hinv : ((m + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    rw [hfac, pow_succ x m, ← hpoch, ← hpow]; simp only [div_eq_mul_inv, mul_inv]
    linear_combination (pochhammer a' (m + n) * pochhammer b₁' m * pochhammer b₂ n *
      (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) * pochhammer (-(N : ℂ)) k *
      pochhammer (-((N - k : ℕ) : ℂ)) ((m + n) * k) * (pochhammer c' (m + n))⁻¹ *
      (m.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ * x ^ m * x * y ^ n) * (-hinv)

private lemma mul_discreteAppell2_shiftY (a' b₁ b₂' c' : ℂ) {N k : ℕ} (hk : 0 < k) (x y : ℂ) :
    ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * y) *
      discreteAppell2 a' b₁ b₂' c' ((N : ℂ) - (k : ℂ)) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), shiftY2Term a' b₁ b₂' c' N k x y p := by
  rw [discreteAppell2_swap a' b₁ b₂' c' ((N : ℂ) - (k : ℂ)) k x y,
    mul_discreteAppell2_shiftX a' b₂' b₁ c' hk y x,
    Finset.sum_product, Finset.sum_product, Finset.sum_comm]; rfl

private lemma shiftX2Term_add_c (a' b₁ b₂ c : ℂ) {N k : ℕ} (hc : NonNegPole c)
    (x y : ℂ) (p : ℕ × ℕ) :
    (b₁ / c) * shiftX2Term a' (b₁ + 1) b₂ (c + 1) N k x y p = match p.1 with
      | 0 => 0
      | m + 1 =>
        ((m + 1 : ℕ) : ℂ) * pochhammer a' (m + p.2) * pochhammer b₁ (m + 1) * pochhammer b₂ p.2 *
          (-1 : ℂ) ^ ((m + 1 + p.2) * k) * pochhammer (-(N : ℂ)) ((m + 1 + p.2) * k) /
          (pochhammer c (m + 1 + p.2) * ((m + 1).factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ (m + 1) * y ^ p.2 := by
  cases hm : p.1 with
  | zero => simp [shiftX2Term, hm]
  | succ m =>
    simp only [shiftX2Term, hm]
    rw [show m + 1 + p.2 = (m + p.2) + 1 by omega,
      pochhammer_succ_left c (m + p.2), pochhammer_succ_left b₁ m]
    field_simp [nonNegPole_ne_zero hc]

private lemma shiftY2Term_add_c (a' b₁ b₂ c : ℂ) {N k : ℕ} (hc : NonNegPole c)
    (x y : ℂ) (p : ℕ × ℕ) :
    (b₂ / c) * shiftY2Term a' b₁ (b₂ + 1) (c + 1) N k x y p = match p.2 with
      | 0 => 0
      | n + 1 =>
        ((n + 1 : ℕ) : ℂ) * pochhammer a' (p.1 + n) * pochhammer b₁ p.1 * pochhammer b₂ (n + 1) *
          (-1 : ℂ) ^ ((p.1 + (n + 1)) * k) * pochhammer (-(N : ℂ)) ((p.1 + (n + 1)) * k) /
          (pochhammer c (p.1 + (n + 1)) * (p.1.factorial : ℂ) * ((n + 1).factorial : ℂ)) *
          x ^ p.1 * y ^ (n + 1) := by
  rw [shiftY2Term, shiftX2Term_add_c a' b₂ b₁ c hc y x (p.2, p.1)]
  cases hn : p.2 with
  | zero => simp
  | succ n => simp only [add_comm n p.1, add_comm (n + 1) p.1]; ring

/-! ### Finite-Sum Recursion Formulae for `\mathcal{F}_1^{(2)}` -/

private lemma discreteAppell2_rec_a_step (a b₁ b₂ c : ℂ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y +
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₁ * x / c) *
          discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y +
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₂ * y / c) *
          discreteAppell2 (a + 1) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  have hx : ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₁ * x / c) *
      discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (b₁ / c) * shiftX2Term (a + 1) (b₁ + 1) b₂ (c + 1) N k x y p := by
    rw [show ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₁ * x / c) =
        (b₁ / c) * ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * x) by ring,
      mul_assoc, mul_discreteAppell2_shiftX _ _ _ _ hk, Finset.mul_sum]
  have hy : ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₂ * y / c) *
      discreteAppell2 (a + 1) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (b₂ / c) * shiftY2Term (a + 1) b₁ (b₂ + 1) (c + 1) N k x y p := by
    rw [show ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₂ * y / c) =
        (b₂ / c) * ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * y) by ring,
      mul_assoc, mul_discreteAppell2_shiftY _ _ _ _ hk, Finset.mul_sum]
  rw [hx, hy, discreteAppell2_eq_finset_sum (a + 1) b₁ b₂ c le_rfl hk x y,
    discreteAppell2_eq_finset_sum a b₁ b₂ c le_rfl hk x y,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ => ?_
  rw [shiftX2Term_add_c (a + 1) b₁ b₂ c hc x y, shiftY2Term_add_c (a + 1) b₁ b₂ c hc x y]
  have hpa : ∀ d : ℕ, pochhammer (a + 1) (d + 1) =
      pochhammer a (d + 1) + ((d + 1 : ℕ) : ℂ) * pochhammer (a + 1) d := fun d => by
    rw [pochhammer_succ_right (a + 1) d, pochhammer_succ_left a d]; push_cast; ring
  cases m with
  | zero => cases n with
    | zero => simp [discreteAppell2Term_def]
    | succ n => simp only [discreteAppell2Term_def, zero_add, add_zero, hpa n]; ring
  | succ m => cases n with
    | zero => simp only [discreteAppell2Term_def, add_zero, hpa m]; ring
    | succ n =>
      simp only [discreteAppell2Term_def]
      rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega,
        show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, hpa (m + n + 1)]
      push_cast; ring

/-- Finite-sum recursion formula for `\mathcal{F}_1^{(2)}` shifting `a` by `+s`. -/
theorem discreteAppell2_rec_a_add (a b₁ b₂ c : ℂ) (s : ℕ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell2 (a + (s : ℂ)) b₁ b₂ c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y +
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₁ * x / c) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell2 (a + (r : ℂ)) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y +
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₂ * y / c) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell2 (a + (r : ℂ)) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : a + ((s + 1 : ℕ) : ℂ) = (a + (s : ℂ)) + 1 := by push_cast; ring
    rw [h1, discreteAppell2_rec_a_step (a + (s : ℂ)) b₁ b₂ c hk hc x y, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos s), Finset.sum_Icc_succ_top (Nat.succ_pos s), ← h1]
    ring

/-- Finite-sum recursion formula for `\mathcal{F}_1^{(2)}` shifting `a` by `-s`. -/
theorem discreteAppell2_rec_a_sub (a b₁ b₂ c : ℂ) (s : ℕ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell2 (a - (s : ℂ)) b₁ b₂ c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y -
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₁ * x / c) *
          ∑ r ∈ Finset.range s,
            discreteAppell2 (a - (r : ℂ)) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y -
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * b₂ * y / c) *
          ∑ r ∈ Finset.range s,
            discreteAppell2 (a - (r : ℂ)) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  have h := discreteAppell2_rec_a_add (a - (s : ℂ)) b₁ b₂ c s (N := N) hk hc x y
  rw [sub_add_cancel,
    sum_Icc_eq_sum_range_sub a s (fun u =>
      discreteAppell2 u (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y),
    sum_Icc_eq_sum_range_sub a s (fun u =>
      discreteAppell2 u b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y)] at h
  linear_combination -h

private lemma discreteAppell2_rec_b1_step (a b₁ b₂ c : ℂ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y +
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * x / c) *
          discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  have hx : ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * x / c) *
      discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (a / c) * shiftX2Term (a + 1) (b₁ + 1) b₂ (c + 1) N k x y p := by
    rw [show ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * x / c) =
        (a / c) * ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * x) by ring,
      mul_assoc, mul_discreteAppell2_shiftX _ _ _ _ hk, Finset.mul_sum]
  rw [hx, discreteAppell2_eq_finset_sum a (b₁ + 1) b₂ c le_rfl hk x y,
    discreteAppell2_eq_finset_sum a b₁ b₂ c le_rfl hk x y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ => ?_
  cases m with
  | zero => simp [discreteAppell2Term_def, shiftX2Term]
  | succ m =>
    simp only [discreteAppell2Term_def, shiftX2Term]
    have hpb : pochhammer (b₁ + 1) (m + 1) =
        pochhammer b₁ (m + 1) + ((m + 1 : ℕ) : ℂ) * pochhammer (b₁ + 1) m := by
      rw [pochhammer_succ_right (b₁ + 1) m, pochhammer_succ_left b₁ m]; push_cast; ring
    rw [show m + 1 + n = (m + n) + 1 by omega,
      pochhammer_succ_left a (m + n), pochhammer_succ_left c (m + n), hpb]
    field_simp [nonNegPole_ne_zero hc]

/-- Finite-sum recursion formula for `\mathcal{F}_1^{(2)}` shifting `b₁` by `+s`. -/
theorem discreteAppell2_rec_b1_add (a b₁ b₂ c : ℂ) (s : ℕ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell2 a (b₁ + (s : ℂ)) b₂ c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y +
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * x / c) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell2 (a + 1) (b₁ + (r : ℂ)) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : b₁ + ((s + 1 : ℕ) : ℂ) = (b₁ + (s : ℂ)) + 1 := by push_cast; ring
    rw [h1, discreteAppell2_rec_b1_step a (b₁ + (s : ℂ)) b₂ c hk hc x y, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos s), ← h1]; ring

/-- Finite-sum recursion formula for `\mathcal{F}_1^{(2)}` shifting `b₁` by `-s`. -/
theorem discreteAppell2_rec_b1_sub (a b₁ b₂ c : ℂ) (s : ℕ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell2 a (b₁ - (s : ℂ)) b₂ c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y -
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * x / c) *
          ∑ r ∈ Finset.range s,
            discreteAppell2 (a + 1) (b₁ - (r : ℂ)) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  have h := discreteAppell2_rec_b1_add a (b₁ - (s : ℂ)) b₂ c s (N := N) hk hc x y
  rw [sub_add_cancel, sum_Icc_eq_sum_range_sub b₁ s (fun u =>
    discreteAppell2 (a + 1) u b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y)] at h
  linear_combination -h

/-- Symmetric finite-sum recursion formula for `\mathcal{F}_1^{(2)}` shifting `b₂` by `+s`. -/
theorem discreteAppell2_rec_b2_add (a b₁ b₂ c : ℂ) (s : ℕ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell2 a b₁ (b₂ + (s : ℂ)) c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y +
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * y / c) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell2 (a + 1) b₁ (b₂ + (r : ℂ)) (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  rw [discreteAppell2_swap a b₁ (b₂ + (s : ℂ)), discreteAppell2_swap a b₁ b₂,
    discreteAppell2_rec_b1_add a b₂ b₁ c s hk hc y x]
  congr 2
  exact Finset.sum_congr rfl fun r _ =>
    discreteAppell2_swap (a + 1) (b₂ + (r : ℂ)) b₁ (c + 1) _ k y x

/-- Symmetric finite-sum recursion formula for `\mathcal{F}_1^{(2)}` shifting `b₂` by `-s`. -/
theorem discreteAppell2_rec_b2_sub (a b₁ b₂ c : ℂ) (s : ℕ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell2 a b₁ (b₂ - (s : ℂ)) c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y -
        ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * y / c) *
          ∑ r ∈ Finset.range s,
            discreteAppell2 (a + 1) b₁ (b₂ - (r : ℂ)) (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  rw [discreteAppell2_swap a b₁ (b₂ - (s : ℂ)), discreteAppell2_swap a b₁ b₂,
    discreteAppell2_rec_b1_sub a b₂ b₁ c s hk hc y x]
  congr 2
  exact Finset.sum_congr rfl fun r _ =>
    discreteAppell2_swap (a + 1) (b₂ - (r : ℂ)) b₁ (c + 1) _ k y x

private lemma discreteAppell2_rec_c_step (a b₁ b₂ c : ℂ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole (c - 1)) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y +
        (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * b₁ * x *
          (discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y /
            ((c - 1) * c)) +
        (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * b₂ * y *
          (discreteAppell2 (a + 1) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y /
            ((c - 1) * c)) := by
  have hc0 : NonNegPole c := nonNegPole_of_sub_one hc
  have hx : (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * b₁ * x *
      (discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y / ((c - 1) * c)) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (a / (c - 1)) * ((b₁ / c) * shiftX2Term (a + 1) (b₁ + 1) b₂ (c + 1) N k x y p) := by
    rw [show (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * b₁ * x *
        (discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y / ((c - 1) * c)) =
        (a / (c - 1)) * ((b₁ / c) * (((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * x) *
          discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y)) by
        simp only [div_eq_mul_inv, mul_inv]; ring,
      mul_discreteAppell2_shiftX _ _ _ _ hk, Finset.mul_sum, Finset.mul_sum]
  have hy : (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * b₂ * y *
      (discreteAppell2 (a + 1) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y / ((c - 1) * c)) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (a / (c - 1)) * ((b₂ / c) * shiftY2Term (a + 1) b₁ (b₂ + 1) (c + 1) N k x y p) := by
    rw [show (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * b₂ * y *
        (discreteAppell2 (a + 1) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y / ((c - 1) * c)) =
        (a / (c - 1)) * ((b₂ / c) * (((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * y) *
          discreteAppell2 (a + 1) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y)) by
        simp only [div_eq_mul_inv, mul_inv]; ring,
      mul_discreteAppell2_shiftY _ _ _ _ hk, Finset.mul_sum, Finset.mul_sum]
  rw [hx, hy, discreteAppell2_eq_finset_sum a b₁ b₂ (c - 1) le_rfl hk x y,
    discreteAppell2_eq_finset_sum a b₁ b₂ c le_rfl hk x y,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ => ?_
  rw [shiftX2Term_add_c (a + 1) b₁ b₂ c hc0 x y, shiftY2Term_add_c (a + 1) b₁ b₂ c hc0 x y]
  have hinv : ∀ d : ℕ, (pochhammer (c - 1) (d + 1))⁻¹ =
      (pochhammer c (d + 1))⁻¹ +
        ((d + 1 : ℕ) : ℂ) * ((c - 1) * pochhammer c (d + 1))⁻¹ := fun d => by
    rw [show pochhammer (c - 1) (d + 1) = (c - 1) * pochhammer c d by
        rw [pochhammer_succ_left (c - 1) d]; ring_nf, pochhammer_succ_right c d]
    field_simp [nonNegPole_ne_zero hc, pochhammer_ne_zero hc0 d, nonNegPole_add_ne_zero hc0 d]
    push_cast; ring
  cases m with
  | zero => cases n with
    | zero => simp [discreteAppell2Term_def]
    | succ n =>
      simp only [discreteAppell2Term_def, zero_add, div_eq_mul_inv, mul_inv,
        hinv n, pochhammer_succ_left a n]; ring
  | succ m => cases n with
    | zero =>
      simp only [discreteAppell2Term_def, add_zero, div_eq_mul_inv, mul_inv,
        hinv m, pochhammer_succ_left a m]; ring
    | succ n =>
      simp only [discreteAppell2Term_def]
      rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega,
        show m + 1 + (n + 1) = (m + n + 1) + 1 by omega]
      simp only [div_eq_mul_inv, mul_inv, hinv (m + n + 1), pochhammer_succ_left a (m + n + 1)]
      push_cast; ring

/-- Finite-sum recursion formula for `\mathcal{F}_1^{(2)}` shifting `c` by `-s`. -/
theorem discreteAppell2_rec_c_sub (a b₁ b₂ c : ℂ) (s : ℕ)
    {N k : ℕ} (hk : 0 < k) (hc : NonNegPole (c - (s : ℂ))) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ (c - (s : ℂ)) (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y +
        (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * b₁ * x *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 2 - (r : ℂ)) ((N : ℂ) - (k : ℂ)) k x y /
              ((c - (r : ℂ)) * (c - (r : ℂ) + 1)) +
        (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * a * b₂ * y *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell2 (a + 1) b₁ (b₂ + 1) (c + 2 - (r : ℂ)) ((N : ℂ) - (k : ℂ)) k x y /
              ((c - (r : ℂ)) * (c - (r : ℂ) + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hcs : NonNegPole (c - (s : ℂ)) := nonNegPole_sub_nat hc (Nat.le_succ s)
    have hstep_c : NonNegPole ((c - (s : ℂ)) - 1) := by
      rwa [show (c - (s : ℂ)) - 1 = c - ((s + 1 : ℕ) : ℂ) by push_cast; ring]
    have h1 : c - ((s + 1 : ℕ) : ℂ) = (c - (s : ℂ)) - 1 := by push_cast; ring
    have h2 : (c - (s : ℂ)) + 1 = c + 2 - ((s + 1 : ℕ) : ℂ) := by push_cast; ring
    have h3 : c - (s : ℂ) = c - ((s + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [h1, discreteAppell2_rec_c_step a b₁ b₂ (c - (s : ℂ)) hk hstep_c x y, ih hcs,
      Finset.sum_Icc_succ_top (Nat.succ_pos s), Finset.sum_Icc_succ_top (Nat.succ_pos s),
      h2, ← h1, h3]; ring

/-! ### Bivariate polynomial and Euler operator helpers -/

private noncomputable def bivarPoly2 (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) (x y : ℂ) : ℂ :=
  ∑ p ∈ S, C p * x ^ p.1 * y ^ p.2

private noncomputable def appell2Coeff (a b₁ b₂ c t : ℂ) (k : ℕ) (p : ℕ × ℕ) : ℂ :=
  pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ))

private lemma discreteAppell2_eq_bivarPoly2 (a b₁ b₂ c : ℂ) {n N k : ℕ}
    (hn : n ≤ N) (hk : 0 < k) :
    discreteAppell2 a b₁ b₂ c (n : ℂ) k =
      bivarPoly2 (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
        (appell2Coeff a b₁ b₂ c (n : ℂ) k) := by
  ext x y; rw [discreteAppell2_eq_finset_sum a b₁ b₂ c hn hk x y]
  refine Finset.sum_congr rfl fun p _ => ?_; rw [discreteAppell2Term_def]; rfl

private lemma thetaX_bivarPoly2 (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    thetaX (bivarPoly2 S C) = bivarPoly2 S (fun p => (p.1 : ℂ) * C p) := by
  ext x y; simp only [thetaX_apply, bivarPoly2]
  have hd : HasDerivAt (fun u => ∑ p ∈ S, C p * u ^ p.1 * y ^ p.2)
      (∑ p ∈ S, C p * ((p.1 : ℂ) * x ^ (p.1 - 1)) * y ^ p.2) x :=
    HasDerivAt.fun_sum fun p _ => ((hasDerivAt_pow p.1 x).const_mul (C p)).mul_const (y ^ p.2)
  rw [hd.deriv, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
  cases p.1 with | zero => simp | succ m => rw [Nat.succ_sub_one, pow_succ]; ring

private lemma phiY_bivarPoly2 (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    phiY (bivarPoly2 S C) = bivarPoly2 S (fun p => (p.2 : ℂ) * C p) := by
  ext x y; simp only [phiY_apply, bivarPoly2]
  have hd : HasDerivAt (fun v => ∑ p ∈ S, C p * x ^ p.1 * v ^ p.2)
      (∑ p ∈ S, C p * x ^ p.1 * ((p.2 : ℂ) * y ^ (p.2 - 1))) y :=
    HasDerivAt.fun_sum fun p _ => (hasDerivAt_pow p.2 y).const_mul (C p * x ^ p.1)
  rw [hd.deriv, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
  cases p.2 with | zero => simp | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

private lemma opThetaPhi_bivarPoly2 (α : ℂ) (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    opThetaPhi α (bivarPoly2 S C) = bivarPoly2 S (fun p => (α + p.1 + p.2) * C p) := by
  ext x y; simp only [opThetaPhi_apply, thetaX_bivarPoly2, phiY_bivarPoly2, bivarPoly2,
    Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma opTheta_bivarPoly2 (α : ℂ) (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    opTheta α (bivarPoly2 S C) = bivarPoly2 S (fun p => (α + p.1) * C p) := by
  ext x y; simp only [opTheta_apply, thetaX_bivarPoly2, bivarPoly2, Finset.mul_sum,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma opPhi_bivarPoly2 (α : ℂ) (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    opPhi α (bivarPoly2 S C) = bivarPoly2 S (fun p => (α + p.2) * C p) := by
  ext x y; simp only [opPhi_apply, phiY_bivarPoly2, bivarPoly2, Finset.mul_sum,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma opThetaPhi_const_mul (α μ : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opThetaPhi α (fun u v => μ * F u v) x y = μ * opThetaPhi α F x y := by
  simp only [opThetaPhi_apply, thetaX_apply, phiY_apply, deriv_const_mul_field]; ring

private lemma opTheta_const_mul (α μ : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opTheta α (fun u v => μ * F u v) x y = μ * opTheta α F x y := by
  simp only [opTheta_apply, thetaX_apply, deriv_const_mul_field]; ring

private lemma opPhi_const_mul (α μ : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opPhi α (fun u v => μ * F u v) x y = μ * opPhi α F x y := by
  simp only [opPhi_apply, phiY_apply, deriv_const_mul_field]; ring

private lemma appell2_op_comm {a b₁ b₂ c : ℂ} {N k : ℕ} (hk : 0 < k)
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {w₁ w₂ : ℕ × ℕ → ℂ}
    (hL₁ : ∀ S C, L₁ (bivarPoly2 S C) = bivarPoly2 S (fun p => w₁ p * C p))
    (hL₂ : ∀ S C, L₂ (bivarPoly2 S C) = bivarPoly2 S (fun p => w₂ p * C p)) (x y : ℂ) :
    L₁ (L₂ (discreteAppell2 a b₁ b₂ c (N : ℂ) k)) x y =
      L₂ (L₁ (discreteAppell2 a b₁ b₂ c (N : ℂ) k)) x y := by
  rw [discreteAppell2_eq_bivarPoly2 a b₁ b₂ c le_rfl hk, hL₂, hL₁, hL₁, hL₂]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma appell2Coeff_a (a b₁ b₂ c t : ℂ) (k : ℕ) (p : ℕ × ℕ) :
    a * appell2Coeff (a + 1) b₁ b₂ c t k p = (a + p.1 + p.2) * appell2Coeff a b₁ b₂ c t k p := by
  have h : a * pochhammer (a + 1) (p.1 + p.2) = (a + p.1 + p.2) * pochhammer a (p.1 + p.2) := by
    rw [← pochhammer_succ_left, pochhammer_succ_right]; push_cast; ring
  simp only [appell2Coeff, div_eq_mul_inv]
  linear_combination (pochhammer b₁ p.1 * pochhammer b₂ p.2 * (-1 : ℂ) ^ ((p.1 + p.2) * k) *
    pochhammer (-t) ((p.1 + p.2) * k) *
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ))⁻¹) * h

private lemma appell2Coeff_b1 (a b₁ b₂ c t : ℂ) (k : ℕ) (p : ℕ × ℕ) :
    b₁ * appell2Coeff a (b₁ + 1) b₂ c t k p = (b₁ + p.1) * appell2Coeff a b₁ b₂ c t k p := by
  have h : b₁ * pochhammer (b₁ + 1) p.1 = (b₁ + p.1) * pochhammer b₁ p.1 := by
    rw [← pochhammer_succ_left, pochhammer_succ_right]; ring
  simp only [appell2Coeff, div_eq_mul_inv]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₂ p.2 * (-1 : ℂ) ^ ((p.1 + p.2) * k) *
    pochhammer (-t) ((p.1 + p.2) * k) *
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ))⁻¹) * h

private lemma appell2Coeff_b2 (a b₁ b₂ c t : ℂ) (k : ℕ) (p : ℕ × ℕ) :
    b₂ * appell2Coeff a b₁ (b₂ + 1) c t k p = (b₂ + p.2) * appell2Coeff a b₁ b₂ c t k p := by
  have h : b₂ * pochhammer (b₂ + 1) p.2 = (b₂ + p.2) * pochhammer b₂ p.2 := by
    rw [← pochhammer_succ_left, pochhammer_succ_right]; ring
  simp only [appell2Coeff, div_eq_mul_inv]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * (-1 : ℂ) ^ ((p.1 + p.2) * k) *
    pochhammer (-t) ((p.1 + p.2) * k) *
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ))⁻¹) * h

private lemma appell2Coeff_c (a b₁ b₂ c t : ℂ) (k : ℕ) (hc : NonNegPole c) (p : ℕ × ℕ) :
    (c + p.1 + p.2) * appell2Coeff a b₁ b₂ (c + 1) t k p = c * appell2Coeff a b₁ b₂ c t k p := by
  have hne : pochhammer c (p.1 + p.2) ≠ 0 := pochhammer_ne_zero hc (p.1 + p.2)
  have hne' : pochhammer (c + 1) (p.1 + p.2) ≠ 0 := by
    simpa using pochhammer_ne_zero (nonNegPole_add_nat hc 1) (p.1 + p.2)
  have hpc : c * pochhammer (c + 1) (p.1 + p.2) = (c + p.1 + p.2) * pochhammer c (p.1 + p.2) := by
    rw [← pochhammer_succ_left, pochhammer_succ_right]; push_cast; ring
  have hrat : (c + p.1 + p.2) * (pochhammer (c + 1) (p.1 + p.2))⁻¹ =
      c * (pochhammer c (p.1 + p.2))⁻¹ := by
    field_simp [hne, hne']; linear_combination -hpc
  simp only [appell2Coeff, div_eq_mul_inv, mul_inv]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) *
    (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * hrat

private lemma bivarPoly2_scale_eq {S : Finset (ℕ × ℕ)} {C₁ C₂ w : ℕ × ℕ → ℂ} {α x y : ℂ}
    (h : ∀ p, α * C₁ p = w p * C₂ p) :
    α * bivarPoly2 S C₁ x y = bivarPoly2 S (fun p => w p * C₂ p) x y := by
  simp only [bivarPoly2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, ← mul_assoc, h p]

/-! ### Eight Basic Differential Relations -/

section BasicDiffRels2

variable (a b₁ b₂ c : ℂ) {N k : ℕ} (hk : 0 < k) (x y : ℂ)
include hk

/-- Basic differential relation for `\mathcal{F}_1^{(2)}` shifting `a` to `a + 1`. -/
theorem discreteAppell2_diffRel_a_add :
    a * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y =
      opThetaPhi a (discreteAppell2 a b₁ b₂ c (N : ℂ) k) x y := by
  rw [discreteAppell2_eq_bivarPoly2 a b₁ b₂ c le_rfl hk, opThetaPhi_bivarPoly2,
    congrFun (congrFun (discreteAppell2_eq_bivarPoly2 (a + 1) b₁ b₂ c le_rfl hk) x) y]
  exact bivarPoly2_scale_eq (appell2Coeff_a a b₁ b₂ c (N : ℂ) k)
/-- Basic differential relation for `\mathcal{F}_1^{(2)}` shifting `a` to `a - 1`. -/
theorem discreteAppell2_diffRel_a_sub :
    opThetaPhi (a - 1) (discreteAppell2 (a - 1) b₁ b₂ c (N : ℂ) k) x y =
      (a - 1) * discreteAppell2 a b₁ b₂ c (N : ℂ) k x y := by
  simpa [sub_add_cancel] using (discreteAppell2_diffRel_a_add (a - 1) b₁ b₂ c (N := N) hk x y).symm
/-- Basic differential relation for `\mathcal{F}_1^{(2)}` shifting `b₁` to `b₁ + 1`. -/
theorem discreteAppell2_diffRel_b1_add :
    b₁ * discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y =
      opTheta b₁ (discreteAppell2 a b₁ b₂ c (N : ℂ) k) x y := by
  rw [discreteAppell2_eq_bivarPoly2 a b₁ b₂ c le_rfl hk, opTheta_bivarPoly2,
    congrFun (congrFun (discreteAppell2_eq_bivarPoly2 a (b₁ + 1) b₂ c le_rfl hk) x) y]
  exact bivarPoly2_scale_eq (appell2Coeff_b1 a b₁ b₂ c (N : ℂ) k)
/-- Basic differential relation for `\mathcal{F}_1^{(2)}` shifting `b₁` to `b₁ - 1`. -/
theorem discreteAppell2_diffRel_b1_sub :
    opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k) x y =
      (b₁ - 1) * discreteAppell2 a b₁ b₂ c (N : ℂ) k x y := by
  simpa [sub_add_cancel] using (discreteAppell2_diffRel_b1_add a (b₁ - 1) b₂ c (N := N) hk x y).symm
/-- Basic differential relation for `\mathcal{F}_1^{(2)}` shifting `b₂` to `b₂ + 1`. -/
theorem discreteAppell2_diffRel_b2_add :
    b₂ * discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k x y =
      opPhi b₂ (discreteAppell2 a b₁ b₂ c (N : ℂ) k) x y := by
  rw [discreteAppell2_eq_bivarPoly2 a b₁ b₂ c le_rfl hk, opPhi_bivarPoly2,
    congrFun (congrFun (discreteAppell2_eq_bivarPoly2 a b₁ (b₂ + 1) c le_rfl hk) x) y]
  exact bivarPoly2_scale_eq (appell2Coeff_b2 a b₁ b₂ c (N : ℂ) k)
/-- Basic differential relation for `\mathcal{F}_1^{(2)}` shifting `b₂` to `b₂ - 1`. -/
theorem discreteAppell2_diffRel_b2_sub :
    opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k) x y =
      (b₂ - 1) * discreteAppell2 a b₁ b₂ c (N : ℂ) k x y := by
  simpa [sub_add_cancel] using (discreteAppell2_diffRel_b2_add a b₁ (b₂ - 1) c (N := N) hk x y).symm
/-- Basic differential relation for `\mathcal{F}_1^{(2)}` shifting `c` to `c + 1`. -/
theorem discreteAppell2_diffRel_c_add (hc : NonNegPole c) :
    opThetaPhi c (discreteAppell2 a b₁ b₂ (c + 1) (N : ℂ) k) x y =
      c * discreteAppell2 a b₁ b₂ c (N : ℂ) k x y := by
  rw [discreteAppell2_eq_bivarPoly2 a b₁ b₂ (c + 1) le_rfl hk, opThetaPhi_bivarPoly2,
    congrFun (congrFun (discreteAppell2_eq_bivarPoly2 a b₁ b₂ c le_rfl hk) x) y]
  exact (bivarPoly2_scale_eq fun p => (appell2Coeff_c a b₁ b₂ c (N : ℂ) k hc p).symm).symm
/-- Basic differential relation for `\mathcal{F}_1^{(2)}` shifting `c` to `c - 1`. -/
theorem discreteAppell2_diffRel_c_sub (hc : NonNegPole (c - 1)) :
    (c - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y =
      opThetaPhi (c - 1) (discreteAppell2 a b₁ b₂ c (N : ℂ) k) x y := by
  simpa [sub_add_cancel] using
    (discreteAppell2_diffRel_c_add a b₁ b₂ (c - 1) (N := N) hk x y hc).symm

end BasicDiffRels2

/-! ### All 28 Differential Recursion Relations -/

private lemma elim2_up_down {α β : ℂ} {F F₁ F₂ : ℂ → ℂ → ℂ} {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ}
    {x y : ℂ} (h1 : α * F₁ x y = L₁ F x y) (h2 : ∀ u v, L₂ F₂ u v = β * F u v)
    (hlin : L₁ (fun u v => β * F u v) x y = β * L₁ F x y) :
    α * β * F₁ x y - L₁ (L₂ F₂) x y = 0 := by
  rw [show L₂ F₂ = fun u v => β * F u v from funext fun u => funext fun v => h2 u v, hlin, ← h1]
  ring

private lemma elim2_up_down_comm {α β : ℂ} {F F₁ F₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : α * F₁ x y = L₁ F x y) (h2 : ∀ u v, L₂ F₂ u v = β * F u v)
    (hlin : L₁ (fun u v => β * F u v) x y = β * L₁ F x y)
    (hcomm : L₂ (L₁ F₂) x y = L₁ (L₂ F₂) x y) : α * β * F₁ x y - L₂ (L₁ F₂) x y = 0 := by
  rw [hcomm]; exact elim2_up_down h1 h2 hlin

private lemma elim2_down_up {α β : ℂ} {F F₁ F₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : ∀ u v, L₁ F₁ u v = β * F u v) (h2 : α * F₂ x y = L₂ F x y)
    (hlin : L₂ (fun u v => β * F u v) x y = β * L₂ F x y)
    (hcomm : L₁ (L₂ F₁) x y = L₂ (L₁ F₁) x y) : L₁ (L₂ F₁) x y - α * β * F₂ x y = 0 := by
  rw [hcomm, show L₁ F₁ = fun u v => β * F u v from funext fun u => funext fun v => h1 u v,
    hlin, ← h2]; ring

private lemma elim2_up_up {α₁ α₂ : ℂ} {F F₁ F₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : ∀ u v, α₁ * F₁ u v = L₁ F u v) (h2 : ∀ u v, α₂ * F₂ u v = L₂ F u v)
    (hlin1 : L₁ (fun u v => α₂ * F₂ u v) x y = α₂ * L₁ F₂ x y)
    (hlin2 : L₂ (fun u v => α₁ * F₁ u v) x y = α₁ * L₂ F₁ x y)
    (hcomm : L₂ (L₁ F) x y = L₁ (L₂ F) x y) : α₁ * L₂ F₁ x y - α₂ * L₁ F₂ x y = 0 := by
  rw [← hlin2, show (fun u v => α₁ * F₁ u v) = L₁ F from funext fun u => funext fun v => h1 u v,
    hcomm, ← show (fun u v => α₂ * F₂ u v) = L₂ F from funext fun u => funext fun v => h2 u v,
    hlin1, sub_self]

section DiffRecursions2

variable (a b₁ b₂ c : ℂ) {N k : ℕ} (hk : 0 < k) (x y : ℂ)
include hk

/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `a - 1`. -/
theorem discreteAppell2_diffRec_aAdd_aSub :
    a * (a - 1) * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y -
      opThetaPhi a (opThetaPhi (a - 1) (discreteAppell2 (a - 1) b₁ b₂ c (N : ℂ) k)) x y = 0 :=
  elim2_up_down (discreteAppell2_diffRel_a_add a b₁ b₂ c hk x y)
    (discreteAppell2_diffRel_a_sub a b₁ b₂ c hk) (opThetaPhi_const_mul a (a - 1) _ x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `b₁ - 1`. -/
theorem discreteAppell2_diffRec_aAdd_b1Sub :
    a * (b₁ - 1) * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y -
      opThetaPhi a (opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k)) x y = 0 :=
  elim2_up_down (discreteAppell2_diffRel_a_add a b₁ b₂ c hk x y)
    (discreteAppell2_diffRel_b1_sub a b₁ b₂ c hk) (opThetaPhi_const_mul a (b₁ - 1) _ x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `b₂ - 1`. -/
theorem discreteAppell2_diffRec_aAdd_b2Sub :
    a * (b₂ - 1) * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y -
      opThetaPhi a (opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k)) x y = 0 :=
  elim2_up_down (discreteAppell2_diffRel_a_add a b₁ b₂ c hk x y)
    (discreteAppell2_diffRel_b2_sub a b₁ b₂ c hk) (opThetaPhi_const_mul a (b₂ - 1) _ x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `c + 1`. -/
theorem discreteAppell2_diffRec_aAdd_cAdd (hc : NonNegPole c) :
    a * c * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y -
      opThetaPhi a (opThetaPhi c (discreteAppell2 a b₁ b₂ (c + 1) (N : ℂ) k)) x y = 0 :=
  elim2_up_down (discreteAppell2_diffRel_a_add a b₁ b₂ c hk x y)
    (fun u v => discreteAppell2_diffRel_c_add a b₁ b₂ c hk u v hc) (opThetaPhi_const_mul a c _ x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `b₁ + 1`. -/
theorem discreteAppell2_diffRec_aAdd_b1Add :
    a * opTheta b₁ (discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k) x y -
      b₁ * opThetaPhi a (discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k) x y = 0 :=
  elim2_up_up (discreteAppell2_diffRel_a_add a b₁ b₂ c hk)
    (discreteAppell2_diffRel_b1_add a b₁ b₂ c hk) (opThetaPhi_const_mul a b₁ _ x y)
    (opTheta_const_mul b₁ a _ x y)
    (appell2_op_comm hk (opTheta_bivarPoly2 b₁) (opThetaPhi_bivarPoly2 a) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `b₂ + 1`. -/
theorem discreteAppell2_diffRec_aAdd_b2Add :
    a * opPhi b₂ (discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k) x y -
      b₂ * opThetaPhi a (discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k) x y = 0 :=
  elim2_up_up (discreteAppell2_diffRel_a_add a b₁ b₂ c hk)
    (discreteAppell2_diffRel_b2_add a b₁ b₂ c hk) (opThetaPhi_const_mul a b₂ _ x y)
    (opPhi_const_mul b₂ a _ x y)
    (appell2_op_comm hk (opPhi_bivarPoly2 b₂) (opThetaPhi_bivarPoly2 a) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `c - 1`. -/
theorem discreteAppell2_diffRec_aAdd_cSub (hc : NonNegPole (c - 1)) :
    a * opThetaPhi (c - 1) (discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k) x y -
      (c - 1) * opThetaPhi a (discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k) x y = 0 :=
  elim2_up_up (discreteAppell2_diffRel_a_add a b₁ b₂ c hk)
    (fun u v => discreteAppell2_diffRel_c_sub a b₁ b₂ c hk u v hc)
    (opThetaPhi_const_mul a (c - 1) _ x y) (opThetaPhi_const_mul (c - 1) a _ x y)
    (appell2_op_comm hk (opThetaPhi_bivarPoly2 (c - 1)) (opThetaPhi_bivarPoly2 a) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `b₁ + 1`. -/
theorem discreteAppell2_diffRec_aSub_b1Add :
    opThetaPhi (a - 1) (opTheta b₁ (discreteAppell2 (a - 1) b₁ b₂ c (N : ℂ) k)) x y -
      b₁ * (a - 1) * discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y = 0 :=
  elim2_down_up (discreteAppell2_diffRel_a_sub a b₁ b₂ c hk)
    (discreteAppell2_diffRel_b1_add a b₁ b₂ c hk x y) (opTheta_const_mul b₁ (a - 1) _ x y)
    (appell2_op_comm hk (opThetaPhi_bivarPoly2 (a - 1)) (opTheta_bivarPoly2 b₁) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `b₂ + 1`. -/
theorem discreteAppell2_diffRec_aSub_b2Add :
    opThetaPhi (a - 1) (opPhi b₂ (discreteAppell2 (a - 1) b₁ b₂ c (N : ℂ) k)) x y -
      b₂ * (a - 1) * discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k x y = 0 :=
  elim2_down_up (discreteAppell2_diffRel_a_sub a b₁ b₂ c hk)
    (discreteAppell2_diffRel_b2_add a b₁ b₂ c hk x y) (opPhi_const_mul b₂ (a - 1) _ x y)
    (appell2_op_comm hk (opThetaPhi_bivarPoly2 (a - 1)) (opPhi_bivarPoly2 b₂) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `c - 1`. -/
theorem discreteAppell2_diffRec_aSub_cSub (hc : NonNegPole (c - 1)) :
    opThetaPhi (a - 1) (opThetaPhi (c - 1) (discreteAppell2 (a - 1) b₁ b₂ c (N : ℂ) k)) x y -
      (c - 1) * (a - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y = 0 :=
  elim2_down_up (discreteAppell2_diffRel_a_sub a b₁ b₂ c hk)
    (discreteAppell2_diffRel_c_sub a b₁ b₂ c hk x y hc)
    (opThetaPhi_const_mul (c - 1) (a - 1) _ x y)
    (appell2_op_comm hk (opThetaPhi_bivarPoly2 (a - 1)) (opThetaPhi_bivarPoly2 (c - 1)) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `b₁ - 1`. -/
theorem discreteAppell2_diffRec_aSub_b1Sub :
    (b₁ - 1) * opThetaPhi (a - 1) (discreteAppell2 (a - 1) b₁ b₂ c (N : ℂ) k) x y -
      (a - 1) * opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k) x y = 0 := by
  rw [discreteAppell2_diffRel_a_sub a b₁ b₂ c hk, discreteAppell2_diffRel_b1_sub a b₁ b₂ c hk]; ring
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `b₂ - 1`. -/
theorem discreteAppell2_diffRec_aSub_b2Sub :
    (b₂ - 1) * opThetaPhi (a - 1) (discreteAppell2 (a - 1) b₁ b₂ c (N : ℂ) k) x y -
      (a - 1) * opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k) x y = 0 := by
  rw [discreteAppell2_diffRel_a_sub a b₁ b₂ c hk, discreteAppell2_diffRel_b2_sub a b₁ b₂ c hk]; ring
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `c + 1`. -/
theorem discreteAppell2_diffRec_aSub_cAdd (hc : NonNegPole c) :
    c * opThetaPhi (a - 1) (discreteAppell2 (a - 1) b₁ b₂ c (N : ℂ) k) x y -
      (a - 1) * opThetaPhi c (discreteAppell2 a b₁ b₂ (c + 1) (N : ℂ) k) x y = 0 := by
  rw [discreteAppell2_diffRel_a_sub a b₁ b₂ c hk,
    discreteAppell2_diffRel_c_add a b₁ b₂ c hk x y hc]; ring
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ + 1` and `b₁ - 1`. -/
theorem discreteAppell2_diffRec_b1Add_b1Sub :
    b₁ * (b₁ - 1) * discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y -
      opTheta b₁ (opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k)) x y = 0 :=
  elim2_up_down (discreteAppell2_diffRel_b1_add a b₁ b₂ c hk x y)
    (discreteAppell2_diffRel_b1_sub a b₁ b₂ c hk) (opTheta_const_mul b₁ (b₁ - 1) _ x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ + 1` and `b₂ + 1`. -/
theorem discreteAppell2_diffRec_b1Add_b2Add :
    b₁ * opPhi b₂ (discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k) x y -
      b₂ * opTheta b₁ (discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k) x y = 0 :=
  elim2_up_up (discreteAppell2_diffRel_b1_add a b₁ b₂ c hk)
    (discreteAppell2_diffRel_b2_add a b₁ b₂ c hk) (opTheta_const_mul b₁ b₂ _ x y)
    (opPhi_const_mul b₂ b₁ _ x y)
    (appell2_op_comm hk (opPhi_bivarPoly2 b₂) (opTheta_bivarPoly2 b₁) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ + 1` and `b₂ - 1`. -/
theorem discreteAppell2_diffRec_b1Add_b2Sub :
    b₁ * (b₂ - 1) * discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y -
      opTheta b₁ (opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k)) x y = 0 :=
  elim2_up_down (discreteAppell2_diffRel_b1_add a b₁ b₂ c hk x y)
    (discreteAppell2_diffRel_b2_sub a b₁ b₂ c hk) (opTheta_const_mul b₁ (b₂ - 1) _ x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ + 1` and `c - 1`. -/
theorem discreteAppell2_diffRec_b1Add_cSub (hc : NonNegPole (c - 1)) :
    b₁ * opThetaPhi (c - 1) (discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k) x y -
      (c - 1) * opTheta b₁ (discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k) x y = 0 :=
  elim2_up_up (discreteAppell2_diffRel_b1_add a b₁ b₂ c hk)
    (fun u v => discreteAppell2_diffRel_c_sub a b₁ b₂ c hk u v hc)
    (opTheta_const_mul b₁ (c - 1) _ x y) (opThetaPhi_const_mul (c - 1) b₁ _ x y)
    (appell2_op_comm hk (opThetaPhi_bivarPoly2 (c - 1)) (opTheta_bivarPoly2 b₁) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ + 1` and `c + 1`. -/
theorem discreteAppell2_diffRec_b1Add_cAdd (hc : NonNegPole c) :
    b₁ * c * discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y -
      opThetaPhi c (opTheta b₁ (discreteAppell2 a b₁ b₂ (c + 1) (N : ℂ) k)) x y = 0 :=
  elim2_up_down_comm (discreteAppell2_diffRel_b1_add a b₁ b₂ c hk x y)
    (fun u v => discreteAppell2_diffRel_c_add a b₁ b₂ c hk u v hc) (opTheta_const_mul b₁ c _ x y)
    (appell2_op_comm hk (opThetaPhi_bivarPoly2 c) (opTheta_bivarPoly2 b₁) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ + 1` and `b₁ - 1`. -/
theorem discreteAppell2_diffRec_b2Add_b1Sub :
    b₂ * (b₁ - 1) * discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k x y -
      opPhi b₂ (opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k)) x y = 0 :=
  elim2_up_down (discreteAppell2_diffRel_b2_add a b₁ b₂ c hk x y)
    (discreteAppell2_diffRel_b1_sub a b₁ b₂ c hk) (opPhi_const_mul b₂ (b₁ - 1) _ x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ + 1` and `b₂ - 1`. -/
theorem discreteAppell2_diffRec_b2Add_b2Sub :
    b₂ * (b₂ - 1) * discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k x y -
      opPhi b₂ (opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k)) x y = 0 :=
  elim2_up_down (discreteAppell2_diffRel_b2_add a b₁ b₂ c hk x y)
    (discreteAppell2_diffRel_b2_sub a b₁ b₂ c hk) (opPhi_const_mul b₂ (b₂ - 1) _ x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ + 1` and `c - 1`. -/
theorem discreteAppell2_diffRec_b2Add_cSub (hc : NonNegPole (c - 1)) :
    b₂ * opThetaPhi (c - 1) (discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k) x y -
      (c - 1) * opPhi b₂ (discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k) x y = 0 :=
  elim2_up_up (discreteAppell2_diffRel_b2_add a b₁ b₂ c hk)
    (fun u v => discreteAppell2_diffRel_c_sub a b₁ b₂ c hk u v hc)
    (opPhi_const_mul b₂ (c - 1) _ x y) (opThetaPhi_const_mul (c - 1) b₂ _ x y)
    (appell2_op_comm hk (opThetaPhi_bivarPoly2 (c - 1)) (opPhi_bivarPoly2 b₂) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ + 1` and `c + 1`. -/
theorem discreteAppell2_diffRec_b2Add_cAdd (hc : NonNegPole c) :
    b₂ * c * discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k x y -
      opThetaPhi c (opPhi b₂ (discreteAppell2 a b₁ b₂ (c + 1) (N : ℂ) k)) x y = 0 :=
  elim2_up_down_comm (discreteAppell2_diffRel_b2_add a b₁ b₂ c hk x y)
    (fun u v => discreteAppell2_diffRel_c_add a b₁ b₂ c hk u v hc) (opPhi_const_mul b₂ c _ x y)
    (appell2_op_comm hk (opThetaPhi_bivarPoly2 c) (opPhi_bivarPoly2 b₂) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ - 1` and `b₂ - 1`. -/
theorem discreteAppell2_diffRec_b1Sub_b2Sub :
    (b₂ - 1) * opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k) x y -
      (b₁ - 1) * opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k) x y = 0 := by
  rw [discreteAppell2_diffRel_b1_sub a b₁ b₂ c hk,
    discreteAppell2_diffRel_b2_sub a b₁ b₂ c hk]; ring
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ - 1` and `c - 1`. -/
theorem discreteAppell2_diffRec_b1Sub_cSub (hc : NonNegPole (c - 1)) :
    opTheta (b₁ - 1) (opThetaPhi (c - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k)) x y -
      (c - 1) * (b₁ - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y = 0 :=
  elim2_down_up (discreteAppell2_diffRel_b1_sub a b₁ b₂ c hk)
    (discreteAppell2_diffRel_c_sub a b₁ b₂ c hk x y hc)
    (opThetaPhi_const_mul (c - 1) (b₁ - 1) _ x y)
    (appell2_op_comm hk (opTheta_bivarPoly2 (b₁ - 1)) (opThetaPhi_bivarPoly2 (c - 1)) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ - 1` and `c + 1`. -/
theorem discreteAppell2_diffRec_b1Sub_cAdd (hc : NonNegPole c) :
    c * opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k) x y -
      (b₁ - 1) * opThetaPhi c (discreteAppell2 a b₁ b₂ (c + 1) (N : ℂ) k) x y = 0 := by
  rw [discreteAppell2_diffRel_b1_sub a b₁ b₂ c hk,
    discreteAppell2_diffRel_c_add a b₁ b₂ c hk x y hc]; ring
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ - 1` and `c - 1`. -/
theorem discreteAppell2_diffRec_b2Sub_cSub (hc : NonNegPole (c - 1)) :
    opPhi (b₂ - 1) (opThetaPhi (c - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k)) x y -
      (c - 1) * (b₂ - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y = 0 :=
  elim2_down_up (discreteAppell2_diffRel_b2_sub a b₁ b₂ c hk)
    (discreteAppell2_diffRel_c_sub a b₁ b₂ c hk x y hc)
    (opThetaPhi_const_mul (c - 1) (b₂ - 1) _ x y)
    (appell2_op_comm hk (opPhi_bivarPoly2 (b₂ - 1)) (opThetaPhi_bivarPoly2 (c - 1)) x y)
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ - 1` and `c + 1`. -/
theorem discreteAppell2_diffRec_b2Sub_cAdd (hc : NonNegPole c) :
    c * opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k) x y -
      (b₂ - 1) * opThetaPhi c (discreteAppell2 a b₁ b₂ (c + 1) (N : ℂ) k) x y = 0 := by
  rw [discreteAppell2_diffRel_b2_sub a b₁ b₂ c hk,
    discreteAppell2_diffRel_c_add a b₁ b₂ c hk x y hc]; ring
/-- Differential recursion for `\mathcal{F}_1^{(2)}` combining `c - 1` and `c + 1`. -/
theorem discreteAppell2_diffRec_cSub_cAdd (hc : NonNegPole (c - 1)) :
    c * (c - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y -
      opThetaPhi (c - 1) (opThetaPhi c (discreteAppell2 a b₁ b₂ (c + 1) (N : ℂ) k)) x y = 0 := by
  have h := elim2_up_down (discreteAppell2_diffRel_c_sub a b₁ b₂ c (N := N) hk x y hc)
    (fun u v => discreteAppell2_diffRel_c_add a b₁ b₂ c (N := N) hk u v (nonNegPole_of_sub_one hc))
    (opThetaPhi_const_mul (c - 1) c (discreteAppell2 a b₁ b₂ c (N : ℂ) k) x y)
  linear_combination h

end DiffRecursions2

/-! ### Difference-differential bridge lemmas -/

private lemma thetaOp_pochhammer_neg (r : ℕ) (t : ℂ) :
    DiscreteDiff.discreteTheta (fun s => pochhammer (-s) r) t = (r : ℂ) * pochhammer (-t) r := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [DiscreteDiff.discreteTheta_apply]
    rw [show -(t - 1) = -t + 1 by ring, pochhammer_succ_left (-t) r,
      pochhammer_succ_right (-t + 1) r]; push_cast; ring

private def AgreeOnNat (N : ℕ) (G H : ℂ → ℂ) : Prop :=
  ∀ n ≤ N, G (n : ℂ) = H (n : ℂ)

private lemma opDiscT_agree {N k : ℕ} {α : ℂ} {G H : ℂ → ℂ} (h : AgreeOnNat N G H) :
    AgreeOnNat N (opDiscT k α G) (opDiscT k α H) := by
  intro n hn
  cases n with
  | zero =>
    have h0 := h 0 hn; simp at h0; simp [opDiscT_apply, DiscreteDiff.discreteTheta_apply, h0]
  | succ m =>
    simp only [opDiscT_apply, DiscreteDiff.discreteTheta_apply]
    rw [show ((m + 1 : ℕ) : ℂ) - 1 = (m : ℂ) by push_cast; ring,
      h (m + 1) hn, h m (Nat.le_of_succ_le hn)]

private lemma appell2Coeff_thetaOp (a b₁ b₂ c t : ℂ) (k : ℕ) (p : ℕ × ℕ) :
    t * (appell2Coeff a b₁ b₂ c t k p - appell2Coeff a b₁ b₂ c (t - 1) k p) =
      (((p.1 + p.2) * k : ℕ) : ℂ) * appell2Coeff a b₁ b₂ c t k p := by
  have h := thetaOp_pochhammer_neg ((p.1 + p.2) * k) t
  simp only [DiscreteDiff.discreteTheta_apply] at h; simp only [appell2Coeff, div_eq_mul_inv]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ ((p.1 + p.2) * k) *
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ))⁻¹) * h

private lemma opDiscT_weightedPoly (N k : ℕ) (hk : 0 < k) (a b₁ b₂ c α : ℂ)
    (w : ℕ × ℕ → ℂ) (x y t : ℂ) :
    opDiscT k α (fun s => bivarPoly2 (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
        (fun p => w p * appell2Coeff a b₁ b₂ c s k p) x y) t =
      bivarPoly2 (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
        (fun p => (α + p.1 + p.2) * w p * appell2Coeff a b₁ b₂ c t k p) x y := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  simp only [opDiscT_apply, DiscreteDiff.discreteTheta_apply, bivarPoly2,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdiff : t * (w p * appell2Coeff a b₁ b₂ c t k p * x ^ p.1 * y ^ p.2 -
        w p * appell2Coeff a b₁ b₂ c (t - 1) k p * x ^ p.1 * y ^ p.2) =
      (((p.1 + p.2) * k : ℕ) : ℂ) * (w p * appell2Coeff a b₁ b₂ c t k p * x ^ p.1 * y ^ p.2) := by
    linear_combination (w p * x ^ p.1 * y ^ p.2) * appell2Coeff_thetaOp a b₁ b₂ c t k p
  rw [hdiff]; push_cast; field_simp [hk0]; ring

private lemma opDiscT_op_eq_opThetaPhi {a b₁ b₂ c α : ℂ} {N k : ℕ} (hk : 0 < k)
    {L : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {w : ℕ × ℕ → ℂ}
    (hL : ∀ S C, L (bivarPoly2 S C) = bivarPoly2 S (fun p => w p * C p)) (x y : ℂ) :
    opDiscT k α (fun t => L (discreteAppell2 a b₁ b₂ c t k) x y) (N : ℂ) =
      opThetaPhi α (L (discreteAppell2 a b₁ b₂ c (N : ℂ) k)) x y := by
  have hag : AgreeOnNat N (fun t => L (discreteAppell2 a b₁ b₂ c t k) x y)
      (fun t => bivarPoly2 (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
        (fun p => w p * appell2Coeff a b₁ b₂ c t k p) x y) := by
    intro n hn; dsimp only; rw [discreteAppell2_eq_bivarPoly2 a b₁ b₂ c hn hk, hL]
  rw [opDiscT_agree hag N le_rfl, opDiscT_weightedPoly N k hk a b₁ b₂ c α w x y (N : ℂ),
    discreteAppell2_eq_bivarPoly2 a b₁ b₂ c le_rfl hk, hL, opThetaPhi_bivarPoly2]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma opDiscT_eq_opThetaPhi (a b₁ b₂ c α : ℂ) {N k : ℕ} (hk : 0 < k) (x y : ℂ) :
    opDiscT k α (fun t => discreteAppell2 a b₁ b₂ c t k x y) (N : ℂ) =
      opThetaPhi α (discreteAppell2 a b₁ b₂ c (N : ℂ) k) x y :=
  opDiscT_op_eq_opThetaPhi (L := id) (w := fun _ => 1) hk
    (fun S C => by ext u v; simp [bivarPoly2]) x y

private lemma opDiscT_opDiscT_eq_opThetaPhi (a b₁ b₂ c α β : ℂ) {N k : ℕ} (hk : 0 < k) (x y : ℂ) :
    opDiscT k α (opDiscT k β (fun t => discreteAppell2 a b₁ b₂ c t k x y)) (N : ℂ) =
      opThetaPhi α (opThetaPhi β (discreteAppell2 a b₁ b₂ c (N : ℂ) k)) x y := by
  have h1 : AgreeOnNat N (opDiscT k β (fun t => discreteAppell2 a b₁ b₂ c t k x y))
      (fun t => bivarPoly2 (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
        (fun p => (β + p.1 + p.2) * appell2Coeff a b₁ b₂ c t k p) x y) := by
    intro n hn; dsimp only
    rw [opDiscT_eq_opThetaPhi a b₁ b₂ c β hk x y, discreteAppell2_eq_bivarPoly2 a b₁ b₂ c hn hk,
      opThetaPhi_bivarPoly2]
  rw [opDiscT_agree h1 N le_rfl,
    opDiscT_weightedPoly N k hk a b₁ b₂ c α (fun p => β + p.1 + p.2) x y (N : ℂ),
    discreteAppell2_eq_bivarPoly2 a b₁ b₂ c le_rfl hk, opThetaPhi_bivarPoly2, opThetaPhi_bivarPoly2]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma opDiscT_fun_eq_opThetaPhi (a b₁ b₂ c α : ℂ) {N k : ℕ} (hk : 0 < k) :
    (fun u v => opDiscT k α (fun t => discreteAppell2 a b₁ b₂ c t k u v) (N : ℂ)) =
      opThetaPhi α (discreteAppell2 a b₁ b₂ c (N : ℂ) k) :=
  funext fun u => funext fun v => opDiscT_eq_opThetaPhi a b₁ b₂ c α hk u v

/-! ### Eight Basic Difference-Differential Relations -/

section BasicDiffDiscRels2

variable (a b₁ b₂ c : ℂ) {N k : ℕ} (hk : 0 < k) (x y : ℂ)
include hk

/-- Basic difference-differential relation for `\mathcal{F}_1^{(2)}` shifting `a` to `a + 1`. -/
theorem discreteAppell2_diffDiscRel_a_add :
    a * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y =
      opDiscT k a (fun t => discreteAppell2 a b₁ b₂ c t k x y) (N : ℂ) := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]; exact discreteAppell2_diffRel_a_add a b₁ b₂ c hk x y
/-- Basic difference-differential relation for `\mathcal{F}_1^{(2)}` shifting `a` to `a - 1`. -/
theorem discreteAppell2_diffDiscRel_a_sub :
    opDiscT k (a - 1) (fun t => discreteAppell2 (a - 1) b₁ b₂ c t k x y) (N : ℂ) =
      (a - 1) * discreteAppell2 a b₁ b₂ c (N : ℂ) k x y := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]; exact discreteAppell2_diffRel_a_sub a b₁ b₂ c hk x y
/-- Basic difference-differential relation for `\mathcal{F}_1^{(2)}` shifting `b₁` to `b₁ + 1`. -/
theorem discreteAppell2_diffDiscRel_b1_add :
    b₁ * discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y =
      opTheta b₁ (discreteAppell2 a b₁ b₂ c (N : ℂ) k) x y :=
  discreteAppell2_diffRel_b1_add a b₁ b₂ c hk x y
/-- Basic difference-differential relation for `\mathcal{F}_1^{(2)}` shifting `b₁` to `b₁ - 1`. -/
theorem discreteAppell2_diffDiscRel_b1_sub :
    opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k) x y =
      (b₁ - 1) * discreteAppell2 a b₁ b₂ c (N : ℂ) k x y :=
  discreteAppell2_diffRel_b1_sub a b₁ b₂ c hk x y
/-- Basic difference-differential relation for `\mathcal{F}_1^{(2)}` shifting `b₂` to `b₂ + 1`. -/
theorem discreteAppell2_diffDiscRel_b2_add :
    b₂ * discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k x y =
      opPhi b₂ (discreteAppell2 a b₁ b₂ c (N : ℂ) k) x y :=
  discreteAppell2_diffRel_b2_add a b₁ b₂ c hk x y
/-- Basic difference-differential relation for `\mathcal{F}_1^{(2)}` shifting `b₂` to `b₂ - 1`. -/
theorem discreteAppell2_diffDiscRel_b2_sub :
    opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k) x y =
      (b₂ - 1) * discreteAppell2 a b₁ b₂ c (N : ℂ) k x y :=
  discreteAppell2_diffRel_b2_sub a b₁ b₂ c hk x y
/-- Basic difference-differential relation for `\mathcal{F}_1^{(2)}` shifting `c` to `c - 1`. -/
theorem discreteAppell2_diffDiscRel_c_sub (hc : NonNegPole (c - 1)) :
    (c - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y =
      opDiscT k (c - 1) (fun t => discreteAppell2 a b₁ b₂ c t k x y) (N : ℂ) := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]; exact discreteAppell2_diffRel_c_sub a b₁ b₂ c hk x y hc
/-- Basic difference-differential relation for `\mathcal{F}_1^{(2)}` shifting `c` to `c + 1`. -/
theorem discreteAppell2_diffDiscRel_c_add (hc : NonNegPole c) :
    opDiscT k c (fun t => discreteAppell2 a b₁ b₂ (c + 1) t k x y) (N : ℂ) =
      c * discreteAppell2 a b₁ b₂ c (N : ℂ) k x y := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]; exact discreteAppell2_diffRel_c_add a b₁ b₂ c hk x y hc

end BasicDiffDiscRels2

/-! ### All 22 Difference-Differential Recursion Relations -/

section DiffDiscRecursions2

variable (a b₁ b₂ c : ℂ) {N k : ℕ} (hk : 0 < k) (x y : ℂ)
include hk

/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `a - 1`. -/
theorem discreteAppell2_diffDiscRec_aAdd_aSub :
    a * (a - 1) * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y -
      opDiscT k a (opDiscT k (a - 1)
        (fun t => discreteAppell2 (a - 1) b₁ b₂ c t k x y)) (N : ℂ) = 0 := by
  rw [opDiscT_opDiscT_eq_opThetaPhi _ _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_aAdd_aSub a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `b₁ - 1`. -/
theorem discreteAppell2_diffDiscRec_aAdd_b1Sub :
    a * (b₁ - 1) * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y -
      opDiscT k a (fun t => opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c t k) x y) (N : ℂ) =
      0 := by
  rw [opDiscT_op_eq_opThetaPhi hk (opTheta_bivarPoly2 _)]
  exact discreteAppell2_diffRec_aAdd_b1Sub a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `b₂ - 1`. -/
theorem discreteAppell2_diffDiscRec_aAdd_b2Sub :
    a * (b₂ - 1) * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y -
      opDiscT k a (fun t => opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c t k) x y) (N : ℂ) =
      0 := by
  rw [opDiscT_op_eq_opThetaPhi hk (opPhi_bivarPoly2 _)]
  exact discreteAppell2_diffRec_aAdd_b2Sub a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `c + 1`. -/
theorem discreteAppell2_diffDiscRec_aAdd_cAdd (hc : NonNegPole c) :
    a * c * discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k x y -
      opDiscT k a (opDiscT k c (fun t => discreteAppell2 a b₁ b₂ (c + 1) t k x y)) (N : ℂ) = 0 := by
  rw [opDiscT_opDiscT_eq_opThetaPhi _ _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_aAdd_cAdd a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `b₁ + 1`. -/
theorem discreteAppell2_diffDiscRec_aAdd_b1Add :
    a * opTheta b₁ (discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k) x y -
      b₁ * opDiscT k a (fun t => discreteAppell2 a (b₁ + 1) b₂ c t k x y) (N : ℂ) = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]; exact discreteAppell2_diffRec_aAdd_b1Add a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `b₂ + 1`. -/
theorem discreteAppell2_diffDiscRec_aAdd_b2Add :
    a * opPhi b₂ (discreteAppell2 (a + 1) b₁ b₂ c (N : ℂ) k) x y -
      b₂ * opDiscT k a (fun t => discreteAppell2 a b₁ (b₂ + 1) c t k x y) (N : ℂ) = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]; exact discreteAppell2_diffRec_aAdd_b2Add a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a + 1` and `c - 1`. -/
theorem discreteAppell2_diffDiscRec_aAdd_cSub (hc : NonNegPole (c - 1)) :
    a * opDiscT k (c - 1) (fun t => discreteAppell2 (a + 1) b₁ b₂ c t k x y) (N : ℂ) -
      (c - 1) * opDiscT k a (fun t => discreteAppell2 a b₁ b₂ (c - 1) t k x y) (N : ℂ) = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk, opDiscT_eq_opThetaPhi _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_aAdd_cSub a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `b₁ + 1`. -/
theorem discreteAppell2_diffDiscRec_aSub_b1Add :
    opDiscT k (a - 1) (fun t => opTheta b₁ (discreteAppell2 (a - 1) b₁ b₂ c t k) x y) (N : ℂ) -
      b₁ * (a - 1) * discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y = 0 := by
  rw [opDiscT_op_eq_opThetaPhi hk (opTheta_bivarPoly2 _)]
  exact discreteAppell2_diffRec_aSub_b1Add a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `b₂ + 1`. -/
theorem discreteAppell2_diffDiscRec_aSub_b2Add :
    opDiscT k (a - 1) (fun t => opPhi b₂ (discreteAppell2 (a - 1) b₁ b₂ c t k) x y) (N : ℂ) -
      b₂ * (a - 1) * discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k x y = 0 := by
  rw [opDiscT_op_eq_opThetaPhi hk (opPhi_bivarPoly2 _)]
  exact discreteAppell2_diffRec_aSub_b2Add a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `c - 1`. -/
theorem discreteAppell2_diffDiscRec_aSub_cSub (hc : NonNegPole (c - 1)) :
    opDiscT k (a - 1) (opDiscT k (c - 1)
      (fun t => discreteAppell2 (a - 1) b₁ b₂ c t k x y)) (N : ℂ) -
      (c - 1) * (a - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y = 0 := by
  rw [opDiscT_opDiscT_eq_opThetaPhi _ _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_aSub_cSub a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `b₁ - 1`. -/
theorem discreteAppell2_diffDiscRec_aSub_b1Sub :
    (b₁ - 1) * opDiscT k (a - 1) (fun t => discreteAppell2 (a - 1) b₁ b₂ c t k x y) (N : ℂ) -
      (a - 1) * opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k) x y = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]; exact discreteAppell2_diffRec_aSub_b1Sub a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `b₂ - 1`. -/
theorem discreteAppell2_diffDiscRec_aSub_b2Sub :
    (b₂ - 1) * opDiscT k (a - 1) (fun t => discreteAppell2 (a - 1) b₁ b₂ c t k x y) (N : ℂ) -
      (a - 1) * opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k) x y = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]; exact discreteAppell2_diffRec_aSub_b2Sub a b₁ b₂ c hk x y
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `a - 1` and `c + 1`. -/
theorem discreteAppell2_diffDiscRec_aSub_cAdd (hc : NonNegPole c) :
    c * opDiscT k (a - 1) (fun t => discreteAppell2 (a - 1) b₁ b₂ c t k x y) (N : ℂ) -
      (a - 1) * opDiscT k c (fun t => discreteAppell2 a b₁ b₂ (c + 1) t k x y) (N : ℂ) = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk, opDiscT_eq_opThetaPhi _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_aSub_cAdd a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ + 1` and `c - 1`. -/
theorem discreteAppell2_diffDiscRec_b1Add_cSub (hc : NonNegPole (c - 1)) :
    b₁ * opDiscT k (c - 1) (fun t => discreteAppell2 a (b₁ + 1) b₂ c t k x y) (N : ℂ) -
      (c - 1) * opTheta b₁ (discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k) x y = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_b1Add_cSub a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ + 1` and `c + 1`. -/
theorem discreteAppell2_diffDiscRec_b1Add_cAdd (hc : NonNegPole c) :
    b₁ * c * discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y -
      opDiscT k c (fun t => opTheta b₁ (discreteAppell2 a b₁ b₂ (c + 1) t k) x y) (N : ℂ) = 0 := by
  rw [opDiscT_op_eq_opThetaPhi hk (opTheta_bivarPoly2 _)]
  exact discreteAppell2_diffRec_b1Add_cAdd a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ + 1` and `c - 1`. -/
theorem discreteAppell2_diffDiscRec_b2Add_cSub (hc : NonNegPole (c - 1)) :
    b₂ * opDiscT k (c - 1) (fun t => discreteAppell2 a b₁ (b₂ + 1) c t k x y) (N : ℂ) -
      (c - 1) * opPhi b₂ (discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k) x y = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_b2Add_cSub a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ + 1` and `c + 1`. -/
theorem discreteAppell2_diffDiscRec_b2Add_cAdd (hc : NonNegPole c) :
    b₂ * c * discreteAppell2 a b₁ (b₂ + 1) c (N : ℂ) k x y -
      opDiscT k c (fun t => opPhi b₂ (discreteAppell2 a b₁ b₂ (c + 1) t k) x y) (N : ℂ) = 0 := by
  rw [opDiscT_op_eq_opThetaPhi hk (opPhi_bivarPoly2 _)]
  exact discreteAppell2_diffRec_b2Add_cAdd a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ - 1` and `c - 1`. -/
theorem discreteAppell2_diffDiscRec_b1Sub_cSub (hc : NonNegPole (c - 1)) :
    opTheta (b₁ - 1) (fun u v => opDiscT k (c - 1)
        (fun t => discreteAppell2 a (b₁ - 1) b₂ c t k u v) (N : ℂ)) x y -
      (c - 1) * (b₁ - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y = 0 := by
  rw [opDiscT_fun_eq_opThetaPhi _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_b1Sub_cSub a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `b₁ - 1` and `c + 1`. -/
theorem discreteAppell2_diffDiscRec_b1Sub_cAdd (hc : NonNegPole c) :
    c * opTheta (b₁ - 1) (discreteAppell2 a (b₁ - 1) b₂ c (N : ℂ) k) x y -
      (b₁ - 1) * opDiscT k c (fun t => discreteAppell2 a b₁ b₂ (c + 1) t k x y) (N : ℂ) = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_b1Sub_cAdd a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ - 1` and `c - 1`. -/
theorem discreteAppell2_diffDiscRec_b2Sub_cSub (hc : NonNegPole (c - 1)) :
    opPhi (b₂ - 1) (fun u v => opDiscT k (c - 1)
        (fun t => discreteAppell2 a b₁ (b₂ - 1) c t k u v) (N : ℂ)) x y -
      (c - 1) * (b₂ - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y = 0 := by
  rw [opDiscT_fun_eq_opThetaPhi _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_b2Sub_cSub a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `b₂ - 1` and `c + 1`. -/
theorem discreteAppell2_diffDiscRec_b2Sub_cAdd (hc : NonNegPole c) :
    c * opPhi (b₂ - 1) (discreteAppell2 a b₁ (b₂ - 1) c (N : ℂ) k) x y -
      (b₂ - 1) * opDiscT k c (fun t => discreteAppell2 a b₁ b₂ (c + 1) t k x y) (N : ℂ) = 0 := by
  rw [opDiscT_eq_opThetaPhi _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_b2Sub_cAdd a b₁ b₂ c hk x y hc
/-- Difference-differential recursion for `\mathcal{F}_1^{(2)}` combining `c - 1` and `c + 1`. -/
theorem discreteAppell2_diffDiscRec_cSub_cAdd (hc : NonNegPole (c - 1)) :
    c * (c - 1) * discreteAppell2 a b₁ b₂ (c - 1) (N : ℂ) k x y -
      opDiscT k (c - 1) (opDiscT k c
        (fun t => discreteAppell2 a b₁ b₂ (c + 1) t k x y)) (N : ℂ) = 0 := by
  rw [opDiscT_opDiscT_eq_opThetaPhi _ _ _ _ _ _ hk]
  exact discreteAppell2_diffRec_cSub_cAdd a b₁ b₂ c hk x y hc

end DiffDiscRecursions2

end

end Papers.arxiv_2401_05677
