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
# Recursion Formulae for the First Discrete Appell Function

Finite-sum recursion formulas, differential recursion relations, and difference recursion
relations for the first discrete Appell function $\mathcal{F}_1^{(1)}$ in the terminating
discrete regime.

## Main declarations

- `appell1XY`, `appell1T`: continuous- and discrete-variable views of $\mathcal{F}_1^{(1)}$.
- Finite-sum recursion formulas: `discreteAppell1_rec_a_add`, `discreteAppell1_rec_a_sub`,
  `discreteAppell1_rec_b1_add`, `discreteAppell1_rec_b1_sub`, `discreteAppell1_rec_b2_add`,
  `discreteAppell1_rec_b2_sub`, `discreteAppell1_rec_c_sub`.
- Eight basic differential relations (`discreteAppell1_diffRel_*`) and all 28 first- and
  second-order differential recursion relations (`discreteAppell1_diffRec_*`).
- Eight basic difference relations (`discreteAppell1_discRel_*`) and all 28 first- and
  second-order difference recursion relations (`discreteAppell1_discRec_*`).

## Source correspondence

Corresponds to Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of Appell function $F_1$*
(`arXiv:2401.05677v1`), `main.tex`, Section 6 (`main.tex:581–757`):
- Theorem 6.1 eqs. (6.1)–(6.5) (`main.tex:582–604`) and the symmetric $b_2 \pm s$ remark
  (`main.tex:649`).
- Basic differential relations (`main.tex:653–660`) and 28 differential recursion relations
  (`main.tex:670–703`).
- Basic difference relations (`main.tex:707–714`) and 28 difference recursion relations
  (`main.tex:718–756`).

## Formalization notes

All identities are proved in the terminating discrete regime (`t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`,
`k₁, k₂ ≥ 1`) per `Papers/arxiv_2401_05677/README.md` (`## Formalization Notes`, item 1).
-/

open scoped BigOperators

namespace Papers.arxiv_2401_05677

public section

/-- Bivariate continuous-variable view of `\mathcal{F}_1^{(1)}` in the terminating regime. -/
noncomputable abbrev appell1XY (a b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) : ℂ → ℂ → ℂ :=
  fun x y => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y

/-- Bivariate discrete-variable view of `\mathcal{F}_1^{(1)}` for fixed `(x, y)`. -/
noncomputable abbrev appell1T (a b₁ b₂ c : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ → ℂ → ℂ :=
  fun t₁ t₂ => discreteAppell1 a b₁ b₂ c t₁ t₂ k₁ k₂ x y

/-! ### Private algebraic and box-sum helpers -/

private lemma nonNegPole_ne_zero {c : ℂ} (hc : NonNegPole c) : c ≠ 0 := by
  simpa using nonNegPole_ne_neg_nat hc 0

private lemma nonNegPole_add_nat_ne_zero {c : ℂ} (hc : NonNegPole c) (n : ℕ) :
    c + (n : ℂ) ≠ 0 := fun h => nonNegPole_ne_neg_nat hc n (by linear_combination h)

private lemma nonNegPole_sub_nat {c : ℂ} {s r : ℕ}
    (hc : NonNegPole (c - (s : ℂ))) (hr : r ≤ s) : NonNegPole (c - (r : ℂ)) := by
  have h : c - (r : ℂ) = (c - (s : ℂ)) + ((s - r : ℕ) : ℂ) := by rw [Nat.cast_sub hr]; ring
  rw [h]; exact nonNegPole_add_nat hc (s - r)

private lemma nonNegPole_of_sub_one {c : ℂ} (hc : NonNegPole (c - 1)) : NonNegPole c := by
  have hc' : NonNegPole (c - ((1 : ℕ) : ℂ)) := by simpa using hc
  simpa using nonNegPole_sub_nat hc' (Nat.zero_le 1)

private lemma discreteAppell1_swap (a b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      discreteAppell1 a b₂ b₁ c t₂ t₁ k₂ k₁ y x := by
  rw [discreteAppell1_def, discreteAppell1_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, discreteAppell1Term_def]
  rw [add_comm n m]; ring

private lemma sum_Icc_eq_sum_range_sub (u : ℂ) (s : ℕ) (g : ℂ → ℂ) :
    ∑ r ∈ Finset.Icc 1 s, g (u - (s : ℂ) + (r : ℂ)) =
      ∑ r ∈ Finset.range s, g (u - (r : ℂ)) := by
  refine Finset.sum_bij (fun r _ => s - r) ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
  · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨s - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro r hr; simp only [Finset.mem_Icc] at hr; congr 1; rw [Nat.cast_sub hr.2]; ring

private noncomputable def shiftXTerm (a' b₁' b₂ c' : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) : ℂ :=
  match p.1 with
  | 0 => 0
  | m + 1 =>
    ((m + 1 : ℕ) : ℂ) * pochhammer a' (m + p.2) * pochhammer b₁' m * pochhammer b₂ p.2 *
      (-1 : ℂ) ^ ((m + 1) * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
      pochhammer (-(N₁ : ℂ)) ((m + 1) * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
      (pochhammer c' (m + p.2) * ((m + 1).factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ (m + 1) * y ^ p.2

private noncomputable def shiftYTerm (a' b₁ b₂' c' : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) : ℂ :=
  shiftXTerm a' b₂' b₁ c' N₂ N₁ k₂ k₁ y x (p.2, p.1)

private lemma mul_discreteAppell1_shiftX (a' b₁' b₂ c' : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * x) *
      discreteAppell1 a' b₁' b₂ c' ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        shiftXTerm a' b₁' b₂ c' N₁ N₂ k₁ k₂ x y p := by
  by_cases hlt : N₁ < k₁
  · rw [pochhammer_neg_nat_eq_zero hlt, mul_zero, zero_mul, zero_mul]
    symm; refine Finset.sum_eq_zero fun ⟨m, n⟩ _ => ?_
    cases m with
    | zero => rfl
    | succ m =>
      have hgt : N₁ < (m + 1) * k₁ :=
        lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k₁ (Nat.succ_pos m))
      simp only [shiftXTerm, pochhammer_neg_nat_eq_zero hgt, mul_zero, zero_mul, zero_div]
  · have hle : k₁ ≤ N₁ := Nat.le_of_not_lt hlt
    have hsub : (N₁ : ℂ) - (k₁ : ℂ) = ((N₁ - k₁ : ℕ) : ℂ) := by rw [Nat.cast_sub hle]
    rw [hsub, discreteAppell1_eq_finset_sum a' b₁' b₂ c' (Nat.sub_le N₁ k₁) le_rfl hk₁ hk₂ x y]
    rw [Finset.mul_sum, Finset.sum_product, Finset.sum_product]
    rw [Finset.sum_range_succ (n := N₁), Finset.sum_range_succ' (n := N₁)]
    have hzero : ∑ n ∈ Finset.range (N₂ + 1),
        shiftXTerm a' b₁' b₂ c' N₁ N₂ k₁ k₂ x y (0, n) = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    have hlast : ∑ n ∈ Finset.range (N₂ + 1),
        ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * x) *
          discreteAppell1Term a' b₁' b₂ c' ((N₁ - k₁ : ℕ) : ℂ) (N₂ : ℂ) k₁ k₂ x y (N₁, n) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      have hgt : N₁ - k₁ < N₁ * k₁ := by
        have := Nat.le_mul_of_pos_right N₁ hk₁; omega
      simp only [discreteAppell1Term_def, pochhammer_neg_nat_eq_zero hgt,
        mul_zero, zero_mul, zero_div]
    rw [hzero, add_zero, hlast, add_zero]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [discreteAppell1Term_def, shiftXTerm]
    have hpoch : pochhammer (-(N₁ : ℂ)) k₁ * pochhammer (-((N₁ - k₁ : ℕ) : ℂ)) (m * k₁) =
        pochhammer (-(N₁ : ℂ)) ((m + 1) * k₁) := by
      have harg : -((N₁ - k₁ : ℕ) : ℂ) = -(N₁ : ℂ) + (k₁ : ℂ) := by rw [Nat.cast_sub hle]; ring
      have hidx : (m + 1) * k₁ = k₁ + m * k₁ := by ring
      rw [harg, hidx, pochhammer_add]
    have hpow : (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁) = (-1 : ℂ) ^ ((m + 1) * k₁) := by
      rw [← pow_add]; congr 1; ring
    have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [hfac, pow_succ x m, ← hpoch, ← hpow,
      show pochhammer c' (m + n) * (((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ)) * (n.factorial : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (pochhammer c' (m + n) * (m.factorial : ℂ) * (n.factorial : ℂ)) by
        ring]
    rw [← mul_div_mul_left _ _ hm1]
    ring

private lemma mul_discreteAppell1_shiftY (a' b₁ b₂' c' : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * y) *
      discreteAppell1 a' b₁ b₂' c' (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        shiftYTerm a' b₁ b₂' c' N₁ N₂ k₁ k₂ x y p := by
  rw [discreteAppell1_swap a' b₁ b₂' c' (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y,
    mul_discreteAppell1_shiftX a' b₂' b₁ c' N₂ N₁ hk₂ hk₁ y x,
    Finset.sum_product, Finset.sum_product, Finset.sum_comm]
  rfl

private lemma inv_mul_pochhammer_succ_inv {c : ℂ} (hc : NonNegPole c) (d : ℕ) :
    c⁻¹ * (pochhammer (c + 1) d)⁻¹ = (pochhammer c (d + 1))⁻¹ := by
  have hc0 : c ≠ 0 := nonNegPole_ne_zero hc
  have hp0 : pochhammer (c + 1) d ≠ 0 := by
    simpa using pochhammer_ne_zero (nonNegPole_add_nat hc 1) d
  rw [pochhammer_succ_left c d]; field_simp [hc0, hp0]

private lemma shiftXTerm_add_c (a' b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hc : NonNegPole c)
    (x y : ℂ) (p : ℕ × ℕ) :
    (b₁ / c) * shiftXTerm a' (b₁ + 1) b₂ (c + 1) N₁ N₂ k₁ k₂ x y p =
      match p.1 with
      | 0 => 0
      | m + 1 =>
        ((m + 1 : ℕ) : ℂ) * pochhammer a' (m + p.2) * pochhammer b₁ (m + 1) * pochhammer b₂ p.2 *
          (-1 : ℂ) ^ ((m + 1) * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-(N₁ : ℂ)) ((m + 1) * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
          (pochhammer c (m + 1 + p.2) * ((m + 1).factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ (m + 1) * y ^ p.2 := by
  rcases p with ⟨m, n⟩
  cases m with
  | zero => simp only [shiftXTerm, mul_zero]
  | succ m =>
    simp only [shiftXTerm]
    rw [show m + 1 + n = (m + n) + 1 by omega, pochhammer_succ_left b₁ m]
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (b₁ * ((m + 1 : ℕ) : ℂ) * pochhammer a' (m + n) * pochhammer (b₁ + 1) m *
      pochhammer b₂ n * (-1 : ℂ) ^ ((m + 1) * k₁) * (-1 : ℂ) ^ (n * k₂) *
      pochhammer (-(N₁ : ℂ)) ((m + 1) * k₁) * pochhammer (-(N₂ : ℂ)) (n * k₂) *
      ((m + 1).factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ * x ^ (m + 1) * y ^ n) *
      inv_mul_pochhammer_succ_inv hc (m + n)

private lemma shiftYTerm_add_c (a' b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hc : NonNegPole c)
    (x y : ℂ) (p : ℕ × ℕ) :
    (b₂ / c) * shiftYTerm a' b₁ (b₂ + 1) (c + 1) N₁ N₂ k₁ k₂ x y p =
      match p.2 with
      | 0 => 0
      | n + 1 =>
        ((n + 1 : ℕ) : ℂ) * pochhammer a' (p.1 + n) * pochhammer b₁ p.1 * pochhammer b₂ (n + 1) *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ ((n + 1) * k₂) *
          pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) ((n + 1) * k₂) /
          (pochhammer c (p.1 + (n + 1)) * (p.1.factorial : ℂ) * ((n + 1).factorial : ℂ)) *
          x ^ p.1 * y ^ (n + 1) := by
  rcases p with ⟨m, n⟩
  rw [shiftYTerm, shiftXTerm_add_c a' b₂ b₁ c N₂ N₁ k₂ k₁ hc y x (n, m)]
  cases n with
  | zero => rfl
  | succ n => simp only [add_comm n m, add_comm (n + 1) m]; ring

/-! ### Finite-Sum Recursion Formulae -/

private lemma discreteAppell1_rec_a_step (a b₁ b₂ c : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell1 (a + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * b₁ * x / c) *
          discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1) ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * b₂ * y / c) *
          discreteAppell1 (a + 1) b₁ (b₂ + 1) (c + 1) (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  have hx : ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * b₁ * x / c) *
      discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1) ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (b₁ / c) * shiftXTerm (a + 1) (b₁ + 1) b₂ (c + 1) N₁ N₂ k₁ k₂ x y p := by
    rw [show ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * b₁ * x / c) =
          (b₁ / c) * ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * x) by ring,
      mul_assoc, mul_discreteAppell1_shiftX (a + 1) (b₁ + 1) b₂ (c + 1) N₁ N₂ hk₁ hk₂ x y,
      Finset.mul_sum]
  have hy : ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * b₂ * y / c) *
      discreteAppell1 (a + 1) b₁ (b₂ + 1) (c + 1) (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (b₂ / c) * shiftYTerm (a + 1) b₁ (b₂ + 1) (c + 1) N₁ N₂ k₁ k₂ x y p := by
    rw [show ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * b₂ * y / c) =
          (b₂ / c) * ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * y) by ring, mul_assoc,
      mul_discreteAppell1_shiftY (a + 1) b₁ (b₂ + 1) (c + 1) N₁ N₂ hk₁ hk₂ x y, Finset.mul_sum]
  rw [hx, hy, discreteAppell1_eq_finset_sum (a + 1) b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y,
    discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ => ?_
  rw [shiftXTerm_add_c (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ hc x y (m, n),
    shiftYTerm_add_c (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ hc x y (m, n)]
  have hpa : ∀ d : ℕ, pochhammer (a + 1) (d + 1) =
      pochhammer a (d + 1) + ((d + 1 : ℕ) : ℂ) * pochhammer (a + 1) d := fun d => by
    rw [pochhammer_succ_right (a + 1) d, pochhammer_succ_left a d]; push_cast; ring
  cases m with
  | zero => cases n with
    | zero => simp [discreteAppell1Term_def]
    | succ n => simp only [discreteAppell1Term_def, zero_add, add_zero, hpa n]; ring
  | succ m => cases n with
    | zero => simp only [discreteAppell1Term_def, add_zero, hpa m]; ring
    | succ n =>
      simp only [discreteAppell1Term_def]
      rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega,
        show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, hpa (m + n + 1)]; push_cast; ring

/-- Finite-sum recursion formula shifting `a` by `+s` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_rec_a_add (a b₁ b₂ c : ℂ) (s N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell1 (a + (s : ℂ)) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * b₁ * x / c) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell1 (a + (r : ℂ)) (b₁ + 1) b₂ (c + 1)
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * b₂ * y / c) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell1 (a + (r : ℂ)) b₁ (b₂ + 1) (c + 1)
              (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : a + ((s + 1 : ℕ) : ℂ) = (a + (s : ℂ)) + 1 := by push_cast; ring
    rw [h1, discreteAppell1_rec_a_step (a + (s : ℂ)) b₁ b₂ c N₁ N₂ hk₁ hk₂ hc x y, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos s), Finset.sum_Icc_succ_top (Nat.succ_pos s), ← h1]
    ring

/-- Finite-sum recursion formula shifting `a` by `-s` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_rec_a_sub (a b₁ b₂ c : ℂ) (s N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell1 (a - (s : ℂ)) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * b₁ * x / c) *
          ∑ r ∈ Finset.range s,
            discreteAppell1 (a - (r : ℂ)) (b₁ + 1) b₂ (c + 1)
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y -
        ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * b₂ * y / c) *
          ∑ r ∈ Finset.range s,
            discreteAppell1 (a - (r : ℂ)) b₁ (b₂ + 1) (c + 1)
              (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  have h := discreteAppell1_rec_a_add (a - (s : ℂ)) b₁ b₂ c s N₁ N₂ hk₁ hk₂ hc x y
  rw [sub_add_cancel,
    sum_Icc_eq_sum_range_sub a s (fun u =>
      discreteAppell1 u (b₁ + 1) b₂ (c + 1) ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y),
    sum_Icc_eq_sum_range_sub a s (fun u =>
      discreteAppell1 u b₁ (b₂ + 1) (c + 1) (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y)] at h
  linear_combination -h

private lemma discreteAppell1_rec_b1_step (a b₁ b₂ c : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell1 a (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * x / c) *
          discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1) ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  have hx : ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * x / c) *
      discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1) ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (a / c) * shiftXTerm (a + 1) (b₁ + 1) b₂ (c + 1) N₁ N₂ k₁ k₂ x y p := by
    rw [show ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * x / c) =
          (a / c) * ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * x) by ring, mul_assoc,
      mul_discreteAppell1_shiftX (a + 1) (b₁ + 1) b₂ (c + 1) N₁ N₂ hk₁ hk₂ x y, Finset.mul_sum]
  rw [hx, discreteAppell1_eq_finset_sum a (b₁ + 1) b₂ c le_rfl le_rfl hk₁ hk₂ x y,
    discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ => ?_
  cases m with
  | zero => simp [discreteAppell1Term_def, shiftXTerm]
  | succ m =>
    simp only [discreteAppell1Term_def, shiftXTerm]
    have hpb : pochhammer (b₁ + 1) (m + 1) =
        pochhammer b₁ (m + 1) + ((m + 1 : ℕ) : ℂ) * pochhammer (b₁ + 1) m := by
      rw [pochhammer_succ_right (b₁ + 1) m, pochhammer_succ_left b₁ m]; push_cast; ring
    rw [show m + 1 + n = (m + n) + 1 by omega, pochhammer_succ_left a (m + n), hpb]
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination -(a * ((m + 1 : ℕ) : ℂ) * pochhammer (a + 1) (m + n) *
      pochhammer (b₁ + 1) m * pochhammer b₂ n * (-1 : ℂ) ^ ((m + 1) * k₁) *
      (-1 : ℂ) ^ (n * k₂) * pochhammer (-(N₁ : ℂ)) ((m + 1) * k₁) *
      pochhammer (-(N₂ : ℂ)) (n * k₂) * ((m + 1).factorial : ℂ)⁻¹ *
      (n.factorial : ℂ)⁻¹ * x ^ (m + 1) * y ^ n) * inv_mul_pochhammer_succ_inv hc (m + n)

/-- Finite-sum recursion formula shifting `b₁` by `+s` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_rec_b1_add (a b₁ b₂ c : ℂ) (s N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell1 a (b₁ + (s : ℂ)) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * x / c) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell1 (a + 1) (b₁ + (r : ℂ)) b₂ (c + 1)
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : b₁ + ((s + 1 : ℕ) : ℂ) = (b₁ + (s : ℂ)) + 1 := by push_cast; ring
    rw [h1, discreteAppell1_rec_b1_step a (b₁ + (s : ℂ)) b₂ c N₁ N₂ hk₁ hk₂ hc x y, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos s), ← h1]
    ring

/-- Finite-sum recursion formula shifting `b₁` by `-s` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_rec_b1_sub (a b₁ b₂ c : ℂ) (s N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell1 a (b₁ - (s : ℂ)) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * x / c) *
          ∑ r ∈ Finset.range s,
            discreteAppell1 (a + 1) (b₁ - (r : ℂ)) b₂ (c + 1)
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  have h := discreteAppell1_rec_b1_add a (b₁ - (s : ℂ)) b₂ c s N₁ N₂ hk₁ hk₂ hc x y
  rw [sub_add_cancel, sum_Icc_eq_sum_range_sub b₁ s (fun u =>
      discreteAppell1 (a + 1) u b₂ (c + 1) ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y)] at h
  linear_combination -h

/-- Symmetric recursion formula shifting `b₂` by `+s`. -/
theorem discreteAppell1_rec_b2_add (a b₁ b₂ c : ℂ) (s N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell1 a b₁ (b₂ + (s : ℂ)) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * a * y / c) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell1 (a + 1) b₁ (b₂ + (r : ℂ)) (c + 1)
              (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  rw [discreteAppell1_swap a b₁ (b₂ + (s : ℂ)), discreteAppell1_swap a b₁ b₂,
    discreteAppell1_rec_b1_add a b₂ b₁ c s N₂ N₁ hk₂ hk₁ hc y x]
  congr 2; refine Finset.sum_congr rfl fun r _ => discreteAppell1_swap ..

/-- Symmetric recursion formula shifting `b₂` by `-s`. -/
theorem discreteAppell1_rec_b2_sub (a b₁ b₂ c : ℂ) (s N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole c) (x y : ℂ) :
    discreteAppell1 a b₁ (b₂ - (s : ℂ)) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
        ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * a * y / c) *
          ∑ r ∈ Finset.range s,
            discreteAppell1 (a + 1) b₁ (b₂ - (r : ℂ)) (c + 1)
              (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  rw [discreteAppell1_swap a b₁ (b₂ - (s : ℂ)), discreteAppell1_swap a b₁ b₂,
    discreteAppell1_rec_b1_sub a b₂ b₁ c s N₂ N₁ hk₂ hk₁ hc y x]
  congr 2; refine Finset.sum_congr rfl fun r _ => discreteAppell1_swap ..

private lemma discreteAppell1_rec_c_step (a b₁ b₂ c : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole (c - 1)) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * b₁ * x *
          (discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1)
            ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y / ((c - 1) * c)) +
        (-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * a * b₂ * y *
          (discreteAppell1 (a + 1) b₁ (b₂ + 1) (c + 1)
            (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y / ((c - 1) * c)) := by
  have hc0 : NonNegPole c := nonNegPole_of_sub_one hc
  have hmul_div : ∀ (P Q : ℂ), P * (Q / ((c - 1) * c)) = (P / ((c - 1) * c)) * Q :=
    fun P Q => by ring
  have hx : (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * b₁ * x *
      (discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1)
        ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y / ((c - 1) * c)) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (a / (c - 1)) * ((b₁ / c) * shiftXTerm (a + 1) (b₁ + 1) b₂ (c + 1) N₁ N₂ k₁ k₂ x y p) := by
    rw [hmul_div, show (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * b₁ * x / ((c - 1) * c) =
          (a / (c - 1)) * ((b₁ / c) * ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * x)) by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
      mul_assoc, mul_assoc,
      mul_discreteAppell1_shiftX (a + 1) (b₁ + 1) b₂ (c + 1) N₁ N₂ hk₁ hk₂ x y,
      Finset.mul_sum, Finset.mul_sum]
  have hy : (-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * a * b₂ * y *
      (discreteAppell1 (a + 1) b₁ (b₂ + 1) (c + 1)
        (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y / ((c - 1) * c)) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (a / (c - 1)) * ((b₂ / c) * shiftYTerm (a + 1) b₁ (b₂ + 1) (c + 1) N₁ N₂ k₁ k₂ x y p) := by
    rw [hmul_div, show (-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * a * b₂ * y / ((c - 1) * c) =
          (a / (c - 1)) * ((b₂ / c) * ((-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * y)) by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
      mul_assoc, mul_assoc,
      mul_discreteAppell1_shiftY (a + 1) b₁ (b₂ + 1) (c + 1) N₁ N₂ hk₁ hk₂ x y,
      Finset.mul_sum, Finset.mul_sum]
  rw [hx, hy, discreteAppell1_eq_finset_sum a b₁ b₂ (c - 1) le_rfl le_rfl hk₁ hk₂ x y,
    discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ => ?_
  rw [shiftXTerm_add_c (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ hc0 x y (m, n),
    shiftYTerm_add_c (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ hc0 x y (m, n)]
  have hinv : ∀ d : ℕ, (pochhammer (c - 1) (d + 1))⁻¹ =
      (pochhammer c (d + 1))⁻¹ + ((d + 1 : ℕ) : ℂ) * (c - 1)⁻¹ * (pochhammer c (d + 1))⁻¹ := by
    intro d
    have hpc1 : pochhammer (c - 1) (d + 1) = (c - 1) * pochhammer c d := by
      rw [pochhammer_succ_left (c - 1) d]; ring_nf
    rw [hpc1, pochhammer_succ_right c d]
    field_simp [nonNegPole_ne_zero hc, pochhammer_ne_zero hc0 d,
      nonNegPole_add_nat_ne_zero hc0 d]; push_cast; ring
  cases m with
  | zero => cases n with
    | zero => simp [discreteAppell1Term_def]
    | succ n =>
      simp only [discreteAppell1Term_def, zero_add, add_zero, mul_zero,
        div_eq_mul_inv, mul_inv, pochhammer_succ_left a n, hinv n]; ring
  | succ m => cases n with
    | zero =>
      simp only [discreteAppell1Term_def, add_zero, mul_zero,
        div_eq_mul_inv, mul_inv, pochhammer_succ_left a m, hinv m]; ring
    | succ n =>
      simp only [discreteAppell1Term_def]
      rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega,
        show m + 1 + (n + 1) = (m + n + 1) + 1 by omega]
      simp only [div_eq_mul_inv, mul_inv, pochhammer_succ_left a (m + n + 1), hinv (m + n + 1)]
      push_cast; ring

/-- Finite-sum recursion formula shifting `c` by `-s` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_rec_c_sub (a b₁ b₂ c : ℂ) (s N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hc : NonNegPole (c - (s : ℂ))) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ (c - (s : ℂ)) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * a * b₁ * x *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 2 - (r : ℂ))
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y /
              ((c - (r : ℂ)) * (c - (r : ℂ) + 1)) +
        (-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * a * b₂ * y *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppell1 (a + 1) b₁ (b₂ + 1) (c + 2 - (r : ℂ))
              (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y /
              ((c - (r : ℂ)) * (c - (r : ℂ) + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : c - ((s + 1 : ℕ) : ℂ) = (c - (s : ℂ)) - 1 := by push_cast; ring
    have hstep_c : NonNegPole ((c - (s : ℂ)) - 1) := by rwa [← h1]
    rw [h1, discreteAppell1_rec_c_step a b₁ b₂ (c - (s : ℂ)) N₁ N₂ hk₁ hk₂ hstep_c x y,
      ih (nonNegPole_sub_nat hc (Nat.le_succ s)), Finset.sum_Icc_succ_top (Nat.succ_pos s),
      Finset.sum_Icc_succ_top (Nat.succ_pos s),
      show (c - (s : ℂ)) + 1 = c + 2 - ((s + 1 : ℕ) : ℂ) by push_cast; ring, ← h1,
      show c - (s : ℂ) = c - ((s + 1 : ℕ) : ℂ) + 1 by push_cast; ring]; ring

/-! ### Bivariate polynomial operator helpers and eight basic differential relations -/

private noncomputable def bivarPoly (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) (x y : ℂ) : ℂ :=
  ∑ p ∈ S, C p * x ^ p.1 * y ^ p.2

private noncomputable def appell1Coeff (a b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (p : ℕ × ℕ) : ℂ :=
  pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
    pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ))

private lemma appell1XY_eq_bivarPoly (a b₁ b₂ c : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂ =
      bivarPoly (Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1))
        (appell1Coeff a b₁ b₂ c N₁ N₂ k₁ k₂) := by
  ext x y
  rw [appell1XY, discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y, bivarPoly]
  exact Finset.sum_congr rfl fun p _ => by simp [discreteAppell1Term_def, appell1Coeff]

private lemma thetaX_bivarPoly (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    thetaX (bivarPoly S C) = bivarPoly S (fun p => (p.1 : ℂ) * C p) := by
  ext x y
  have hd : HasDerivAt (fun u => bivarPoly S C u y)
      (∑ p ∈ S, C p * ((p.1 : ℂ) * x ^ (p.1 - 1)) * y ^ p.2) x := by
    simpa [bivarPoly] using HasDerivAt.fun_sum fun p (_ : p ∈ S) =>
      (((hasDerivAt_pow p.1 x).const_mul (C p)).mul_const (y ^ p.2))
  rw [thetaX_apply, hd.deriv, bivarPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases m : p.1 with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one, pow_succ]; ring

private lemma phiY_bivarPoly (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    phiY (bivarPoly S C) = bivarPoly S (fun p => (p.2 : ℂ) * C p) := by
  ext x y
  have hd : HasDerivAt (fun v => bivarPoly S C x v)
      (∑ p ∈ S, C p * x ^ p.1 * ((p.2 : ℂ) * y ^ (p.2 - 1))) y := by
    simpa [bivarPoly] using HasDerivAt.fun_sum fun p (_ : p ∈ S) =>
      ((hasDerivAt_pow p.2 y).const_mul (C p * x ^ p.1))
  rw [phiY_apply, hd.deriv, bivarPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases n : p.2 with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

private lemma opThetaPhi_bivarPoly (α : ℂ) (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    opThetaPhi α (bivarPoly S C) = bivarPoly S (fun p => (α + p.1 + p.2) * C p) := by
  ext x y; simp only [opThetaPhi_apply, thetaX_bivarPoly, phiY_bivarPoly, bivarPoly,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

private lemma opTheta_bivarPoly (α : ℂ) (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    opTheta α (bivarPoly S C) = bivarPoly S (fun p => (α + p.1) * C p) := by
  ext x y; simp only [opTheta_apply, thetaX_bivarPoly, bivarPoly, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

private lemma opPhi_bivarPoly (α : ℂ) (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) :
    opPhi α (bivarPoly S C) = bivarPoly S (fun p => (α + p.2) * C p) := by
  ext x y; simp only [opPhi_apply, phiY_bivarPoly, bivarPoly, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

private lemma opThetaPhi_const_mul (α μ : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opThetaPhi α (fun u v => μ * F u v) x y = μ * opThetaPhi α F x y := by
  simp only [opThetaPhi_apply, thetaX_apply, phiY_apply, deriv_const_mul_field]; ring

private lemma opTheta_const_mul (α μ : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opTheta α (fun u v => μ * F u v) x y = μ * opTheta α F x y := by
  simp only [opTheta_apply, thetaX_apply, deriv_const_mul_field]; ring

private lemma opPhi_const_mul (α μ : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opPhi α (fun u v => μ * F u v) x y = μ * opPhi α F x y := by
  simp only [opPhi_apply, phiY_apply, deriv_const_mul_field]; ring

private lemma appell1_op_comm {a b₁ b₂ c : ℂ} {N₁ N₂ k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {w₁ w₂ : ℕ × ℕ → ℂ}
    (hL₁ : ∀ S C, L₁ (bivarPoly S C) = bivarPoly S (fun p => w₁ p * C p))
    (hL₂ : ∀ S C, L₂ (bivarPoly S C) = bivarPoly S (fun p => w₂ p * C p)) (x y : ℂ) :
    L₁ (L₂ (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂)) x y =
      L₂ (L₁ (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂)) x y := by
  rw [appell1XY_eq_bivarPoly a b₁ b₂ c N₁ N₂ hk₁ hk₂, hL₂, hL₁, hL₁, hL₂]
  simp only [bivarPoly]; exact Finset.sum_congr rfl fun p _ => by ring

section BasicDiffRels

variable (a b₁ b₂ c : ℂ) (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ)
include hk₁ hk₂

/-- Basic differential relation shifting `a` to `a + 1`. -/
theorem discreteAppell1_diffRel_a_add :
    a * appell1XY (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ x y =
      opThetaPhi a (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂) x y := by
  rw [appell1XY_eq_bivarPoly a b₁ b₂ c N₁ N₂ hk₁ hk₂, opThetaPhi_bivarPoly,
    appell1XY_eq_bivarPoly (a + 1) b₁ b₂ c N₁ N₂ hk₁ hk₂]
  simp only [bivarPoly, Finset.mul_sum, appell1Coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : a * pochhammer (a + 1) (p.1 + p.2) = (a + p.1 + p.2) * pochhammer a (p.1 + p.2) := by
    rw [← pochhammer_succ_left, pochhammer_succ_right]; push_cast; ring
  linear_combination (pochhammer b₁ p.1 * pochhammer b₂ p.2 * (-1 : ℂ) ^ (p.1 * k₁) *
    (-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) * h

/-- Basic differential relation shifting `a` to `a - 1`. -/
theorem discreteAppell1_diffRel_a_sub :
    opThetaPhi (a - 1) (appell1XY (a - 1) b₁ b₂ c N₁ N₂ k₁ k₂) x y =
      (a - 1) * appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂ x y := by
  have h := discreteAppell1_diffRel_a_add (a - 1) b₁ b₂ c N₁ N₂ hk₁ hk₂ x y
  rw [sub_add_cancel] at h; exact h.symm

/-- Basic differential relation shifting `b₁` to `b₁ + 1`. -/
theorem discreteAppell1_diffRel_b1_add :
    b₁ * appell1XY a (b₁ + 1) b₂ c N₁ N₂ k₁ k₂ x y =
      opTheta b₁ (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂) x y := by
  rw [appell1XY_eq_bivarPoly a b₁ b₂ c N₁ N₂ hk₁ hk₂, opTheta_bivarPoly,
    appell1XY_eq_bivarPoly a (b₁ + 1) b₂ c N₁ N₂ hk₁ hk₂]
  simp only [bivarPoly, Finset.mul_sum, appell1Coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : b₁ * pochhammer (b₁ + 1) p.1 = (b₁ + p.1) * pochhammer b₁ p.1 := by
    rw [← pochhammer_succ_left, pochhammer_succ_right]; ring
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₂ p.2 * (-1 : ℂ) ^ (p.1 * k₁) *
    (-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) * h

/-- Basic differential relation shifting `b₁` to `b₁ - 1`. -/
theorem discreteAppell1_diffRel_b1_sub :
    opTheta (b₁ - 1) (appell1XY a (b₁ - 1) b₂ c N₁ N₂ k₁ k₂) x y =
      (b₁ - 1) * appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂ x y := by
  have h := discreteAppell1_diffRel_b1_add a (b₁ - 1) b₂ c N₁ N₂ hk₁ hk₂ x y
  rw [sub_add_cancel] at h; exact h.symm

/-- Basic differential relation shifting `b₂` to `b₂ + 1`. -/
theorem discreteAppell1_diffRel_b2_add :
    b₂ * appell1XY a b₁ (b₂ + 1) c N₁ N₂ k₁ k₂ x y =
      opPhi b₂ (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂) x y := by
  rw [appell1XY_eq_bivarPoly a b₁ b₂ c N₁ N₂ hk₁ hk₂, opPhi_bivarPoly,
    appell1XY_eq_bivarPoly a b₁ (b₂ + 1) c N₁ N₂ hk₁ hk₂]
  simp only [bivarPoly, Finset.mul_sum, appell1Coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : b₂ * pochhammer (b₂ + 1) p.2 = (b₂ + p.2) * pochhammer b₂ p.2 := by
    rw [← pochhammer_succ_left, pochhammer_succ_right]; ring
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * (-1 : ℂ) ^ (p.1 * k₁) *
    (-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) * h

/-- Basic differential relation shifting `b₂` to `b₂ - 1`. -/
theorem discreteAppell1_diffRel_b2_sub :
    opPhi (b₂ - 1) (appell1XY a b₁ (b₂ - 1) c N₁ N₂ k₁ k₂) x y =
      (b₂ - 1) * appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂ x y := by
  have h := discreteAppell1_diffRel_b2_add a b₁ (b₂ - 1) c N₁ N₂ hk₁ hk₂ x y
  rw [sub_add_cancel] at h; exact h.symm

/-- Basic differential relation shifting `c` to `c + 1`. -/
theorem discreteAppell1_diffRel_c_add (hc : NonNegPole c) :
    opThetaPhi c (appell1XY a b₁ b₂ (c + 1) N₁ N₂ k₁ k₂) x y =
      c * appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂ x y := by
  rw [appell1XY_eq_bivarPoly a b₁ b₂ (c + 1) N₁ N₂ hk₁ hk₂, opThetaPhi_bivarPoly,
    appell1XY_eq_bivarPoly a b₁ b₂ c N₁ N₂ hk₁ hk₂]
  simp only [bivarPoly, Finset.mul_sum, appell1Coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hne : pochhammer c (p.1 + p.2) ≠ 0 := pochhammer_ne_zero hc (p.1 + p.2)
  have hne' : pochhammer (c + 1) (p.1 + p.2) ≠ 0 := by
    simpa using pochhammer_ne_zero (nonNegPole_add_nat hc 1) (p.1 + p.2)
  have hrat : (c + p.1 + p.2) * (pochhammer (c + 1) (p.1 + p.2))⁻¹ =
      c * (pochhammer c (p.1 + p.2))⁻¹ := by
    have hpc : c * pochhammer (c + 1) (p.1 + p.2) =
        (c + p.1 + p.2) * pochhammer c (p.1 + p.2) := by
      rw [← pochhammer_succ_left, pochhammer_succ_right]; push_cast; ring
    field_simp [hne, hne']; linear_combination -hpc
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-(N₁ : ℂ)) (p.1 * k₁) *
    pochhammer (-(N₂ : ℂ)) (p.2 * k₂) * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ *
    x ^ p.1 * y ^ p.2) * hrat

/-- Basic differential relation shifting `c` to `c - 1`. -/
theorem discreteAppell1_diffRel_c_sub (hc : NonNegPole (c - 1)) :
    (c - 1) * appell1XY a b₁ b₂ (c - 1) N₁ N₂ k₁ k₂ x y =
      opThetaPhi (c - 1) (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂) x y := by
  have h := discreteAppell1_diffRel_c_add a b₁ b₂ (c - 1) N₁ N₂ hk₁ hk₂ x y hc
  rw [sub_add_cancel] at h; exact h.symm

end BasicDiffRels

/-! ### All 28 Differential Recursion Relations -/

private lemma elim_up_down {α β : ℂ} {F F₁ F₂ : ℂ → ℂ → ℂ} {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ}
    {x y : ℂ} (h1 : α * F₁ x y = L₁ F x y) (h2 : ∀ u v, L₂ F₂ u v = β * F u v)
    (hlin : L₁ (fun u v => β * F u v) x y = β * L₁ F x y) :
    α * β * F₁ x y - L₁ (L₂ F₂) x y = 0 := by
  rw [show L₂ F₂ = fun u v => β * F u v from funext fun u => funext fun v => h2 u v,
    hlin, ← h1]; ring

private lemma elim_up_down_comm {α β : ℂ} {F F₁ F₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : α * F₁ x y = L₁ F x y) (h2 : ∀ u v, L₂ F₂ u v = β * F u v)
    (hlin : L₁ (fun u v => β * F u v) x y = β * L₁ F x y)
    (hcomm : L₂ (L₁ F₂) x y = L₁ (L₂ F₂) x y) :
    α * β * F₁ x y - L₂ (L₁ F₂) x y = 0 := by
  rw [hcomm]; exact elim_up_down h1 h2 hlin

private lemma elim_down_up {α β : ℂ} {F F₁ F₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : ∀ u v, L₁ F₁ u v = β * F u v) (h2 : α * F₂ x y = L₂ F x y)
    (hlin : L₂ (fun u v => β * F u v) x y = β * L₂ F x y)
    (hcomm : L₁ (L₂ F₁) x y = L₂ (L₁ F₁) x y) :
    L₁ (L₂ F₁) x y - α * β * F₂ x y = 0 := by
  rw [hcomm, show L₁ F₁ = fun u v => β * F u v from funext fun u => funext fun v => h1 u v,
    hlin, ← h2]; ring

private lemma elim_up_up {α₁ α₂ : ℂ} {F F₁ F₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : ∀ u v, α₁ * F₁ u v = L₁ F u v) (h2 : ∀ u v, α₂ * F₂ u v = L₂ F u v)
    (hlin1 : L₁ (fun u v => α₂ * F₂ u v) x y = α₂ * L₁ F₂ x y)
    (hlin2 : L₂ (fun u v => α₁ * F₁ u v) x y = α₁ * L₂ F₁ x y)
    (hcomm : L₂ (L₁ F) x y = L₁ (L₂ F) x y) :
    α₁ * L₂ F₁ x y - α₂ * L₁ F₂ x y = 0 := by
  have heq1 : (fun u v => α₁ * F₁ u v) = L₁ F := funext fun u => funext fun v => h1 u v
  have heq2 : (fun u v => α₂ * F₂ u v) = L₂ F := funext fun u => funext fun v => h2 u v
  rw [← hlin2, heq1, hcomm, ← heq2, hlin1, sub_self]

section DiffRecursions

variable (a b₁ b₂ c : ℂ) (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ)
include hk₁ hk₂

/-- Differential recursion relation combining `a + 1` and `a - 1`. -/
theorem discreteAppell1_diffRec_aAdd_aSub :
    a * (a - 1) * appell1XY (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ x y -
      opThetaPhi a (opThetaPhi (a - 1) (appell1XY (a - 1) b₁ b₂ c N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down (discreteAppell1_diffRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (discreteAppell1_diffRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂) (opThetaPhi_const_mul a (a - 1) _ x y)

/-- Differential recursion relation combining `a + 1` and `b₁ - 1`. -/
theorem discreteAppell1_diffRec_aAdd_b1Sub :
    a * (b₁ - 1) * appell1XY (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ x y -
      opThetaPhi a (opTheta (b₁ - 1) (appell1XY a (b₁ - 1) b₂ c N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down (discreteAppell1_diffRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (discreteAppell1_diffRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (opThetaPhi_const_mul a (b₁ - 1) _ x y)

/-- Differential recursion relation combining `a + 1` and `b₂ - 1`. -/
theorem discreteAppell1_diffRec_aAdd_b2Sub :
    a * (b₂ - 1) * appell1XY (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ x y -
      opThetaPhi a (opPhi (b₂ - 1) (appell1XY a b₁ (b₂ - 1) c N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down (discreteAppell1_diffRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (discreteAppell1_diffRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (opThetaPhi_const_mul a (b₂ - 1) _ x y)

/-- Differential recursion relation combining `a + 1` and `c + 1`. -/
theorem discreteAppell1_diffRec_aAdd_cAdd (hc : NonNegPole c) :
    a * c * appell1XY (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂ x y -
      opThetaPhi a (opThetaPhi c (appell1XY a b₁ b₂ (c + 1) N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down (discreteAppell1_diffRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun u v => discreteAppell1_diffRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ u v hc)
    (opThetaPhi_const_mul a c _ x y)

/-- Differential recursion relation combining `a + 1` and `b₁ + 1`. -/
theorem discreteAppell1_diffRec_aAdd_b1Add :
    a * opTheta b₁ (appell1XY (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂) x y -
      b₁ * opThetaPhi a (appell1XY a (b₁ + 1) b₂ c N₁ N₂ k₁ k₂) x y = 0 :=
  elim_up_up (discreteAppell1_diffRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (discreteAppell1_diffRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (opThetaPhi_const_mul a b₁ _ x y) (opTheta_const_mul b₁ a _ x y)
    (appell1_op_comm hk₁ hk₂ (opTheta_bivarPoly b₁) (opThetaPhi_bivarPoly a) x y)

/-- Differential recursion relation combining `a + 1` and `b₂ + 1`. -/
theorem discreteAppell1_diffRec_aAdd_b2Add :
    a * opPhi b₂ (appell1XY (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂) x y -
      b₂ * opThetaPhi a (appell1XY a b₁ (b₂ + 1) c N₁ N₂ k₁ k₂) x y = 0 :=
  elim_up_up (discreteAppell1_diffRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (discreteAppell1_diffRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (opThetaPhi_const_mul a b₂ _ x y) (opPhi_const_mul b₂ a _ x y)
    (appell1_op_comm hk₁ hk₂ (opPhi_bivarPoly b₂) (opThetaPhi_bivarPoly a) x y)

/-- Differential recursion relation combining `a + 1` and `c - 1`. -/
theorem discreteAppell1_diffRec_aAdd_cSub (hc : NonNegPole (c - 1)) :
    a * opThetaPhi (c - 1) (appell1XY (a + 1) b₁ b₂ c N₁ N₂ k₁ k₂) x y -
      (c - 1) * opThetaPhi a (appell1XY a b₁ b₂ (c - 1) N₁ N₂ k₁ k₂) x y = 0 :=
  elim_up_up (discreteAppell1_diffRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (fun u v => discreteAppell1_diffRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ u v hc)
    (opThetaPhi_const_mul a (c - 1) _ x y) (opThetaPhi_const_mul (c - 1) a _ x y)
    (appell1_op_comm hk₁ hk₂ (opThetaPhi_bivarPoly (c - 1)) (opThetaPhi_bivarPoly a) x y)

/-- Differential recursion relation combining `a - 1` and `b₁ + 1`. -/
theorem discreteAppell1_diffRec_aSub_b1Add :
    opThetaPhi (a - 1) (opTheta b₁ (appell1XY (a - 1) b₁ b₂ c N₁ N₂ k₁ k₂)) x y -
      b₁ * (a - 1) * appell1XY a (b₁ + 1) b₂ c N₁ N₂ k₁ k₂ x y = 0 :=
  elim_down_up (discreteAppell1_diffRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (discreteAppell1_diffRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (opTheta_const_mul b₁ (a - 1) _ x y)
    (appell1_op_comm hk₁ hk₂ (opThetaPhi_bivarPoly (a - 1)) (opTheta_bivarPoly b₁) x y)

/-- Differential recursion relation combining `a - 1` and `b₂ + 1`. -/
theorem discreteAppell1_diffRec_aSub_b2Add :
    opThetaPhi (a - 1) (opPhi b₂ (appell1XY (a - 1) b₁ b₂ c N₁ N₂ k₁ k₂)) x y -
      b₂ * (a - 1) * appell1XY a b₁ (b₂ + 1) c N₁ N₂ k₁ k₂ x y = 0 :=
  elim_down_up (discreteAppell1_diffRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (discreteAppell1_diffRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (opPhi_const_mul b₂ (a - 1) _ x y)
    (appell1_op_comm hk₁ hk₂ (opThetaPhi_bivarPoly (a - 1)) (opPhi_bivarPoly b₂) x y)

/-- Differential recursion relation combining `a - 1` and `c - 1`. -/
theorem discreteAppell1_diffRec_aSub_cSub (hc : NonNegPole (c - 1)) :
    opThetaPhi (a - 1) (opThetaPhi (c - 1) (appell1XY (a - 1) b₁ b₂ c N₁ N₂ k₁ k₂)) x y -
      (c - 1) * (a - 1) * appell1XY a b₁ b₂ (c - 1) N₁ N₂ k₁ k₂ x y = 0 :=
  elim_down_up (discreteAppell1_diffRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (discreteAppell1_diffRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc)
    (opThetaPhi_const_mul (c - 1) (a - 1) _ x y)
    (appell1_op_comm hk₁ hk₂ (opThetaPhi_bivarPoly (a - 1)) (opThetaPhi_bivarPoly (c - 1)) x y)

/-- Differential recursion relation combining `a - 1` and `b₁ - 1`. -/
theorem discreteAppell1_diffRec_aSub_b1Sub :
    (b₁ - 1) * opThetaPhi (a - 1) (appell1XY (a - 1) b₁ b₂ c N₁ N₂ k₁ k₂) x y -
      (a - 1) * opTheta (b₁ - 1) (appell1XY a (b₁ - 1) b₂ c N₁ N₂ k₁ k₂) x y = 0 := by
  rw [discreteAppell1_diffRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_diffRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y]; ring

/-- Differential recursion relation combining `a - 1` and `b₂ - 1`. -/
theorem discreteAppell1_diffRec_aSub_b2Sub :
    (b₂ - 1) * opThetaPhi (a - 1) (appell1XY (a - 1) b₁ b₂ c N₁ N₂ k₁ k₂) x y -
      (a - 1) * opPhi (b₂ - 1) (appell1XY a b₁ (b₂ - 1) c N₁ N₂ k₁ k₂) x y = 0 := by
  rw [discreteAppell1_diffRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_diffRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y]; ring

/-- Differential recursion relation combining `a - 1` and `c + 1`. -/
theorem discreteAppell1_diffRec_aSub_cAdd (hc : NonNegPole c) :
    c * opThetaPhi (a - 1) (appell1XY (a - 1) b₁ b₂ c N₁ N₂ k₁ k₂) x y -
      (a - 1) * opThetaPhi c (appell1XY a b₁ b₂ (c + 1) N₁ N₂ k₁ k₂) x y = 0 := by
  rw [discreteAppell1_diffRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_diffRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc]; ring

/-- Differential recursion relation combining `b₁ + 1` and `b₁ - 1`. -/
theorem discreteAppell1_diffRec_b1Add_b1Sub :
    b₁ * (b₁ - 1) * appell1XY a (b₁ + 1) b₂ c N₁ N₂ k₁ k₂ x y -
      opTheta b₁ (opTheta (b₁ - 1) (appell1XY a (b₁ - 1) b₂ c N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down (discreteAppell1_diffRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (discreteAppell1_diffRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂) (opTheta_const_mul b₁ (b₁ - 1) _ x y)

/-- Differential recursion relation combining `b₁ + 1` and `b₂ + 1`. -/
theorem discreteAppell1_diffRec_b1Add_b2Add :
    b₁ * opPhi b₂ (appell1XY a (b₁ + 1) b₂ c N₁ N₂ k₁ k₂) x y -
      b₂ * opTheta b₁ (appell1XY a b₁ (b₂ + 1) c N₁ N₂ k₁ k₂) x y = 0 :=
  elim_up_up (discreteAppell1_diffRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (discreteAppell1_diffRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (opTheta_const_mul b₁ b₂ _ x y) (opPhi_const_mul b₂ b₁ _ x y)
    (appell1_op_comm hk₁ hk₂ (opPhi_bivarPoly b₂) (opTheta_bivarPoly b₁) x y)

/-- Differential recursion relation combining `b₁ + 1` and `b₂ - 1`. -/
theorem discreteAppell1_diffRec_b1Add_b2Sub :
    b₁ * (b₂ - 1) * appell1XY a (b₁ + 1) b₂ c N₁ N₂ k₁ k₂ x y -
      opTheta b₁ (opPhi (b₂ - 1) (appell1XY a b₁ (b₂ - 1) c N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down (discreteAppell1_diffRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (discreteAppell1_diffRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂) (opTheta_const_mul b₁ (b₂ - 1) _ x y)

/-- Differential recursion relation combining `b₁ + 1` and `c - 1`. -/
theorem discreteAppell1_diffRec_b1Add_cSub (hc : NonNegPole (c - 1)) :
    b₁ * opThetaPhi (c - 1) (appell1XY a (b₁ + 1) b₂ c N₁ N₂ k₁ k₂) x y -
      (c - 1) * opTheta b₁ (appell1XY a b₁ b₂ (c - 1) N₁ N₂ k₁ k₂) x y = 0 :=
  elim_up_up (discreteAppell1_diffRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (fun u v => discreteAppell1_diffRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ u v hc)
    (opTheta_const_mul b₁ (c - 1) _ x y) (opThetaPhi_const_mul (c - 1) b₁ _ x y)
    (appell1_op_comm hk₁ hk₂ (opThetaPhi_bivarPoly (c - 1)) (opTheta_bivarPoly b₁) x y)

/-- Differential recursion relation combining `b₁ + 1` and `c + 1`. -/
theorem discreteAppell1_diffRec_b1Add_cAdd (hc : NonNegPole c) :
    b₁ * c * appell1XY a (b₁ + 1) b₂ c N₁ N₂ k₁ k₂ x y -
      opThetaPhi c (opTheta b₁ (appell1XY a b₁ b₂ (c + 1) N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down_comm (discreteAppell1_diffRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun u v => discreteAppell1_diffRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ u v hc)
    (opTheta_const_mul b₁ c _ x y)
    (appell1_op_comm hk₁ hk₂ (opThetaPhi_bivarPoly c) (opTheta_bivarPoly b₁) x y)

/-- Differential recursion relation combining `b₂ + 1` and `b₁ - 1`. -/
theorem discreteAppell1_diffRec_b2Add_b1Sub :
    b₂ * (b₁ - 1) * appell1XY a b₁ (b₂ + 1) c N₁ N₂ k₁ k₂ x y -
      opPhi b₂ (opTheta (b₁ - 1) (appell1XY a (b₁ - 1) b₂ c N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down (discreteAppell1_diffRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (discreteAppell1_diffRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂) (opPhi_const_mul b₂ (b₁ - 1) _ x y)

/-- Differential recursion relation combining `b₂ + 1` and `b₂ - 1`. -/
theorem discreteAppell1_diffRec_b2Add_b2Sub :
    b₂ * (b₂ - 1) * appell1XY a b₁ (b₂ + 1) c N₁ N₂ k₁ k₂ x y -
      opPhi b₂ (opPhi (b₂ - 1) (appell1XY a b₁ (b₂ - 1) c N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down (discreteAppell1_diffRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (discreteAppell1_diffRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂) (opPhi_const_mul b₂ (b₂ - 1) _ x y)

/-- Differential recursion relation combining `b₂ + 1` and `c - 1`. -/
theorem discreteAppell1_diffRec_b2Add_cSub (hc : NonNegPole (c - 1)) :
    b₂ * opThetaPhi (c - 1) (appell1XY a b₁ (b₂ + 1) c N₁ N₂ k₁ k₂) x y -
      (c - 1) * opPhi b₂ (appell1XY a b₁ b₂ (c - 1) N₁ N₂ k₁ k₂) x y = 0 :=
  elim_up_up (discreteAppell1_diffRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (fun u v => discreteAppell1_diffRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ u v hc)
    (opPhi_const_mul b₂ (c - 1) _ x y) (opThetaPhi_const_mul (c - 1) b₂ _ x y)
    (appell1_op_comm hk₁ hk₂ (opThetaPhi_bivarPoly (c - 1)) (opPhi_bivarPoly b₂) x y)

/-- Differential recursion relation combining `b₂ + 1` and `c + 1`. -/
theorem discreteAppell1_diffRec_b2Add_cAdd (hc : NonNegPole c) :
    b₂ * c * appell1XY a b₁ (b₂ + 1) c N₁ N₂ k₁ k₂ x y -
      opThetaPhi c (opPhi b₂ (appell1XY a b₁ b₂ (c + 1) N₁ N₂ k₁ k₂)) x y = 0 :=
  elim_up_down_comm (discreteAppell1_diffRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun u v => discreteAppell1_diffRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ u v hc)
    (opPhi_const_mul b₂ c _ x y)
    (appell1_op_comm hk₁ hk₂ (opThetaPhi_bivarPoly c) (opPhi_bivarPoly b₂) x y)

/-- Differential recursion relation combining `b₁ - 1` and `b₂ - 1`. -/
theorem discreteAppell1_diffRec_b1Sub_b2Sub :
    (b₂ - 1) * opTheta (b₁ - 1) (appell1XY a (b₁ - 1) b₂ c N₁ N₂ k₁ k₂) x y -
      (b₁ - 1) * opPhi (b₂ - 1) (appell1XY a b₁ (b₂ - 1) c N₁ N₂ k₁ k₂) x y = 0 := by
  rw [discreteAppell1_diffRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_diffRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y]; ring

/-- Differential recursion relation combining `b₁ - 1` and `c - 1`. -/
theorem discreteAppell1_diffRec_b1Sub_cSub (hc : NonNegPole (c - 1)) :
    opTheta (b₁ - 1) (opThetaPhi (c - 1) (appell1XY a (b₁ - 1) b₂ c N₁ N₂ k₁ k₂)) x y -
      (c - 1) * (b₁ - 1) * appell1XY a b₁ b₂ (c - 1) N₁ N₂ k₁ k₂ x y = 0 :=
  elim_down_up (discreteAppell1_diffRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (discreteAppell1_diffRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc)
    (opThetaPhi_const_mul (c - 1) (b₁ - 1) _ x y)
    (appell1_op_comm hk₁ hk₂ (opTheta_bivarPoly (b₁ - 1)) (opThetaPhi_bivarPoly (c - 1)) x y)

/-- Differential recursion relation combining `b₁ - 1` and `c + 1`. -/
theorem discreteAppell1_diffRec_b1Sub_cAdd (hc : NonNegPole c) :
    c * opTheta (b₁ - 1) (appell1XY a (b₁ - 1) b₂ c N₁ N₂ k₁ k₂) x y -
      (b₁ - 1) * opThetaPhi c (appell1XY a b₁ b₂ (c + 1) N₁ N₂ k₁ k₂) x y = 0 := by
  rw [discreteAppell1_diffRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_diffRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc]; ring

/-- Differential recursion relation combining `b₂ - 1` and `c - 1`. -/
theorem discreteAppell1_diffRec_b2Sub_cSub (hc : NonNegPole (c - 1)) :
    opPhi (b₂ - 1) (opThetaPhi (c - 1) (appell1XY a b₁ (b₂ - 1) c N₁ N₂ k₁ k₂)) x y -
      (c - 1) * (b₂ - 1) * appell1XY a b₁ b₂ (c - 1) N₁ N₂ k₁ k₂ x y = 0 :=
  elim_down_up (discreteAppell1_diffRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂)
    (discreteAppell1_diffRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc)
    (opThetaPhi_const_mul (c - 1) (b₂ - 1) _ x y)
    (appell1_op_comm hk₁ hk₂ (opPhi_bivarPoly (b₂ - 1)) (opThetaPhi_bivarPoly (c - 1)) x y)

/-- Differential recursion relation combining `b₂ - 1` and `c + 1`. -/
theorem discreteAppell1_diffRec_b2Sub_cAdd (hc : NonNegPole c) :
    c * opPhi (b₂ - 1) (appell1XY a b₁ (b₂ - 1) c N₁ N₂ k₁ k₂) x y -
      (b₂ - 1) * opThetaPhi c (appell1XY a b₁ b₂ (c + 1) N₁ N₂ k₁ k₂) x y = 0 := by
  rw [discreteAppell1_diffRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_diffRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc]; ring

/-- Differential recursion relation combining `c - 1` and `c + 1`. -/
theorem discreteAppell1_diffRec_cSub_cAdd (hc : NonNegPole (c - 1)) :
    c * (c - 1) * appell1XY a b₁ b₂ (c - 1) N₁ N₂ k₁ k₂ x y -
      opThetaPhi (c - 1) (opThetaPhi c (appell1XY a b₁ b₂ (c + 1) N₁ N₂ k₁ k₂)) x y = 0 := by
  have h := elim_up_down (discreteAppell1_diffRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc)
    (fun u v => discreteAppell1_diffRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ u v
      (nonNegPole_of_sub_one hc))
    (opThetaPhi_const_mul (c - 1) c _ x y)
  linear_combination h

end DiffRecursions

/-! ### Difference operator helpers and eight basic difference relations -/

private lemma thetaOp_pochhammer_neg (r : ℕ) (t : ℂ) :
    DiscreteDiff.discreteTheta (fun s => pochhammer (-s) r) t = (r : ℂ) * pochhammer (-t) r := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [DiscreteDiff.discreteTheta_apply, show -(t - 1) = -t + 1 by ring]
    rw [pochhammer_succ_left (-t) r, pochhammer_succ_right (-t + 1) r]; push_cast; ring

private def AgreeOnBox (N₁ N₂ : ℕ) (G H : ℂ → ℂ → ℂ) : Prop :=
  ∀ n₁ ≤ N₁, ∀ n₂ ≤ N₂, G (n₁ : ℂ) (n₂ : ℂ) = H (n₁ : ℂ) (n₂ : ℂ)

private lemma thetaT1_agreeOnBox {N₁ N₂ : ℕ} {G H : ℂ → ℂ → ℂ} (h : AgreeOnBox N₁ N₂ G H) :
    AgreeOnBox N₁ N₂ (thetaT1 G) (thetaT1 H) := fun n₁ hn₁ n₂ hn₂ => by
  cases n₁ with
  | zero => simp [DiscreteDiff.discreteTheta_apply]
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℂ) - 1 = (m : ℂ) := by push_cast; ring
    simp only [thetaT1_apply, DiscreteDiff.discreteTheta_apply, hsub]
    rw [h (m + 1) hn₁ n₂ hn₂, h m (Nat.le_of_succ_le hn₁) n₂ hn₂]

private lemma thetaT2_agreeOnBox {N₁ N₂ : ℕ} {G H : ℂ → ℂ → ℂ} (h : AgreeOnBox N₁ N₂ G H) :
    AgreeOnBox N₁ N₂ (thetaT2 G) (thetaT2 H) := fun n₁ hn₁ n₂ hn₂ => by
  cases n₂ with
  | zero => simp [DiscreteDiff.discreteTheta_apply]
  | succ n =>
    have hsub : ((n + 1 : ℕ) : ℂ) - 1 = (n : ℂ) := by push_cast; ring
    simp only [thetaT2_apply, DiscreteDiff.discreteTheta_apply, hsub]
    rw [h n₁ hn₁ (n + 1) hn₂, h n₁ hn₁ n (Nat.le_of_succ_le hn₂)]

private lemma opDisc12_agree {N₁ N₂ k₁ k₂ : ℕ} {α : ℂ} {G H : ℂ → ℂ → ℂ}
    (h : AgreeOnBox N₁ N₂ G H) : AgreeOnBox N₁ N₂ (opDisc12 k₁ k₂ α G) (opDisc12 k₁ k₂ α H) :=
  fun n₁ hn₁ n₂ hn₂ => by
    simp only [opDisc12_apply, h n₁ hn₁ n₂ hn₂, thetaT1_agreeOnBox h n₁ hn₁ n₂ hn₂,
      thetaT2_agreeOnBox h n₁ hn₁ n₂ hn₂]

private lemma opDisc1_agree {N₁ N₂ k₁ : ℕ} {α : ℂ} {G H : ℂ → ℂ → ℂ}
    (h : AgreeOnBox N₁ N₂ G H) : AgreeOnBox N₁ N₂ (opDisc1 k₁ α G) (opDisc1 k₁ α H) :=
  fun n₁ hn₁ n₂ hn₂ => by
    simp only [opDisc1_apply, h n₁ hn₁ n₂ hn₂, thetaT1_agreeOnBox h n₁ hn₁ n₂ hn₂]

private lemma opDisc2_agree {N₁ N₂ k₂ : ℕ} {α : ℂ} {G H : ℂ → ℂ → ℂ}
    (h : AgreeOnBox N₁ N₂ G H) : AgreeOnBox N₁ N₂ (opDisc2 k₂ α G) (opDisc2 k₂ α H) :=
  fun n₁ hn₁ n₂ hn₂ => by
    simp only [opDisc2_apply, h n₁ hn₁ n₂ hn₂, thetaT2_agreeOnBox h n₁ hn₁ n₂ hn₂]

private lemma opDisc12_const_mul (k₁ k₂ : ℕ) (α μ : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    opDisc12 k₁ k₂ α (fun u v => μ * G u v) t₁ t₂ = μ * opDisc12 k₁ k₂ α G t₁ t₂ := by
  simp only [opDisc12_apply, thetaT1_apply, thetaT2_apply, DiscreteDiff.discreteTheta_apply]; ring

private lemma opDisc1_const_mul (k₁ : ℕ) (α μ : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    opDisc1 k₁ α (fun u v => μ * G u v) t₁ t₂ = μ * opDisc1 k₁ α G t₁ t₂ := by
  simp only [opDisc1_apply, thetaT1_apply, DiscreteDiff.discreteTheta_apply]; ring

private lemma opDisc2_const_mul (k₂ : ℕ) (α μ : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    opDisc2 k₂ α (fun u v => μ * G u v) t₁ t₂ = μ * opDisc2 k₂ α G t₁ t₂ := by
  simp only [opDisc2_apply, thetaT2_apply, DiscreteDiff.discreteTheta_apply]; ring

private lemma opDisc_comm_all {k₁ k₂ : ℕ} (α β : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    (opDisc12 k₁ k₂ α (opDisc12 k₁ k₂ β G) t₁ t₂ = opDisc12 k₁ k₂ β (opDisc12 k₁ k₂ α G) t₁ t₂) ∧
    (opDisc12 k₁ k₂ α (opDisc1 k₁ β G) t₁ t₂ = opDisc1 k₁ β (opDisc12 k₁ k₂ α G) t₁ t₂) ∧
    (opDisc12 k₁ k₂ α (opDisc2 k₂ β G) t₁ t₂ = opDisc2 k₂ β (opDisc12 k₁ k₂ α G) t₁ t₂) ∧
    (opDisc1 k₁ α (opDisc2 k₂ β G) t₁ t₂ = opDisc2 k₂ β (opDisc1 k₁ α G) t₁ t₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [opDisc12_apply, opDisc1_apply, opDisc2_apply,
      thetaT1_apply, thetaT2_apply, DiscreteDiff.discreteTheta_apply]; ring)

private noncomputable def discPoly (N₁ N₂ k₁ k₂ : ℕ) (a b₁ b₂ c x y t₁ t₂ : ℂ) : ℂ :=
  ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
    discreteAppell1Term a b₁ b₂ c t₁ t₂ k₁ k₂ x y p

private lemma thetaT1_discPoly (N₁ N₂ k₁ k₂ : ℕ) (a b₁ b₂ c x y t₁ t₂ : ℂ) :
    thetaT1 (discPoly N₁ N₂ k₁ k₂ a b₁ b₂ c x y) t₁ t₂ =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((p.1 * k₁ : ℕ) : ℂ) * discreteAppell1Term a b₁ b₂ c t₁ t₂ k₁ k₂ x y p := by
  simp only [thetaT1_apply, DiscreteDiff.discreteTheta_apply, discPoly,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : t₁ * (pochhammer (-t₁) (p.1 * k₁) - pochhammer (-(t₁ - 1)) (p.1 * k₁)) =
      ((p.1 * k₁ : ℕ) : ℂ) * pochhammer (-t₁) (p.1 * k₁) := by
    simpa [DiscreteDiff.discreteTheta_apply] using thetaOp_pochhammer_neg (p.1 * k₁) t₁
  simp only [discreteAppell1Term_def]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-t₂) (p.2 * k₂) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) * h

private lemma thetaT2_discPoly (N₁ N₂ k₁ k₂ : ℕ) (a b₁ b₂ c x y t₁ t₂ : ℂ) :
    thetaT2 (discPoly N₁ N₂ k₁ k₂ a b₁ b₂ c x y) t₁ t₂ =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((p.2 * k₂ : ℕ) : ℂ) * discreteAppell1Term a b₁ b₂ c t₁ t₂ k₁ k₂ x y p := by
  simp only [thetaT2_apply, DiscreteDiff.discreteTheta_apply, discPoly,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : t₂ * (pochhammer (-t₂) (p.2 * k₂) - pochhammer (-(t₂ - 1)) (p.2 * k₂)) =
      ((p.2 * k₂ : ℕ) : ℂ) * pochhammer (-t₂) (p.2 * k₂) := by
    simpa [DiscreteDiff.discreteTheta_apply] using thetaOp_pochhammer_neg (p.2 * k₂) t₂
  simp only [discreteAppell1Term_def]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-t₁) (p.1 * k₁) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) * h

private lemma appell1T_agree_discPoly (a b₁ b₂ c x y : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    AgreeOnBox N₁ N₂ (appell1T a b₁ b₂ c k₁ k₂ x y) (discPoly N₁ N₂ k₁ k₂ a b₁ b₂ c x y) :=
  fun _ hn₁ _ hn₂ => discreteAppell1_eq_finset_sum a b₁ b₂ c hn₁ hn₂ hk₁ hk₂ x y

private lemma opDisc12_appell1T (a b₁ b₂ c α x y : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    opDisc12 k₁ k₂ α (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (α + p.1 + p.2) * discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  rw [opDisc12_agree (appell1T_agree_discPoly a b₁ b₂ c x y N₁ N₂ hk₁ hk₂) N₁ le_rfl N₂ le_rfl]
  simp only [opDisc12_apply, thetaT1_discPoly, thetaT2_discPoly, discPoly,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have hk1 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₁)
  have hk2 : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₂)
  exact Finset.sum_congr rfl fun p _ => by push_cast; field_simp [hk1, hk2]

private lemma opDisc1_appell1T (a b₁ b₂ c α x y : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    opDisc1 k₁ α (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (α + p.1) * discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  rw [opDisc1_agree (appell1T_agree_discPoly a b₁ b₂ c x y N₁ N₂ hk₁ hk₂) N₁ le_rfl N₂ le_rfl]
  simp only [opDisc1_apply, thetaT1_discPoly, discPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hk1 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₁)
  exact Finset.sum_congr rfl fun p _ => by push_cast; field_simp [hk1]

private lemma opDisc2_appell1T (a b₁ b₂ c α x y : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    opDisc2 k₂ α (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (α + p.2) * discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  rw [opDisc2_agree (appell1T_agree_discPoly a b₁ b₂ c x y N₁ N₂ hk₁ hk₂) N₁ le_rfl N₂ le_rfl]
  simp only [opDisc2_apply, thetaT2_discPoly, discPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hk2 : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₂)
  exact Finset.sum_congr rfl fun p _ => by push_cast; field_simp [hk2]

private lemma opDisc12_eq_opThetaPhi (a b₁ b₂ c α x y : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    opDisc12 k₁ k₂ α (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      opThetaPhi α (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂) x y := by
  rw [opDisc12_appell1T a b₁ b₂ c α x y N₁ N₂ hk₁ hk₂,
    appell1XY_eq_bivarPoly a b₁ b₂ c N₁ N₂ hk₁ hk₂, opThetaPhi_bivarPoly, bivarPoly]
  exact Finset.sum_congr rfl fun p _ => by simp [discreteAppell1Term_def, appell1Coeff]; ring

private lemma opDisc1_eq_opTheta (a b₁ b₂ c α x y : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    opDisc1 k₁ α (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      opTheta α (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂) x y := by
  rw [opDisc1_appell1T a b₁ b₂ c α x y N₁ N₂ hk₁ hk₂,
    appell1XY_eq_bivarPoly a b₁ b₂ c N₁ N₂ hk₁ hk₂, opTheta_bivarPoly, bivarPoly]
  exact Finset.sum_congr rfl fun p _ => by simp [discreteAppell1Term_def, appell1Coeff]; ring

private lemma opDisc2_eq_opPhi (a b₁ b₂ c α x y : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    opDisc2 k₂ α (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      opPhi α (appell1XY a b₁ b₂ c N₁ N₂ k₁ k₂) x y := by
  rw [opDisc2_appell1T a b₁ b₂ c α x y N₁ N₂ hk₁ hk₂,
    appell1XY_eq_bivarPoly a b₁ b₂ c N₁ N₂ hk₁ hk₂, opPhi_bivarPoly, bivarPoly]
  exact Finset.sum_congr rfl fun p _ => by simp [discreteAppell1Term_def, appell1Coeff]; ring

section BasicDiscRels

variable (a b₁ b₂ c : ℂ) (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ)
include hk₁ hk₂

/-- Basic difference relation shifting `a` to `a + 1`. -/
theorem discreteAppell1_discRel_a_add :
    a * appell1T (a + 1) b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) =
      opDisc12 k₁ k₂ a (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) := by
  rw [opDisc12_eq_opThetaPhi a b₁ b₂ c a x y N₁ N₂ hk₁ hk₂]
  exact discreteAppell1_diffRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y

/-- Basic difference relation shifting `a` to `a - 1`. -/
theorem discreteAppell1_discRel_a_sub :
    opDisc12 k₁ k₂ (a - 1) (appell1T (a - 1) b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      (a - 1) * appell1T a b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) := by
  rw [opDisc12_eq_opThetaPhi (a - 1) b₁ b₂ c (a - 1) x y N₁ N₂ hk₁ hk₂]
  exact discreteAppell1_diffRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y

/-- Basic difference relation shifting `b₁` to `b₁ + 1`. -/
theorem discreteAppell1_discRel_b1_add :
    b₁ * appell1T a (b₁ + 1) b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) =
      opDisc1 k₁ b₁ (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) := by
  rw [opDisc1_eq_opTheta a b₁ b₂ c b₁ x y N₁ N₂ hk₁ hk₂]
  exact discreteAppell1_diffRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y

/-- Basic difference relation shifting `b₁` to `b₁ - 1`. -/
theorem discreteAppell1_discRel_b1_sub :
    opDisc1 k₁ (b₁ - 1) (appell1T a (b₁ - 1) b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      (b₁ - 1) * appell1T a b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) := by
  rw [opDisc1_eq_opTheta a (b₁ - 1) b₂ c (b₁ - 1) x y N₁ N₂ hk₁ hk₂]
  exact discreteAppell1_diffRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y

/-- Basic difference relation shifting `b₂` to `b₂ + 1`. -/
theorem discreteAppell1_discRel_b2_add :
    b₂ * appell1T a b₁ (b₂ + 1) c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) =
      opDisc2 k₂ b₂ (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) := by
  rw [opDisc2_eq_opPhi a b₁ b₂ c b₂ x y N₁ N₂ hk₁ hk₂]
  exact discreteAppell1_diffRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y

/-- Basic difference relation shifting `b₂` to `b₂ - 1`. -/
theorem discreteAppell1_discRel_b2_sub :
    opDisc2 k₂ (b₂ - 1) (appell1T a b₁ (b₂ - 1) c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      (b₂ - 1) * appell1T a b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) := by
  rw [opDisc2_eq_opPhi a b₁ (b₂ - 1) c (b₂ - 1) x y N₁ N₂ hk₁ hk₂]
  exact discreteAppell1_diffRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y

/-- Basic difference relation shifting `c` to `c + 1`. -/
theorem discreteAppell1_discRel_c_add (hc : NonNegPole c) :
    opDisc12 k₁ k₂ c (appell1T a b₁ b₂ (c + 1) k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) =
      c * appell1T a b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) := by
  rw [opDisc12_eq_opThetaPhi a b₁ b₂ (c + 1) c x y N₁ N₂ hk₁ hk₂]
  exact discreteAppell1_diffRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc

/-- Basic difference relation shifting `c` to `c - 1`. -/
theorem discreteAppell1_discRel_c_sub (hc : NonNegPole (c - 1)) :
    (c - 1) * appell1T a b₁ b₂ (c - 1) k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) =
      opDisc12 k₁ k₂ (c - 1) (appell1T a b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) := by
  rw [opDisc12_eq_opThetaPhi a b₁ b₂ c (c - 1) x y N₁ N₂ hk₁ hk₂]
  exact discreteAppell1_diffRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc

end BasicDiscRels

/-! ### All 28 Difference Recursion Relations -/

private lemma box_up_down {N₁ N₂ : ℕ} {α β : ℂ} {G G₁ G₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ}
    (h1 : α * G₁ (N₁ : ℂ) (N₂ : ℂ) = L₁ G (N₁ : ℂ) (N₂ : ℂ))
    (h2 : ∀ n₁ n₂ : ℕ, L₂ G₂ (n₁ : ℂ) (n₂ : ℂ) = β * G (n₁ : ℂ) (n₂ : ℂ))
    (hcongr : ∀ {A B}, AgreeOnBox N₁ N₂ A B → AgreeOnBox N₁ N₂ (L₁ A) (L₁ B))
    (hlin : L₁ (fun u v => β * G u v) (N₁ : ℂ) (N₂ : ℂ) = β * L₁ G (N₁ : ℂ) (N₂ : ℂ)) :
    α * β * G₁ (N₁ : ℂ) (N₂ : ℂ) - L₁ (L₂ G₂) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  have hag : AgreeOnBox N₁ N₂ (L₂ G₂) (fun u v => β * G u v) := fun n₁ _ n₂ _ => h2 n₁ n₂
  rw [hcongr hag N₁ le_rfl N₂ le_rfl, hlin, ← h1]; ring

private lemma box_up_down_comm {N₁ N₂ : ℕ} {α β : ℂ} {G G₁ G₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ}
    (h1 : α * G₁ (N₁ : ℂ) (N₂ : ℂ) = L₁ G (N₁ : ℂ) (N₂ : ℂ))
    (h2 : ∀ n₁ n₂ : ℕ, L₂ G₂ (n₁ : ℂ) (n₂ : ℂ) = β * G (n₁ : ℂ) (n₂ : ℂ))
    (hcongr : ∀ {A B}, AgreeOnBox N₁ N₂ A B → AgreeOnBox N₁ N₂ (L₁ A) (L₁ B))
    (hlin : L₁ (fun u v => β * G u v) (N₁ : ℂ) (N₂ : ℂ) = β * L₁ G (N₁ : ℂ) (N₂ : ℂ))
    (hcomm : L₂ (L₁ G₂) (N₁ : ℂ) (N₂ : ℂ) = L₁ (L₂ G₂) (N₁ : ℂ) (N₂ : ℂ)) :
    α * β * G₁ (N₁ : ℂ) (N₂ : ℂ) - L₂ (L₁ G₂) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [hcomm]; exact box_up_down h1 h2 hcongr hlin

private lemma box_down_up {N₁ N₂ : ℕ} {α β : ℂ} {G G₁ G₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ}
    (h1 : ∀ n₁ n₂ : ℕ, L₁ G₁ (n₁ : ℂ) (n₂ : ℂ) = β * G (n₁ : ℂ) (n₂ : ℂ))
    (h2 : α * G₂ (N₁ : ℂ) (N₂ : ℂ) = L₂ G (N₁ : ℂ) (N₂ : ℂ))
    (hcongr : ∀ {A B}, AgreeOnBox N₁ N₂ A B → AgreeOnBox N₁ N₂ (L₂ A) (L₂ B))
    (hlin : L₂ (fun u v => β * G u v) (N₁ : ℂ) (N₂ : ℂ) = β * L₂ G (N₁ : ℂ) (N₂ : ℂ))
    (hcomm : L₁ (L₂ G₁) (N₁ : ℂ) (N₂ : ℂ) = L₂ (L₁ G₁) (N₁ : ℂ) (N₂ : ℂ)) :
    L₁ (L₂ G₁) (N₁ : ℂ) (N₂ : ℂ) - α * β * G₂ (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  have hag : AgreeOnBox N₁ N₂ (L₁ G₁) (fun u v => β * G u v) := fun n₁ _ n₂ _ => h1 n₁ n₂
  rw [hcomm, hcongr hag N₁ le_rfl N₂ le_rfl, hlin, ← h2]; ring

private lemma box_up_up {N₁ N₂ : ℕ} {α₁ α₂ : ℂ} {G G₁ G₂ : ℂ → ℂ → ℂ}
    {L₁ L₂ : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ}
    (h1 : ∀ n₁ n₂ : ℕ, α₁ * G₁ (n₁ : ℂ) (n₂ : ℂ) = L₁ G (n₁ : ℂ) (n₂ : ℂ))
    (h2 : ∀ n₁ n₂ : ℕ, α₂ * G₂ (n₁ : ℂ) (n₂ : ℂ) = L₂ G (n₁ : ℂ) (n₂ : ℂ))
    (hc1 : ∀ {A B}, AgreeOnBox N₁ N₂ A B → AgreeOnBox N₁ N₂ (L₁ A) (L₁ B))
    (hc2 : ∀ {A B}, AgreeOnBox N₁ N₂ A B → AgreeOnBox N₁ N₂ (L₂ A) (L₂ B))
    (hlin1 : L₁ (fun u v => α₂ * G₂ u v) (N₁ : ℂ) (N₂ : ℂ) = α₂ * L₁ G₂ (N₁ : ℂ) (N₂ : ℂ))
    (hlin2 : L₂ (fun u v => α₁ * G₁ u v) (N₁ : ℂ) (N₂ : ℂ) = α₁ * L₂ G₁ (N₁ : ℂ) (N₂ : ℂ))
    (hcomm : L₂ (L₁ G) (N₁ : ℂ) (N₂ : ℂ) = L₁ (L₂ G) (N₁ : ℂ) (N₂ : ℂ)) :
    α₁ * L₂ G₁ (N₁ : ℂ) (N₂ : ℂ) - α₂ * L₁ G₂ (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  have hag1 : AgreeOnBox N₁ N₂ (fun u v => α₁ * G₁ u v) (L₁ G) := fun n₁ _ n₂ _ => h1 n₁ n₂
  have hag2 : AgreeOnBox N₁ N₂ (fun u v => α₂ * G₂ u v) (L₂ G) := fun n₁ _ n₂ _ => h2 n₁ n₂
  rw [← hlin2, hc2 hag1 N₁ le_rfl N₂ le_rfl, hcomm, ← hc1 hag2 N₁ le_rfl N₂ le_rfl, hlin1, sub_self]

section DiscRecursions

variable (a b₁ b₂ c : ℂ) (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ)
include hk₁ hk₂

/-- Difference recursion relation combining `a + 1` and `a - 1`. -/
theorem discreteAppell1_discRec_aAdd_aSub :
    a * (a - 1) * appell1T (a + 1) b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc12 k₁ k₂ a (opDisc12 k₁ k₂ (a - 1)
        (appell1T (a - 1) b₁ b₂ c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down (discreteAppell1_discRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_a_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc12_agree (opDisc12_const_mul k₁ k₂ a (a - 1) _ _ _)

/-- Difference recursion relation combining `a + 1` and `b₁ - 1`. -/
theorem discreteAppell1_discRec_aAdd_b1Sub :
    a * (b₁ - 1) * appell1T (a + 1) b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc12 k₁ k₂ a (opDisc1 k₁ (b₁ - 1)
        (appell1T a (b₁ - 1) b₂ c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down (discreteAppell1_discRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b1_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc12_agree (opDisc12_const_mul k₁ k₂ a (b₁ - 1) _ _ _)

/-- Difference recursion relation combining `a + 1` and `b₂ - 1`. -/
theorem discreteAppell1_discRec_aAdd_b2Sub :
    a * (b₂ - 1) * appell1T (a + 1) b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc12 k₁ k₂ a (opDisc2 k₂ (b₂ - 1)
        (appell1T a b₁ (b₂ - 1) c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down (discreteAppell1_discRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b2_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc12_agree (opDisc12_const_mul k₁ k₂ a (b₂ - 1) _ _ _)

/-- Difference recursion relation combining `a + 1` and `c + 1`. -/
theorem discreteAppell1_discRec_aAdd_cAdd (hc : NonNegPole c) :
    a * c * appell1T (a + 1) b₁ b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc12 k₁ k₂ a (opDisc12 k₁ k₂ c
        (appell1T a b₁ b₂ (c + 1) k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down (discreteAppell1_discRel_a_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_c_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y hc)
    opDisc12_agree (opDisc12_const_mul k₁ k₂ a c _ _ _)

/-- Difference recursion relation combining `a + 1` and `b₁ + 1`. -/
theorem discreteAppell1_discRec_aAdd_b1Add :
    a * opDisc1 k₁ b₁ (appell1T (a + 1) b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      b₁ * opDisc12 k₁ k₂ a (appell1T a (b₁ + 1) b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_up (fun n₁ n₂ => discreteAppell1_discRel_a_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b1_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc12_agree opDisc1_agree (opDisc12_const_mul k₁ k₂ a b₁ _ _ _)
    (opDisc1_const_mul k₁ b₁ a _ _ _) (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) a b₁ _ _ _).2.1.symm

/-- Difference recursion relation combining `a + 1` and `b₂ + 1`. -/
theorem discreteAppell1_discRec_aAdd_b2Add :
    a * opDisc2 k₂ b₂ (appell1T (a + 1) b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      b₂ * opDisc12 k₁ k₂ a (appell1T a b₁ (b₂ + 1) c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_up (fun n₁ n₂ => discreteAppell1_discRel_a_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b2_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc12_agree opDisc2_agree (opDisc12_const_mul k₁ k₂ a b₂ _ _ _)
    (opDisc2_const_mul k₂ b₂ a _ _ _) (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) a b₂ _ _ _).2.2.1.symm

/-- Difference recursion relation combining `a + 1` and `c - 1`. -/
theorem discreteAppell1_discRec_aAdd_cSub (hc : NonNegPole (c - 1)) :
    a * opDisc12 k₁ k₂ (c - 1) (appell1T (a + 1) b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * opDisc12 k₁ k₂ a (appell1T a b₁ b₂ (c - 1) k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_up (fun n₁ n₂ => discreteAppell1_discRel_a_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_c_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y hc)
    opDisc12_agree opDisc12_agree (opDisc12_const_mul k₁ k₂ a (c - 1) _ _ _)
    (opDisc12_const_mul k₁ k₂ (c - 1) a _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) (c - 1) a _ _ _).1

/-- Difference recursion relation combining `a - 1` and `b₁ + 1`. -/
theorem discreteAppell1_discRec_aSub_b1Add :
    opDisc12 k₁ k₂ (a - 1) (opDisc1 k₁ b₁
        (appell1T (a - 1) b₁ b₂ c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) -
      b₁ * (a - 1) * appell1T a (b₁ + 1) b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_down_up (fun n₁ n₂ => discreteAppell1_discRel_a_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (discreteAppell1_discRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y) opDisc1_agree
    (opDisc1_const_mul k₁ b₁ (a - 1) _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) (a - 1) b₁ _ _ _).2.1

/-- Difference recursion relation combining `a - 1` and `b₂ + 1`. -/
theorem discreteAppell1_discRec_aSub_b2Add :
    opDisc12 k₁ k₂ (a - 1) (opDisc2 k₂ b₂
        (appell1T (a - 1) b₁ b₂ c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) -
      b₂ * (a - 1) * appell1T a b₁ (b₂ + 1) c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_down_up (fun n₁ n₂ => discreteAppell1_discRel_a_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (discreteAppell1_discRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y) opDisc2_agree
    (opDisc2_const_mul k₂ b₂ (a - 1) _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) (a - 1) b₂ _ _ _).2.2.1

/-- Difference recursion relation combining `a - 1` and `c - 1`. -/
theorem discreteAppell1_discRec_aSub_cSub (hc : NonNegPole (c - 1)) :
    opDisc12 k₁ k₂ (a - 1) (opDisc12 k₁ k₂ (c - 1)
        (appell1T (a - 1) b₁ b₂ c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * (a - 1) * appell1T a b₁ b₂ (c - 1) k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_down_up (fun n₁ n₂ => discreteAppell1_discRel_a_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (discreteAppell1_discRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc) opDisc12_agree
    (opDisc12_const_mul k₁ k₂ (c - 1) (a - 1) _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) (a - 1) (c - 1) _ _ _).1

/-- Difference recursion relation combining `a - 1` and `b₁ - 1`. -/
theorem discreteAppell1_discRec_aSub_b1Sub :
    (b₁ - 1) * opDisc12 k₁ k₂ (a - 1) (appell1T (a - 1) b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a - 1) * opDisc1 k₁ (b₁ - 1) (appell1T a (b₁ - 1) b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [discreteAppell1_discRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_discRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y]; ring

/-- Difference recursion relation combining `a - 1` and `b₂ - 1`. -/
theorem discreteAppell1_discRec_aSub_b2Sub :
    (b₂ - 1) * opDisc12 k₁ k₂ (a - 1) (appell1T (a - 1) b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a - 1) * opDisc2 k₂ (b₂ - 1) (appell1T a b₁ (b₂ - 1) c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [discreteAppell1_discRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_discRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y]; ring

/-- Difference recursion relation combining `a - 1` and `c + 1`. -/
theorem discreteAppell1_discRec_aSub_cAdd (hc : NonNegPole c) :
    c * opDisc12 k₁ k₂ (a - 1) (appell1T (a - 1) b₁ b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a - 1) * opDisc12 k₁ k₂ c (appell1T a b₁ b₂ (c + 1) k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [discreteAppell1_discRel_a_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_discRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc]; ring

/-- Difference recursion relation combining `b₁ + 1` and `b₁ - 1`. -/
theorem discreteAppell1_discRec_b1Add_b1Sub :
    b₁ * (b₁ - 1) * appell1T a (b₁ + 1) b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc1 k₁ b₁ (opDisc1 k₁ (b₁ - 1)
        (appell1T a (b₁ - 1) b₂ c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down (discreteAppell1_discRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b1_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc1_agree (opDisc1_const_mul k₁ b₁ (b₁ - 1) _ _ _)

/-- Difference recursion relation combining `b₁ + 1` and `b₂ + 1`. -/
theorem discreteAppell1_discRec_b1Add_b2Add :
    b₁ * opDisc2 k₂ b₂ (appell1T a (b₁ + 1) b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      b₂ * opDisc1 k₁ b₁ (appell1T a b₁ (b₂ + 1) c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_up (fun n₁ n₂ => discreteAppell1_discRel_b1_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b2_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc1_agree opDisc2_agree (opDisc1_const_mul k₁ b₁ b₂ _ _ _)
    (opDisc2_const_mul k₂ b₂ b₁ _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) b₁ b₂ _ _ _).2.2.2.symm

/-- Difference recursion relation combining `b₁ + 1` and `b₂ - 1`. -/
theorem discreteAppell1_discRec_b1Add_b2Sub :
    b₁ * (b₂ - 1) * appell1T a (b₁ + 1) b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc1 k₁ b₁ (opDisc2 k₂ (b₂ - 1)
        (appell1T a b₁ (b₂ - 1) c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down (discreteAppell1_discRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b2_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc1_agree (opDisc1_const_mul k₁ b₁ (b₂ - 1) _ _ _)

/-- Difference recursion relation combining `b₁ + 1` and `c - 1`. -/
theorem discreteAppell1_discRec_b1Add_cSub (hc : NonNegPole (c - 1)) :
    b₁ * opDisc12 k₁ k₂ (c - 1) (appell1T a (b₁ + 1) b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * opDisc1 k₁ b₁ (appell1T a b₁ b₂ (c - 1) k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_up (fun n₁ n₂ => discreteAppell1_discRel_b1_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_c_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y hc)
    opDisc1_agree opDisc12_agree (opDisc1_const_mul k₁ b₁ (c - 1) _ _ _)
    (opDisc12_const_mul k₁ k₂ (c - 1) b₁ _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) (c - 1) b₁ _ _ _).2.1

/-- Difference recursion relation combining `b₁ + 1` and `c + 1`. -/
theorem discreteAppell1_discRec_b1Add_cAdd (hc : NonNegPole c) :
    b₁ * c * appell1T a (b₁ + 1) b₂ c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc12 k₁ k₂ c (opDisc1 k₁ b₁
        (appell1T a b₁ b₂ (c + 1) k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down_comm (discreteAppell1_discRel_b1_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_c_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y hc)
    opDisc1_agree (opDisc1_const_mul k₁ b₁ c _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) c b₁ _ _ _).2.1

/-- Difference recursion relation combining `b₂ + 1` and `b₁ - 1`. -/
theorem discreteAppell1_discRec_b2Add_b1Sub :
    b₂ * (b₁ - 1) * appell1T a b₁ (b₂ + 1) c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc2 k₂ b₂ (opDisc1 k₁ (b₁ - 1)
        (appell1T a (b₁ - 1) b₂ c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down (discreteAppell1_discRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b1_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc2_agree (opDisc2_const_mul k₂ b₂ (b₁ - 1) _ _ _)

/-- Difference recursion relation combining `b₂ + 1` and `b₂ - 1`. -/
theorem discreteAppell1_discRec_b2Add_b2Sub :
    b₂ * (b₂ - 1) * appell1T a b₁ (b₂ + 1) c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc2 k₂ b₂ (opDisc2 k₂ (b₂ - 1)
        (appell1T a b₁ (b₂ - 1) c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down (discreteAppell1_discRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_b2_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    opDisc2_agree (opDisc2_const_mul k₂ b₂ (b₂ - 1) _ _ _)

/-- Difference recursion relation combining `b₂ + 1` and `c - 1`. -/
theorem discreteAppell1_discRec_b2Add_cSub (hc : NonNegPole (c - 1)) :
    b₂ * opDisc12 k₁ k₂ (c - 1) (appell1T a b₁ (b₂ + 1) c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * opDisc2 k₂ b₂ (appell1T a b₁ b₂ (c - 1) k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_up (fun n₁ n₂ => discreteAppell1_discRel_b2_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_c_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y hc)
    opDisc2_agree opDisc12_agree (opDisc2_const_mul k₂ b₂ (c - 1) _ _ _)
    (opDisc12_const_mul k₁ k₂ (c - 1) b₂ _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) (c - 1) b₂ _ _ _).2.2.1

/-- Difference recursion relation combining `b₂ + 1` and `c + 1`. -/
theorem discreteAppell1_discRec_b2Add_cAdd (hc : NonNegPole c) :
    b₂ * c * appell1T a b₁ (b₂ + 1) c k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc12 k₁ k₂ c (opDisc2 k₂ b₂
        (appell1T a b₁ b₂ (c + 1) k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_up_down_comm (discreteAppell1_discRel_b2_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y)
    (fun n₁ n₂ => discreteAppell1_discRel_c_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y hc)
    opDisc2_agree (opDisc2_const_mul k₂ b₂ c _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) c b₂ _ _ _).2.2.1

/-- Difference recursion relation combining `b₁ - 1` and `b₂ - 1`. -/
theorem discreteAppell1_discRec_b1Sub_b2Sub :
    (b₂ - 1) * opDisc1 k₁ (b₁ - 1) (appell1T a (b₁ - 1) b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (b₁ - 1) * opDisc2 k₂ (b₂ - 1)
        (appell1T a b₁ (b₂ - 1) c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [discreteAppell1_discRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_discRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y]; ring

/-- Difference recursion relation combining `b₁ - 1` and `c - 1`. -/
theorem discreteAppell1_discRec_b1Sub_cSub (hc : NonNegPole (c - 1)) :
    opDisc1 k₁ (b₁ - 1) (opDisc12 k₁ k₂ (c - 1)
        (appell1T a (b₁ - 1) b₂ c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * (b₁ - 1) * appell1T a b₁ b₂ (c - 1) k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_down_up (fun n₁ n₂ => discreteAppell1_discRel_b1_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (discreteAppell1_discRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc) opDisc12_agree
    (opDisc12_const_mul k₁ k₂ (c - 1) (b₁ - 1) _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) (c - 1) (b₁ - 1) _ _ _).2.1.symm

/-- Difference recursion relation combining `b₁ - 1` and `c + 1`. -/
theorem discreteAppell1_discRec_b1Sub_cAdd (hc : NonNegPole c) :
    c * opDisc1 k₁ (b₁ - 1) (appell1T a (b₁ - 1) b₂ c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (b₁ - 1) * opDisc12 k₁ k₂ c (appell1T a b₁ b₂ (c + 1) k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [discreteAppell1_discRel_b1_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_discRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc]; ring

/-- Difference recursion relation combining `b₂ - 1` and `c - 1`. -/
theorem discreteAppell1_discRec_b2Sub_cSub (hc : NonNegPole (c - 1)) :
    opDisc2 k₂ (b₂ - 1) (opDisc12 k₁ k₂ (c - 1)
        (appell1T a b₁ (b₂ - 1) c k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * (b₂ - 1) * appell1T a b₁ b₂ (c - 1) k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  box_down_up (fun n₁ n₂ => discreteAppell1_discRel_b2_sub a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y)
    (discreteAppell1_discRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc) opDisc12_agree
    (opDisc12_const_mul k₁ k₂ (c - 1) (b₂ - 1) _ _ _)
    (opDisc_comm_all (k₁ := k₁) (k₂ := k₂) (c - 1) (b₂ - 1) _ _ _).2.2.1.symm

/-- Difference recursion relation combining `b₂ - 1` and `c + 1`. -/
theorem discreteAppell1_discRec_b2Sub_cAdd (hc : NonNegPole c) :
    c * opDisc2 k₂ (b₂ - 1) (appell1T a b₁ (b₂ - 1) c k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (b₂ - 1) * opDisc12 k₁ k₂ c (appell1T a b₁ b₂ (c + 1) k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [discreteAppell1_discRel_b2_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y,
    discreteAppell1_discRel_c_add a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc]; ring

/-- Difference recursion relation combining `c - 1` and `c + 1`. -/
theorem discreteAppell1_discRec_cSub_cAdd (hc : NonNegPole (c - 1)) :
    c * (c - 1) * appell1T a b₁ b₂ (c - 1) k₁ k₂ x y (N₁ : ℂ) (N₂ : ℂ) -
      opDisc12 k₁ k₂ (c - 1) (opDisc12 k₁ k₂ c
        (appell1T a b₁ b₂ (c + 1) k₁ k₂ x y)) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  have h := box_up_down (discreteAppell1_discRel_c_sub a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y hc)
    (fun n₁ n₂ => discreteAppell1_discRel_c_add a b₁ b₂ c n₁ n₂ hk₁ hk₂ x y
      (nonNegPole_of_sub_one hc))
    opDisc12_agree (opDisc12_const_mul k₁ k₂ (c - 1) c _ _ _)
  linear_combination h

end DiscRecursions

end

end Papers.arxiv_2401_05677
