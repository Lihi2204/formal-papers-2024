module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Boutry, Stéphane Kastenbaum, Clément
   Saintier, "Towards an Independent Version of Tarski's System of Geometry", arXiv:2401.11904,
   https://arxiv.org/abs/2401.11904, DOI: https://doi.org/10.4204/EPTCS.398.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11904.CartesianPlane

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Givant's $n$-Dimensional Upper Dimension Axiom $A9^{(n)}$

This module formalizes Section 5 (`main.tex:467-471`) of Boutry, Kastenbaum, and Saintier
(`arXiv:2401.11904`) concerning Givant's $n$-dimensional upper dimension axiom $A9^{(n)}$:

- `cart_upperDimN_two`: $A9^{(2)}$ holds in the 2D Cartesian model `Fin 2 → R` over any linearly
  ordered field `R`.
- `cart_upperDimN_three`: $A9^{(3)}$ holds in the 3D Cartesian model `Fin 3 → R` over any linearly
  ordered field `R` (proved via the 3D cross product and equidistance hyperplanes).
- `not_cart_upperDimN_of_four_le`: for every dimension `n = m + 1 ≥ 4`, $A9^{(n)}$ fails in the
  standard Euclidean model `Fin (m + 1) → ℝ`, witnessed by the paper's exact regular $n$-gon
  $P_i = (\cos(2 i \pi / n), \sin(2 i \pi / n), 0, \dots, 0)$ and points $(0, 0, x_3, \dots, x_n)$
  (`main.tex:471`).
- `literal_upperDimN_vacuous`: records that the literal index typography $1 \le i \le j \le n$
  printed in `main.tex:470` makes the premise unsatisfiable via $i = j = 1$, confirming that the
  intended hypothesis is pairwise distinctness $1 \le i < j \le n$ (`UpperDimN`).

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_11904

section UpperDimSmall

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Three points lying on a common affine line `t ↦ a + t • w` are collinear. -/
theorem col_of_same_line {n : ℕ} {a b c w : Fin (n + 1) → R} {s₁ s₂ : R}
    (hb : b - a = s₁ • w) (hc : c - a = s₂ • w) :
    Col (cartBet (R := R) (n := n)) a b c := by
  by_cases hw : w = 0
  · subst hw
    rw [smul_zero] at hb
    exact Or.inl (cartBet_of_cartBetE ((cartBetE_iff a b c).mpr (Or.inl (sub_eq_zero.mp hb).symm)))
  · by_cases hs1 : s₁ = 0
    · rw [hs1, zero_smul] at hb
      exact Or.inl
        (cartBet_of_cartBetE ((cartBetE_iff a b c).mpr (Or.inl (sub_eq_zero.mp hb).symm)))
    · by_cases hs2 : s₂ = 0
      · rw [hs2, zero_smul] at hc
        exact Or.inr (Or.inr
          (cartBet_of_cartBetE ((cartBetE_iff c a b).mpr (Or.inl (sub_eq_zero.mp hc)))))
      · by_cases hs12 : s₁ = s₂
        · have hbc : b = c := by
            have : b - a = c - a := by rw [hb, hc, hs12]
            exact sub_left_inj.mp this
          exact Or.inl (cartBet_of_cartBetE ((cartBetE_iff a b c).mpr (Or.inr hbc)))
        · -- Order the three scalars `0`, `s₁`, `s₂` on the line `a + t • w`.
          have hbetween : ∀ {x y z : Fin (n + 1) → R} {tx ty tz : R},
              x - a = tx • w → y - a = ty • w → z - a = tz • w →
              tx ≤ ty → ty ≤ tz → cartBet x y z := by
            intro x y z tx ty tz hx hy hz hxy hyz
            rw [cartBet_iff_exists]
            by_cases hxz : tx = tz
            · refine ⟨0, le_rfl, zero_le_one, ?_⟩
              have hty : ty = tx := le_antisymm (hxz ▸ hyz) hxy
              funext i
              have hxi := congr_fun hx i
              have hyi := congr_fun hy i
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_mul, hty] at hxi hyi ⊢
              linarith
            · have hlt : tx < tz := lt_of_le_of_ne (hxy.trans hyz) hxz
              have hpos : 0 < tz - tx := sub_pos.mpr hlt
              have hne : tz - tx ≠ 0 := ne_of_gt hpos
              refine ⟨(ty - tx) / (tz - tx), div_nonneg (sub_nonneg.mpr hxy) hpos.le,
                (div_le_one hpos).mpr (by linarith), ?_⟩
              funext i
              have hxi := congr_fun hx i
              have hyi := congr_fun hy i
              have hzi := congr_fun hz i
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hxi hyi hzi ⊢
              have hx' : x i = a i + tx * w i := by linarith
              have hy' : y i = a i + ty * w i := by linarith
              have hz' : z i = a i + tz * w i := by linarith
              rw [hx', hy', hz']
              field_simp [hne]
              ring
          have ha0 : a - a = (0 : R) • w := by simp
          rcases le_total 0 s₁ with h01 | h10
          · rcases le_total s₁ s₂ with h12 | h21
            · exact Or.inl (hbetween ha0 hb hc h01 h12)
            · rcases le_total 0 s₂ with h02 | h20
              · exact Or.inr (Or.inl (cart_betSymm a c b (hbetween ha0 hc hb h02 h21)))
              · exact Or.inr (Or.inr (hbetween hc ha0 hb h20 h01))
          · rcases le_total s₂ s₁ with h21 | h12
            · exact Or.inl (cart_betSymm c b a (hbetween hc hb ha0 h21 h10))
            · rcases le_total s₂ 0 with h20 | h02
              · exact Or.inr (Or.inl (hbetween hb hc ha0 h12 h20))
              · exact Or.inr (Or.inr (cart_betSymm b a c (hbetween hb ha0 hc h10 h02)))

/-- Givant's axiom $A9^{(2)}$ holds in the 2D Cartesian model `Fin 2 → R` (`main.tex:468`). -/
theorem cart_upperDimN_two :
    UpperDimN 2 (by decide) (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) := by
  intro P a b c hdist ha hb hc
  have hp01 : P 0 ≠ P 1 := hdist 0 1 (by decide)
  exact cart_upperDim_2D a b c (P 0) (P 1)
    (ha 1 (by decide)) (hb 1 (by decide)) (hc 1 (by decide)) hp01

/-- 3D cross product on `Fin 3 → R`. -/
private def cross3 (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem cross3_eq_zero_imp_smul {u v : Fin 3 → R}
    (hu : u ≠ 0) (h : cross3 u v = 0) : ∃ t : R, v = t • u := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congr_fun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congr_fun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congr_fun h 2
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, ?_⟩
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      exact (div_mul_cancel₀ (v 0) hu0).symm
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp [hu0]
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp [hu0]
      linarith
  · push Not at hu0
    by_cases hu1 : u 1 ≠ 0
    · refine ⟨v 1 / u 1, ?_⟩
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hu0, mul_zero]
        rw [hu0, zero_mul] at h2
        have : u 1 * v 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hu1
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ (v 1) hu1).symm
      · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp [hu1]
        linarith
    · push Not at hu1
      have hu2 : u 2 ≠ 0 := by
        intro h2zero
        apply hu
        funext i
        fin_cases i <;> assumption
      refine ⟨v 2 / u 2, ?_⟩
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hu0, mul_zero]
        rw [hu0, zero_mul] at h1
        have : u 2 * v 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hu2
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, hu1, mul_zero]
        rw [hu1, zero_mul] at h0
        have : u 2 * v 1 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hu2
      · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ (v 2) hu2).symm

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem cross3_cross3 (u v z : Fin 3 → R) :
    cross3 (cross3 u v) z = (u ⬝ᵥ z) • v - (v ⬝ᵥ z) • u := by
  funext i
  fin_cases i <;>
    simp only [cross3, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Givant's axiom $A9^{(3)}$ holds in the 3D Cartesian model `Fin 3 → R` over any linearly
ordered field `R` (`main.tex:468`). -/
theorem cart_upperDimN_three :
    UpperDimN 3 (by decide) (cartBet (R := R) (n := 2)) (cartCong (R := R) (n := 2)) := by
  intro P a b c hdist ha hb hc
  have hp01 : P 0 ≠ P 1 := hdist 0 1 (by decide)
  have hp02 : P 0 ≠ P 2 := hdist 0 2 (by decide)
  have hp12 : P 1 ≠ P 2 := hdist 1 2 (by decide)
  let u : Fin 3 → R := P 1 - P 0
  let v : Fin 3 → R := P 2 - P 0
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hp01.symm
  have hequidist : ∀ (x : Fin 3 → R) (i : Fin 3),
      cartCong x (P 0) x (P i) →
      2 * ((P i - P 0) ⬝ᵥ (x - P 0)) = (P i - P 0) ⬝ᵥ (P i - P 0) := by
    intro x i hcong
    change (P 0 - x) ⬝ᵥ (P 0 - x) = (P i - x) ⬝ᵥ (P i - x) at hcong
    have hcos := cosine_rule (P 0) (P i) x
    have hcomm : (P i - x) ⬝ᵥ (P i - x) = (x - P i) ⬝ᵥ (x - P i) := by
      rw [show P i - x = -(x - P i) by abel, neg_dotProduct_neg]
    have hcomm0 : (P 0 - x) ⬝ᵥ (P 0 - x) = (x - P 0) ⬝ᵥ (x - P 0) := by
      rw [show P 0 - x = -(x - P 0) by abel, neg_dotProduct_neg]
    linarith
  have hau : 2 * (u ⬝ᵥ (a - P 0)) = u ⬝ᵥ u := hequidist a 1 (ha 1 (by decide))
  have hav : 2 * (v ⬝ᵥ (a - P 0)) = v ⬝ᵥ v := hequidist a 2 (ha 2 (by decide))
  have hbu : 2 * (u ⬝ᵥ (b - P 0)) = u ⬝ᵥ u := hequidist b 1 (hb 1 (by decide))
  have hbv : 2 * (v ⬝ᵥ (b - P 0)) = v ⬝ᵥ v := hequidist b 2 (hb 2 (by decide))
  have hcu : 2 * (u ⬝ᵥ (c - P 0)) = u ⬝ᵥ u := hequidist c 1 (hc 1 (by decide))
  have hcv : 2 * (v ⬝ᵥ (c - P 0)) = v ⬝ᵥ v := hequidist c 2 (hc 2 (by decide))
  -- Show `w = cross3 u v ≠ 0` (otherwise `P 0, P 1, P 2` are collinear and cannot have an
  -- equidistant point `a`).
  let w : Fin 3 → R := cross3 u v
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨t, ht⟩ := cross3_eq_zero_imp_smul hu_ne hw0
    have h1 : t * (u ⬝ᵥ u) = t ^ 2 * (u ⬝ᵥ u) := by
      have hv_dot : v ⬝ᵥ (a - P 0) = t * (u ⬝ᵥ (a - P 0)) := by
        rw [ht, smul_dotProduct, smul_eq_mul]
      have hvv : v ⬝ᵥ v = t ^ 2 * (u ⬝ᵥ u) := by
        rw [ht, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
      calc
        t * (u ⬝ᵥ u) = t * (2 * (u ⬝ᵥ (a - P 0))) := by rw [hau]
        _ = 2 * (t * (u ⬝ᵥ (a - P 0))) := by ring
        _ = 2 * (v ⬝ᵥ (a - P 0)) := by rw [hv_dot]
        _ = v ⬝ᵥ v := hav
        _ = t ^ 2 * (u ⬝ᵥ u) := hvv
    have hupos : 0 < u ⬝ᵥ u := dotProduct_self_pos hu_ne
    have ht_eq : t = t ^ 2 := mul_right_cancel₀ (ne_of_gt hupos) h1
    have hfact : t * (t - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with ht0 | ht1
    · rw [ht0, zero_smul] at ht
      exact hp02 (sub_eq_zero.mp ht).symm
    · have ht1' : t = 1 := sub_eq_zero.mp ht1
      rw [ht1', one_smul] at ht
      exact hp12 (sub_left_inj.mp ht.symm)
  -- `b - a` and `c - a` are orthogonal to both `u` and `v`, hence parallel to `w`.
  have h2ne : (2 : R) ≠ 0 := by positivity
  have hba_u : u ⬝ᵥ (b - a) = 0 := by
    have hsub : b - a = (b - P 0) - (a - P 0) := by abel
    rw [hsub, dotProduct_sub]
    have : 2 * (u ⬝ᵥ (b - P 0) - u ⬝ᵥ (a - P 0)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h2ne
  have hba_v : v ⬝ᵥ (b - a) = 0 := by
    have hsub : b - a = (b - P 0) - (a - P 0) := by abel
    rw [hsub, dotProduct_sub]
    have : 2 * (v ⬝ᵥ (b - P 0) - v ⬝ᵥ (a - P 0)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h2ne
  have hca_u : u ⬝ᵥ (c - a) = 0 := by
    have hsub : c - a = (c - P 0) - (a - P 0) := by abel
    rw [hsub, dotProduct_sub]
    have : 2 * (u ⬝ᵥ (c - P 0) - u ⬝ᵥ (a - P 0)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h2ne
  have hca_v : v ⬝ᵥ (c - a) = 0 := by
    have hsub : c - a = (c - P 0) - (a - P 0) := by abel
    rw [hsub, dotProduct_sub]
    have : 2 * (v ⬝ᵥ (c - P 0) - v ⬝ᵥ (a - P 0)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h2ne
  have hba_cross : cross3 w (b - a) = 0 := by
    simp only [w, cross3_cross3, hba_u, hba_v, zero_smul, sub_self]
  have hca_cross : cross3 w (c - a) = 0 := by
    simp only [w, cross3_cross3, hca_u, hca_v, zero_smul, sub_self]
  obtain ⟨s₁, hs₁⟩ := cross3_eq_zero_imp_smul hw_ne hba_cross
  obtain ⟨s₂, hs₂⟩ := cross3_eq_zero_imp_smul hw_ne hca_cross
  exact col_of_same_line hs₁ hs₂

end UpperDimSmall

section UpperDimCounterexample

/-- Regular `(m + 1)`-gon vertex $P_i = (\cos \frac{2(i+1)\pi}{m+1}, \sin \frac{2(i+1)\pi}{m+1},
0, \dots, 0) \in \mathbb{R}^{m+1}$ (`main.tex:471`). -/
noncomputable def circlePoint (m : ℕ) (i : Fin (m + 1)) : Fin (m + 1) → ℝ :=
  fun k ↦
    if k.val = 0 then Real.cos (2 * ((i.val : ℝ) + 1) * Real.pi / (m + 1 : ℝ))
    else if k.val = 1 then Real.sin (2 * ((i.val : ℝ) + 1) * Real.pi / (m + 1 : ℝ))
    else 0

/-- Failure of Givant's $n$-dimensional upper dimension axiom $A9^{(n)}$ in $\mathbb{R}^n$ for
every $n = m + 1 \ge 4$ (`main.tex:468-471`), using the paper's exact regular $n$-gon points
`circlePoint m i` and non-collinear points in the complementary subspace `(0, 0, x_3, ..., x_n)`. -/
theorem not_cart_upperDimN_of_four_le (m : ℕ) (hm : 3 ≤ m) :
    ¬ UpperDimN (m + 1) (Nat.succ_pos m)
        (cartBet (R := ℝ) (n := m)) (cartCong (R := ℝ) (n := m)) := by
  intro hupper
  let P : Fin (m + 1) → (Fin (m + 1) → ℝ) := circlePoint m
  let idx0 : Fin (m + 1) := ⟨0, by omega⟩
  let idx1 : Fin (m + 1) := ⟨1, by omega⟩
  let idx2 : Fin (m + 1) := ⟨2, by omega⟩
  let idx3 : Fin (m + 1) := ⟨3, by omega⟩
  -- Step 1: The `m + 1` points `P i` are pairwise distinct.
  have hdist : ∀ i j : Fin (m + 1), i < j → P i ≠ P j := by
    intro i j hij hEq
    set θi : ℝ := 2 * ((i.val : ℝ) + 1) * Real.pi / (m + 1 : ℝ)
    set θj : ℝ := 2 * ((j.val : ℝ) + 1) * Real.pi / (m + 1 : ℝ)
    have hcos : Real.cos θi = Real.cos θj := by
      have h0 := congr_fun hEq idx0
      simpa [P, circlePoint, idx0, θi, θj] using h0
    have hsin : Real.sin θi = Real.sin θj := by
      have h1 := congr_fun hEq idx1
      simpa [P, circlePoint, idx1, θi, θj] using h1
    have hcos_sub : Real.cos (θj - θi) = 1 := by
      rw [Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq]
      exact Real.cos_sq_add_sin_sq θi
    have hcos0 : Real.cos (θj - θi) = Real.cos 0 := by rw [hcos_sub, Real.cos_zero]
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp hcos0
    have hpi : 0 < Real.pi := Real.pi_pos
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hdiff_pos : 0 < θj - θi := by
      have hij_r : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      have : θj - θi = 2 * ((j.val : ℝ) - (i.val : ℝ)) * Real.pi / (m + 1 : ℝ) := by
        simp only [θi, θj]
        ring
      rw [this]
      have : 0 < (j.val : ℝ) - (i.val : ℝ) := sub_pos.mpr hij_r
      positivity
    have hdiff_lt : θj - θi < 2 * Real.pi := by
      have hj_lt : (j.val : ℝ) < (m + 1 : ℝ) := by exact_mod_cast j.isLt
      have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
      have : θj - θi = 2 * ((j.val : ℝ) - (i.val : ℝ)) * Real.pi / (m + 1 : ℝ) := by
        simp only [θi, θj]
        ring
      rw [this, div_lt_iff₀ hm_pos]
      nlinarith
    rcases hk with h1 | h2
    · have : (2 * (k : ℝ)) * Real.pi = -(θj - θi) := by linarith
      have hk_neg : (k : ℝ) < 0 := by nlinarith
      have hk_gt : -1 < (k : ℝ) := by nlinarith
      have hk_lt_int : k < 0 := by exact_mod_cast hk_neg
      have hk_gt_int : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      omega
    · have : (2 * (k : ℝ)) * Real.pi = θj - θi := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
      have hk_lt : (k : ℝ) < 1 := by nlinarith
      have hk_pos_int : (0 : ℤ) < k := by exact_mod_cast hk_pos
      have hk_lt_int : k < 1 := by exact_mod_cast hk_lt
      omega
  -- Step 2: Every point `(0, 0, x_3, ..., x_n)` is equidistant from all `P i`.
  have hequidist : ∀ (x : Fin (m + 1) → ℝ), x idx0 = 0 → x idx1 = 0 →
      ∀ i : Fin (m + 1), cartCong x (P ⟨0, Nat.succ_pos m⟩) x (P i) := by
    intro x hx0 hx1 i
    have hnorm : ∀ j : Fin (m + 1),
        (P j - x) ⬝ᵥ (P j - x) = 1 + ∑ k : Fin (m + 1), x k ^ 2 := by
      intro j
      have hterm : ∀ k : Fin (m + 1),
          (P j k - x k) * (P j k - x k) = P j k ^ 2 + x k ^ 2 := by
        intro k
        by_cases hk0 : k.val = 0
        · have hk_eq : k = idx0 := Fin.ext hk0
          rw [hk_eq, hx0]; ring
        · by_cases hk1 : k.val = 1
          · have hk_eq : k = idx1 := Fin.ext hk1
            rw [hk_eq, hx1]; ring
          · have hp0 : P j k = 0 := by simp [P, circlePoint, hk0, hk1]
            rw [hp0]; ring
      have hsum_P : ∑ k : Fin (m + 1), P j k ^ 2 = 1 := by
        have hpair : ∑ k : Fin (m + 1), P j k ^ 2 = P j idx0 ^ 2 + P j idx1 ^ 2 := by
          have hsub : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
              k ∉ ({idx0, idx1} : Finset (Fin (m + 1))) → P j k ^ 2 = 0 := by
            intro k _ hkmem
            have hk0 : k.val ≠ 0 := fun h ↦
              hkmem (Finset.mem_insert.mpr (Or.inl (Fin.ext (show k.val = idx0.val from h))))
            have hk1 : k.val ≠ 1 := fun h ↦
              hkmem (Finset.mem_insert_of_mem
                (Finset.mem_singleton.mpr (Fin.ext (show k.val = idx1.val from h))))
            simp [P, circlePoint, hk0, hk1]
          rw [← Finset.sum_subset (Finset.subset_univ ({idx0, idx1} : Finset (Fin (m + 1)))) hsub]
          have hne01 : idx0 ≠ idx1 := by
            intro h
            have hval : (0 : ℕ) = 1 := congr_arg Fin.val h
            exact Nat.zero_ne_one hval
          rw [Finset.sum_pair hne01]
        rw [hpair]
        simp only [P, circlePoint, idx0, idx1, ↓reduceIte, Nat.one_ne_zero]
        exact Real.cos_sq_add_sin_sq _
      change ∑ k : Fin (m + 1), (P j k - x k) * (P j k - x k) = 1 + ∑ k : Fin (m + 1), x k ^ 2
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, hsum_P]
    change (P ⟨0, Nat.succ_pos m⟩ - x) ⬝ᵥ (P ⟨0, Nat.succ_pos m⟩ - x) =
      (P i - x) ⬝ᵥ (P i - x)
    rw [hnorm ⟨0, Nat.succ_pos m⟩, hnorm i]
  -- Step 3: Pick three non-collinear points `a = 0`, `b = e_2`, `c = e_3`.
  let a : Fin (m + 1) → ℝ := 0
  let b : Fin (m + 1) → ℝ := Pi.single idx2 1
  let c : Fin (m + 1) → ℝ := Pi.single idx3 1
  have h02 : idx0 ≠ idx2 := fun h ↦ by have : (0 : ℕ) = 2 := congr_arg Fin.val h; omega
  have h12 : idx1 ≠ idx2 := fun h ↦ by have : (1 : ℕ) = 2 := congr_arg Fin.val h; omega
  have h03 : idx0 ≠ idx3 := fun h ↦ by have : (0 : ℕ) = 3 := congr_arg Fin.val h; omega
  have h13 : idx1 ≠ idx3 := fun h ↦ by have : (1 : ℕ) = 3 := congr_arg Fin.val h; omega
  have h23 : idx2 ≠ idx3 := fun h ↦ by have : (2 : ℕ) = 3 := congr_arg Fin.val h; omega
  have hcol : Col (cartBet (R := ℝ) (n := m)) a b c :=
    hupper P a b c hdist
      (fun i _ ↦ hequidist a rfl rfl i)
      (fun i _ ↦ hequidist b (Pi.single_eq_of_ne h02 1) (Pi.single_eq_of_ne h12 1) i)
      (fun i _ ↦ hequidist c (Pi.single_eq_of_ne h03 1) (Pi.single_eq_of_ne h13 1) i)
  have h32 : idx3 ≠ idx2 := h23.symm
  rcases hcol with habc | hbca | hcab
  · obtain ⟨k, _, _, hba⟩ := (cartBet_iff_exists a b c).mp habc
    have h2 := congr_fun hba idx2
    simp only [a, b, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne h23, sub_zero, mul_zero] at h2
    exact one_ne_zero h2
  · obtain ⟨k, _, _, hcb⟩ := (cartBet_iff_exists b c a).mp hbca
    have h3 := congr_fun hcb idx3
    simp only [a, b, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne h32, sub_zero, mul_zero] at h3
    exact one_ne_zero h3
  · obtain ⟨k, _, _, hac⟩ := (cartBet_iff_exists c a b).mp hcab
    have h2 := congr_fun hac idx2
    have h3 := congr_fun hac idx3
    simp only [a, b, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h32] at h2 h3
    linarith

/-- Formalization note witness (`main.tex:470`): if the displayed index condition
$1 \le i \le j \le n$ of $A9^{(n)}$ is read literally (allowing $i = j$), then the premise is
unsatisfiable for every $n \ge 1$ and the statement holds vacuously even for $n \ge 4$. -/
theorem literal_upperDimN_vacuous {Point : Type*} {Bet : Point → Point → Point → Prop}
    {Cong : Point → Point → Point → Point → Prop} (n : ℕ) (hn : 0 < n) :
    ∀ (P : Fin n → Point) (a b c : Point),
      (∀ i j : Fin n, i ≤ j → P i ≠ P j) →
      (∀ i : Fin n, 1 ≤ i.val → Cong a (P ⟨0, hn⟩) a (P i)) →
      (∀ i : Fin n, 1 ≤ i.val → Cong b (P ⟨0, hn⟩) b (P i)) →
      (∀ i : Fin n, 1 ≤ i.val → Cong c (P ⟨0, hn⟩) c (P i)) →
      Col Bet a b c :=
  fun _ _ _ _ hle _ _ _ ↦ absurd rfl (hle ⟨0, hn⟩ ⟨0, hn⟩ le_rfl)

end UpperDimCounterexample

end Papers.arxiv_2401_11904
