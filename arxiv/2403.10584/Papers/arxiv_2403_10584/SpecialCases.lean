module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, A. Bravo, H. Render, "The
   apolar inner product and a Bombieri type inequality for polynomials", arXiv:2403.10584,
   https://arxiv.org/abs/2403.10584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10584.ApolarDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bombieri-Type Inequalities for Nonnegative-Coefficient and Even Polynomials (Section 4a)

Formalization of the first half of Section 4 of J. M. Aldaz, A. Bravo, and H. Render,
*The apolar inner product and a Bombieri type inequality for polynomials* (`arXiv:2403.10584v1`).

## Main declarations

- `Papers.arxiv_2403_10584.bombieriPos` (Theorem 5): constant-`1` Bombieri
  inequality `‖P * Q‖_a ≥ ‖P‖_a * ‖Q‖_a` for polynomials with real nonnegative coefficients.
- `Papers.arxiv_2403_10584.manyVarHomog`: many-variable homogenization
  `∑_{j=0}^k P_j(z) ∏_{t=0}^{k-j-1} w_t`.
- `Papers.arxiv_2403_10584.twoVarEvenHomog`,
  `Papers.arxiv_2403_10584.twoVarEvenHomog_eq_manyVarHomog`,
  `Papers.arxiv_2403_10584.isHomogeneous_twoVarEvenHomog`,
  `Papers.arxiv_2403_10584.apolarNorm_twoVarEvenHomog_sq`: two-variable even homogenization
  and its norm-squared formula.
- `Papers.arxiv_2403_10584.bombieriEven` (Theorem 6):
  `((m + n) / 2)! ‖P * Q‖_a ≥ ‖P‖_a * ‖Q‖_a` for even-exponent polynomials.

## Source correspondence

- `main.tex`:
  - Theorem 5 (`main.tex:311-319`): `bombieriPos`.
  - Many-variable homogenization (`main.tex:361-368`): `manyVarHomog`.
  - Two-variable homogenization (`main.tex:395-397`): `twoVarEvenHomog`,
    `twoVarEvenHomog_eq_manyVarHomog`, `isHomogeneous_twoVarEvenHomog`,
    `apolarNorm_twoVarEvenHomog_sq`.
  - Theorem 6 (`main.tex:372-386`): `bombieriEven`.
-/

public section

open MvPolynomial Finset

namespace Papers.arxiv_2403_10584

section BombieriPosSection

variable {d : ℕ}

private def IsRealNonnegCoeff (P : MvPolynomial (Fin d) ℂ) : Prop :=
  ∀ α, (P.coeff α).im = 0 ∧ 0 ≤ (P.coeff α).re

private lemma isRealNonnegCoeff_homogeneousComponent {P : MvPolynomial (Fin d) ℂ}
    (hP : IsRealNonnegCoeff P) (j : ℕ) : IsRealNonnegCoeff (homogeneousComponent j P) := by
  intro α
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hP α
  · simp

private lemma isRealNonnegCoeff_mul {A B : MvPolynomial (Fin d) ℂ}
    (hA : IsRealNonnegCoeff A) (hB : IsRealNonnegCoeff B) : IsRealNonnegCoeff (A * B) := by
  classical
  intro γ
  rw [coeff_mul]
  constructor
  · rw [Complex.im_sum]
    refine sum_eq_zero fun x _ ↦ ?_
    rw [Complex.mul_im, (hA x.1).1, (hB x.2).1]
    ring
  · rw [Complex.re_sum]
    refine sum_nonneg fun x _ ↦ ?_
    rw [Complex.mul_re, (hA x.1).1, (hB x.2).1, mul_zero, sub_zero]
    exact mul_nonneg (hA x.1).2 (hB x.2).2

private lemma re_apolarInner_nonneg_of_isRealNonnegCoeff {A B : MvPolynomial (Fin d) ℂ}
    (hA : IsRealNonnegCoeff A) (hB : IsRealNonnegCoeff B) : 0 ≤ (apolarInner A B).re := by
  rw [apolarInner_eq_sum, Complex.re_sum]
  refine sum_nonneg fun α _ ↦ ?_
  have himA : (A.coeff α).im = 0 := (hA α).1
  have himB : (B.coeff α).im = 0 := (hB α).1
  have hcA : A.coeff α = ((A.coeff α).re : ℂ) := Complex.ext rfl himA
  have hcB : star (B.coeff α) = ((B.coeff α).re : ℂ) := by
    rw [Complex.star_def]
    exact Complex.ext (Complex.conj_re _)
      (by rw [Complex.conj_im, himB, neg_zero, Complex.ofReal_im])
  rw [hcA, hcB, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA α).2) (hB α).2

/-- Constant-`1` Bombieri inequality for polynomials `P, Q ∈ ℂ[z₁, ..., z_d]` with real,
non-negative coefficients: `‖P * Q‖_a ≥ ‖P‖_a * ‖Q‖_a`. -/
theorem bombieriPos {P Q : MvPolynomial (Fin d) ℂ}
    (hP_nonneg : ∀ α, (P.coeff α).im = 0 ∧ 0 ≤ (P.coeff α).re)
    (hQ_nonneg : ∀ α, (Q.coeff α).im = 0 ∧ 0 ≤ (Q.coeff α).re) :
    apolarNorm (P * Q) ≥ apolarNorm P * apolarNorm Q := by
  have hsq : apolarNorm P ^ 2 * apolarNorm Q ^ 2 ≤ apolarNorm (P * Q) ^ 2 := by
    let m := P.totalDegree
    let n := Q.totalDegree
    let u : (ℕ × ℕ) → MvPolynomial (Fin d) ℂ := fun jk ↦
      homogeneousComponent jk.1 P * homogeneousComponent jk.2 Q
    let S := range (m + 1) ×ˢ range (n + 1)
    have hPQ_sum : P * Q = ∑ jk ∈ S, u jk := by
      dsimp only [S]
      rw [sum_product]
      conv_lhs => rw [← sum_homogeneousComponent P, ← sum_homogeneousComponent Q]
      rw [sum_mul_sum]
    have hnn : ∀ jk ∈ S, IsRealNonnegCoeff (u jk) := fun jk _ ↦
      isRealNonnegCoeff_mul (isRealNonnegCoeff_homogeneousComponent hP_nonneg jk.1)
        (isRealNonnegCoeff_homogeneousComponent hQ_nonneg jk.2)
    have h_inner : ∀ T : Finset (ℕ × ℕ),
        apolarInner (∑ a ∈ T, u a) (∑ b ∈ T, u b) =
          ∑ a ∈ T, ∑ b ∈ T, apolarInner (u a) (u b) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        have h_left (U : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → MvPolynomial (Fin d) ℂ)
            (g : MvPolynomial (Fin d) ℂ) :
            apolarInner (∑ b ∈ U, f b) g = ∑ b ∈ U, apolarInner (f b) g := by
          induction U using Finset.induction_on with
          | empty => simp
          | @insert y t hy iht =>
            rw [sum_insert hy, sum_insert hy, apolarInner_add_left, iht]
        have h_right (U : Finset (ℕ × ℕ)) (f : MvPolynomial (Fin d) ℂ)
            (g : (ℕ × ℕ) → MvPolynomial (Fin d) ℂ) :
            apolarInner f (∑ b ∈ U, g b) = ∑ b ∈ U, apolarInner f (g b) := by
          induction U using Finset.induction_on with
          | empty => simp
          | @insert y t hy iht =>
            rw [sum_insert hy, sum_insert hy, apolarInner_add_right, iht]
        rw [sum_insert hx, sum_insert hx, apolarInner_add_left, apolarInner_add_right,
          apolarInner_add_right, ih, sum_insert hx, h_right, h_left]
        simp only [sum_insert hx]
        rw [← sum_add_distrib]
    have hge_diag : ∑ jk ∈ S, apolarNorm (u jk) ^ 2 ≤ apolarNorm (P * Q) ^ 2 := by
      rw [hPQ_sum, apolarNorm_sq_eq_re_apolarInner, h_inner, Complex.re_sum]
      refine sum_le_sum fun a ha ↦ ?_
      rw [Complex.re_sum]
      rw [← sum_erase_add S (fun b ↦ (apolarInner (u a) (u b)).re) ha]
      refine le_add_of_nonneg_of_le (sum_nonneg fun b hb ↦
        re_apolarInner_nonneg_of_isRealNonnegCoeff (hnn a ha)
          (hnn b (mem_of_mem_erase hb))) ?_
      rw [apolarNorm_sq_eq_re_apolarInner]
    have hhom_sum : apolarNorm P ^ 2 * apolarNorm Q ^ 2 ≤ ∑ jk ∈ S, apolarNorm (u jk) ^ 2 := by
      rw [apolarNorm_sq_eq_sum_homogeneousComponent (le_refl m),
        apolarNorm_sq_eq_sum_homogeneousComponent (le_refl n), sum_mul_sum]
      dsimp only [S]
      rw [sum_product]
      refine sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ ?_
      have h1 := oneHomog_bombieri_ineq (homogeneousComponent j P)
        (homogeneousComponent k Q) (homogeneousComponent_isHomogeneous k Q)
      calc apolarNorm (homogeneousComponent j P) ^ 2 * apolarNorm (homogeneousComponent k Q) ^ 2
          = (apolarNorm (homogeneousComponent j P) *
              apolarNorm (homogeneousComponent k Q)) ^ 2 := by
            ring
        _ ≤ apolarNorm (u (j, k)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (apolarNorm_nonneg _) (apolarNorm_nonneg _)) h1 2
    exact hhom_sum.trans hge_diag
  rw [ge_iff_le]
  calc apolarNorm P * apolarNorm Q
      = Real.sqrt ((apolarNorm P * apolarNorm Q) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (apolarNorm_nonneg P) (apolarNorm_nonneg Q))).symm
    _ ≤ Real.sqrt (apolarNorm (P * Q) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow]
        exact hsq
    _ = apolarNorm (P * Q) := Real.sqrt_sq (apolarNorm_nonneg _)

end BombieriPosSection

section ManyVarAndEvenHomogenization

variable {d : ℕ}

/-- Many-variable homogenization:
`P_{hom}(z, w₁, ..., w_k) = ∑_{j=0}^k P_j(z) ∏_{t=0}^{k-j-1} w_t`. -/
noncomputable def manyVarHomog {τ : Type*} (k : ℕ) (w : Fin k → τ)
    (P : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d ⊕ τ) ℂ :=
  ∑ j ∈ range (k + 1), rename Sum.inl (homogeneousComponent j P) *
    ∏ t : Fin (k - j), X (Sum.inr (w ⟨t.1, by omega⟩))

/-- Two-variable even homogenization for degree bound `m`:
`P_{hom}(z, w₁, w₂) = ∑_{j=0}^{m/2} P_{2j}(z) (w₁ w₂)^{m/2 - j}`. -/
noncomputable def twoVarEvenHomog (m : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d ⊕ Fin 2) ℂ :=
  ∑ j ∈ range (m / 2 + 1), rename Sum.inl (homogeneousComponent (2 * j) P) *
    (X (Sum.inr 0) * X (Sum.inr 1)) ^ (m / 2 - j)

/-- Definitional expansion of `twoVarEvenHomog`. -/
theorem twoVarEvenHomog_def (m : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    twoVarEvenHomog m P =
      ∑ j ∈ range (m / 2 + 1), rename Sum.inl (homogeneousComponent (2 * j) P) *
        (X (Sum.inr 0) * X (Sum.inr 1)) ^ (m / 2 - j) := by
  rw [twoVarEvenHomog]

private lemma prod_alternating_two_vars (r : ℕ) :
    (∏ t : Fin (2 * r), (X (Sum.inr (if Even t.1 then (0 : Fin 2) else 1)) :
      MvPolynomial (Fin d ⊕ Fin 2) ℂ)) =
      (X (Sum.inr 0) * X (Sum.inr 1)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hcast : 2 * (r + 1) = 2 * r + 1 + 1 := by ring
    rw [Fintype.prod_equiv (finCongr hcast) _
      (fun t : Fin (2 * r + 1 + 1) ↦ (X (Sum.inr (if Even t.1 then (0 : Fin 2) else 1)) :
        MvPolynomial (Fin d ⊕ Fin 2) ℂ)) (fun x ↦ by simp)]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have h0 : Even (2 * r) := ⟨r, by ring⟩
    have h1 : ¬ Even (2 * r + 1) := fun ⟨k, hk⟩ ↦ by omega
    simp only [Fin.val_castSucc, Fin.val_last, h0, ↓reduceIte, h1, ih, pow_succ]
    ring

private lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    (∑ j ∈ range (2 * k + 1), f j) =
      (∑ j ∈ range (k + 1), f (2 * j)) + ∑ j ∈ range k, f (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j ↦ f (2 * j)) (k + 1),
      sum_range_succ (fun j ↦ f (2 * j + 1)) k,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    ac_rfl

/-- `twoVarEvenHomog (2 * k) P` agrees with `manyVarHomog (2 * k)` evaluated on the alternating
two-variable sequence `(w₁, w₂, w₁, w₂, ...)` whenever odd homogeneous components of `P` vanish. -/
theorem twoVarEvenHomog_eq_manyVarHomog (k : ℕ) {P : MvPolynomial (Fin d) ℂ}
    (hodd : ∀ j, homogeneousComponent (2 * j + 1) P = 0) :
    twoVarEvenHomog (2 * k) P =
      manyVarHomog (2 * k) (fun t : Fin (2 * k) ↦ if Even t.1 then (0 : Fin 2) else 1) P := by
  rw [twoVarEvenHomog_def, manyVarHomog, sum_range_two_mul_add_one]
  have hodd_sum : (∑ j ∈ range k, rename Sum.inl (homogeneousComponent (2 * j + 1) P) *
      ∏ t : Fin (2 * k - (2 * j + 1)),
        (X (Sum.inr (if Even t.1 then (0 : Fin 2) else 1)) :
          MvPolynomial (Fin d ⊕ Fin 2) ℂ)) = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    rw [hodd j, map_zero, zero_mul]
  rw [hodd_sum, add_zero, Nat.mul_div_right k two_pos]
  refine sum_congr rfl fun j _ ↦ ?_
  have h_sub : 2 * k - 2 * j = 2 * (k - j) := by omega
  congr 1
  symm
  rw [Fintype.prod_equiv (finCongr h_sub) _
    (fun t : Fin (2 * (k - j)) ↦ (X (Sum.inr (if Even t.1 then (0 : Fin 2) else 1)) :
      MvPolynomial (Fin d ⊕ Fin 2) ℂ)) (fun x ↦ by simp)]
  exact prod_alternating_two_vars (k - j)

private lemma homogeneousComponent_odd_eq_zero_of_isEvenExp
    {P : MvPolynomial (Fin d) ℂ} (hP : ∀ α ∈ P.support, ∀ i, Even (α i)) (j : ℕ) :
    homogeneousComponent (2 * j + 1) P = 0 := by
  ext α
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hdeg
  · by_contra hne
    have hev : ∀ i ∈ α.support, Even (α i) := fun i _ ↦ hP α (mem_support_iff.mpr hne) i
    have hsum_ev : Even (∑ i ∈ α.support, α i) :=
      Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) Even.zero hev
    have hsum_eq : ∑ i ∈ α.support, α i = 2 * j + 1 := by
      simpa only [Finsupp.degree_apply] using hdeg
    rw [hsum_eq] at hsum_ev
    obtain ⟨t, ht⟩ := hsum_ev
    omega
  · rfl

/-- `twoVarEvenHomog (2 * k) P` is homogeneous of degree `2 * k`. -/
theorem isHomogeneous_twoVarEvenHomog (k : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    (twoVarEvenHomog (2 * k) P).IsHomogeneous (2 * k) := by
  rw [twoVarEvenHomog_def, Nat.mul_div_right k two_pos]
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h1 : (rename (Sum.inl : Fin d → Fin d ⊕ Fin 2)
      (homogeneousComponent (2 * j) P)).IsHomogeneous (2 * j) :=
    isHomogeneous_rename Sum.inl (homogeneousComponent_isHomogeneous (2 * j) P)
  have h2 : ((X (Sum.inr (0 : Fin 2)) * X (Sum.inr (1 : Fin 2)) :
      MvPolynomial (Fin d ⊕ Fin 2) ℂ) ^ (k - j)).IsHomogeneous (2 * (k - j)) := by
    have hmul : (X (Sum.inr (0 : Fin 2)) * X (Sum.inr (1 : Fin 2)) :
        MvPolynomial (Fin d ⊕ Fin 2) ℂ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℂ (Sum.inr (0 : Fin 2) : Fin d ⊕ Fin 2)).mul
        (isHomogeneous_X ℂ (Sum.inr (1 : Fin 2) : Fin d ⊕ Fin 2))
    simpa [mul_comm 2 (k - j)] using hmul.pow (k - j)
  have h := h1.mul h2
  rwa [show 2 * j + 2 * (k - j) = 2 * k by omega] at h

private lemma sum_even_homogeneousComponent {P : MvPolynomial (Fin d) ℂ} {k : ℕ}
    (hk : P.totalDegree ≤ 2 * k) (hP : ∀ α ∈ P.support, ∀ i, Even (α i)) :
    P = ∑ j ∈ range (k + 1), homogeneousComponent (2 * j) P := by
  calc P = ∑ r ∈ range (P.totalDegree + 1), homogeneousComponent r P :=
        (sum_homogeneousComponent P).symm
    _ = ∑ r ∈ range (2 * k + 1), homogeneousComponent r P :=
        sum_subset (range_subset_range.mpr (Nat.succ_le_succ hk)) fun r hr hnot ↦
          homogeneousComponent_eq_zero r P (by
            have := mem_range.mp hr
            have : ¬ r < P.totalDegree + 1 := fun hlt ↦ hnot (mem_range.mpr hlt)
            omega)
    _ = (∑ j ∈ range (k + 1), homogeneousComponent (2 * j) P) +
          ∑ j ∈ range k, homogeneousComponent (2 * j + 1) P :=
        sum_range_two_mul_add_one k _
    _ = ∑ j ∈ range (k + 1), homogeneousComponent (2 * j) P := by
        rw [sum_eq_zero (fun j _ ↦ homogeneousComponent_odd_eq_zero_of_isEvenExp hP j), add_zero]

private lemma twoVarEvenHomog_mul {P Q : MvPolynomial (Fin d) ℂ} {k l : ℕ}
    (hk : P.totalDegree ≤ 2 * k) (hl : Q.totalDegree ≤ 2 * l)
    (hP : ∀ α ∈ P.support, ∀ i, Even (α i))
    (hQ : ∀ α ∈ Q.support, ∀ i, Even (α i)) :
    twoVarEvenHomog (2 * k) P * twoVarEvenHomog (2 * l) Q =
      twoVarEvenHomog (2 * (k + l)) (P * Q) := by
  let u : MvPolynomial (Fin d ⊕ Fin 2) ℂ := X (Sum.inr 0) * X (Sum.inr 1)
  have hPsum := sum_even_homogeneousComponent hk hP
  have hQsum := sum_even_homogeneousComponent hl hQ
  have hhom_PQ (t : ℕ) :
      homogeneousComponent (2 * t) (P * Q) =
        ∑ x ∈ range (k + 1) ×ˢ range (l + 1),
          if x.1 + x.2 = t then homogeneousComponent (2 * x.1) P * homogeneousComponent (2 * x.2) Q
          else 0 := by
    rw [sum_product]
    conv_lhs => rw [hPsum, hQsum, sum_mul]
    rw [map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hdeg := (homogeneousComponent_isHomogeneous (2 * j) P).mul
      (homogeneousComponent_isHomogeneous (2 * i) Q)
    rw [homogeneousComponent_of_mem (show _ ∈ homogeneousSubmodule _ _ (2 * j + 2 * i) from hdeg)]
    by_cases hji : j + i = t
    · rw [ite_eq_left hji, ite_eq_left (by omega)]
    · rw [ite_eq_right hji, ite_eq_right (by omega)]
  rw [twoVarEvenHomog_def, twoVarEvenHomog_def, twoVarEvenHomog_def,
    Nat.mul_div_right k two_pos, Nat.mul_div_right l two_pos,
    Nat.mul_div_right (k + l) two_pos, sum_mul_sum, ← sum_product']
  change (∑ x ∈ range (k + 1) ×ˢ range (l + 1),
      (rename Sum.inl (homogeneousComponent (2 * x.1) P) * u ^ (k - x.1)) *
        (rename Sum.inl (homogeneousComponent (2 * x.2) Q) * u ^ (l - x.2))) =
    ∑ t ∈ range (k + l + 1), rename Sum.inl (homogeneousComponent (2 * t) (P * Q)) * u ^ (k + l - t)
  have hterm : ∀ x ∈ range (k + 1) ×ˢ range (l + 1),
      (rename Sum.inl (homogeneousComponent (2 * x.1) P) * u ^ (k - x.1)) *
        (rename Sum.inl (homogeneousComponent (2 * x.2) Q) * u ^ (l - x.2)) =
      rename Sum.inl (homogeneousComponent (2 * x.1) P * homogeneousComponent (2 * x.2) Q) *
        u ^ (k + l - (x.1 + x.2)) := by
    intro x hx
    rcases mem_product.mp hx with ⟨hx1, hx2⟩
    have h1 : x.1 ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hx1)
    have h2 : x.2 ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hx2)
    rw [map_mul, show k + l - (x.1 + x.2) = (k - x.1) + (l - x.2) by omega, pow_add]
    ring
  rw [sum_congr rfl hterm]
  have hrhs : ∀ t ∈ range (k + l + 1),
      rename Sum.inl (homogeneousComponent (2 * t) (P * Q)) * u ^ (k + l - t) =
      ∑ x ∈ range (k + 1) ×ˢ range (l + 1),
        if x.1 + x.2 = t then
          rename Sum.inl (homogeneousComponent (2 * x.1) P * homogeneousComponent (2 * x.2) Q) *
            u ^ (k + l - (x.1 + x.2))
        else 0 := by
    intro t _
    rw [hhom_PQ t, map_sum, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with h
    · subst h; rfl
    · rw [map_zero, zero_mul]
  rw [sum_congr rfl hrhs, sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  rcases mem_product.mp hx with ⟨hx1, hx2⟩
  have hmem : x.1 + x.2 ∈ range (k + l + 1) :=
    mem_range.mpr (by
      have := mem_range.mp hx1
      have := mem_range.mp hx2
      omega)
  rw [sum_ite_eq (range (k + l + 1)) (x.1 + x.2)
    (fun _ ↦ rename Sum.inl (homogeneousComponent (2 * x.1) P * homogeneousComponent (2 * x.2) Q) *
      u ^ (k + l - (x.1 + x.2))), ite_eq_left hmem]

private lemma fischerNorm_X0_mul_X1_pow_sq (r : ℕ) :
    fischerNorm ((X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ r) ^ 2 =
      (r.factorial : ℝ) ^ 2 := by
  have hmon : (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ r =
      monomial (Finsupp.single 0 r + Finsupp.single 1 r) (1 : ℂ) := by
    rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hmf : multiFactorial (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 r) =
      r.factorial ^ 2 := by
    classical
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 r + Finsupp.single 1 r
    have hα0 : α 0 = r := by simp [α]
    have hα1 : α 1 = r := by simp [α]
    rw [multiFactorial_def, α.prod_fintype _ (fun _ ↦ Nat.factorial_zero), Fin.prod_univ_two,
      hα0, hα1, sq]
  rw [hmon, fischerNorm_monomial, norm_one, one_mul, hmf, Nat.cast_pow,
    Real.sq_sqrt (sq_nonneg _)]

/-- Exact squared apolar norm of `twoVarEvenHomog (2 * k) P`:
`‖twoVarEvenHomog (2 * k) P‖_a^2 = ∑_{j=0}^k ((k - j)!)^2 ‖P_{2j}‖_a^2`. -/
theorem apolarNorm_twoVarEvenHomog_sq (k : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    apolarNorm (twoVarEvenHomog (2 * k) P) ^ 2 =
      ∑ j ∈ range (k + 1), ((k - j).factorial : ℝ) ^ 2 *
        apolarNorm (homogeneousComponent (2 * j) P) ^ 2 := by
  rw [twoVarEvenHomog_def, Nat.mul_div_right k two_pos, apolarNorm_def]
  have hterm (j : ℕ) :
      rename (Sum.inl : Fin d → Fin d ⊕ Fin 2) (homogeneousComponent (2 * j) P) *
          (X (Sum.inr 0) * X (Sum.inr 1)) ^ (k - j) =
        rename (Equiv.sumComm (Fin 2) (Fin d))
          (rename Sum.inl ((X (0 : Fin 2) * X (1 : Fin 2)) ^ (k - j)) *
            rename Sum.inr (homogeneousComponent (2 * j) P)) := by
    simp only [map_mul, map_pow, rename_X, Equiv.sumComm_apply, Sum.swap_inl]
    rw [← AlgHom.comp_apply, rename_comp_rename, mul_comm]
    congr 2
  simp_rw [hterm]
  rw [← map_sum, fischerNorm_rename_equiv]
  have horth : ∀ j₁ ∈ range (k + 1), ∀ j₂ ∈ range (k + 1), j₁ ≠ j₂ →
      fischerInner
        (rename Sum.inl ((X (0 : Fin 2) * X (1 : Fin 2)) ^ (k - j₁)) *
          rename Sum.inr (homogeneousComponent (2 * j₁) P))
        (rename Sum.inl ((X (0 : Fin 2) * X (1 : Fin 2)) ^ (k - j₂)) *
          rename Sum.inr (homogeneousComponent (2 * j₂) P)) = 0 := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [fischerInner_rename_sum_inl_mul_inr]
    have hj1 : j₁ ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj₁)
    have hj2 : j₂ ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj₂)
    have hdeg_ne : 2 * (k - j₁) ≠ 2 * (k - j₂) := by omega
    have hhom (r : ℕ) : ((X (0 : Fin 2) * X (1 : Fin 2) :
        MvPolynomial (Fin 2) ℂ) ^ r).IsHomogeneous (2 * r) := by
      have hmul : (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
        simpa using (isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2))
      simpa [mul_comm 2 r] using hmul.pow r
    rw [(hhom (k - j₁)).fischerInner_eq_zero_of_ne (hhom (k - j₂)) hdeg_ne, zero_mul]
  rw [fischerNorm_sum_sq_of_orthogonal (range (k + 1)) _ horth]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [fischerNorm_rename_sum_inl_mul_inr, mul_pow, fischerNorm_X0_mul_X1_pow_sq, apolarNorm_def]

private lemma apolarNorm_le_twoVarEvenHomog {k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hk : P.totalDegree ≤ 2 * k) (hP : ∀ α ∈ P.support, ∀ i, Even (α i)) :
    apolarNorm P ≤ apolarNorm (twoVarEvenHomog (2 * k) P) := by
  have hPsum := sum_even_homogeneousComponent hk hP
  have hnorm_sq : apolarNorm P ^ 2 =
      ∑ j ∈ range (k + 1), apolarNorm (homogeneousComponent (2 * j) P) ^ 2 := by
    conv_lhs => rw [hPsum]
    exact apolarNorm_sum_sq_of_orthogonal (range (k + 1))
      (fun j ↦ homogeneousComponent (2 * j) P) fun j₁ _ j₂ _ hne ↦
        isHomogeneous_apolarInner_eq_zero_of_ne
          (homogeneousComponent_isHomogeneous (2 * j₁) P)
          (homogeneousComponent_isHomogeneous (2 * j₂) P) (by omega)
  have hsq : apolarNorm P ^ 2 ≤ apolarNorm (twoVarEvenHomog (2 * k) P) ^ 2 := by
    rw [apolarNorm_twoVarEvenHomog_sq, hnorm_sq]
    refine sum_le_sum fun j _ ↦ ?_
    have h1 : (1 : ℝ) ≤ ((k - j).factorial : ℝ) ^ 2 := by
      have hf : (1 : ℝ) ≤ ((k - j).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      nlinarith
    exact le_mul_of_one_le_left (sq_nonneg _) h1
  calc apolarNorm P = Real.sqrt (apolarNorm P ^ 2) := (Real.sqrt_sq (apolarNorm_nonneg _)).symm
    _ ≤ Real.sqrt (apolarNorm (twoVarEvenHomog (2 * k) P) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = apolarNorm (twoVarEvenHomog (2 * k) P) := Real.sqrt_sq (apolarNorm_nonneg _)

private lemma twoVarEvenHomog_apolarNorm_le {k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hk : P.totalDegree ≤ 2 * k) (hP : ∀ α ∈ P.support, ∀ i, Even (α i)) :
    apolarNorm (twoVarEvenHomog (2 * k) P) ≤ (k.factorial : ℝ) * apolarNorm P := by
  have hPsum := sum_even_homogeneousComponent hk hP
  have hnorm_sq : apolarNorm P ^ 2 =
      ∑ j ∈ range (k + 1), apolarNorm (homogeneousComponent (2 * j) P) ^ 2 := by
    conv_lhs => rw [hPsum]
    exact apolarNorm_sum_sq_of_orthogonal (range (k + 1))
      (fun j ↦ homogeneousComponent (2 * j) P) fun j₁ _ j₂ _ hne ↦
        isHomogeneous_apolarInner_eq_zero_of_ne
          (homogeneousComponent_isHomogeneous (2 * j₁) P)
          (homogeneousComponent_isHomogeneous (2 * j₂) P) (by omega)
  have hsq : apolarNorm (twoVarEvenHomog (2 * k) P) ^ 2 ≤
      ((k.factorial : ℝ) * apolarNorm P) ^ 2 := by
    rw [apolarNorm_twoVarEvenHomog_sq, mul_pow, hnorm_sq, mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have hfac : ((k - j).factorial : ℝ) ^ 2 ≤ (k.factorial : ℝ) ^ 2 := by
      have hf : ((k - j).factorial : ℝ) ≤ (k.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le _ _))
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
    exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
  calc apolarNorm (twoVarEvenHomog (2 * k) P)
      = Real.sqrt (apolarNorm (twoVarEvenHomog (2 * k) P) ^ 2) :=
        (Real.sqrt_sq (apolarNorm_nonneg _)).symm
    _ ≤ Real.sqrt (((k.factorial : ℝ) * apolarNorm P) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (k.factorial : ℝ) * apolarNorm P :=
        Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (apolarNorm_nonneg _))

/-- Bombieri-type inequality for even `m, n : ℕ` and even-exponent polynomials
`P, Q ∈ ℂ[z₁, ..., z_d]` supported on multi-indices `α ∈ (2ℕ)^d` of degree at most `m` and `n`
respectively: `[(m + n) / 2]! ‖P * Q‖_a ≥ ‖P‖_a ‖Q‖_a`. -/
theorem bombieriEven {m n : ℕ} (hm_even : Even m) (hn_even : Even n)
    {P Q : MvPolynomial (Fin d) ℂ}
    (hP_even : ∀ α ∈ P.support, (∀ i, Even (α i)) ∧ α.degree ≤ m)
    (hQ_even : ∀ α ∈ Q.support, (∀ i, Even (α i)) ∧ α.degree ≤ n) :
    (((m + n) / 2).factorial : ℝ) * apolarNorm (P * Q) ≥ apolarNorm P * apolarNorm Q := by
  classical
  obtain ⟨k, rfl⟩ := hm_even
  obtain ⟨l, rfl⟩ := hn_even
  have hP_deg : P.totalDegree ≤ 2 * k := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun α hα ↦ ?_
    have hle := (hP_even α hα).2
    rw [Finsupp.degree_apply] at hle
    change (∑ i ∈ α.support, α i) ≤ 2 * k
    omega
  have hQ_deg : Q.totalDegree ≤ 2 * l := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun α hα ↦ ?_
    have hle := (hQ_even α hα).2
    rw [Finsupp.degree_apply] at hle
    change (∑ i ∈ α.support, α i) ≤ 2 * l
    omega
  have hP_exp : ∀ α ∈ P.support, ∀ i, Even (α i) := fun α hα ↦ (hP_even α hα).1
  have hQ_exp : ∀ α ∈ Q.support, ∀ i, Even (α i) := fun α hα ↦ (hQ_even α hα).1
  have hPQ_exp : ∀ α ∈ (P * Q).support, ∀ i, Even (α i) := by
    intro α hα i
    rw [mem_support_iff, coeff_mul] at hα
    obtain ⟨x, hx_anti, hx_ne⟩ := exists_ne_zero_of_sum_ne_zero hα
    have hx1 : x.1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hx_ne)
    have hx2 : x.2 ∈ Q.support := mem_support_iff.mpr (right_ne_zero_of_mul hx_ne)
    rw [← mem_antidiagonal.mp hx_anti, Finsupp.add_apply]
    exact (hP_exp x.1 hx1 i).add (hQ_exp x.2 hx2 i)
  have hPQ_deg : (P * Q).totalDegree ≤ 2 * (k + l) := by
    calc (P * Q).totalDegree ≤ P.totalDegree + Q.totalDegree := totalDegree_mul P Q
      _ ≤ 2 * k + 2 * l := add_le_add hP_deg hQ_deg
      _ = 2 * (k + l) := by ring
  have h_half : (k + k + (l + l)) / 2 = k + l := by omega
  have h2k : k + k = 2 * k := by ring
  have h2l : l + l = 2 * l := by ring
  rw [h_half, h2k, h2l] at *
  have hhom_bomb :
      apolarNorm (twoVarEvenHomog (2 * k) P) * apolarNorm (twoVarEvenHomog (2 * l) Q) ≤
        apolarNorm (twoVarEvenHomog (2 * k) P * twoVarEvenHomog (2 * l) Q) := by
    rw [apolarNorm_def, apolarNorm_def, apolarNorm_def,
      mul_comm (fischerNorm (twoVarEvenHomog (2 * k) P)),
      mul_comm (twoVarEvenHomog (2 * k) P)]
    exact mul_fischerNorm_le_fischerNorm_mul (isHomogeneous_twoVarEvenHomog l Q)
      (twoVarEvenHomog (2 * k) P)
  calc apolarNorm P * apolarNorm Q
      ≤ apolarNorm (twoVarEvenHomog (2 * k) P) * apolarNorm (twoVarEvenHomog (2 * l) Q) :=
        mul_le_mul (apolarNorm_le_twoVarEvenHomog hP_deg hP_exp)
          (apolarNorm_le_twoVarEvenHomog hQ_deg hQ_exp) (apolarNorm_nonneg _) (apolarNorm_nonneg _)
    _ ≤ apolarNorm (twoVarEvenHomog (2 * k) P * twoVarEvenHomog (2 * l) Q) := hhom_bomb
    _ = apolarNorm (twoVarEvenHomog (2 * (k + l)) (P * Q)) := by
        rw [twoVarEvenHomog_mul hP_deg hQ_deg hP_exp hQ_exp]
    _ ≤ ((k + l).factorial : ℝ) * apolarNorm (P * Q) :=
        twoVarEvenHomog_apolarNorm_le hPQ_deg hPQ_exp

end ManyVarAndEvenHomogenization

end Papers.arxiv_2403_10584
