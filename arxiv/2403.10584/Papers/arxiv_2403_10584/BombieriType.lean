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

public import PaperLib.RingTheory.MvPolynomial.ProjectiveHomogenization
public import Papers.arxiv_2403_10584.ApolarDefs

/-!
# One-Variable Homogenization and Bombieri-Type Inequalities (Section 3)

Formalization of Section 3 of J. M. Aldaz, A. Bravo, and H. Render, *The apolar inner product
and a Bombieri type inequality for polynomials* (`arXiv:2403.10584v1`).

## Main declarations

- `Papers.arxiv_2403_10584.oneVarHomog`: one-variable homogenization `P_{hom}` via
  `MvPolynomial.projHomogenize`.
- `Papers.arxiv_2403_10584.oneVarHomog_mul`,
  `Papers.arxiv_2403_10584.oneVarHomog_prod` (Lemma 2): multiplicativity of
  one-variable homogenization.
- `Papers.arxiv_2403_10584.apolarNorm_projHomogenize_sq`: exact norm-squared formula
  `‖projHomogenize d k P‖_a^2 = ∑_{j=0}^k (k - j)! ‖P_j‖_a^2`.
- `Papers.arxiv_2403_10584.apolarNorm_sq_le_oneVarHomog`,
  `Papers.arxiv_2403_10584.oneVarHomog_apolarNorm_sq_le`,
  `Papers.arxiv_2403_10584.homogenization_norm_bounds` (Lemma 3):
  `‖P‖_a^2 ≤ ‖P_{hom}‖_a^2 ≤ |α|! ‖P‖_a^2`.
- `Papers.arxiv_2403_10584.bombieriType` (Theorem 1):
  `(n₁ + ... + n_s)! ‖P₁ ⋯ P_s‖_a^2 ≥ ‖P₁‖_a^2 ⋯ ‖P_s‖_a^2`.
- `Papers.arxiv_2403_10584.bombieriType_lowTermsZero` (Theorem 4):
  sharper constant `(j + i)!` when low-degree homogeneous components vanish.

## Source correspondence

- `main.tex`:
  - One-variable homogenization (`main.tex:192-201`): `oneVarHomog`.
  - Lemma 2 (`main.tex:205-210`): `oneVarHomog_mul`, `oneVarHomog_prod`.
  - Lemma 3 (`main.tex:241-247`): `apolarNorm_sq_le_oneVarHomog`,
    `oneVarHomog_apolarNorm_sq_le`, `homogenization_norm_bounds`.
  - Theorem 1 (`main.tex:180-188`): `bombieriType`.
  - Theorem 4 (`main.tex:292-302`): `bombieriType_lowTermsZero`.
-/

public section

open MvPolynomial Finset

namespace Papers.arxiv_2403_10584

section OneVarHomogenization

variable {d : ℕ}

/-- One-variable homogenization `P_{hom} ∈ ℂ[z₁, ..., z_d, w]` of a polynomial `P` of total
degree `P.totalDegree`, realized canonically as `MvPolynomial.projHomogenize d P.totalDegree P`
with homogenizing variable `X 0` and original variables shifted by `Fin.succ`. -/
noncomputable def oneVarHomog (P : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin (d + 1)) ℂ :=
  projHomogenize d P.totalDegree P

/-- Definitional expansion of `oneVarHomog`. -/
theorem oneVarHomog_def (P : MvPolynomial (Fin d) ℂ) :
    oneVarHomog P = projHomogenize d P.totalDegree P := by
  rw [oneVarHomog]

/-- `oneVarHomog P` is homogeneous of degree `P.totalDegree`. -/
theorem isHomogeneous_oneVarHomog (P : MvPolynomial (Fin d) ℂ) :
    (oneVarHomog P).IsHomogeneous P.totalDegree := by
  rw [oneVarHomog_def]
  exact isHomogeneous_projHomogenize d P.totalDegree P

/-- Projective homogenization commutes with multiplication whenever the degree bounds exceed
the respective total degrees. -/
theorem projHomogenize_mul {m n : ℕ} {P Q : MvPolynomial (Fin d) ℂ}
    (hP : P.totalDegree ≤ m) (hQ : Q.totalDegree ≤ n) :
    projHomogenize d m P * projHomogenize d n Q = projHomogenize d (m + n) (P * Q) := by
  have hhom : (projHomogenize d m P * projHomogenize d n Q).IsHomogeneous (m + n) :=
    (isHomogeneous_projHomogenize d m P).mul (isHomogeneous_projHomogenize d n Q)
  have hdehom : TauCeti.dehomogenize (0 : Fin (d + 1))
      (projHomogenize d m P * projHomogenize d n Q) = P * Q := by
    rw [map_mul, dehomogenize_zero_projHomogenize hP, dehomogenize_zero_projHomogenize hQ]
  simpa only [hdehom] using (projHomogenize_dehomogenize_zero hhom).symm

/-- Binary multiplicativity of one-variable homogenization: `(PQ)_{hom} = P_{hom} Q_{hom}`. -/
theorem oneVarHomog_mul (P Q : MvPolynomial (Fin d) ℂ) :
    oneVarHomog P * oneVarHomog Q = oneVarHomog (P * Q) := by
  by_cases hP : P = 0
  · subst hP
    simp [oneVarHomog_def]
  by_cases hQ : Q = 0
  · subst hQ
    simp [oneVarHomog_def]
  rw [oneVarHomog_def, oneVarHomog_def, oneVarHomog_def, totalDegree_mul_of_ne_zero hP hQ]
  exact projHomogenize_mul le_rfl le_rfl

/-- One-variable homogenization commutes with finite products of polynomials:
`∏ i, P^{(i)}_{hom} = (∏ i, P^{(i)})_{hom}`. -/
theorem oneVarHomog_prod (s : ℕ) (P : Fin s → MvPolynomial (Fin d) ℂ) :
    ∏ i, oneVarHomog (P i) = oneVarHomog (∏ i, P i) := by
  induction s with
  | zero =>
    simp [oneVarHomog_def]
  | succ s ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ih (fun i ↦ P i.succ), oneVarHomog_mul]

private def unitSumFinEquiv (d : ℕ) : Unit ⊕ Fin d ≃ Fin (d + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by cases x with | inl u => cases u; rfl | inr i => simp
  right_inv i := by refine Fin.cases rfl (fun j ↦ rfl) i

private lemma rename_unitSumFinEquiv_inl_pow (d k : ℕ) :
    rename (unitSumFinEquiv d) (rename Sum.inl (X (() : Unit) ^ k : MvPolynomial Unit ℂ)) =
      (X 0 ^ k : MvPolynomial (Fin (d + 1)) ℂ) := by
  simp [unitSumFinEquiv]

private lemma rename_unitSumFinEquiv_inr (d : ℕ) (q : MvPolynomial (Fin d) ℂ) :
    rename (unitSumFinEquiv d) (rename Sum.inr q) = rename Fin.succ q := by
  rw [← AlgHom.comp_apply, rename_comp_rename]
  rfl

/-- Exact squared apolar norm of `projHomogenize d k P` in terms of the homogeneous components
of `P`: `‖projHomogenize d k P‖_a^2 = ∑_{j=0}^k (k - j)! ‖P_j‖_a^2`. -/
theorem apolarNorm_projHomogenize_sq {k : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    apolarNorm (projHomogenize d k P) ^ 2 =
      ∑ j ∈ range (k + 1), ((k - j).factorial : ℝ) * apolarNorm (homogeneousComponent j P) ^ 2 := by
  rw [projHomogenize_def, apolarNorm_def]
  have hterm (j : ℕ) :
      homogeneousComponent j (rename Fin.succ P) * (X 0 : MvPolynomial (Fin (d + 1)) ℂ) ^ (k - j) =
        rename (unitSumFinEquiv d)
          (rename Sum.inl (X (() : Unit) ^ (k - j)) *
            rename Sum.inr (homogeneousComponent j P)) := by
    rw [← rename_homogeneousComponent, map_mul, rename_unitSumFinEquiv_inl_pow,
      rename_unitSumFinEquiv_inr, mul_comm]
  simp_rw [hterm]
  rw [← map_sum, fischerNorm_rename_equiv]
  have horth : ∀ j₁ ∈ range (k + 1), ∀ j₂ ∈ range (k + 1), j₁ ≠ j₂ →
      fischerInner
        (rename Sum.inl (X (() : Unit) ^ (k - j₁)) * rename Sum.inr (homogeneousComponent j₁ P))
        (rename Sum.inl (X (() : Unit) ^ (k - j₂)) * rename Sum.inr (homogeneousComponent j₂ P)) =
        0 := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [fischerInner_rename_sum_inl_mul_inr]
    have hj1 : j₁ ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj₁)
    have hj2 : j₂ ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj₂)
    have hdeg_ne : k - j₁ ≠ k - j₂ := by omega
    have h0 : fischerInner (X (() : Unit) ^ (k - j₁) : MvPolynomial Unit ℂ)
        (X (() : Unit) ^ (k - j₂)) = 0 :=
      (isHomogeneous_X_pow (R := ℂ) () (k - j₁)).fischerInner_eq_zero_of_ne
        (isHomogeneous_X_pow (R := ℂ) () (k - j₂)) hdeg_ne
    rw [h0, zero_mul]
  rw [fischerNorm_sum_sq_of_orthogonal (range (k + 1)) _ horth]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [fischerNorm_rename_sum_inl_mul_inr, mul_pow]
  have hX : (X (() : Unit) ^ (k - j) : MvPolynomial Unit ℂ) =
      monomial (Finsupp.single () (k - j)) 1 := X_pow_eq_monomial
  rw [hX, fischerNorm_monomial, norm_one, one_mul, multiFactorial_single,
    Real.sq_sqrt (Nat.cast_nonneg _), ← apolarNorm_def]

/-- Lower bound for one-variable homogenization: `‖P‖_a^2 ≤ ‖P_{hom}‖_a^2`. -/
theorem apolarNorm_sq_le_oneVarHomog (P : MvPolynomial (Fin d) ℂ) :
    apolarNorm P ^ 2 ≤ apolarNorm (oneVarHomog P) ^ 2 := by
  rw [oneVarHomog_def, apolarNorm_projHomogenize_sq,
    apolarNorm_sq_eq_sum_homogeneousComponent (le_refl P.totalDegree)]
  refine sum_le_sum fun j _ ↦ ?_
  have h1 : (1 : ℝ) ≤ ((P.totalDegree - j).factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos _)
  exact le_mul_of_one_le_left (sq_nonneg _) h1

/-- Upper bound for one-variable homogenization: `‖P_{hom}‖_a^2 ≤ (deg P)! ‖P‖_a^2`. -/
theorem oneVarHomog_apolarNorm_sq_le (P : MvPolynomial (Fin d) ℂ) :
    apolarNorm (oneVarHomog P) ^ 2 ≤ (P.totalDegree.factorial : ℝ) * apolarNorm P ^ 2 := by
  rw [oneVarHomog_def, apolarNorm_projHomogenize_sq,
    apolarNorm_sq_eq_sum_homogeneousComponent (le_refl P.totalDegree), mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hfac : ((P.totalDegree - j).factorial : ℝ) ≤ (P.totalDegree.factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le _ _))
  exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)

/-- Two-sided norm bounds for one-variable homogenization:
`‖P‖_a^2 ≤ ‖P_{hom}‖_a^2 ≤ (deg P)! ‖P‖_a^2`. -/
theorem homogenization_norm_bounds (P : MvPolynomial (Fin d) ℂ) :
    apolarNorm P ^ 2 ≤ apolarNorm (oneVarHomog P) ^ 2 ∧
      apolarNorm (oneVarHomog P) ^ 2 ≤ (P.totalDegree.factorial : ℝ) * apolarNorm P ^ 2 :=
  ⟨apolarNorm_sq_le_oneVarHomog P, oneVarHomog_apolarNorm_sq_le P⟩

end OneVarHomogenization

section BombieriTypeTheorems

variable {d : ℕ}

/-- Bombieri-type inequality for `s` nonzero polynomials `P^{(0)}, ..., P^{(s-1)}` of total
degrees `n_0, ..., n_{s-1}`: `(n_0 + ... + n_{s-1})! ‖∏ i, P^{(i)}‖_a^2 ≥ ∏ i, ‖P^{(i)}‖_a^2`. -/
theorem bombieriType (s : ℕ) (P : Fin s → MvPolynomial (Fin d) ℂ)
    (n : Fin s → ℕ) (hP : ∀ i, P i ≠ 0) (hn : ∀ i, (P i).totalDegree = n i) :
    ((∑ i, n i).factorial : ℝ) * apolarNorm (∏ i, P i) ^ 2 ≥ ∏ i, apolarNorm (P i) ^ 2 := by
  have hdeg_prod : (∏ i, P i).totalDegree = ∑ i, n i := by
    induction s with
    | zero =>
      simp only [univ_eq_empty, prod_empty, sum_empty]
      exact totalDegree_one
    | succ s ih =>
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      have hne_tail : (∏ i : Fin s, P i.succ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP i.succ
      rw [totalDegree_mul_of_ne_zero (hP 0) hne_tail, hn 0,
        ih (fun i ↦ P i.succ) (fun i ↦ n i.succ) (fun i ↦ hP i.succ) (fun i ↦ hn i.succ)]
  calc ∏ i, apolarNorm (P i) ^ 2
      ≤ ∏ i, apolarNorm (oneVarHomog (P i)) ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
          (fun i _ ↦ apolarNorm_sq_le_oneVarHomog (P i))
    _ = (∏ i, apolarNorm (oneVarHomog (P i))) ^ 2 :=
        Finset.prod_pow univ 2 (fun i ↦ apolarNorm (oneVarHomog (P i)))
    _ ≤ apolarNorm (∏ i, oneVarHomog (P i)) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ apolarNorm_nonneg _)
          (multiHomog_bombieri_ineq s (fun i ↦ oneVarHomog (P i))
            (fun i ↦ (P i).totalDegree) (fun i ↦ isHomogeneous_oneVarHomog (P i))) 2
    _ = apolarNorm (oneVarHomog (∏ i, P i)) ^ 2 := by rw [oneVarHomog_prod]
    _ ≤ ((∏ i, P i).totalDegree.factorial : ℝ) * apolarNorm (∏ i, P i) ^ 2 :=
        oneVarHomog_apolarNorm_sq_le (∏ i, P i)
    _ = ((∑ i, n i).factorial : ℝ) * apolarNorm (∏ i, P i) ^ 2 := by rw [hdeg_prod]

private lemma homogeneousComponent_mul_eq_zero_of_lowTermsZero
    {P Q : MvPolynomial (Fin d) ℂ} {m n j i t : ℕ}
    (hm : P.totalDegree ≤ m) (hn : Q.totalDegree ≤ n)
    (hP_low : ∀ r < m - j, homogeneousComponent r P = 0)
    (hQ_low : ∀ s < n - i, homogeneousComponent s Q = 0)
    (ht : t < m + n - (j + i)) :
    homogeneousComponent t (P * Q) = 0 := by
  have hPsum : P = ∑ r ∈ range (m + 1), homogeneousComponent r P := by
    calc P = ∑ r ∈ range (P.totalDegree + 1), homogeneousComponent r P :=
          (sum_homogeneousComponent P).symm
      _ = ∑ r ∈ range (m + 1), homogeneousComponent r P :=
          sum_subset (range_subset_range.mpr (Nat.succ_le_succ hm)) fun r hr hnot ↦
            homogeneousComponent_eq_zero r P (by
              have := mem_range.mp hr
              have : ¬ r < P.totalDegree + 1 := fun hlt ↦ hnot (mem_range.mpr hlt)
              omega)
  have hQsum : Q = ∑ s ∈ range (n + 1), homogeneousComponent s Q := by
    calc Q = ∑ s ∈ range (Q.totalDegree + 1), homogeneousComponent s Q :=
          (sum_homogeneousComponent Q).symm
      _ = ∑ s ∈ range (n + 1), homogeneousComponent s Q :=
          sum_subset (range_subset_range.mpr (Nat.succ_le_succ hn)) fun s hs hnot ↦
            homogeneousComponent_eq_zero s Q (by
              have := mem_range.mp hs
              have : ¬ s < Q.totalDegree + 1 := fun hlt ↦ hnot (mem_range.mpr hlt)
              omega)
  conv_lhs => rw [hPsum, hQsum, sum_mul]
  rw [map_sum]
  refine sum_eq_zero fun r _ ↦ ?_
  rw [mul_sum, map_sum]
  refine sum_eq_zero fun s _ ↦ ?_
  by_cases hrs : r + s = t
  · have hor : r < m - j ∨ s < n - i := by omega
    rcases hor with hr | hs
    · rw [hP_low r hr, zero_mul, map_zero]
    · rw [hQ_low s hs, mul_zero, map_zero]
  · have hdeg : (homogeneousComponent r P * homogeneousComponent s Q).IsHomogeneous (r + s) :=
      (homogeneousComponent_isHomogeneous r P).mul (homogeneousComponent_isHomogeneous s Q)
    rw [homogeneousComponent_of_mem hdeg, ite_eq_right (Ne.symm hrs)]

/-- Sharpened Bombieri-type inequality when nonzero polynomials `P` and `Q` of total degrees
`m` and `n` have zero homogeneous components of degrees `< m - j` and `< n - i` respectively:
`(j + i)! ‖P * Q‖_a^2 ≥ ‖P‖_a^2 ‖Q‖_a^2`. -/
theorem bombieriType_lowTermsZero {P Q : MvPolynomial (Fin d) ℂ} {m n j i : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hm : P.totalDegree = m) (hn : Q.totalDegree = n)
    (hP_low : ∀ r < m - j, homogeneousComponent r P = 0)
    (hQ_low : ∀ s < n - i, homogeneousComponent s Q = 0) :
    ((j + i).factorial : ℝ) * apolarNorm (P * Q) ^ 2 ≥ apolarNorm P ^ 2 * apolarNorm Q ^ 2 := by
  have hdeg_PQ : (P * Q).totalDegree = m + n := by
    rw [totalDegree_mul_of_ne_zero hP hQ, hm, hn]
  have hhom_upper :
      apolarNorm (oneVarHomog (P * Q)) ^ 2 ≤ ((j + i).factorial : ℝ) * apolarNorm (P * Q) ^ 2 := by
    rw [oneVarHomog_def, apolarNorm_projHomogenize_sq,
      apolarNorm_sq_eq_sum_homogeneousComponent (le_refl (P * Q).totalDegree), mul_sum, hdeg_PQ]
    refine sum_le_sum fun t _ ↦ ?_
    by_cases ht : t < m + n - (j + i)
    · rw [homogeneousComponent_mul_eq_zero_of_lowTermsZero hm.le hn.le hP_low hQ_low ht,
        apolarNorm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · have hfac : ((m + n - t).factorial : ℝ) ≤ ((j + i).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
  calc apolarNorm P ^ 2 * apolarNorm Q ^ 2
      ≤ apolarNorm (oneVarHomog P) ^ 2 * apolarNorm (oneVarHomog Q) ^ 2 :=
        mul_le_mul (apolarNorm_sq_le_oneVarHomog P) (apolarNorm_sq_le_oneVarHomog Q)
          (sq_nonneg _) (sq_nonneg _)
    _ = (apolarNorm (oneVarHomog P) * apolarNorm (oneVarHomog Q)) ^ 2 := by ring
    _ ≤ apolarNorm (oneVarHomog P * oneVarHomog Q) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (apolarNorm_nonneg _) (apolarNorm_nonneg _))
          (oneHomog_bombieri_ineq (oneVarHomog P) (oneVarHomog Q)
            (isHomogeneous_oneVarHomog Q)) 2
    _ = apolarNorm (oneVarHomog (P * Q)) ^ 2 := by rw [oneVarHomog_mul]
    _ ≤ ((j + i).factorial : ℝ) * apolarNorm (P * Q) ^ 2 := hhom_upper

end BombieriTypeTheorems

end Papers.arxiv_2403_10584
