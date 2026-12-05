module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. P. Burskii, "On differential operators
   and linear differential equations on torus", arXiv:2407.01632,
   https://arxiv.org/abs/2407.01632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01632.HypoellipticityCriterion
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

import PaperLib.NumberTheory.DiophantineApproximation.Roth
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-!
# Irreducible Operators, Liouville Counterexample, and Continuous Sobolev Inverses

Formalizes under standard Lean axioms the arithmetic and inversion results of Section 3 of
V. P. Burskii, "On differential operators and linear differential equations on torus"
(`arXiv:2407.01632`): Liouville's transcendental counterexample and algebraic approximation bound,
torus hypoellipticity of $\mathbb{Q}$-irreducible homogeneous operators of degree $p \ge 2$
(`prop7_hypoelliptic_of_irreducible_rat`), and continuous Sobolev inverses via Roth's theorem
(`prop8_inv_continuous_sharp`, `prop8_inv_continuous`, `prop8_inv_continuous_quot`) and via
Liouville's theorem in degree $2$ (`note2_inv_continuous_deg_two`).

## Main declarations

* `Papers.«arxiv-2407.01632».liouvilleTenTail`,
  `Papers.«arxiv-2407.01632».liouville_liouvilleTenTail`,
  `Papers.«arxiv-2407.01632».not_isAlgebraic_liouvilleTenTail`,
  `Papers.«arxiv-2407.01632».liouville_not_diophantine_lowerBound`,
  `Papers.«arxiv-2407.01632».remark3_liouvilleTenTail_counterexample`,
  `Papers.«arxiv-2407.01632».remark3_liouville_algebraic_bound`,
  `Papers.«arxiv-2407.01632».remark3_liouville_algebraic_rat_bound`: Liouville transcendental
  failure and algebraic rational-approximation theorem.
* `Papers.«arxiv-2407.01632».prop7_hypoelliptic_of_irreducible_rat`,
  `Papers.«arxiv-2407.01632».prop7_hypoelliptic_of_irreducible_int`,
  `Papers.«arxiv-2407.01632».prop7_degree_one_counterexample`: torus hypoellipticity for
  $\mathbb{Q}$-irreducible homogeneous polynomials of degree $p \ge 2$ and degree-1 sharpness.
* `Papers.«arxiv-2407.01632».prop8_inv_continuous_sharp`,
  `Papers.«arxiv-2407.01632».prop8_inv_continuous`,
  `Papers.«arxiv-2407.01632».prop8_inv_continuous_quot`,
  `Papers.«arxiv-2407.01632».note2_inv_continuous_deg_two`: continuous inverse operators on
  zero-mean and quotient Sobolev spaces.

## Source correspondence

* `main.tex` (Section 3, lines 654–700):
  * Remark 3 (lines 654–661): `liouvilleTenTail`, `remark3_liouvilleTenTail_counterexample`,
    `remark3_liouville_algebraic_bound`, `remark3_liouville_algebraic_rat_bound`
  * `\label{St7}` (lines 665–669): `prop7_hypoelliptic_of_irreducible_rat`,
    `prop7_hypoelliptic_of_irreducible_int`, `prop7_degree_one_counterexample`
  * `\label{St8}` (lines 673–690): `prop8_inv_continuous_sharp`, `prop8_inv_continuous`,
    `prop8_inv_continuous_quot`
  * Remark 4 / Note 2 (lines 695–700): `note2_inv_continuous_deg_two` (`Proposition 8` gives the
    weaker-but-valid Sobolev index `p / 2 + m - r - ε ≤ m + p - 2r - ε`, and `Proposition 7`
    applies under the Section 3 standing assumption `2 ≤ p`).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Nat

namespace Papers.arxiv_2407_01632

private abbrev evZ (P : MvPolynomial (Fin 2) ℂ) (n : Fin 2 → ℤ) : ℂ :=
  MvPolynomial.eval (fun i ↦ (n i : ℂ)) P

/-! ### 1. Remark 3: Liouville Counterexample and Algebraic Bound -/
section Remark3

/-- Base-10 Liouville tail series $\sum_{\nu=1}^\infty 10^{-\nu!}$. -/
def liouvilleTenTail : ℝ := ∑' ν : ℕ, 1 / (10 : ℝ) ^ (ν + 1)!

/-- `liouvilleTenTail` equals `liouvilleNumber 10 - 1 / 10`. -/
theorem liouvilleTenTail_eq_liouvilleNumber_sub :
    liouvilleTenTail = liouvilleNumber 10 - 1 / 10 := by
  have hsum := LiouvilleNumber.partialSum_add_remainder (by norm_num : (1 : ℝ) < 10) 0
  have hps : LiouvilleNumber.partialSum 10 0 = 1 / 10 := by simp [LiouvilleNumber.partialSum]
  have hrem : LiouvilleNumber.remainder 10 0 = liouvilleTenTail := rfl; linarith

/-- `liouvilleTenTail = ∑_{ν=1}^∞ 10^{-ν!}` is a Liouville number. -/
theorem liouville_liouvilleTenTail : Liouville liouvilleTenTail := by
  rw [liouvilleTenTail_eq_liouvilleNumber_sub, ← forall_liouvilleWith_iff]; intro p
  simpa using ((liouville_liouvilleNumber (by norm_num : 2 ≤ 10)).liouvilleWith p).sub_rat
    (1 / 10 : ℚ)

/-- `liouvilleTenTail` is transcendental over `ℚ`. -/
theorem not_isAlgebraic_liouvilleTenTail : ¬IsAlgebraic ℚ liouvilleTenTail :=
  fun h ↦ liouville_liouvilleTenTail.transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h)

/-- Every Liouville number fails the rational-approximation lower bound for every exponent `k`. -/
theorem liouville_not_diophantine_lowerBound {x : ℝ} (hx : Liouville x) (k : ℝ) :
    ¬∃ C > (0 : ℝ), ∀ (p_num : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ k ≤ |x - (p_num : ℝ) / q| := by
  rintro ⟨C, hC, h⟩; apply hx.not_exists_pos_mul_den_rpow_neg_le_abs_sub k
  refine ⟨C, hC, fun r ↦ ?_⟩
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ r.den), ← div_eq_mul_inv]
  simpa only [Rat.cast_def] using h r.num r.den r.pos

/-- **Transcendental failure**: `liouvilleTenTail` is transcendental, violates every Diophantine
exponent `k`, and yields a non-hypoelliptic operator `(X₀ - liouvilleTenTail * X₁)^2`. -/
theorem remark3_liouvilleTenTail_counterexample :
    ¬IsAlgebraic ℚ liouvilleTenTail ∧
      (∀ k : ℝ, ¬∃ C > (0 : ℝ), ∀ (p_num : ℤ) (q : ℕ), 0 < q →
        C / (q : ℝ) ^ k ≤ |liouvilleTenTail - (p_num : ℝ) / q|) ∧
      (let P : MvPolynomial (Fin 2) ℂ :=
        (MvPolynomial.X 0 - MvPolynomial.C (liouvilleTenTail : ℂ) * MvPolynomial.X 1) ^ 2
      P.IsHomogeneous 2 ∧ IsRealRoot P liouvilleTenTail ∧ ¬IsTorusHypoelliptic P) := by
  refine ⟨not_isAlgebraic_liouvilleTenTail,
    liouville_not_diophantine_lowerBound liouville_liouvilleTenTail, ?_⟩
  let P : MvPolynomial (Fin 2) ℂ :=
    (MvPolynomial.X 0 - MvPolynomial.C (liouvilleTenTail : ℂ) * MvPolynomial.X 1) ^ 2
  have hP : P.IsHomogeneous 2 := by simpa only [P, one_mul] using
    ((MvPolynomial.isHomogeneous_X ℂ 0).sub (MvPolynomial.isHomogeneous_C_mul_X _ 1)).pow 2
  have hroot : IsRealRoot P liouvilleTenTail := by rw [isRealRoot_def, slicePoly_eval]; simp [P]
  refine ⟨hP, hroot, fun hL ↦ ?_⟩
  obtain ⟨C, hC, k, hk⟩ := ((prop6_hypoelliptic_iff P 2 hP).1 hL).2 liouvilleTenTail hroot
  exact liouville_not_diophantine_lowerBound liouville_liouvilleTenTail k ⟨C, hC, hk⟩

/-- **Liouville's algebraic approximation theorem**: for real algebraic `α` of degree `ν`,
there exists `C > 0` with `C / q ^ ν ≤ |α - p_num / q|` for `p_num / q ≠ α`. -/
theorem remark3_liouville_algebraic_bound {α : ℝ} (hα : IsAlgebraic ℚ α) :
    ∃ C > (0 : ℝ), ∀ (p_num : ℤ) (q : ℕ), 0 < q → (p_num : ℝ) / q ≠ α →
      C / (q : ℝ) ^ (minpoly ℚ α).natDegree ≤ |α - (p_num : ℝ) / q| := by
  by_cases ha : Irrational α
  · obtain ⟨A, hA, hbound⟩ := Liouville.exists_pos_real_of_irrational_root ha
      (TauCeti.primitiveMinpoly_ne_zero α)
      (by rw [Polynomial.eval_map_algebraMap]; exact TauCeti.aeval_primitiveMinpoly hα)
    refine ⟨A⁻¹, inv_pos.2 hA, fun p_num q hq _ ↦ ?_⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq.ne'; have hspec := hbound p_num b
    rw [TauCeti.natDegree_primitiveMinpoly α,
      ← show ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 by push_cast; rfl] at hspec
    rw [div_le_iff₀ (pow_pos (by exact_mod_cast hq) _), mul_comm, inv_le_iff_one_le_mul₀ hA]
    simpa only [mul_assoc] using hspec
  · rw [Irrational, not_not] at ha; obtain ⟨r₀, rfl⟩ := ha
    rw [minpoly.natDegree_eq_one_iff.2 ⟨r₀, _root_.eq_ratCast (algebraMap ℚ ℝ) r₀⟩]
    have hden0 : (0 : ℝ) < r₀.den := by exact_mod_cast r₀.pos
    refine ⟨(r₀.den : ℝ)⁻¹, inv_pos.2 hden0, fun p_num q hq hne ↦ ?_⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hdiff : (r₀.num * (q : ℤ) - p_num * (r₀.den : ℤ) : ℤ) ≠ 0 := fun h0 ↦ hne (by
      have h0R : (r₀.num : ℝ) * q - p_num * r₀.den = 0 := by exact_mod_cast h0
      rw [Rat.cast_def]; field_simp; linarith)
    have heq : |(r₀ : ℝ) - (p_num : ℝ) / q| =
        |((r₀.num * (q : ℤ) - p_num * (r₀.den : ℤ) : ℤ) : ℝ)| / ((r₀.den : ℝ) * q) := by
      rw [Rat.cast_def, ← abs_of_pos (mul_pos hden0 hqpos), ← abs_div]
      congr 1; push_cast; field_simp
    rw [pow_one, heq, div_eq_mul_inv (r₀.den : ℝ)⁻¹, ← mul_inv, ← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hdiff)
      (mul_pos hden0 hqpos).le

/-- Rational-argument version of Liouville's algebraic approximation theorem. -/
theorem remark3_liouville_algebraic_rat_bound {α : ℝ} (hα : IsAlgebraic ℚ α) :
    ∃ C > (0 : ℝ), ∀ r : ℚ, (r : ℝ) ≠ α →
      C / (r.den : ℝ) ^ (minpoly ℚ α).natDegree ≤ |α - (r : ℝ)| := by
  obtain ⟨C, hC, h⟩ := remark3_liouville_algebraic_bound hα; refine ⟨C, hC, fun r hr ↦ ?_⟩
  simpa only [Rat.cast_def] using h r.num r.den r.pos (by simpa [Rat.cast_def] using hr)

end Remark3

/-! ### 2. Proposition 7: Irreducible Rational Homogeneous Polynomials -/
section Proposition7

private def homogRat (q : Polynomial ℚ) (d : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (d + 1),
    (MvPolynomial.C (σ := Fin 2) (q.coeff i)) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)

private theorem homogRat_isHomogeneous (q : Polynomial ℚ) (d : ℕ) :
    (homogRat q d).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have h1 := ((MvPolynomial.isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) i).C_mul (q.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (1 : Fin 2) (d - i))
  rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at h1

private theorem slicePolyRat_homogRat {q : Polynomial ℚ} {d : ℕ} (hq : q.natDegree ≤ d) :
    slicePolyRat (homogRat q d) = q := by
  rw [slicePolyRat_def, homogRat, MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  exact (Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_iff.2 hq)).symm

private theorem homogRat_slicePolyRat {P : MvPolynomial (Fin 2) ℚ} {p : ℕ}
    (hP : P.IsHomogeneous p) : homogRat (slicePolyRat P) p = P := by
  ext d; rw [homogRat, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  by_cases hdeg : d 0 + d 1 = p
  · have huniq : ∀ i ∈ Finset.range (p + 1),
        (if Finsupp.single 0 i + Finsupp.single 1 (p - i) = d
            then (slicePolyRat P).coeff i else 0) =
          if i = d 0 then (slicePolyRat P).coeff i else 0 := fun i hi ↦ by
      have hi_le : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      by_cases hi0 : i = d 0
      · have heq : Finsupp.single 0 i + Finsupp.single 1 (p - i) = d := by
          ext j; fin_cases j <;> simp [hi0, show d 1 = p - d 0 by omega]
        rw [ite_eq_left_iff.2 (fun h ↦ absurd heq h), ite_eq_left_iff.2 (fun h ↦ absurd hi0 h)]
      · have hne : Finsupp.single 0 i + Finsupp.single 1 (p - i) ≠ d := fun heq ↦
          hi0 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq)
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hne), ite_eq_right_iff.2 (fun h ↦ absurd h hi0)]
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq',
      ite_eq_left_iff.2 (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h), slicePolyRat_def]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    rw [MvPolynomial.eval₂_sum, ← Polynomial.lcoeff_apply, map_sum]
    have hterm : ∀ e ∈ P.support, Polynomial.lcoeff ℚ (d 0) (MvPolynomial.eval₂ Polynomial.C
          ![Polynomial.X, 1] (MvPolynomial.monomial e (P.coeff e))) =
          if e = d then P.coeff e else 0 := fun e he ↦ by
      have hedeg := deg_eq_of_isHomogeneous hP he
      rw [Polynomial.lcoeff_apply, MvPolynomial.eval₂_monomial, Finsupp.prod_of_support_subset _
        (Finset.subset_univ e.support) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        Polynomial.coeff_C_mul_X_pow]
      by_cases h0 : e 0 = d 0
      · have hed : e = d := by ext j; fin_cases j <;> simp [h0, show e 1 = d 1 by omega]
        rw [ite_eq_left_iff.2 (fun h ↦ absurd h0.symm h), ite_eq_left_iff.2 (fun h ↦ absurd hed h)]
      · have hene : e ≠ d := fun heq ↦ h0 (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq)
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h.symm h0),
          ite_eq_right_iff.2 (fun h ↦ absurd h hene)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem <;> [rfl; exact (MvPolynomial.notMem_support_iff.1 hmem).symm]
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.2 fun heq ↦ absurd ?_ hdeg]
    · symm; by_contra hc
      exact hdeg (deg_eq_of_isHomogeneous hP (MvPolynomial.mem_support_iff.2 hc))
    · have hi_le : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0 + f 1) heq; simp only [Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at this
      omega

private theorem eval_one_zero_ne_zero_of_irreducible_rat {P : MvPolynomial (Fin 2) ℚ} {p : ℕ}
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) :
    MvPolynomial.eval ![1, 0] P ≠ 0 := by
  intro h10
  have hdvd : MvPolynomial.X 1 ∣ P := by
    have hcoeff0 : P.coeff (Finsupp.single (0 : Fin 2) p) = 0 := by
      rw [← h10]; conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
      rw [map_sum]
      have hts : MvPolynomial.eval ![1, 0] (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) p)
            (P.coeff (Finsupp.single (0 : Fin 2) p))) =
          P.coeff (Finsupp.single (0 : Fin 2) p) := by
        rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]; simp
      rw [← hts]; symm; refine Finset.sum_eq_single (Finsupp.single (0 : Fin 2) p)
        (fun d hd hne ↦ ?_) (fun hnot ↦ by simp [MvPolynomial.notMem_support_iff.1 hnot])
      have hdeg := deg_eq_of_isHomogeneous hP hd
      have hd1 : d 1 ≠ 0 := fun h1 ↦
        hne (by ext j; fin_cases j <;> simp [show d 0 = p by omega, h1])
      rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _
        (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
      simp [zero_pow hd1]
    refine ⟨∑ d ∈ P.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (P.coeff d), ?_⟩
    rw [Finset.mul_sum]; conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    refine Finset.sum_congr rfl fun d hd ↦ ?_; have hdeg := deg_eq_of_isHomogeneous hP hd
    have hd1 : 1 ≤ d 1 := by
      by_contra hlt; have hd_eq : d = Finsupp.single 0 p := by
        ext j; fin_cases j <;> simp [show d 0 = p by omega, show d 1 = 0 by omega]
      rw [hd_eq] at hd; exact (MvPolynomial.mem_support_iff.1 hd) hcoeff0
    have hsum_d : Finsupp.single 1 1 + (d - Finsupp.single 1 1) = d := by
      ext j; fin_cases j <;> [simp; (simp; omega)]
    rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, hsum_d, one_mul]
  obtain ⟨Q, hQ⟩ := hdvd
  have hXnot : ¬IsUnit (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) := by
    rintro ⟨U, hU⟩
    have hmul : MvPolynomial.eval (0 : Fin 2 → ℚ) (1 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.eval (0 : Fin 2 → ℚ)
          (MvPolynomial.X 1 * ((U⁻¹ : (MvPolynomial (Fin 2) ℚ)ˣ) : MvPolynomial (Fin 2) ℚ)) := by
      rw [← hU, Units.mul_inv]
    simp at hmul
  have hQu : IsUnit Q := (hirr.isUnit_or_isUnit hQ).resolve_left hXnot
  let evDiag : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X]
  have hφP : evDiag P = Polynomial.C (MvPolynomial.eval ![1, 1] P) * Polynomial.X ^ p := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    rw [map_sum, map_sum, map_sum Polynomial.C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_; have hdeg := deg_eq_of_isHomogeneous hP hd
    simp only [evDiag, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _
      (fun _ _ ↦ pow_zero _), Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one, ← pow_add, hdeg]
  have hP11 : MvPolynomial.eval ![1, 1] P ≠ 0 := by
    have h1 := congrArg (MvPolynomial.eval ![1, 1]) hQ
    simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      one_mul] at h1
    rw [h1]; exact (hQu.map (MvPolynomial.eval ![1, 1])).ne_zero
  have hdeg1 : (evDiag P).natDegree = p := by rw [hφP, Polynomial.natDegree_C_mul_X_pow p _ hP11]
  have hdeg2 : (evDiag P).natDegree = 1 := by
    rw [show evDiag P = Polynomial.X * evDiag Q by simpa [evDiag] using congrArg evDiag hQ,
      Polynomial.natDegree_mul Polynomial.X_ne_zero (hQu.map evDiag).ne_zero,
      Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit (hQu.map evDiag), add_zero]
  omega

private theorem eval_one_zero_map_ne_zero {P : MvPolynomial (Fin 2) ℚ} {p : ℕ}
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) :
    MvPolynomial.eval ![1, 0] (MvPolynomial.map (algebraMap ℚ ℂ) P) ≠ 0 := by
  have heq : ∀ Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.eval ![1, 0] (MvPolynomial.map (algebraMap ℚ ℂ) Q) =
        algebraMap ℚ ℂ (MvPolynomial.eval ![1, 0] Q) := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X q i hq =>
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hq]; fin_cases i <;> simp
  rw [heq]; exact mt (algebraMap ℚ ℂ).map_eq_zero_iff.1
    (eval_one_zero_ne_zero_of_irreducible_rat hp hP hirr)

private theorem irreducible_slicePolyRat_of_irreducible_rat {P : MvPolynomial (Fin 2) ℚ} {p : ℕ}
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) :
    Irreducible (slicePolyRat P) ∧ (slicePolyRat P).natDegree = p := by
  have hdegC : (slicePoly (MvPolynomial.map (algebraMap ℚ ℂ) P)).natDegree = p :=
    (slicePoly_ne_zero_of_eval_ne_zero (hP.map _) (eval_one_zero_map_ne_zero hp hP hirr)).2.1
  rw [slicePoly_map_rat, Polynomial.natDegree_map] at hdegC
  refine ⟨⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩, hdegC⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have hne : slicePolyRat P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdegC; omega
    have hdeg_sum : a.natDegree + b.natDegree = p := by
      rw [← hdegC, hab, Polynomial.natDegree_mul (left_ne_zero_of_mul (hab ▸ hne))
        (right_ne_zero_of_mul (hab ▸ hne))]
    let A := homogRat a a.natDegree; let B := homogRat b b.natDegree
    have hAB_hom : (A * B).IsHomogeneous p := by
      rw [← hdeg_sum]; exact (homogRat_isHomogeneous _ _).mul (homogRat_isHomogeneous _ _)
    have hAB_slice : slicePolyRat (A * B) = slicePolyRat P := by
      rw [slicePolyRat_def, MvPolynomial.eval₂_mul, ← slicePolyRat_def A, ← slicePolyRat_def B,
        slicePolyRat_homogRat le_rfl, slicePolyRat_homogRat le_rfl, ← hab]
    have hAB_eq : P = A * B := by
      rw [← homogRat_slicePolyRat hAB_hom, hAB_slice, homogRat_slicePolyRat hP]
    rcases hirr.isUnit_or_isUnit hAB_eq with hAu | hBu
    · left; have hU := hAu.map (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1])
      change IsUnit (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] A) at hU
      rwa [← slicePolyRat_def A, slicePolyRat_homogRat le_rfl] at hU
    · right; have hU := hBu.map (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1])
      change IsUnit (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] B) at hU
      rwa [← slicePolyRat_def B, slicePolyRat_homogRat le_rfl] at hU

private theorem isRealRoot_irrational_of_irreducible_rat {P : MvPolynomial (Fin 2) ℚ} {p : ℕ}
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) {α : ℝ}
    (hα : IsRealRoot (MvPolynomial.map (algebraMap ℚ ℂ) P) α) :
    IsAlgebraic ℚ α ∧ Irrational α ∧ (minpoly ℚ α).natDegree = (slicePolyRat P).natDegree := by
  obtain ⟨hirr_slice, hdeg⟩ := irreducible_slicePolyRat_of_irreducible_rat hp hP hirr
  have hroot_alg : Polynomial.aeval α (slicePolyRat P) = 0 := Complex.ofReal_eq_zero.1 (by
    change (IsScalarTower.toAlgHom ℚ ℝ ℂ) (Polynomial.aeval α (slicePolyRat P)) = 0
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) α (slicePolyRat P)]
    have hst : (IsScalarTower.toAlgHom ℚ ℝ ℂ) α = (α : ℂ) := rfl
    rw [hst, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← slicePoly_map_rat]
    exact (isRealRoot_def _ _).1 hα)
  have hα_alg : IsAlgebraic ℚ α := ⟨slicePolyRat P, hirr_slice.ne_zero, hroot_alg⟩
  have hα_irr : Irrational α := by
    rintro ⟨r, rfl⟩
    have hcast : (((slicePolyRat P).eval r : ℚ) : ℝ) =
        Polynomial.aeval (r : ℝ) (slicePolyRat P) := by
      simpa using (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℝ) r (slicePolyRat P)).symm
    have hr0 : (slicePolyRat P).eval r = 0 := by rw [hroot_alg] at hcast; exact_mod_cast hcast
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.2 hr0
    have hu_unit := (hirr_slice.isUnit_or_isUnit hu).resolve_left (Polynomial.not_isUnit_X_sub_C r)
    have hdeg1 : (slicePolyRat P).natDegree = 1 := by
      rw [hu, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hu_unit.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu_unit, add_zero]
    omega
  obtain ⟨u, hu⟩ := (minpoly.irreducible hα_alg.isIntegral).associated_of_dvd hirr_slice
    (minpoly.dvd ℚ α hroot_alg)
  have hdeg_eq : (minpoly ℚ α).natDegree = (slicePolyRat P).natDegree := by
    rw [← hu, Polynomial.natDegree_mul (minpoly.ne_zero hα_alg.isIntegral) u.isUnit.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
  exact ⟨hα_alg, hα_irr, hdeg_eq⟩

/-- **Irreducible rational operators are torus-hypoelliptic**: `P ∈ ℚ[X₀, X₁]` homogeneous of
degree `p ≥ 2` and irreducible over `ℚ` defines a torus-hypoelliptic operator. -/
theorem prop7_hypoelliptic_of_irreducible_rat (P : MvPolynomial (Fin 2) ℚ) (p : ℕ)
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) :
    IsTorusHypoelliptic (MvPolynomial.map (algebraMap ℚ ℂ) P) := by
  let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P
  rw [prop6_hypoelliptic_iff Pℂ p (hP.map _)]
  refine ⟨eval_one_zero_map_ne_zero hp hP hirr, fun α hα ↦ ?_⟩
  obtain ⟨hα_alg, hα_irr, _⟩ := isRealRoot_irrational_of_irreducible_rat hp hP hirr hα
  obtain ⟨C, hC, hbd⟩ := remark3_liouville_algebraic_bound hα_alg
  refine ⟨C, hC, (minpoly ℚ α).natDegree, fun p_num q hq ↦ ?_⟩
  have hne : (p_num : ℝ) / q ≠ α := by
    simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      (hα_irr.ne_rat (((p_num : ℤ) : ℚ) / (q : ℚ))).symm
  simpa only [Real.rpow_natCast] using hbd p_num q hq hne

/-- **Irreducible integer operators are torus-hypoelliptic**: integer-coefficient version. -/
theorem prop7_hypoelliptic_of_irreducible_int (P : MvPolynomial (Fin 2) ℤ) (p : ℕ)
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p)
    (hirr : Irreducible (MvPolynomial.map (algebraMap ℤ ℚ) P)) :
    IsTorusHypoelliptic (MvPolynomial.map (algebraMap ℤ ℂ) P) := by
  rw [show MvPolynomial.map (algebraMap ℤ ℂ) P =
    MvPolynomial.map (algebraMap ℚ ℂ) (MvPolynomial.map (algebraMap ℤ ℚ) P) from by
      rw [MvPolynomial.map_map]; rfl]
  exact prop7_hypoelliptic_of_irreducible_rat _ p hp (hP.map _) hirr

/-- Sharpness check for `2 ≤ p`: `X₀ - X₁` over `ℚ` is degree-1 irreducible and not
torus-hypoelliptic. -/
theorem prop7_degree_one_counterexample :
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
    P.IsHomogeneous 1 ∧ Irreducible P ∧
      ¬IsTorusHypoelliptic (MvPolynomial.map (algebraMap ℚ ℂ) P) := by
  let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
  have hP : P.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℚ 0).sub (MvPolynomial.isHomogeneous_X ℚ 1)
  have hirr : Irreducible P := by
    let e := MvPolynomial.finSuccEquiv ℚ 1
    let f : Polynomial (MvPolynomial (Fin 1) ℚ) := Polynomial.X - Polynomial.C (MvPolynomial.X 0)
    have hf_irr : Irreducible f := by
      refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; simp [f] at this,
        fun a b hab ↦ ?_⟩
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab]; exact (Polynomial.monic_X_sub_C _).leadingCoeff
      have hau : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.2 ⟨b.leadingCoeff, hlc⟩
      have hbu : IsUnit b.leadingCoeff :=
        isUnit_iff_exists_inv.2 ⟨a.leadingCoeff, mul_comm b.leadingCoeff a.leadingCoeff ▸ hlc⟩
      have hdeg : a.natDegree + b.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul' (by rw [hlc]; exact one_ne_zero), ← hab,
          Polynomial.natDegree_X_sub_C]
      rcases Nat.add_eq_one_iff.1 hdeg with ⟨ha0, _⟩ | ⟨_, hb0⟩
      · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
        exact Polynomial.isUnit_C.2 (by rwa [← ha0])
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        exact Polynomial.isUnit_C.2 (by rwa [← hb0])
    have heP : e P = f := by
      simp only [P, e, f, map_sub, MvPolynomial.finSuccEquiv_X_zero]
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, MvPolynomial.finSuccEquiv_X_succ]
    rw [show P = e.symm f from (e.symm_apply_eq.2 heP.symm).symm]
    exact hf_irr.map e.symm.toMulEquiv
  refine ⟨hP, hirr, fun hL ↦ ?_⟩
  have hne := eval_ne_zero_of_isTorusHypoelliptic (hP.map (algebraMap ℚ ℂ)) hL (n := ![1, 1])
    (fun h0 ↦ by simpa using congrFun h0 0)
  simp [P] at hne

end Proposition7

/-! ### 3. Proposition 8 and Remark 4: Continuous Inverse via Roth and Liouville -/
section Proposition8

private def invCoeff (P : MvPolynomial (Fin 2) ℂ) (f : FormalSeries) : FormalSeries :=
  fun k ↦ if k = 0 then 0 else f k / evZ P k

private def invZeroMeanCLMOfBound {P : MvPolynomial (Fin 2) ℂ} {C k₁ m s : ℝ} (hC : 0 < C)
    (hbd : ∀ n : Fin 2 → ℤ, n ≠ 0 → C * freqSq n ^ k₁ ≤ ‖evZ P n‖)
    (hs : s ≤ m + 2 * k₁) : ZeroMeanSobolev m →L[ℂ] ZeroMeanSobolev s :=
  let C' := C * min 1 ((2 : ℝ) ^ (-k₁))
  have hC' : 0 < C' := mul_pos hC (lt_min zero_lt_one (by positivity))
  have hbd' : ∀ n : Fin 2 → ℤ, n ≠ 0 → C' * oneAddFreqSq n ^ k₁ ≤ ‖evZ P n‖ := fun n hn ↦ by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (rpow_freqSq_comparable hn k₁).1 hC.le).trans (hbd n hn)
  have hterm : ∀ (f : ZeroMeanSobolev m) (k : Fin 2 → ℤ),
      oneAddFreqSq k ^ s * ‖invCoeff P f.1.coeff k‖ ^ 2 ≤
        (C'⁻¹) ^ 2 * (oneAddFreqSq k ^ m * ‖f.1.coeff k‖ ^ 2) := fun f k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [invCoeff, (mem_zeroMeanSubmodule_iff m f.1).1 f.2]
    · have hinv : ‖evZ P k‖⁻¹ ≤ C'⁻¹ * oneAddFreqSq k ^ (-k₁) := by
        have := inv_anti₀ (mul_pos hC' (oneAddFreqSq_rpow_pos k₁ k)) (hbd' k hk)
        rwa [mul_inv, ← Real.rpow_neg (oneAddFreqSq_pos k).le] at this
      have hpow_r : (oneAddFreqSq k ^ (-k₁)) ^ (2 : ℕ) = oneAddFreqSq k ^ (-2 * k₁) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le]; ring_nf
      have hsq : ‖invCoeff P f.1.coeff k‖ ^ 2 ≤
          (C'⁻¹) ^ 2 * (oneAddFreqSq k ^ (-2 * k₁) * ‖f.1.coeff k‖ ^ 2) := by
        simp only [invCoeff, hk, ↓reduceIte, div_eq_mul_inv]; rw [norm_mul, norm_inv, mul_pow]
        have hpow := (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) hinv 2).trans_eq
          (by rw [mul_pow, hpow_r])
        exact (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)).trans_eq (by ring)
      have hexp : oneAddFreqSq k ^ s * oneAddFreqSq k ^ (-2 * k₁) ≤ oneAddFreqSq k ^ m := by
        rw [← Real.rpow_add (oneAddFreqSq_pos k)]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_oneAddFreqSq k) (by linarith)
      exact (mul_le_mul_of_nonneg_left hsq (oneAddFreqSq_rpow_pos s k).le).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)) (sq_nonneg _)))
  have hmem : ∀ f : ZeroMeanSobolev m, MemRealSobolev s (invCoeff P f.1.coeff) := fun f ↦ by
    rw [memRealSobolev_iff]
    exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (oneAddFreqSq_rpow_pos s k).le (sq_nonneg _))
      (hterm f) (((memRealSobolev_iff m f.1.coeff).1 f.1.mem).mul_left ((C'⁻¹) ^ 2))
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨RealSobolev.ofCoeffs (invCoeff P f.1.coeff) (hmem f), by
        simp [mem_zeroMeanSubmodule_iff, invCoeff]⟩
      map_add' := fun _ _ ↦ by
        apply Subtype.ext; apply RealSobolev.ext; ext k
        by_cases hk : k = 0 <;> simp [invCoeff, hk, add_div]
      map_smul' := fun _ _ ↦ by
        apply Subtype.ext; apply RealSobolev.ext; ext k
        by_cases hk : k = 0 <;> simp [invCoeff, hk, mul_div_assoc] }
    C'⁻¹ fun f ↦ by
      let u := RealSobolev.ofCoeffs (invCoeff P f.1.coeff) (hmem f)
      have hsq : ‖u‖ ^ 2 ≤ (C'⁻¹ * ‖f‖) ^ 2 := by
        change ‖u‖ ^ 2 ≤ (C'⁻¹ * ‖f.1‖) ^ 2; rw [mul_pow]
        exact hasSum_le (hterm f) (by simpa [u] using RealSobolev.hasSum_norm_sq u)
          ((RealSobolev.hasSum_norm_sq f.1).mul_left ((C'⁻¹) ^ 2))
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (inv_nonneg.2 hC'.le) (norm_nonneg f)) hsq

private theorem coeff_invZeroMeanCLMOfBound {P : MvPolynomial (Fin 2) ℂ} {C k₁ m s : ℝ}
    (hC : 0 < C) (hbd : ∀ n : Fin 2 → ℤ, n ≠ 0 → C * freqSq n ^ k₁ ≤ ‖evZ P n‖)
    (hs : s ≤ m + 2 * k₁) (f : ZeroMeanSobolev m) (k : Fin 2 → ℤ) :
    (invZeroMeanCLMOfBound hC hbd hs f).1.coeff k = invCoeff P f.1.coeff k := by
  simp [invZeroMeanCLMOfBound]

private theorem polyOp_invZeroMean_right {P : MvPolynomial (Fin 2) ℂ} {C k₁ m s : ℝ}
    (hC : 0 < C) (hbd : ∀ n : Fin 2 → ℤ, n ≠ 0 → C * freqSq n ^ k₁ ≤ ‖evZ P n‖)
    (hs : s ≤ m + 2 * k₁) (f : ZeroMeanSobolev m) :
    polyOp P (invZeroMeanCLMOfBound hC hbd hs f).1.coeff = f.1.coeff := by
  ext k; rw [polyOp_apply, coeff_invZeroMeanCLMOfBound]; by_cases hk : k = 0
  · subst hk; simp [invCoeff, (mem_zeroMeanSubmodule_iff m f.1).1 f.2]
  · have hPn : evZ P k ≠ 0 := norm_pos_iff.1
      ((mul_pos hC (Real.rpow_pos_of_pos (freqSq_pos_of_ne_zero hk) _)).trans_le (hbd k hk))
    simp only [invCoeff, hk, ↓reduceIte]; exact mul_div_cancel₀ _ hPn

private theorem polyOp_invZeroMean_unique {P : MvPolynomial (Fin 2) ℂ} {C k₁ m s s' : ℝ}
    (hC : 0 < C) (hbd : ∀ n : Fin 2 → ℤ, n ≠ 0 → C * freqSq n ^ k₁ ≤ ‖evZ P n‖)
    (hs : s ≤ m + 2 * k₁) (f : ZeroMeanSobolev m) (u : ZeroMeanSobolev s')
    (hu : polyOp P u.1.coeff = f.1.coeff) :
    u.1.coeff = (invZeroMeanCLMOfBound hC hbd hs f).1.coeff := by
  ext k; rw [coeff_invZeroMeanCLMOfBound]; by_cases hk : k = 0
  · subst hk; simp [invCoeff, (mem_zeroMeanSubmodule_iff s' u.1).1 u.2]
  · have hPn : evZ P k ≠ 0 := norm_pos_iff.1
      ((mul_pos hC (Real.rpow_pos_of_pos (freqSq_pos_of_ne_zero hk) _)).trans_le (hbd k hk))
    have huk := congrFun hu k; rw [polyOp_apply] at huk; simp only [invCoeff, hk, ↓reduceIte]
    exact (eq_div_iff hPn).2 (mul_comm (evZ P k) (u.1.coeff k) ▸ huk)

private theorem maxRealRootMultiplicity_le_one_of_irreducible_rat {P : MvPolynomial (Fin 2) ℚ}
    {p : ℕ} (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) :
    maxRealRootMultiplicity (MvPolynomial.map (algebraMap ℚ ℂ) P) ≤ 1 := by
  obtain ⟨hirr_slice, _⟩ := irreducible_slicePolyRat_of_irreducible_rat hp hP hirr
  exact maxRealRootMultiplicity_le_one_of_nodup
    (Polynomial.nodup_roots (by rw [slicePoly_map_rat]; exact hirr_slice.separable.map))

private theorem roth_lowerBound_of_irreducible_rat (P : MvPolynomial (Fin 2) ℚ) (p : ℕ)
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * freqSq n ^ (((p : ℝ) - 2 * (maxRealRootMultiplicity
          (MvPolynomial.map (algebraMap ℚ ℂ) P) : ℝ) - ε) / 2) ≤
        ‖evZ (MvPolynomial.map (algebraMap ℚ ℂ) P) n‖ := by
  let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P; have hPℂ := hP.map (algebraMap ℚ ℂ)
  have h10ℂ := eval_one_zero_map_ne_zero hp hP hirr
  have hr_le := maxRealRootMultiplicity_le_one_of_irreducible_rat hp hP hirr
  by_cases hr0 : maxRealRootMultiplicity Pℂ = 0
  · have hroots : ∀ α : ℝ, IsRealRoot Pℂ α → ∃ C > (0 : ℝ),
        ∀ (p_num : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ (0 : ℝ) ≤ |α - (p_num : ℝ) / q| := by
      intro α hα; obtain ⟨hf0, _, _⟩ := slicePoly_ne_zero_of_eval_ne_zero hPℂ h10ℂ
      have hrt : (α : ℂ) ∈ (slicePoly Pℂ).roots :=
        (Polynomial.mem_roots hf0).2 ((isRealRoot_def _ _).1 hα)
      have hcnt := count_le_maxRealRootMultiplicity hrt rfl
      have hpos := Multiset.count_pos.2 hrt
      rw [hr0] at hcnt; omega
    obtain ⟨C, hC, hbd⟩ := lowerBound_of_root_diophantine hPℂ h10ℂ (le_refl (0 : ℝ)) hroots
    refine ⟨C, hC, fun n hn ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (one_le_freqSq_of_ne_zero hn) (by rw [hr0]; simp; linarith)) hC.le).trans (hbd n hn)⟩
  · have hr1 : maxRealRootMultiplicity Pℂ = 1 := by dsimp only [Pℂ] at hr0 ⊢; omega
    have hroots : ∀ α : ℝ, IsRealRoot Pℂ α → ∃ C > (0 : ℝ),
        ∀ (p_num : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ (2 + ε) ≤ |α - (p_num : ℝ) / q| := by
      intro α hα
      obtain ⟨hα_alg, hα_irr, _⟩ := isRealRoot_irrational_of_irreducible_rat hp hP hirr hα
      obtain ⟨C, hC, hbd⟩ := hα_alg.exists_pos_mul_rpow_neg_le_abs_sub_div hα_irr hε
      refine ⟨C, hC, fun p_num q hq ↦ ?_⟩
      have h1 := hbd p_num q hq; rwa [Real.rpow_neg (by positivity), ← div_eq_mul_inv] at h1
    obtain ⟨C, hC, hbd⟩ :=
      lowerBound_of_root_diophantine hPℂ h10ℂ (by linarith : (0 : ℝ) ≤ 2 + ε) hroots
    refine ⟨C, hC, fun n hn ↦ ?_⟩
    rw [show ((p : ℝ) - 2 * (maxRealRootMultiplicity Pℂ : ℝ) - ε) / 2 =
      ((p : ℝ) - (maxRealRootMultiplicity Pℂ : ℝ) * (2 + ε)) / 2 by rw [hr1]; norm_num; ring]
    exact hbd n hn

/-- **Continuous inverse on zero-mean Sobolev spaces (sharp Roth exponent)**. -/
theorem prop8_inv_continuous_sharp (P : MvPolynomial (Fin 2) ℚ) (p : ℕ)
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P
    let r : ℕ := maxRealRootMultiplicity Pℂ
    ∃ L_inv : ZeroMeanSobolev m →L[ℂ] ZeroMeanSobolev (m + (p : ℝ) - 2 * (r : ℝ) - ε),
      ∀ f : ZeroMeanSobolev m, polyOp Pℂ (L_inv f).1.coeff = f.1.coeff ∧
        ∀ (s : ℝ) (u : ZeroMeanSobolev s),
          polyOp Pℂ u.1.coeff = f.1.coeff → u.1.coeff = (L_inv f).1.coeff := by
  let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P; let r := maxRealRootMultiplicity Pℂ
  obtain ⟨C, hC, hbd⟩ := roth_lowerBound_of_irreducible_rat P p hp hP hirr hε
  have hs : m + (p : ℝ) - 2 * (r : ℝ) - ε ≤ m + 2 * (((p : ℝ) - 2 * (r : ℝ) - ε) / 2) := by
    linarith
  exact ⟨invZeroMeanCLMOfBound hC hbd hs, fun f ↦
    ⟨polyOp_invZeroMean_right hC hbd hs f, fun s u hu ↦ polyOp_invZeroMean_unique hC hbd hs f u hu⟩⟩

/-- **Continuous inverse on zero-mean Sobolev spaces**: `L⁻¹ : ZeroMeanSobolev m →L[ℂ]
ZeroMeanSobolev (p / 2 + m - r - ε)`. -/
theorem prop8_inv_continuous (P : MvPolynomial (Fin 2) ℚ) (p : ℕ)
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P
    let r : ℕ := maxRealRootMultiplicity Pℂ
    ∃ L_inv : ZeroMeanSobolev m →L[ℂ] ZeroMeanSobolev ((p : ℝ) / 2 + m - (r : ℝ) - ε),
      ∀ f : ZeroMeanSobolev m, polyOp Pℂ (L_inv f).1.coeff = f.1.coeff ∧
        ∀ (s : ℝ) (u : ZeroMeanSobolev s),
          polyOp Pℂ u.1.coeff = f.1.coeff → u.1.coeff = (L_inv f).1.coeff := by
  let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P
  have hle : (p : ℝ) / 2 + m - (maxRealRootMultiplicity Pℂ : ℝ) - ε ≤
      m + (p : ℝ) - 2 * (maxRealRootMultiplicity Pℂ : ℝ) - ε := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have : (maxRealRootMultiplicity Pℂ : ℝ) ≤ 1 :=
      by exact_mod_cast maxRealRootMultiplicity_le_one_of_irreducible_rat hp hP hirr
    linarith
  obtain ⟨L_sharp, hL_sharp⟩ := prop8_inv_continuous_sharp P p hp hP hirr m hε
  refine ⟨zeroMeanToLower hle ∘L L_sharp, fun f ↦ ?_⟩; obtain ⟨h1, h2⟩ := hL_sharp f
  refine ⟨?_, fun s u hu ↦ ?_⟩
  · change polyOp Pℂ (zeroMeanToLower hle (L_sharp f)).1.coeff = f.1.coeff
    rw [coeff_zeroMeanToLower]; exact h1
  · change u.1.coeff = (zeroMeanToLower hle (L_sharp f)).1.coeff
    rw [coeff_zeroMeanToLower]; exact h2 s u hu

/-- **Continuous inverse on quotient Sobolev spaces**: `L⁻¹ : RealSobolevQuot m →L[ℂ]
RealSobolevQuot (p / 2 + m - r - ε)` inverting `polyOpQuotCLM`. -/
theorem prop8_inv_continuous_quot (P : MvPolynomial (Fin 2) ℚ) (p : ℕ)
    (hp : 2 ≤ p) (hP : P.IsHomogeneous p) (hirr : Irreducible P) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P
    let hPℂ : Pℂ.IsHomogeneous p := hP.map (algebraMap ℚ ℂ)
    let r : ℕ := maxRealRootMultiplicity Pℂ
    let s : ℝ := (p : ℝ) / 2 + m - (r : ℝ) - ε
    have hs_le : s - p ≤ m := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
      dsimp only [s]; linarith [hε, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    ∃ L_inv : RealSobolevQuot m →L[ℂ] RealSobolevQuot s,
      ∀ f : RealSobolev m,
        polyOpQuotCLM Pℂ p hPℂ s (L_inv (Submodule.Quotient.mk f)) =
          Submodule.Quotient.mk (RealSobolev.toLower hs_le f) ∧
        ∀ u : RealSobolev s,
          polyOpQuotCLM Pℂ p hPℂ s (Submodule.Quotient.mk u) =
            Submodule.Quotient.mk (RealSobolev.toLower hs_le f) →
            Submodule.Quotient.mk u = L_inv (Submodule.Quotient.mk f) := by
  let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P; let hPℂ := hP.map (algebraMap ℚ ℂ)
  let r := maxRealRootMultiplicity Pℂ; let s := (p : ℝ) / 2 + m - (r : ℝ) - ε
  have hs_le : s - p ≤ m := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp only [s]; linarith [hε, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨L0, hL0⟩ := prop8_inv_continuous P p hp hP hirr m hε
  let Lq : RealSobolevQuot m →L[ℂ] RealSobolevQuot s :=
    ((realSobolevQuotEquivZeroMean s).symm : ZeroMeanSobolev s →L[ℂ] RealSobolevQuot s) ∘L
      L0 ∘L ((realSobolevQuotEquivZeroMean m) : RealSobolevQuot m →L[ℂ] ZeroMeanSobolev m)
  refine ⟨Lq, fun f ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
  · apply (realSobolevQuotEquivZeroMean (s - p)).injective
    have hLq : (realSobolevQuotEquivZeroMean s) (Lq (Submodule.Quotient.mk f)) =
        L0 (realSobolevQuotEquivZeroMean m (Submodule.Quotient.mk f)) :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rw [realSobolevQuotEquivZeroMean_polyOpQuotCLM, hLq]
    apply Subtype.ext; apply RealSobolev.ext; ext k
    rw [coeff_polyOpZeroMeanCLM, (hL0 (realSobolevQuotEquivZeroMean m (Submodule.Quotient.mk f))).1,
      realSobolevQuotEquivZeroMean_mk_coeff, realSobolevQuotEquivZeroMean_mk_coeff]
    simp [RealSobolev.coeff_toLower]
  · apply (realSobolevQuotEquivZeroMean s).injective
    have hpoly : polyOp Pℂ (realSobolevQuotEquivZeroMean s (Submodule.Quotient.mk u)).1.coeff =
        (realSobolevQuotEquivZeroMean m (Submodule.Quotient.mk f)).1.coeff := by
      have hcongr := congrArg (realSobolevQuotEquivZeroMean (s - p)) hu
      rw [realSobolevQuotEquivZeroMean_polyOpQuotCLM] at hcongr
      ext k
      have hk := congrFun (congrArg (fun x : ZeroMeanSobolev (s - p) ↦ x.1.coeff) hcongr) k
      rw [coeff_polyOpZeroMeanCLM, realSobolevQuotEquivZeroMean_mk_coeff] at hk
      rw [hk, realSobolevQuotEquivZeroMean_mk_coeff]; simp [RealSobolev.coeff_toLower]
    have hcoeff := (hL0 (realSobolevQuotEquivZeroMean m (Submodule.Quotient.mk f))).2 s
      (realSobolevQuotEquivZeroMean s (Submodule.Quotient.mk u)) hpoly
    have hLq : (realSobolevQuotEquivZeroMean s) (Lq (Submodule.Quotient.mk f)) =
        L0 (realSobolevQuotEquivZeroMean m (Submodule.Quotient.mk f)) :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rw [hLq]; exact Subtype.ext (RealSobolev.ext hcoeff)

/-- **Degree-two case via Liouville's theorem**: continuous inverse with `ε = 0`. -/
theorem note2_inv_continuous_deg_two (P : MvPolynomial (Fin 2) ℚ)
    (hP : P.IsHomogeneous 2) (hirr : Irreducible P) (m : ℝ) :
    let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P
    let r : ℕ := maxRealRootMultiplicity Pℂ
    ∃ L_inv : ZeroMeanSobolev m →L[ℂ] ZeroMeanSobolev ((2 : ℝ) / 2 + m - (r : ℝ)),
      ∀ f : ZeroMeanSobolev m, polyOp Pℂ (L_inv f).1.coeff = f.1.coeff ∧
        ∀ (s : ℝ) (u : ZeroMeanSobolev s),
          polyOp Pℂ u.1.coeff = f.1.coeff → u.1.coeff = (L_inv f).1.coeff := by
  let Pℂ := MvPolynomial.map (algebraMap ℚ ℂ) P
  obtain ⟨_, hdeg⟩ := irreducible_slicePolyRat_of_irreducible_rat le_rfl hP hirr
  have hroots : ∀ α : ℝ, IsRealRoot Pℂ α → ∃ C > (0 : ℝ),
      ∀ (p_num : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ (2 : ℝ) ≤ |α - (p_num : ℝ) / q| := by
    intro α hα
    obtain ⟨hα_alg, hα_irr, hdeg_eq⟩ := isRealRoot_irrational_of_irreducible_rat le_rfl hP hirr hα
    obtain ⟨C, hC, hbd⟩ := remark3_liouville_algebraic_bound hα_alg
    refine ⟨C, hC, fun p_num q hq ↦ ?_⟩
    have hne : (p_num : ℝ) / q ≠ α := by
      simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
        (hα_irr.ne_rat (((p_num : ℤ) : ℚ) / (q : ℚ))).symm
    have hbd' := hbd p_num q hq hne; rw [hdeg_eq, hdeg] at hbd'; exact_mod_cast hbd'
  obtain ⟨C, hC, hbd⟩ := lowerBound_of_root_diophantine (hP.map _)
    (eval_one_zero_map_ne_zero le_rfl hP hirr) (by norm_num : (0 : ℝ) ≤ 2) hroots
  have hs : (2 : ℝ) / 2 + m - (maxRealRootMultiplicity Pℂ : ℝ) ≤
      m + 2 * (((2 : ℝ) - (maxRealRootMultiplicity Pℂ : ℝ) * 2) / 2) := by
    have : (maxRealRootMultiplicity Pℂ : ℝ) ≤ 1 :=
      by exact_mod_cast maxRealRootMultiplicity_le_one_of_irreducible_rat le_rfl hP hirr
    linarith
  exact ⟨invZeroMeanCLMOfBound hC hbd hs, fun f ↦
    ⟨polyOp_invZeroMean_right hC hbd hs f, fun s u hu ↦ polyOp_invZeroMean_unique hC hbd hs f u hu⟩⟩

end Proposition8
end Papers.arxiv_2407_01632
end
