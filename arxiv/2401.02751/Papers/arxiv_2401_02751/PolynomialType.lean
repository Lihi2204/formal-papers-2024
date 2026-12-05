module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal, "A convenient
   category to study asymptotic primes and related questions", arXiv:2401.02751,
   https://arxiv.org/abs/2401.02751, DOI: https://doi.org/10.1016/j.jpaa.2025.108071. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Order.WithBot
public import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Functions of Polynomial Type and Discrete Antidifferentiation

This module defines functions `ℕ → ℕ` of polynomial type and dimension-bounded polynomial type,
establishing invariance under index shifts, pointwise addition, and discrete antidifferentiation
needed for the Hilbert–Serre theorem and Theorem 5.2 / Theorem 6.1(3) of `arXiv:2401.02751`.

## Main declarations

* `Papers.«arxiv-2401.02751».IsPolynomialType`,
  `Papers.«arxiv-2401.02751».IsPolynomialTypeOfDimBound`: eventual agreement with a rational
  polynomial (and degree bound `≤ d - 1`).
* `Papers.«arxiv-2401.02751».isPolynomialType_iff`,
  `Papers.«arxiv-2401.02751».isPolynomialTypeOfDimBound_iff`: characterization lemmas.
* `Papers.«arxiv-2401.02751».IsPolynomialType.shift`,
  `Papers.«arxiv-2401.02751».IsPolynomialType.add`,
  `Papers.«arxiv-2401.02751».IsPolynomialType.of_succ_sub`: closure properties.
* `Papers.«arxiv-2401.02751».IsPolynomialTypeOfDimBound.shift`,
  `Papers.«arxiv-2401.02751».IsPolynomialTypeOfDimBound.add`,
  `Papers.«arxiv-2401.02751».IsPolynomialTypeOfDimBound.of_succ_sub`: dimension-bounded closures.
-/

public section

namespace Papers.arxiv_2401_02751

/-- A sequence `f : ℕ → ℕ` is of *polynomial type* if there exist a rational polynomial
`P : Polynomial ℚ` and a threshold `n₀ : ℕ` such that `(f n : ℚ) = P.eval (n : ℚ)` for all
`n ≥ n₀`. -/
def IsPolynomialType (f : ℕ → ℕ) : Prop :=
  ∃ (P : Polynomial ℚ) (n₀ : ℕ), ∀ n ≥ n₀, (f n : ℚ) = P.eval (n : ℚ)

/-- Definitional characterization of `IsPolynomialType`. -/
theorem isPolynomialType_def (f : ℕ → ℕ) :
    IsPolynomialType f = (∃ (P : Polynomial ℚ) (n₀ : ℕ), ∀ n ≥ n₀, (f n : ℚ) = P.eval (n : ℚ)) := by
  rfl

/-- Characterization of `IsPolynomialType`. -/
@[simp]
theorem isPolynomialType_iff (f : ℕ → ℕ) :
    IsPolynomialType f ↔ ∃ (P : Polynomial ℚ) (n₀ : ℕ), ∀ n ≥ n₀, (f n : ℚ) = P.eval (n : ℚ) := by
  rfl

/-- A sequence `f : ℕ → ℕ` is of *polynomial type with dimension bound `d : WithBot ℕ∞`* if there
exist `P : Polynomial ℚ` and `n₀ : ℕ` such that `(f n : ℚ) = P.eval (n : ℚ)` for all `n ≥ n₀` and
every `m : ℕ` with `P.coeff m ≠ 0` satisfies `((m + 1 : ℕ) : WithBot ℕ∞) ≤ d`. -/
def IsPolynomialTypeOfDimBound (d : WithBot ℕ∞) (f : ℕ → ℕ) : Prop :=
  ∃ (P : Polynomial ℚ) (n₀ : ℕ),
    (∀ n ≥ n₀, (f n : ℚ) = P.eval (n : ℚ)) ∧
      ∀ m : ℕ, P.coeff m ≠ 0 → ((m + 1 : ℕ) : WithBot ℕ∞) ≤ d

/-- Definitional characterization of `IsPolynomialTypeOfDimBound`. -/
theorem isPolynomialTypeOfDimBound_def (d : WithBot ℕ∞) (f : ℕ → ℕ) :
    IsPolynomialTypeOfDimBound d f =
      (∃ (P : Polynomial ℚ) (n₀ : ℕ),
        (∀ n ≥ n₀, (f n : ℚ) = P.eval (n : ℚ)) ∧
          ∀ m : ℕ, P.coeff m ≠ 0 → ((m + 1 : ℕ) : WithBot ℕ∞) ≤ d) := by
  rfl

/-- Characterization of `IsPolynomialTypeOfDimBound`. -/
@[simp]
theorem isPolynomialTypeOfDimBound_iff (d : WithBot ℕ∞) (f : ℕ → ℕ) :
    IsPolynomialTypeOfDimBound d f ↔
      ∃ (P : Polynomial ℚ) (n₀ : ℕ),
        (∀ n ≥ n₀, (f n : ℚ) = P.eval (n : ℚ)) ∧
          ∀ m : ℕ, P.coeff m ≠ 0 → ((m + 1 : ℕ) : WithBot ℕ∞) ≤ d := by
  rfl

/-- Forget the dimension bound from `IsPolynomialTypeOfDimBound`. -/
theorem IsPolynomialTypeOfDimBound.isPolynomialType {d : WithBot ℕ∞} {f : ℕ → ℕ}
    (hf : IsPolynomialTypeOfDimBound d f) : IsPolynomialType f := by
  obtain ⟨P, n₀, hP, _⟩ := (isPolynomialTypeOfDimBound_iff d f).mp hf
  exact (isPolynomialType_iff f).mpr ⟨P, n₀, hP⟩

/-- Monotonicity of `IsPolynomialTypeOfDimBound` in the dimension bound `d`. -/
theorem IsPolynomialTypeOfDimBound.mono {d₁ d₂ : WithBot ℕ∞} {f : ℕ → ℕ} (hd : d₁ ≤ d₂)
    (hf : IsPolynomialTypeOfDimBound d₁ f) : IsPolynomialTypeOfDimBound d₂ f := by
  obtain ⟨P, n₀, hP, hdeg⟩ := (isPolynomialTypeOfDimBound_iff d₁ f).mp hf
  exact (isPolynomialTypeOfDimBound_iff d₂ f).mpr ⟨P, n₀, hP, fun m hm ↦ (hdeg m hm).trans hd⟩

/-- An eventually zero sequence is of dimension-bounded polynomial type for every `d`. -/
theorem IsPolynomialTypeOfDimBound.of_eventually_zero (d : WithBot ℕ∞) {f : ℕ → ℕ}
    (hf : ∃ n₀ : ℕ, ∀ n ≥ n₀, f n = 0) : IsPolynomialTypeOfDimBound d f := by
  obtain ⟨n₀, hn₀⟩ := hf
  exact (isPolynomialTypeOfDimBound_iff d f).mpr
    ⟨0, n₀, fun n hn ↦ by simp [hn₀ n hn], fun m hm ↦ by simp at hm⟩

/-- Eventual equality preserves dimension-bounded polynomial type. -/
theorem IsPolynomialTypeOfDimBound.of_eventually_eq {d : WithBot ℕ∞} {f g : ℕ → ℕ}
    (hfg : ∃ n₁ : ℕ, ∀ n ≥ n₁, f n = g n) (hg : IsPolynomialTypeOfDimBound d g) :
    IsPolynomialTypeOfDimBound d f := by
  obtain ⟨n₁, hn₁⟩ := hfg
  obtain ⟨P, n₀, hP, hdeg⟩ := (isPolynomialTypeOfDimBound_iff d g).mp hg
  refine (isPolynomialTypeOfDimBound_iff d f).mpr ⟨P, max n₀ n₁, fun n hn ↦ ?_, hdeg⟩
  rw [hn₁ n ((le_max_right n₀ n₁).trans hn), hP n ((le_max_left n₀ n₁).trans hn)]

/-- Shifting a sequence of polynomial type preserves polynomial type. -/
theorem IsPolynomialType.shift {f : ℕ → ℕ} (k : ℕ)
    (hf : IsPolynomialType (fun n ↦ f (n + k))) : IsPolynomialType f := by
  obtain ⟨P, n₀, hP⟩ := (isPolynomialType_iff _).mp hf
  refine (isPolynomialType_iff f).mpr
    ⟨P.comp (Polynomial.X - Polynomial.C (k : ℚ)), n₀ + k, fun n hn ↦ ?_⟩
  have hsub : n - k + k = n := Nat.sub_add_cancel (by omega)
  have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub (by omega)
  calc (f n : ℚ) = (f (n - k + k) : ℚ) := by rw [hsub]
    _ = P.eval ((n - k : ℕ) : ℚ) := hP (n - k) (by omega)
    _ = (P.comp (Polynomial.X - Polynomial.C (k : ℚ))).eval (n : ℚ) := by
      simp [Polynomial.eval_comp, hcast]

/-- Shifting a sequence of dimension-bounded polynomial type preserves the degree bound. -/
theorem IsPolynomialTypeOfDimBound.shift {d : WithBot ℕ∞} {f : ℕ → ℕ} (k : ℕ)
    (hf : IsPolynomialTypeOfDimBound d (fun n ↦ f (n + k))) :
    IsPolynomialTypeOfDimBound d f := by
  obtain ⟨P, n₀, hP, hdeg⟩ := (isPolynomialTypeOfDimBound_iff d _).mp hf
  let Q : Polynomial ℚ := P.comp (Polynomial.X - Polynomial.C (k : ℚ))
  refine (isPolynomialTypeOfDimBound_iff d f).mpr ⟨Q, n₀ + k, fun n hn ↦ ?_, fun m hm ↦ ?_⟩
  · have hsub : n - k + k = n := Nat.sub_add_cancel (by omega)
    have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub (by omega)
    calc (f n : ℚ) = (f (n - k + k) : ℚ) := by rw [hsub]
      _ = P.eval ((n - k : ℕ) : ℚ) := hP (n - k) (by omega)
      _ = Q.eval (n : ℚ) := by simp [Q, Polynomial.eval_comp, hcast]
  · have hP_ne : P ≠ 0 := by
      rintro rfl
      simp [Q] at hm
    have hm_le_Q : m ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hm
    have hQ_le_P : Q.natDegree ≤ P.natDegree := by
      calc Q.natDegree ≤ P.natDegree * (Polynomial.X - Polynomial.C (k : ℚ)).natDegree :=
            Polynomial.natDegree_comp_le
        _ = P.natDegree * 1 := by rw [Polynomial.natDegree_X_sub_C]
        _ = P.natDegree := mul_one _
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hm_le : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ((P.natDegree + 1 : ℕ) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    exact hm_le.trans (hdeg P.natDegree hlead)

/-- Pointwise sum of two sequences of polynomial type is of polynomial type. -/
theorem IsPolynomialType.add {f g : ℕ → ℕ} (hf : IsPolynomialType f) (hg : IsPolynomialType g) :
    IsPolynomialType (fun n ↦ f n + g n) := by
  obtain ⟨P, n₁, hP⟩ := (isPolynomialType_iff f).mp hf
  obtain ⟨Q, n₂, hQ⟩ := (isPolynomialType_iff g).mp hg
  refine (isPolynomialType_iff _).mpr ⟨P + Q, max n₁ n₂, fun n hn ↦ ?_⟩
  simp [hP n ((le_max_left n₁ n₂).trans hn), hQ n ((le_max_right n₁ n₂).trans hn)]

/-- Pointwise sum of two sequences of dimension-bounded polynomial type is dimension-bounded. -/
theorem IsPolynomialTypeOfDimBound.add {d : WithBot ℕ∞} {f g : ℕ → ℕ}
    (hf : IsPolynomialTypeOfDimBound d f) (hg : IsPolynomialTypeOfDimBound d g) :
    IsPolynomialTypeOfDimBound d (fun n ↦ f n + g n) := by
  obtain ⟨P, n₁, hP, hdegP⟩ := (isPolynomialTypeOfDimBound_iff d f).mp hf
  obtain ⟨Q, n₂, hQ, hdegQ⟩ := (isPolynomialTypeOfDimBound_iff d g).mp hg
  refine (isPolynomialTypeOfDimBound_iff d _).mpr ⟨P + Q, max n₁ n₂, fun n hn ↦ ?_, fun m hm ↦ ?_⟩
  · simp [hP n ((le_max_left n₁ n₂).trans hn), hQ n ((le_max_right n₁ n₂).trans hn)]
  · rw [Polynomial.coeff_add] at hm
    by_cases hPm : P.coeff m = 0
    · rw [hPm, zero_add] at hm
      exact hdegQ m hm
    · exact hdegP m hPm

private lemma preHilbertPoly_eval_succ_sub (m n : ℕ) :
    (Polynomial.preHilbertPoly ℚ (m + 1) 1).eval ((n + 1 : ℕ) : ℚ) -
      (Polynomial.preHilbertPoly ℚ (m + 1) 1).eval (n : ℚ) =
      (Polynomial.preHilbertPoly ℚ m 0).eval (n : ℚ) := by
  rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (m + 1) (by omega),
    Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (m + 1) (by omega),
    Polynomial.preHilbertPoly_eq_choose_add_sub ℚ m (Nat.zero_le _)]
  simp only [Nat.sub_zero]
  have h1 : n + 1 + (m + 1) - 1 = n + m + 1 := by omega
  have h2 : n + (m + 1) - 1 = n + m := by omega
  have hcho : (n + m + 1).choose (m + 1) = (n + m).choose m + (n + m).choose (m + 1) :=
    Nat.choose_succ_succ (n + m) m
  rw [h1, h2, hcho, Nat.cast_add, add_sub_cancel_right]

private lemma exists_poly_antideriv :
    ∀ (k : ℕ) (Q : Polynomial ℚ), Q.natDegree ≤ k →
      ∃ R : Polynomial ℚ, R.natDegree ≤ k + 1 ∧
        ∀ n : ℕ, R.eval ((n + 1 : ℕ) : ℚ) - R.eval (n : ℚ) = Q.eval (n : ℚ)
  | 0, Q, hQ => by
    refine ⟨(Q.coeff 0) • Polynomial.preHilbertPoly ℚ 1 1, ?_, fun n ↦ ?_⟩
    · calc ((Q.coeff 0) • Polynomial.preHilbertPoly ℚ 1 1).natDegree
          ≤ (Polynomial.preHilbertPoly ℚ 1 1).natDegree := Polynomial.natDegree_smul_le _ _
        _ = 1 := Polynomial.natDegree_preHilbertPoly ℚ 1 1
    · have hQ0 : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQ
      have h1 := preHilbertPoly_eval_succ_sub 0 n
      have h0 : (Polynomial.preHilbertPoly ℚ 0 0).eval (n : ℚ) = 1 := by
        rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ 0 (Nat.zero_le _)]
        simp
      rw [h0] at h1
      calc ((Q.coeff 0) • Polynomial.preHilbertPoly ℚ 1 1).eval ((n + 1 : ℕ) : ℚ) -
            ((Q.coeff 0) • Polynomial.preHilbertPoly ℚ 1 1).eval (n : ℚ)
          = Q.coeff 0 * ((Polynomial.preHilbertPoly ℚ 1 1).eval ((n + 1 : ℕ) : ℚ) -
              (Polynomial.preHilbertPoly ℚ 1 1).eval (n : ℚ)) := by
            simp only [Polynomial.eval_smul, smul_eq_mul]; ring
        _ = Q.eval (n : ℚ) := by rw [h1, mul_one]; conv_rhs => rw [hQ0]; simp
  | k + 1, Q, hQ => by
    let a : ℚ := Q.coeff (k + 1) * (((k + 1).factorial : ℕ) : ℚ)
    let Q' : Polynomial ℚ := Q - a • Polynomial.preHilbertPoly ℚ (k + 1) 0
    have hfac_ne : (((k + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have hcoeff_k1 : Q'.coeff (k + 1) = 0 := by
      simp only [Q', a, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_preHilbertPoly_self, smul_eq_mul]
      rw [mul_assoc, mul_inv_cancel₀ hfac_ne, mul_one, sub_self]
    have hQ'_deg : Q'.natDegree ≤ k := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rcases eq_or_ne m (k + 1) with rfl | hne
      · exact hcoeff_k1
      · have hm_gt : k + 1 < m := by omega
        have h1 : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hm_gt)
        have h2 : (Polynomial.preHilbertPoly ℚ (k + 1) 0).coeff m = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [Polynomial.natDegree_preHilbertPoly]
          exact hm_gt
        simp [Q', h1, h2]
    obtain ⟨R', hR'_deg, hR'_diff⟩ := exists_poly_antideriv k Q' hQ'_deg
    refine ⟨R' + a • Polynomial.preHilbertPoly ℚ (k + 2) 1, ?_, fun n ↦ ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (hR'_deg.trans (by omega)) ?_)
      calc (a • Polynomial.preHilbertPoly ℚ (k + 2) 1).natDegree
          ≤ (Polynomial.preHilbertPoly ℚ (k + 2) 1).natDegree := Polynomial.natDegree_smul_le _ _
        _ = k + 2 := Polynomial.natDegree_preHilbertPoly ℚ (k + 2) 1
    · have hsub := preHilbertPoly_eval_succ_sub (k + 1) n
      calc (R' + a • Polynomial.preHilbertPoly ℚ (k + 2) 1).eval ((n + 1 : ℕ) : ℚ) -
            (R' + a • Polynomial.preHilbertPoly ℚ (k + 2) 1).eval (n : ℚ)
          = (R'.eval ((n + 1 : ℕ) : ℚ) - R'.eval (n : ℚ)) +
              a * ((Polynomial.preHilbertPoly ℚ (k + 2) 1).eval ((n + 1 : ℕ) : ℚ) -
                (Polynomial.preHilbertPoly ℚ (k + 2) 1).eval (n : ℚ)) := by
            simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]; ring
        _ = Q'.eval (n : ℚ) + a * (Polynomial.preHilbertPoly ℚ (k + 1) 0).eval (n : ℚ) := by
            rw [hR'_diff, hsub]
        _ = Q.eval (n : ℚ) := by
            simp only [Q', Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul]; ring

/-- **Discrete antidifferentiation with dimension bound.** If `Q : Polynomial ℚ` satisfies
`(f (n + 1) : ℚ) - (f n : ℚ) = Q.eval (n : ℚ)` for all `n ≥ n₀` and every nonzero coefficient of
`Q` has degree `< d` (in the sense `m + 1 ≤ d`) with `0 ≤ d`, then `f` is of polynomial type with
dimension bound `d + 1`. -/
theorem IsPolynomialTypeOfDimBound.of_succ_sub {d : WithBot ℕ∞} (hd : 0 ≤ d) {f : ℕ → ℕ}
    {Q : Polynomial ℚ} {n₀ : ℕ}
    (hdiff : ∀ n ≥ n₀, (f (n + 1) : ℚ) - (f n : ℚ) = Q.eval (n : ℚ))
    (hdeg : ∀ m : ℕ, Q.coeff m ≠ 0 → ((m + 1 : ℕ) : WithBot ℕ∞) ≤ d) :
    IsPolynomialTypeOfDimBound (d + 1) f := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    refine (isPolynomialTypeOfDimBound_iff (d + 1) f).mpr
      ⟨Polynomial.C (f n₀ : ℚ), n₀, fun n hn ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hdiff (n₀ + t) (by omega)
        simp only [Polynomial.eval_zero, sub_eq_zero] at hstep
        simp only [Polynomial.eval_C] at ih ⊢
        rw [← Nat.add_assoc, hstep, ih (by omega)]
    · by_cases hm0 : m = 0
      · subst hm0
        calc ((0 + 1 : ℕ) : WithBot ℕ∞) = 0 + 1 := by simp
          _ ≤ d + 1 := add_le_add_left hd 1
      · simp [hm0] at hm
  · obtain ⟨R, hR_deg, hR_diff⟩ := exists_poly_antideriv Q.natDegree Q le_rfl
    let c₀ : ℚ := (f n₀ : ℚ) - R.eval (n₀ : ℚ)
    let P : Polynomial ℚ := R + Polynomial.C c₀
    refine (isPolynomialTypeOfDimBound_iff (d + 1) f).mpr ⟨P, n₀, fun n hn ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction t with
      | zero => simp [P, c₀]
      | succ t ih =>
        have hstep := hdiff (n₀ + t) (by omega)
        have hRstep := hR_diff (n₀ + t)
        have hih := ih (by omega)
        simp only [P, Polynomial.eval_add, Polynomial.eval_C] at hih ⊢
        rw [← Nat.add_assoc]
        linarith
    · have hm_le_P : m ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hm
      have hP_le : P.natDegree ≤ Q.natDegree + 1 := by
        calc P.natDegree ≤ max R.natDegree (Polynomial.C c₀).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ Q.natDegree + 1 := by simp [hR_deg]
      have hlead : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      have hQ_bound : ((Q.natDegree + 1 : ℕ) : WithBot ℕ∞) ≤ d := hdeg Q.natDegree hlead
      have hm_le : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ((Q.natDegree + 1 : ℕ) : WithBot ℕ∞) + 1 := by
        have h1 : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ((Q.natDegree + 1 + 1 : ℕ) : WithBot ℕ∞) :=
          WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
        simpa [Nat.cast_add] using h1
      exact hm_le.trans (add_le_add_left hQ_bound 1)

/-- **Discrete antidifferentiation.** If `Q : Polynomial ℚ` satisfies
`(f (n + 1) : ℚ) - (f n : ℚ) = Q.eval (n : ℚ)` for all `n ≥ n₀`, then `f` is of polynomial
type. -/
theorem IsPolynomialType.of_succ_sub {f : ℕ → ℕ} {Q : Polynomial ℚ} {n₀ : ℕ}
    (hdiff : ∀ n ≥ n₀, (f (n + 1) : ℚ) - (f n : ℚ) = Q.eval (n : ℚ)) :
    IsPolynomialType f :=
  (IsPolynomialTypeOfDimBound.of_succ_sub (d := ⊤) le_top hdiff fun _ _ ↦ le_top).isPolynomialType

end Papers.arxiv_2401_02751
