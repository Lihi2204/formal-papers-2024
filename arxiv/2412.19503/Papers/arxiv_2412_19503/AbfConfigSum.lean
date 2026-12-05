module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v2), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19503.BitSequenceCrystal
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Relation to Andrews–Baxter–Forrester Configuration Sums

Formalization of Appendix C (`\label{secC}`, lines 1819–1916) of Taichiro Takagi, *A polynomial
bosonic form of statistical configuration sums and the odd/even minimal excludant in integer
partitions* (`arXiv:2412.19503v2`, `takagi2024_2_revised_eps.tex`). In `R[T;T⁻¹]`, `T 1`, `T 2`,
and `T 4` represent $q^{1/4}$, $q^{1/2}$, and $q$; polynomial forms in `R[X]` ($X = q^{1/2}$) are
also provided for $Z^{\nearrow}_{L,s}$ and $Z^{\searrow}_{L,s}$.

## Main declarations

- `abfF`, `abfX`, `abfX_regimeII_stabilizes`, `abfX_spec_up`, `abfX_spec_down`: ABF regime-II sums
  $f_m(a,b,c)$, $x_m(a,b,c)$, $r \to \infty$, and `\eqref{eq:2025jun16_1}`–`\eqref{eq:2025jun16_2}`.
- `localHAbf`, `abfEnergy`, `abfZUp`, `abfZDown`, `abfZUp_rec`, `abfZDown_rec`,
  `abfZUp_eq_sub_intQBinom`, `abfZDown_eq_sub_intQBinom`: $H_{\mathrm{ABF}}$, $E_{\mathrm{ABF}}$,
  $Z^{\nearrow}_{L,s}$, $Z^{\searrow}_{L,s}$, coupled recursions, and `\eqref{eq:2025jun16_4}`.
- `abfExtendUp`, `localMaxPos`, `localMinPos`, `alphaPos`, `betaPos`, `sum_betaPos_sub_alphaPos_eq`,
  `abfEnergy_add_boundary_eq_bitEnergy_add_half`, `abfZUp_eq_mul_bitZEps`: local extrema of
  $S(\eta^{\nearrow})$, $\sum_{k=1}^p (\beta_k - \alpha_k) = s$, and
  $Z^{\nearrow}_{L,s}(q) = q^{s/2} Z^{(0)}_{L,s}(q)$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v2`, Appendix C):
  lines 1820–1851 (`abfF`, `abfX`, `abfX_spec_up`, `abfX_spec_down`); lines 1856–1889 (`localHAbf`,
  `abfEnergy`, `abfZUp`, `abfZDown`, `abfZUp_eq_sub_intQBinom`, `abfZDown_eq_sub_intQBinom`);
  lines 1890–1915 (`abfExtendUp`, `alphaPos_lt_betaPos`, `sum_betaPos_sub_alphaPos_eq`,
  `abfZUp_eq_mul_bitZEps`).

## Formalization Notes

- Appendix C (`\eqref{eq:2025jun16_4}`, lines 1870–1884) omits repeating $2s \le L$ (from
  $b = L + 1 - 2s \ge 1$). For $2s > L$, $\mathcal{H}^{(0)}(L, s) = \emptyset$, giving
  counterexamples at $(1, 1)$ and $(2, 2)$ (`abfZ_domain_counterexamples`); sharp domains are
  $2s \le L + 1$ (`abfZUp_eq_sub_intQBinom`) and $2s \le L$ (`abfZUp_rec`, `abfZDown_rec`,
  `abfZDown_eq_sub_intQBinom`).
-/

public section
namespace Papers.arxiv_2412_19503
open QAnalogue
open scoped Finset Polynomial LaurentPolynomial
/-! ### 1. Andrews–Baxter–Forrester Regime-II Sums $f_m(a,b,c)$ and $x_m(a,b,c)$ -/
section AbfRegimeII
/-- Quarter-integer $q$-exponent $4(r\lambda^2 - a\lambda) + (b + 1 - c)(2r\lambda + b - a)$. -/
def abfFExp (r : ℕ) (a b c lam : ℤ) : ℤ :=
  4 * ((r : ℤ) * lam ^ 2 - a * lam) + (b + 1 - c) * (2 * (r : ℤ) * lam + b - a)
theorem abfFExp_def (r : ℕ) (a b c lam : ℤ) : abfFExp r a b c lam =
    4 * ((r : ℤ) * lam ^ 2 - a * lam) + (b + 1 - c) * (2 * (r : ℤ) * lam + b - a) := by rfl
@[simp, grind =] theorem abfFExp_zero (r : ℕ) (a b c : ℤ) :
    abfFExp r a b c 0 = (b + 1 - c) * (b - a) := by simp [abfFExp_def]
/-- Individual $\lambda$-summand of $f_m(a, b, c)$ in `R[T;T⁻¹]` (`T 1 = q^{1/4}`, `T 4 = q`). -/
noncomputable def abfFTerm (R : Type*) [Semiring R] (r m : ℕ) (a b c lam : ℤ) : R[T;T⁻¹] :=
  if ((m : ℤ) + a - b) % 2 = 0 then LaurentPolynomial.T (abfFExp r a b c lam) *
    intQBinom (LaurentPolynomial.T 4) m (((m : ℤ) + a - b) / 2 - (r : ℤ) * lam) else 0
theorem abfFTerm_def (R : Type*) [Semiring R] (r m : ℕ) (a b c lam : ℤ) :
    abfFTerm R r m a b c lam = if ((m : ℤ) + a - b) % 2 = 0 then
      LaurentPolynomial.T (abfFExp r a b c lam) *
        intQBinom (LaurentPolynomial.T 4) m (((m : ℤ) + a - b) / 2 - (r : ℤ) * lam) else 0 := by
  rfl
private lemma abfFTerm_of_even (R : Type*) [Semiring R] {r m : ℕ} {a b c : ℤ}
    (hpar : ((m : ℤ) + a - b) % 2 = 0) (lam : ℤ) : abfFTerm R r m a b c lam =
      LaurentPolynomial.T (abfFExp r a b c lam) *
        intQBinom (LaurentPolynomial.T 4) m (((m : ℤ) + a - b) / 2 - (r : ℤ) * lam) := by
  simp [abfFTerm_def, hpar]
private lemma abfFTerm_eq_zero_outside_Icc {R : Type*} [Semiring R] {r m : ℕ} (hr : 1 ≤ r)
    (a b c : ℤ) {lam : ℤ} (hlam : lam ∉ Finset.Icc (-((((m : ℤ) + a - b) / 2).natAbs + m : ℤ))
      ((((m : ℤ) + a - b) / 2).natAbs + m)) : abfFTerm R r m a b c lam = 0 := by
  rw [abfFTerm_def]; split_ifs with hpar
  · set k : ℤ := ((m : ℤ) + a - b) / 2; set B : ℤ := (k.natAbs : ℤ) + m
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hlam
    have : -B ≤ k - m ∧ k ≤ B := by have := Int.abs_eq_natAbs k; omega
    rcases hlam with hlt | hgt
    · have : (r : ℤ) * lam < -B := by nlinarith
      rw [intQBinom_eq_zero_of_lt _ (by omega), mul_zero]
    · have : B < (r : ℤ) * lam := by nlinarith
      rw [intQBinom_of_neg _ _ (by omega), mul_zero]
  · rfl
theorem hasFiniteSupport_abfFTerm (R : Type*) [Semiring R] {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    (a b c : ℤ) : (abfFTerm R r m a b c).HasFiniteSupport :=
  (Finset.Icc (-((((m : ℤ) + a - b) / 2).natAbs + m : ℤ))
    ((((m : ℤ) + a - b) / 2).natAbs + m)).finite_toSet.subset fun _ hmem ↦ by
    by_contra hnot; exact hmem (abfFTerm_eq_zero_outside_Icc hr a b c hnot)
/-- Andrews–Baxter–Forrester regime-II configuration sum $f_m(a, b, c)$ in `R[T;T⁻¹]`. -/
noncomputable def abfF (R : Type*) [Semiring R] (r m : ℕ) (a b c : ℤ) : R[T;T⁻¹] :=
  ∑ᶠ lam : ℤ, abfFTerm R r m a b c lam
theorem abfF_def (R : Type*) [Semiring R] (r m : ℕ) (a b c : ℤ) :
    abfF R r m a b c = ∑ᶠ lam : ℤ, abfFTerm R r m a b c lam := by rfl
theorem abfF_eq_sum_Icc (R : Type*) [Semiring R] {r : ℕ} (hr : 1 ≤ r) (m : ℕ) (a b c : ℤ) :
    abfF R r m a b c = ∑ lam ∈ Finset.Icc (-((((m : ℤ) + a - b) / 2).natAbs + m : ℤ))
      ((((m : ℤ) + a - b) / 2).natAbs + m), abfFTerm R r m a b c lam :=
  finsum_eq_sum_of_support_subset _ fun _ hmem ↦ by
    by_contra hnot; exact hmem (abfFTerm_eq_zero_outside_Icc hr a b c hnot)
theorem abfFTerm_eq_zero_of_ne_zero (R : Type*) [Semiring R] {r m : ℕ} {a b c lam : ℤ}
    (hpar : ((m : ℤ) + a - b) % 2 = 0) (hr : m + (a - b).natAbs < 2 * r) (hlam : lam ≠ 0) :
    abfFTerm R r m a b c lam = 0 := by
  rw [abfFTerm_of_even R hpar]; set k : ℤ := ((m : ℤ) + a - b) / 2
  have : k < r ∧ (m : ℤ) < k + r := by omega
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · have : (r : ℤ) * lam ≤ -(r : ℤ) := by nlinarith
    rw [intQBinom_eq_zero_of_lt _ (by omega), mul_zero]
  · have : (r : ℤ) ≤ (r : ℤ) * lam := by nlinarith
    rw [intQBinom_of_neg _ _ (by omega), mul_zero]
theorem abfF_eq_zero_term (R : Type*) [Semiring R] {r m : ℕ} {a b c : ℤ}
    (hpar : ((m : ℤ) + a - b) % 2 = 0) (hr : m + (a - b).natAbs < 2 * r) : abfF R r m a b c =
      LaurentPolynomial.T ((b + 1 - c) * (b - a)) *
        intQBinom (LaurentPolynomial.T 4) m (((m : ℤ) + a - b) / 2) := by
  rw [abfF_def, finsum_eq_sum_of_support_subset _ (s := {0})]; · simp [abfFTerm_of_even R hpar]
  · intro lam hmem; simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hne; exact hmem (abfFTerm_eq_zero_of_ne_zero R hpar hr hne)
/-- Andrews–Baxter–Forrester regime-II configuration sum $x_m(a, b, c)$ in `R[T;T⁻¹]`. -/
noncomputable def abfX (R : Type*) [Ring R] (r m : ℕ) (a b c : ℤ) : R[T;T⁻¹] :=
  LaurentPolynomial.T ((m : ℤ) + a - b) * (abfF R r m a b c - abfF R r m (-a) b c)
theorem abfX_def (R : Type*) [Ring R] (r m : ℕ) (a b c : ℤ) : abfX R r m a b c =
    LaurentPolynomial.T ((m : ℤ) + a - b) * (abfF R r m a b c - abfF R r m (-a) b c) := by rfl
theorem abfX_eq_of_lt_two_mul (R : Type*) [Ring R] {r m : ℕ} {a b c : ℤ}
    (hpar : ((m : ℤ) + a - b) % 2 = 0) (hr : m + a.natAbs + b.natAbs < 2 * r) :
    abfX R r m a b c = LaurentPolynomial.T ((m : ℤ) + a - b) *
      (LaurentPolynomial.T ((b + 1 - c) * (b - a)) *
          intQBinom (LaurentPolynomial.T 4) m (((m : ℤ) + a - b) / 2) -
        LaurentPolynomial.T ((b + 1 - c) * (b + a)) *
          intQBinom (LaurentPolynomial.T 4) m (((m : ℤ) - a - b) / 2)) := by
  rw [abfX_def, abfF_eq_zero_term R hpar (by omega), abfF_eq_zero_term R (by omega) (by omega),
    show (m : ℤ) + -a - b = (m : ℤ) - a - b by ring, show b - -a = b + a by ring]
theorem abfX_regimeII_stabilizes (R : Type*) [Ring R] (m : ℕ) {a b c : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcb : c = b + 1 ∨ c = b - 1)
    (hpar : ((m : ℤ) + a - b) % 2 = 0) {r : ℕ} (hr : max 3 (m + a.natAbs + b.natAbs + 1) ≤ r) :
    (3 ≤ r ∧ 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r ∧ 1 ≤ c ∧ c ≤ r) ∧ abfX R r m a b c =
      LaurentPolynomial.T ((m : ℤ) + a - b) *
        (LaurentPolynomial.T ((b + 1 - c) * (b - a)) *
            intQBinom (LaurentPolynomial.T 4) m (((m : ℤ) + a - b) / 2) -
          LaurentPolynomial.T ((b + 1 - c) * (b + a)) *
            intQBinom (LaurentPolynomial.T 4) m (((m : ℤ) - a - b) / 2)) :=
  ⟨⟨by omega, ha, by omega, hb, by omega, hc, by omega⟩, abfX_eq_of_lt_two_mul R hpar (by omega)⟩
theorem abfX_spec_up (R : Type*) [Ring R] {L s r : ℕ} (hr : max s (L + 1 - s) < r) :
    abfX R r L 1 ((L : ℤ) + 1 - 2 * s) ((L : ℤ) + 2 - 2 * s) = LaurentPolynomial.T (2 * (s : ℤ)) *
      (intQBinom (LaurentPolynomial.T 4) L (s : ℤ) -
        intQBinom (LaurentPolynomial.T 4) L ((s : ℤ) - 1)) := by
  set b : ℤ := (L : ℤ) + 1 - 2 * s
  rw [abfX_eq_of_lt_two_mul R (by omega) (by omega), show ((L : ℤ) + 1 - b) / 2 = s by omega,
    show ((L : ℤ) - 1 - b) / 2 = (s : ℤ) - 1 by omega, show (L : ℤ) + 1 - b = 2 * s by omega,
    show b + 1 - ((L : ℤ) + 2 - 2 * s) = 0 by omega]; simp
theorem abfX_spec_down (R : Type*) [Ring R] {L s r : ℕ} (hr : max s (L + 1 - s) < r) :
    abfX R r L 1 ((L : ℤ) + 1 - 2 * s) ((L : ℤ) - 2 * s) =
      LaurentPolynomial.T (2 * ((L : ℤ) - s)) * (intQBinom (LaurentPolynomial.T 4) L (s : ℤ) -
        LaurentPolynomial.T 4 * intQBinom (LaurentPolynomial.T 4) L ((s : ℤ) - 1)) := by
  set b : ℤ := (L : ℤ) + 1 - 2 * s
  rw [abfX_eq_of_lt_two_mul R (by omega) (by omega), show ((L : ℤ) + 1 - b) / 2 = s by omega,
    show ((L : ℤ) - 1 - b) / 2 = (s : ℤ) - 1 by omega, show (L : ℤ) + 1 - b = 2 * s by omega,
    show (b + 1 - ((L : ℤ) - 2 * s)) * (b - 1) = 2 * ((L : ℤ) - 2 * s) by omega,
    show (b + 1 - ((L : ℤ) - 2 * s)) * (b + 1) = 2 * ((L : ℤ) - 2 * s) + 4 by omega,
    mul_sub, ← mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← LaurentPolynomial.T_add,
    show 2 * (s : ℤ) + 2 * ((L : ℤ) - 2 * s) = 2 * ((L : ℤ) - s) by ring,
    show 2 * (s : ℤ) + (2 * ((L : ℤ) - 2 * s) + 4) = 2 * ((L : ℤ) - s) + 4 by ring,
    LaurentPolynomial.T_add, mul_assoc, ← mul_sub]
end AbfRegimeII
/-! ### 2. ABF Energy $H_{\mathrm{ABF}}$, $E_{\mathrm{ABF}}$, and Partition Functions -/
section AbfEnergyAndPartitionFunctions
/-- Doubled local ABF energy $2 H_{\mathrm{ABF}} : \{0, 1\}^2 \to \{0, 1\}$. -/
def twoLocalHAbf (a b : Bool) : ℕ := if a != b then 1 else 0
theorem twoLocalHAbf_def (a b : Bool) : twoLocalHAbf a b = if a != b then 1 else 0 := by rfl
@[simp, grind =] theorem twoLocalHAbf_self (a : Bool) : twoLocalHAbf a a = 0 := by
  cases a <;> decide
@[simp, grind =] theorem twoLocalHAbf_false_true : twoLocalHAbf false true = 1 := by decide
@[simp, grind =] theorem twoLocalHAbf_true_false : twoLocalHAbf true false = 1 := by decide
/-- Local ABF energy $H_{\mathrm{ABF}} : \{0, 1\}^2 \to \mathbb{Q}$ (`1 / 2` off the diagonal). -/
def localHAbf (a b : Bool) : ℚ := (twoLocalHAbf a b : ℚ) / 2
theorem localHAbf_def (a b : Bool) : localHAbf a b = (twoLocalHAbf a b : ℚ) / 2 := by rfl
@[simp] theorem localHAbf_self (a : Bool) : localHAbf a a = 0 := by simp [localHAbf_def]
@[simp] theorem localHAbf_false_true : localHAbf false true = 1 / 2 := by simp [localHAbf_def]
@[simp] theorem localHAbf_true_false : localHAbf true false = 1 / 2 := by simp [localHAbf_def]
/-- Doubled ABF energy $2 E_{\mathrm{ABF}}(\eta) = \sum_{j=1}^{L-1} j \cdot 2 H_{\mathrm{ABF}}$. -/
def twoAbfEnergy {L : ℕ} (η : Fin L → Bool) : ℕ :=
  ∑ j : Fin (L - 1), (j.1 + 1) * twoLocalHAbf (η ⟨j.1, by omega⟩) (η ⟨j.1 + 1, by omega⟩)
theorem twoAbfEnergy_def {L : ℕ} (η : Fin L → Bool) : twoAbfEnergy η = ∑ j : Fin (L - 1),
    (j.1 + 1) * twoLocalHAbf (η ⟨j.1, by omega⟩) (η ⟨j.1 + 1, by omega⟩) := by rfl
@[simp] theorem twoAbfEnergy_const (L : ℕ) (b : Bool) :
    twoAbfEnergy (fun _ : Fin L ↦ b) = 0 := by simp [twoAbfEnergy_def]
/-- Rational ABF energy $E_{\mathrm{ABF}}(\eta) = (2 E_{\mathrm{ABF}}(\eta)) / 2$. -/
def abfEnergy {L : ℕ} (η : Fin L → Bool) : ℚ := (twoAbfEnergy η : ℚ) / 2
theorem abfEnergy_def {L : ℕ} (η : Fin L → Bool) : abfEnergy η = (twoAbfEnergy η : ℚ) / 2 := by rfl
theorem abfEnergy_eq_sum {L : ℕ} (η : Fin L → Bool) : abfEnergy η = ∑ j : Fin (L - 1),
    ((j.1 + 1 : ℕ) : ℚ) * localHAbf (η ⟨j.1, by omega⟩) (η ⟨j.1 + 1, by omega⟩) := by
  have h : (twoAbfEnergy η : ℚ) = (∑ j : Fin (L - 1), ((j.1 + 1 : ℕ) : ℚ) *
      localHAbf (η ⟨j.1, by omega⟩) (η ⟨j.1 + 1, by omega⟩)) * 2 := by
    rw [twoAbfEnergy_def, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [localHAbf_def]; push_cast; ring
  rw [abfEnergy_def, h, mul_div_cancel_right₀ _ two_ne_zero]
/-- Doubled boundary term $2 L H_{\mathrm{ABF}}(\eta_L, b)$ (`0` when `L = 0`). -/
def twoAbfBoundaryTerm {L : ℕ} (η : Fin L → Bool) (b : Bool) : ℕ :=
  if hL : 0 < L then L * twoLocalHAbf (η ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) b else 0
theorem twoAbfBoundaryTerm_def {L : ℕ} (η : Fin L → Bool) (b : Bool) : twoAbfBoundaryTerm η b =
    if hL : 0 < L then L * twoLocalHAbf (η ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) b else 0 := by rfl
private lemma twoAbfBoundaryTerm_succ {L : ℕ} (η : Fin (L + 1) → Bool) (b : Bool) :
    twoAbfBoundaryTerm η b = (L + 1) * twoLocalHAbf (η (Fin.last L)) b := by
  simp [twoAbfBoundaryTerm_def, Fin.last]
/-- Rational boundary term $L H_{\mathrm{ABF}}(\eta_L, b)$ (`0` when `L = 0`). -/
def abfBoundaryTerm {L : ℕ} (η : Fin L → Bool) (b : Bool) : ℚ :=
  if hL : 0 < L then (L : ℚ) * localHAbf (η ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) b else 0
theorem abfBoundaryTerm_eq_div {L : ℕ} (η : Fin L → Bool) (b : Bool) :
    abfBoundaryTerm η b = (twoAbfBoundaryTerm η b : ℚ) / 2 := by
  unfold abfBoundaryTerm; rw [twoAbfBoundaryTerm_def]
  split_ifs <;> simp [localHAbf_def, mul_div_assoc]
theorem twoAbfEnergy_snoc {L : ℕ} (η : Fin L → Bool) (b : Bool) :
    twoAbfEnergy (Fin.snoc (α := fun _ ↦ Bool) η b) = twoAbfEnergy η + twoAbfBoundaryTerm η b := by
  cases L with
  | zero => simp [twoAbfEnergy_def, twoAbfBoundaryTerm_def]
  | succ m =>
    rw [twoAbfBoundaryTerm_succ]
    change (∑ j : Fin (m + 1), (j.1 + 1) * twoLocalHAbf (Fin.snoc (α := fun _ ↦ Bool) η b
      j.castSucc) (Fin.snoc (α := fun _ ↦ Bool) η b j.succ)) = _
    rw [Fin.sum_univ_castSucc]; congr 1
    · rw [twoAbfEnergy_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc,
        show j.castSucc.castSucc = (⟨j.1, by omega⟩ : Fin (m + 1)).castSucc from Fin.ext (by simp),
        show j.castSucc.succ = (⟨j.1 + 1, by omega⟩ : Fin (m + 1)).castSucc from Fin.ext (by simp),
        Fin.snoc_castSucc, Fin.snoc_castSucc]
    · rw [Fin.val_last, Fin.snoc_castSucc,
        show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp), Fin.snoc_last]
/-- Polynomial ABF configuration sum $Z^{\nearrow}_{L,s}$ in $u = q^{1/2}$ (`Polynomial.X`). -/
noncomputable def abfZUpPoly (R : Type*) [Semiring R] (L s : ℕ) : R[X] :=
  ∑ η : BitSeqEps L s 0, Polynomial.X ^ (twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 false)
theorem abfZUpPoly_def (R : Type*) [Semiring R] (L s : ℕ) :
    abfZUpPoly R L s = ∑ η : BitSeqEps L s 0,
      Polynomial.X ^ (twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 false) := by rfl
theorem map_abfZUpPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (L s : ℕ) :
    (abfZUpPoly R L s).map f = abfZUpPoly S L s := by simp [abfZUpPoly_def, Polynomial.map_sum]
/-- Polynomial ABF configuration sum $Z^{\searrow}_{L,s}$ in $u = q^{1/2}$ (`Polynomial.X`). -/
noncomputable def abfZDownPoly (R : Type*) [Semiring R] (L s : ℕ) : R[X] :=
  ∑ η : BitSeqEps L s 0, Polynomial.X ^ (twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 true)
theorem abfZDownPoly_def (R : Type*) [Semiring R] (L s : ℕ) :
    abfZDownPoly R L s = ∑ η : BitSeqEps L s 0,
      Polynomial.X ^ (twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 true) := by rfl
theorem map_abfZDownPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (L s : ℕ) :
    (abfZDownPoly R L s).map f = abfZDownPoly S L s := by
  simp [abfZDownPoly_def, Polynomial.map_sum]
/-- ABF configuration sum $Z^{\nearrow}_{L,s}(q)$ in `R[T;T⁻¹]` (`T 2 = q^{1/2}`). -/
noncomputable def abfZUp (R : Type*) [Semiring R] (L s : ℕ) : R[T;T⁻¹] := ∑ η : BitSeqEps L s 0,
  LaurentPolynomial.T (2 * ((twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 false : ℕ) : ℤ))
theorem abfZUp_def (R : Type*) [Semiring R] (L s : ℕ) : abfZUp R L s = ∑ η : BitSeqEps L s 0,
    LaurentPolynomial.T (2 * ((twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 false : ℕ) : ℤ)) := by
  rfl
/-- ABF configuration sum $Z^{\searrow}_{L,s}(q)$ in `R[T;T⁻¹]` (`T 2 = q^{1/2}`). -/
noncomputable def abfZDown (R : Type*) [Semiring R] (L s : ℕ) : R[T;T⁻¹] := ∑ η : BitSeqEps L s 0,
  LaurentPolynomial.T (2 * ((twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 true : ℕ) : ℤ))
theorem abfZDown_def (R : Type*) [Semiring R] (L s : ℕ) : abfZDown R L s = ∑ η : BitSeqEps L s 0,
    LaurentPolynomial.T (2 * ((twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 true : ℕ) : ℤ)) := by
  rfl
private noncomputable def polyToLaurentHalf {R : Type*} [Semiring R] : R[X] →+* R[T;T⁻¹] :=
  Polynomial.eval₂RingHom' LaurentPolynomial.C (LaurentPolynomial.T 2) fun a ↦
    (LaurentPolynomial.commute_T 2 (LaurentPolynomial.C a)).symm
private lemma polyToLaurentHalf_X_pow {R : Type*} [Semiring R] (n : ℕ) :
    polyToLaurentHalf (Polynomial.X ^ n : R[X]) = LaurentPolynomial.T (2 * (n : ℤ)) := by
  simp [polyToLaurentHalf, Polynomial.eval₂RingHom', LaurentPolynomial.T_pow, mul_comm]
theorem abfZUp_eq_eval₂_abfZUpPoly (R : Type*) [Semiring R] (L s : ℕ) :
    abfZUp R L s = (abfZUpPoly R L s).eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2) := by
  change abfZUp R L s = polyToLaurentHalf _
  simp [abfZUp_def, abfZUpPoly_def, polyToLaurentHalf_X_pow]
theorem abfZDown_eq_eval₂_abfZDownPoly (R : Type*) [Semiring R] (L s : ℕ) :
    abfZDown R L s = (abfZDownPoly R L s).eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2) := by
  change abfZDown R L s = polyToLaurentHalf _
  simp [abfZDown_def, abfZDownPoly_def, polyToLaurentHalf_X_pow]
private lemma sum_abfZPoly_zero_right (R : Type*) [Semiring R] (L : ℕ) (b : Bool) :
    (∑ η : BitSeqEps L 0 0, (Polynomial.X : R[X]) ^
      (twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 b)) = Polynomial.X ^ (if b then L else 0) := by
  let z0 : BitSeqEps L 0 0 := ⟨⟨fun _ ↦ false, bitWeight_const_false L⟩, epsilonOne_const_false L⟩
  rw [Finset.sum_eq_single z0]; · cases L <;> cases b <;> simp [z0, twoAbfBoundaryTerm_def]
  · exact fun η _ hne ↦ absurd (Subtype.ext (Subtype.ext (bitWeight_eq_zero_iff.mp η.1.2))) hne
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
@[simp, grind =] theorem abfZUpPoly_zero_right (R : Type*) [Semiring R] (L : ℕ) :
    abfZUpPoly R L 0 = 1 := by simpa [abfZUpPoly_def] using sum_abfZPoly_zero_right R L false
@[simp, grind =] theorem abfZDownPoly_zero_right (R : Type*) [Semiring R] (L : ℕ) :
    abfZDownPoly R L 0 = Polynomial.X ^ L := by
  simpa [abfZDownPoly_def] using sum_abfZPoly_zero_right R L true
private lemma abfZUpPoly_eq_zero_of_two_mul_gt {R : Type*} [Semiring R] {L s : ℕ} (h : L < 2 * s) :
    abfZUpPoly R L s = 0 := by
  have := isEmpty_bitSeqEps_of_two_mul_gt (r := 0) (by omega : L + 0 < 2 * s); simp [abfZUpPoly_def]
private lemma abfZDownPoly_eq_zero_of_two_mul_gt {R : Type*} [Semiring R] {L s : ℕ}
    (h : L < 2 * s) : abfZDownPoly R L s = 0 := by
  have := isEmpty_bitSeqEps_of_two_mul_gt (r := 0) (by omega : L + 0 < 2 * s)
  simp [abfZDownPoly_def]
@[simp, grind =] theorem abfZUp_zero_right (R : Type*) [Semiring R] (L : ℕ) : abfZUp R L 0 = 1 := by
  rw [abfZUp_eq_eval₂_abfZUpPoly, abfZUpPoly_zero_right, Polynomial.eval₂_one]
@[simp, grind =] theorem abfZDown_zero_right (R : Type*) [Semiring R] (L : ℕ) :
    abfZDown R L 0 = LaurentPolynomial.T (2 * (L : ℤ)) := by
  rw [abfZDown_eq_eval₂_abfZDownPoly, abfZDownPoly_zero_right, Polynomial.eval₂_X_pow,
    LaurentPolynomial.T_pow, mul_comm]
theorem abfZUp_eq_zero_of_two_mul_gt {R : Type*} [Semiring R] {L s : ℕ} (h : L < 2 * s) :
    abfZUp R L s = 0 := by
  rw [abfZUp_eq_eval₂_abfZUpPoly, abfZUpPoly_eq_zero_of_two_mul_gt h, Polynomial.eval₂_zero]
theorem abfZDown_eq_zero_of_two_mul_gt {R : Type*} [Semiring R] {L s : ℕ} (h : L < 2 * s) :
    abfZDown R L s = 0 := by
  rw [abfZDown_eq_eval₂_abfZDownPoly, abfZDownPoly_eq_zero_of_two_mul_gt h, Polynomial.eval₂_zero]
theorem abfZUp_two_mul_sub_one (R : Type*) [Semiring R] {s : ℕ} (hs : 1 ≤ s) :
    abfZUp R (2 * s - 1) s = 0 := abfZUp_eq_zero_of_two_mul_gt (by omega)
private lemma epsilonOne_init_eq_zero {m s : ℕ} (η : BitSeqEps (m + 1) s 0) :
    epsilonOne (Fin.init η.1.1) = 0 := by
  rw [epsilonOne_eq_zero_iff]; intro i hi
  have hp := pathEnc_snoc_of_le (Fin.init η.1.1) (η.1.1 (Fin.last m)) hi
  rw [Fin.snoc_init_self] at hp; exact hp ▸ epsilonOne_eq_zero_iff.mp η.2 i (by omega)
private lemma epsilonOne_snoc_eq_zero {m s : ℕ} (ξ : BitSeqEps m s 0) (b : Bool)
    (hb : b = true → 2 * (s + 1) ≤ m + 1) :
    epsilonOne (Fin.snoc (α := fun _ ↦ Bool) ξ.1.1 b) = 0 := by
  rw [epsilonOne_eq_zero_iff]; intro i hi; rcases eq_or_lt_of_le hi with rfl | hlt
  · cases b
    · rw [pathEnc_snoc_last]; have := epsilonOne_eq_zero_iff.mp ξ.2 m le_rfl; simp; omega
    · rw [pathEnc_self, bitWeight_snoc, ξ.1.2]; have := hb rfl; simp; omega
  · rw [pathEnc_snoc_of_le _ _ (by omega)]; exact epsilonOne_eq_zero_iff.mp ξ.2 i (by omega)
private def bitSeqEpsZeroSplitSucc {m s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ m + 1) :
    BitSeqEps (m + 1) s 0 ≃ BitSeqEps m (s - 1) 0 ⊕ BitSeqEps m s 0 where
  toFun η := if hb : η.1.1 (Fin.last m) = true then Sum.inl ⟨⟨Fin.init η.1.1, by
      have hw := bitWeight_snoc (Fin.init η.1.1) (η.1.1 (Fin.last m))
      rw [Fin.snoc_init_self, η.1.2, hb] at hw; simp only [↓reduceIte] at hw; omega⟩,
      epsilonOne_init_eq_zero η⟩
    else Sum.inr ⟨⟨Fin.init η.1.1, by
      have hw := bitWeight_snoc (Fin.init η.1.1) (η.1.1 (Fin.last m))
      rw [Fin.snoc_init_self, η.1.2, Bool.eq_false_iff.mpr hb] at hw; simpa using hw.symm⟩,
      epsilonOne_init_eq_zero η⟩
  invFun
    | Sum.inl ξ => ⟨⟨Fin.snoc (α := fun _ ↦ Bool) ξ.1.1 true, by
        rw [bitWeight_snoc, ξ.1.2]; simp; omega⟩, epsilonOne_snoc_eq_zero ξ true fun _ ↦ by omega⟩
    | Sum.inr ξ => ⟨⟨Fin.snoc (α := fun _ ↦ Bool) ξ.1.1 false, by
        rw [bitWeight_snoc, ξ.1.2]; simp⟩, epsilonOne_snoc_eq_zero ξ false nofun⟩
  left_inv η := by dsimp only; split_ifs with hb <;>
    exact Subtype.ext (Subtype.ext (by simpa [hb] using Fin.snoc_init_self η.1.1))
  right_inv | Sum.inl _ => by simp [Fin.init_snoc] | Sum.inr _ => by simp [Fin.init_snoc]
private lemma abfZPoly_split_rec {R : Type*} [Semiring R] {L s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ L)
    (b : Bool) : (∑ η : BitSeqEps L s 0,
      (Polynomial.X : R[X]) ^ (twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 b)) =
      (Polynomial.X : R[X]) ^ (L * twoLocalHAbf true b) * abfZDownPoly R (L - 1) (s - 1) +
        (Polynomial.X : R[X]) ^ (L * twoLocalHAbf false b) * abfZUpPoly R (L - 1) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0); rw [Nat.succ_sub_one]
  refine (Fintype.sum_equiv (bitSeqEpsZeroSplitSucc hs hL) _ (fun x ↦ Sum.elim
    (fun ξ : BitSeqEps m (s - 1) 0 ↦ (Polynomial.X : R[X]) ^
      ((m + 1) * twoLocalHAbf true b + (twoAbfEnergy ξ.1.1 + twoAbfBoundaryTerm ξ.1.1 true)))
    (fun ξ : BitSeqEps m s 0 ↦ (Polynomial.X : R[X]) ^
      ((m + 1) * twoLocalHAbf false b + (twoAbfEnergy ξ.1.1 + twoAbfBoundaryTerm ξ.1.1 false))) x)
    fun η ↦ ?_).trans ?_
  · dsimp only [bitSeqEpsZeroSplitSucc, Equiv.coe_fn_mk]; split_ifs with hb <;>
      (conv_lhs => rw [← Fin.snoc_init_self η.1.1])
    · rw [hb, twoAbfEnergy_snoc, twoAbfBoundaryTerm_succ, Fin.snoc_last, Nat.add_comm]; rfl
    · rw [Bool.eq_false_iff.mpr hb, twoAbfEnergy_snoc, twoAbfBoundaryTerm_succ, Fin.snoc_last,
        Nat.add_comm]; rfl
  · rw [Fintype.sum_sum_type, abfZDownPoly_def, abfZUpPoly_def, Finset.mul_sum, Finset.mul_sum]
    simp_rw [pow_add]; rfl
theorem abfZUpPoly_rec {R : Type*} [Semiring R] {L s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ L) :
    abfZUpPoly R L s = Polynomial.X ^ L * abfZDownPoly R (L - 1) (s - 1) + abfZUpPoly R (L - 1) s :=
  by simpa [abfZUpPoly_def] using abfZPoly_split_rec (R := R) hs hL false
theorem abfZDownPoly_rec {R : Type*} [Semiring R] {L s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ L) :
    abfZDownPoly R L s =
      abfZDownPoly R (L - 1) (s - 1) + Polynomial.X ^ L * abfZUpPoly R (L - 1) s := by
  simpa [abfZDownPoly_def] using abfZPoly_split_rec (R := R) hs hL true
theorem abfZUp_rec {R : Type*} [Semiring R] {L s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ L) :
    abfZUp R L s =
      LaurentPolynomial.T (2 * (L : ℤ)) * abfZDown R (L - 1) (s - 1) + abfZUp R (L - 1) s := by
  simp only [abfZUp_eq_eval₂_abfZUpPoly, abfZDown_eq_eval₂_abfZDownPoly]
  change polyToLaurentHalf (abfZUpPoly R L s) =
    LaurentPolynomial.T (2 * (L : ℤ)) * polyToLaurentHalf (abfZDownPoly R (L - 1) (s - 1)) +
      polyToLaurentHalf (abfZUpPoly R (L - 1) s)
  rw [abfZUpPoly_rec hs hL, map_add, map_mul, polyToLaurentHalf_X_pow]
theorem abfZDown_rec {R : Type*} [Semiring R] {L s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ L) :
    abfZDown R L s =
      abfZDown R (L - 1) (s - 1) + LaurentPolynomial.T (2 * (L : ℤ)) * abfZUp R (L - 1) s := by
  simp only [abfZUp_eq_eval₂_abfZUpPoly, abfZDown_eq_eval₂_abfZDownPoly]
  change polyToLaurentHalf (abfZDownPoly R L s) =
    polyToLaurentHalf (abfZDownPoly R (L - 1) (s - 1)) +
      LaurentPolynomial.T (2 * (L : ℤ)) * polyToLaurentHalf (abfZUpPoly R (L - 1) s)
  rw [abfZDownPoly_rec hs hL, map_add, map_mul, polyToLaurentHalf_X_pow]
theorem eq_of_abf_coupled_rec {A : Type*} [Semiring A] (w : ℕ → A) {U₁ D₁ U₂ D₂ : ℕ → ℕ → A}
    (hbU0 : ∀ L, U₁ L 0 = U₂ L 0) (hbD0 : ∀ L, D₁ L 0 = D₂ L 0)
    (hbUodd : ∀ s, 1 ≤ s → U₁ (2 * s - 1) s = U₂ (2 * s - 1) s)
    (hrecU₁ : ∀ L s, 1 ≤ s → 2 * s ≤ L → U₁ L s = w L * D₁ (L - 1) (s - 1) + U₁ (L - 1) s)
    (hrecD₁ : ∀ L s, 1 ≤ s → 2 * s ≤ L → D₁ L s = D₁ (L - 1) (s - 1) + w L * U₁ (L - 1) s)
    (hrecU₂ : ∀ L s, 1 ≤ s → 2 * s ≤ L → U₂ L s = w L * D₂ (L - 1) (s - 1) + U₂ (L - 1) s)
    (hrecD₂ : ∀ L s, 1 ≤ s → 2 * s ≤ L → D₂ L s = D₂ (L - 1) (s - 1) + w L * U₂ (L - 1) s) :
    (∀ L s, 2 * s ≤ L + 1 → U₁ L s = U₂ L s) ∧ (∀ L s, 2 * s ≤ L → D₁ L s = D₂ L s) := by
  suffices hall : ∀ L s, (2 * s ≤ L + 1 → U₁ L s = U₂ L s) ∧ (2 * s ≤ L → D₁ L s = D₂ L s) from
    ⟨fun L s h ↦ (hall L s).1 h, fun L s h ↦ (hall L s).2 h⟩
  intro L; induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro s; rcases Nat.eq_zero_or_pos s with rfl | hs; · exact ⟨fun _ ↦ hbU0 L, fun _ ↦ hbD0 L⟩
    refine ⟨fun hU ↦ ?_, fun hD ↦ ?_⟩
    · rcases eq_or_lt_of_le (by omega : 2 * s - 1 ≤ L) with hEq | hLt
      · exact hEq ▸ hbUodd s hs
      · have h2s : 2 * s ≤ L := by omega
        rw [hrecU₁ L s hs h2s, hrecU₂ L s hs h2s, (ih (L - 1) (by omega) (s - 1)).2 (by omega),
          (ih (L - 1) (by omega) s).1 (by omega)]
    · rw [hrecD₁ L s hs hD, hrecD₂ L s hs hD, (ih (L - 1) (by omega) (s - 1)).2 (by omega),
        (ih (L - 1) (by omega) s).1 (by omega)]

private lemma intQBinom_pascal_right_nat {A : Type*} [Semiring A] (q : A) {L s : ℕ} (hs : s ≤ L)
    (hL : 1 ≤ L) : intQBinom q L (s : ℤ) =
      intQBinom q (L - 1) (s : ℤ) + q ^ (L - s) * intQBinom q (L - 1) ((s : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1; · simp
  · rw [intQBinom_natCast, intQBinom_natCast, show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) by omega,
      intQBinom_natCast]; exact qBinom_pascal_right q hL hs1
private lemma intQBinom_pascal_left_nat {A : Type*} [Semiring A] (q : A) {L : ℕ} (hL : 1 ≤ L)
    (s : ℕ) : intQBinom q L (s : ℤ) =
      q ^ s * intQBinom q (L - 1) (s : ℤ) + intQBinom q (L - 1) ((s : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1; · simp
  · rw [intQBinom_natCast, intQBinom_natCast, show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) by omega,
      intQBinom_natCast]; exact qBinom_pascal_left q hL hs1
private lemma abfPolyRhs_coupled_rec_int :
    (∀ L s, 2 * s ≤ L + 1 → abfZUpPoly ℤ L s = Polynomial.X ^ s *
      (intQBinom (Polynomial.X ^ 2 : ℤ[X]) L (s : ℤ) -
        intQBinom (Polynomial.X ^ 2 : ℤ[X]) L ((s : ℤ) - 1))) ∧
    (∀ L s, 2 * s ≤ L → abfZDownPoly ℤ L s = Polynomial.X ^ (L - s) *
      (intQBinom (Polynomial.X ^ 2 : ℤ[X]) L (s : ℤ) -
        Polynomial.X ^ 2 * intQBinom (Polynomial.X ^ 2 : ℤ[X]) L ((s : ℤ) - 1))) := by
  set q : ℤ[X] := Polynomial.X ^ 2
  refine eq_of_abf_coupled_rec (fun L ↦ (Polynomial.X : ℤ[X]) ^ L) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun s hs ↦ ?_) (fun _ _ hs hL ↦ abfZUpPoly_rec hs hL)
    (fun _ _ hs hL ↦ abfZDownPoly_rec hs hL) (fun L s hs hL ↦ ?_) (fun L s hs hL ↦ ?_)
  · have hsym := intQBinom_sub_self q (n := 2 * s - 1) (m := (s : ℤ)) (by omega) (by omega)
    rw [show ((2 * s - 1 : ℕ) : ℤ) - (s : ℤ) = (s : ℤ) - 1 by omega] at hsym
    rw [abfZUpPoly_eq_zero_of_two_mul_gt (by omega), hsym, sub_self, mul_zero]
  · have hp2 := intQBinom_pascal_right_nat q (by omega : s - 1 ≤ L) (by omega)
    rw [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega, show L - (s - 1) = L - s + 1 by omega] at hp2
    have hpow : (Polynomial.X : ℤ[X]) ^ L * Polynomial.X ^ (L - s) =
        Polynomial.X ^ s * q ^ (L - s) := by
      dsimp only [q]; rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
    rw [intQBinom_pascal_right_nat q (by omega : s ≤ L) (by omega), hp2,
      show L - 1 - (s - 1) = L - s by omega, show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega,
      pow_succ q (L - s), ← mul_assoc, hpow]; ring
  · have hp2 := intQBinom_pascal_left_nat q (by omega : 1 ≤ L) (s - 1)
    rw [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega] at hp2 ⊢
    have hpow : (Polynomial.X : ℤ[X]) ^ L * Polynomial.X ^ s = Polynomial.X ^ (L - s) * q ^ s := by
      dsimp only [q]; rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
    have hpow2 : q * q ^ (s - 1) = q ^ s := by rw [← pow_succ']; congr 1; omega
    rw [intQBinom_pascal_left_nat q (by omega : 1 ≤ L) s, hp2,
      show L - 1 - (s - 1) = L - s by omega, ← mul_assoc, hpow, mul_add, ← mul_assoc, hpow2]; ring
private lemma map_intCast_intQBinom (R : Type*) [Ring R] (L : ℕ) (m : ℤ) :
    (intQBinom (Polynomial.X ^ 2 : ℤ[X]) L m).map (Int.castRingHom R) =
      intQBinom (Polynomial.X ^ 2 : R[X]) L m := by
  have h := map_intQBinom (Polynomial.mapRingHom (Int.castRingHom R)) (Polynomial.X ^ 2 : ℤ[X]) L m
  rwa [Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X] at h
theorem abfZUpPoly_eq_sub_intQBinom (R : Type*) [Ring R] {L s : ℕ} (hL : 2 * s ≤ L + 1) :
    abfZUpPoly R L s = Polynomial.X ^ s * (intQBinom (Polynomial.X ^ 2 : R[X]) L (s : ℤ) -
      intQBinom (Polynomial.X ^ 2 : R[X]) L ((s : ℤ) - 1)) := by
  rw [← map_abfZUpPoly (Int.castRingHom R), abfPolyRhs_coupled_rec_int.1 L s hL, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub, map_intCast_intQBinom,
    map_intCast_intQBinom]
theorem abfZDownPoly_eq_sub_intQBinom (R : Type*) [Ring R] {L s : ℕ} (hL : 2 * s ≤ L) :
    abfZDownPoly R L s = Polynomial.X ^ (L - s) * (intQBinom (Polynomial.X ^ 2 : R[X]) L (s : ℤ) -
      Polynomial.X ^ 2 * intQBinom (Polynomial.X ^ 2 : R[X]) L ((s : ℤ) - 1)) := by
  rw [← map_abfZDownPoly (Int.castRingHom R), abfPolyRhs_coupled_rec_int.2 L s hL,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_intCast_intQBinom,
    map_intCast_intQBinom]
theorem abfZUp_eq_sub_intQBinom (R : Type*) [Ring R] {L s : ℕ} (hL : 2 * s ≤ L + 1) :
    abfZUp R L s = LaurentPolynomial.T (2 * (s : ℤ)) *
      (intQBinom (LaurentPolynomial.T 4) L (s : ℤ) -
        intQBinom (LaurentPolynomial.T 4) L ((s : ℤ) - 1)) := by
  rw [abfZUp_eq_eval₂_abfZUpPoly]; change polyToLaurentHalf (abfZUpPoly R L s) = _
  rw [abfZUpPoly_eq_sub_intQBinom R hL, map_mul, map_sub, map_intQBinom, map_intQBinom,
    polyToLaurentHalf_X_pow, polyToLaurentHalf_X_pow]; rfl
theorem abfZDown_eq_sub_intQBinom (R : Type*) [Ring R] {L s : ℕ} (hL : 2 * s ≤ L) :
    abfZDown R L s = LaurentPolynomial.T (2 * ((L : ℤ) - s)) *
      (intQBinom (LaurentPolynomial.T 4) L (s : ℤ) -
        LaurentPolynomial.T 4 * intQBinom (LaurentPolynomial.T 4) L ((s : ℤ) - 1)) := by
  rw [abfZDown_eq_eval₂_abfZDownPoly]; change polyToLaurentHalf (abfZDownPoly R L s) = _
  rw [abfZDownPoly_eq_sub_intQBinom R hL, map_mul, map_sub, map_mul, map_intQBinom, map_intQBinom,
    polyToLaurentHalf_X_pow, polyToLaurentHalf_X_pow,
    show 2 * ((L - s : ℕ) : ℤ) = 2 * ((L : ℤ) - s) by omega]; rfl
theorem abfZUp_eq_abfX (R : Type*) [Ring R] {L s r : ℕ} (hL : 2 * s ≤ L + 1)
    (hr : max s (L + 1 - s) < r) :
    abfZUp R L s = abfX R r L 1 ((L : ℤ) + 1 - 2 * s) ((L : ℤ) + 2 - 2 * s) :=
  (abfZUp_eq_sub_intQBinom R hL).trans (abfX_spec_up R hr).symm
theorem abfZDown_eq_abfX (R : Type*) [Ring R] {L s r : ℕ} (hL : 2 * s ≤ L)
    (hr : max s (L + 1 - s) < r) :
    abfZDown R L s = abfX R r L 1 ((L : ℤ) + 1 - 2 * s) ((L : ℤ) - 2 * s) :=
  (abfZDown_eq_sub_intQBinom R hL).trans (abfX_spec_down R hr).symm
theorem abfZ_domain_counterexamples :
    (abfZDown ℤ 1 1 = 0 ∧ abfZDown ℤ 1 1 ≠ LaurentPolynomial.T (2 * ((1 : ℤ) - 1)) *
      (intQBinom (LaurentPolynomial.T 4 : ℤ[T;T⁻¹]) 1 1 -
        LaurentPolynomial.T 4 * intQBinom (LaurentPolynomial.T 4) 1 0)) ∧
    (abfZUp ℤ 2 2 = 0 ∧ abfZUp ℤ 2 2 ≠ LaurentPolynomial.T (2 * (2 : ℤ)) *
      (intQBinom (LaurentPolynomial.T 4 : ℤ[T;T⁻¹]) 2 2 -
        intQBinom (LaurentPolynomial.T 4) 2 1)) := by
  have hd0 : abfZDown ℤ 1 1 = 0 := abfZDown_eq_zero_of_two_mul_gt (by omega)
  have hu0 : abfZUp ℤ 2 2 = 0 := abfZUp_eq_zero_of_two_mul_gt (by omega)
  refine ⟨⟨hd0, fun h ↦ ?_⟩, ⟨hu0, fun h ↦ ?_⟩⟩
  · rw [hd0, show (1 : ℤ) - 1 = 0 by ring, mul_zero, LaurentPolynomial.T_zero, one_mul,
      show (1 : ℤ) = Nat.cast 1 from rfl, intQBinom_natCast, qBinom_self, intQBinom_zero,
      mul_one] at h
    have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 0) h; simp [LaurentPolynomial.T_apply] at hc
  · have h21 : qBinom (LaurentPolynomial.T 4 : ℤ[T;T⁻¹]) 2 1 = 1 + LaurentPolynomial.T 4 := by
      rw [qBinom_one_right, qInt_succ, qInt_one_right, pow_one]
    rw [hu0, show 2 * (2 : ℤ) = 4 by ring, show (2 : ℤ) = Nat.cast 2 from rfl,
      show (1 : ℤ) = Nat.cast 1 from rfl, intQBinom_natCast, intQBinom_natCast, qBinom_self, h21,
      show (1 : ℤ[T;T⁻¹]) - (1 + LaurentPolynomial.T 4) = -LaurentPolynomial.T 4 by ring,
      mul_neg, ← LaurentPolynomial.T_add] at h
    have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 8) h; simp [LaurentPolynomial.T_apply] at hc
end AbfEnergyAndPartitionFunctions

/-! ### 3. Local-Extrema Path Identity Explaining the $q^{s/2}$ Factor -/

section LocalExtremaPathIdentity
theorem bitSeqEps_zero_first_eq_false {L s : ℕ} (hL : 0 < L) (η : BitSeqEps L s 0) :
    η.1.1 ⟨0, hL⟩ = false := by
  have h1 := epsilonOne_eq_zero_iff.mp η.2 1 hL
  rw [pathEnc_succ η.1.1 hL, pathEnc_zero] at h1; cases hb : η.1.1 ⟨0, hL⟩ <;> simp_all

/-- Extended sequence $\eta^{\nearrow} = (\eta_1, \dots, \eta_L, 0) \in
\mathcal{H}^{(0)}(L + 1, s)$. -/
def abfExtendUp {L s : ℕ} (η : BitSeqEps L s 0) : BitSeqEps (L + 1) s 0 :=
  ⟨⟨Fin.snoc (α := fun _ ↦ Bool) η.1.1 false, by rw [bitWeight_snoc, η.1.2]; simp⟩,
    epsilonOne_snoc_eq_zero η false nofun⟩
theorem abfExtendUp_val {L s : ℕ} (η : BitSeqEps L s 0) :
    (abfExtendUp η).1.1 = Fin.snoc (α := fun _ ↦ Bool) η.1.1 false := by rfl
theorem abfExtendUp_first {L s : ℕ} (η : BitSeqEps L s 0) : (abfExtendUp η).1.1 0 = false :=
  bitSeqEps_zero_first_eq_false (Nat.succ_pos L) (abfExtendUp η)
theorem abfExtendUp_last {L s : ℕ} (η : BitSeqEps L s 0) :
    (abfExtendUp η).1.1 (Fin.last L) = false := by simp [abfExtendUp_val]

/-- Positions `j : Fin L` (`j.1 + 1`) of local maxima (`0 -> 1`) of $S(\eta^{\nearrow})$. -/
def localMaxPos {L s : ℕ} (η : BitSeqEps L s 0) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L ↦ !(abfExtendUp η).1.1 j.castSucc && (abfExtendUp η).1.1 j.succ
theorem localMaxPos_def {L s : ℕ} (η : BitSeqEps L s 0) : localMaxPos η = Finset.univ.filter
    fun j : Fin L ↦ !(abfExtendUp η).1.1 j.castSucc && (abfExtendUp η).1.1 j.succ := by rfl
@[simp] theorem mem_localMaxPos_iff {L s : ℕ} {η : BitSeqEps L s 0} {j : Fin L} :
    j ∈ localMaxPos η ↔
      (abfExtendUp η).1.1 j.castSucc = false ∧ (abfExtendUp η).1.1 j.succ = true := by
  simp [localMaxPos_def]
/-- Positions `j : Fin L` (`j.1 + 1`) of local minima (`1 -> 0`) of $S(\eta^{\nearrow})$. -/
def localMinPos {L s : ℕ} (η : BitSeqEps L s 0) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L ↦ (abfExtendUp η).1.1 j.castSucc && !(abfExtendUp η).1.1 j.succ
theorem localMinPos_def {L s : ℕ} (η : BitSeqEps L s 0) : localMinPos η = Finset.univ.filter
    fun j : Fin L ↦ (abfExtendUp η).1.1 j.castSucc && !(abfExtendUp η).1.1 j.succ := by rfl
@[simp] theorem mem_localMinPos_iff {L s : ℕ} {η : BitSeqEps L s 0} {j : Fin L} :
    j ∈ localMinPos η ↔
      (abfExtendUp η).1.1 j.castSucc = true ∧ (abfExtendUp η).1.1 j.succ = false := by
  simp [localMinPos_def]
theorem mem_localMaxPos_iff_pathEnc {L s : ℕ} {η : BitSeqEps L s 0} {j : Fin L} :
    j ∈ localMaxPos η ↔
      pathEnc (abfExtendUp η).1.1 j.1 < pathEnc (abfExtendUp η).1.1 (j.1 + 1) ∧
        pathEnc (abfExtendUp η).1.1 (j.1 + 2) < pathEnc (abfExtendUp η).1.1 (j.1 + 1) := by
  rw [mem_localMaxPos_iff, pathEnc_succ (abfExtendUp η).1.1 (by omega : j.1 + 1 < L + 1),
    pathEnc_succ (abfExtendUp η).1.1 (by omega : j.1 < L + 1)]
  change (_ ∧ _) ↔ _ < _ + (if (abfExtendUp η).1.1 j.castSucc then -1 else 1) ∧
    _ + (if (abfExtendUp η).1.1 j.succ then -1 else 1) < _
  cases (abfExtendUp η).1.1 j.castSucc <;> cases (abfExtendUp η).1.1 j.succ <;> simp
theorem mem_localMinPos_iff_pathEnc {L s : ℕ} {η : BitSeqEps L s 0} {j : Fin L} :
    j ∈ localMinPos η ↔
      pathEnc (abfExtendUp η).1.1 (j.1 + 1) < pathEnc (abfExtendUp η).1.1 j.1 ∧
        pathEnc (abfExtendUp η).1.1 (j.1 + 1) < pathEnc (abfExtendUp η).1.1 (j.1 + 2) := by
  rw [mem_localMinPos_iff, pathEnc_succ (abfExtendUp η).1.1 (by omega : j.1 + 1 < L + 1),
    pathEnc_succ (abfExtendUp η).1.1 (by omega : j.1 < L + 1)]
  change (_ ∧ _) ↔ _ + (if (abfExtendUp η).1.1 j.castSucc then -1 else 1) < _ ∧
    _ < _ + (if (abfExtendUp η).1.1 j.succ then -1 else 1)
  cases (abfExtendUp η).1.1 j.castSucc <;> cases (abfExtendUp η).1.1 j.succ <;> simp
theorem disjoint_localMaxPos_localMinPos {L s : ℕ} (η : BitSeqEps L s 0) :
    Disjoint (localMaxPos η) (localMinPos η) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
  rw [mem_localMaxPos_iff] at h1; rw [mem_localMinPos_iff] at h2; simp_all
private lemma card_filter_lt_succ {L : ℕ} (S : Finset (Fin L)) {m : ℕ} (hm : m + 1 ≤ L) :
    (S.filter fun j ↦ j.1 < m + 1).card =
      (if (⟨m, hm⟩ : Fin L) ∈ S then 1 else 0) + (S.filter fun j ↦ j.1 < m).card := by
  set j₀ : Fin L := ⟨m, hm⟩; by_cases hmem : j₀ ∈ S
  · have hins : (S.filter fun j ↦ j.1 < m + 1) = insert j₀ (S.filter fun j ↦ j.1 < m) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hj, hlt⟩ ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt)).imp Fin.ext (⟨hj, ·⟩),
        fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨hmem, Nat.lt_succ_self m⟩) fun ⟨hj, _⟩ ↦ ⟨hj, by omega⟩⟩
    rw [hins, Finset.card_insert_of_notMem (by simp [j₀])]; simp [hmem, Nat.add_comm]
  · have heq : (S.filter fun j ↦ j.1 < m + 1) = (S.filter fun j ↦ j.1 < m) := by
      ext j; simp only [Finset.mem_filter]; refine ⟨fun ⟨hj, _⟩ ↦ ⟨hj, ?_⟩, fun ⟨hj, _⟩ ↦ ⟨hj, ?_⟩⟩
      · have : j.1 ≠ m := fun h ↦ hmem (by rwa [show j₀ = j from Fin.ext h.symm]); omega
      · omega
    rw [heq]; simp [hmem]
private lemma card_prefix_localMax_eq_card_prefix_localMin {L s : ℕ} (η : BitSeqEps L s 0) :
    ∀ {m : ℕ} (hm : m ≤ L), ((localMaxPos η).filter fun j ↦ j.1 < m).card =
      ((localMinPos η).filter fun j ↦ j.1 < m).card +
        if (abfExtendUp η).1.1 ⟨m, by omega⟩ then 1 else 0
  | 0, _ => by simp [abfExtendUp_first]
  | m + 1, hm => by
    rw [card_filter_lt_succ (localMaxPos η) hm, card_filter_lt_succ (localMinPos η) hm,
      card_prefix_localMax_eq_card_prefix_localMin η (by omega : m ≤ L)]; let j₀ : Fin L := ⟨m, hm⟩
    change (if j₀ ∈ localMaxPos η then 1 else 0) + (_ + if (abfExtendUp η).1.1 j₀.castSucc then 1
      else 0) = (if j₀ ∈ localMinPos η then 1 else 0) + _ +
        if (abfExtendUp η).1.1 j₀.succ then 1 else 0
    simp only [mem_localMaxPos_iff, mem_localMinPos_iff]
    cases (abfExtendUp η).1.1 j₀.castSucc <;> cases (abfExtendUp η).1.1 j₀.succ <;> simp <;> omega
theorem card_localMaxPos_eq_card_localMinPos {L s : ℕ} (η : BitSeqEps L s 0) :
    (localMaxPos η).card = (localMinPos η).card := by
  have h := card_prefix_localMax_eq_card_prefix_localMin η le_rfl
  rw [Finset.filter_true_of_mem fun j _ ↦ j.2, Finset.filter_true_of_mem fun j _ ↦ j.2,
    show (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L from rfl, abfExtendUp_last] at h
  simpa using h
/-- Common number $p$ of local maxima and local minima of $S(\eta^{\nearrow})$. -/
abbrev numLocalExtrema {L s : ℕ} (η : BitSeqEps L s 0) : ℕ := (localMaxPos η).card
/-- Increasing 1-indexed local-maximum positions $\alpha_1 < \dots < \alpha_p$. -/
noncomputable def alphaPos {L s : ℕ} (η : BitSeqEps L s 0) (k : Fin (numLocalExtrema η)) : ℕ :=
  ((localMaxPos η).orderIsoOfFin rfl k).1.1 + 1
/-- Increasing 1-indexed local-minimum positions $\beta_1 < \dots < \beta_p$. -/
noncomputable def betaPos {L s : ℕ} (η : BitSeqEps L s 0) (k : Fin (numLocalExtrema η)) : ℕ :=
  ((localMinPos η).orderIsoOfFin (card_localMaxPos_eq_card_localMinPos η).symm k).1.1 + 1
theorem strictMono_alphaPos {L s : ℕ} (η : BitSeqEps L s 0) : StrictMono (alphaPos η) :=
  fun _ _ hlt ↦ Nat.add_lt_add_right (((localMaxPos η).orderIsoOfFin rfl).strictMono hlt) 1
theorem strictMono_betaPos {L s : ℕ} (η : BitSeqEps L s 0) : StrictMono (betaPos η) :=
  fun _ _ hlt ↦ Nat.add_lt_add_right
    (((localMinPos η).orderIsoOfFin (card_localMaxPos_eq_card_localMinPos η).symm).strictMono hlt) 1
private lemma card_filter_lt_orderIsoOfFin {L p : ℕ} (S : Finset (Fin L)) (hp : S.card = p)
    (k : Fin p) : (S.filter fun j ↦ j.1 < (S.orderIsoOfFin hp k).1.1).card = k.1 := by
  let e := S.orderIsoOfFin hp
  have himg : (S.filter fun j ↦ j.1 < (e k).1.1) = (Finset.Iio k).image (fun i ↦ (e i).1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨e.symm ⟨j, hj⟩, not_le.mp fun hge ↦ not_le.mpr hlt ?_, by simp⟩,
      fun ⟨i, hik, hi⟩ ↦ hi ▸ ⟨(e i).2, e.strictMono hik⟩⟩
    simpa using Subtype.coe_le_coe.mpr (e.monotone hge)
  rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ e.injective (Subtype.ext h), Fin.card_Iio]
private lemma card_filter_mono_lt {L : ℕ} (S : Finset (Fin L)) {m n : ℕ} (h : m ≤ n) :
    (S.filter fun j ↦ j.1 < m).card ≤ (S.filter fun j ↦ j.1 < n).card :=
  Finset.card_le_card fun _ hj ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.trans_le h⟩
theorem alphaPos_lt_betaPos {L s : ℕ} (η : BitSeqEps L s 0) (k : Fin (numLocalExtrema η)) :
    alphaPos η k < betaPos η k := by
  set a := (localMaxPos η).orderIsoOfFin rfl k
  set b := (localMinPos η).orderIsoOfFin (card_localMaxPos_eq_card_localMinPos η).symm k
  suffices hlt : a.1.1 < b.1.1 from Nat.add_lt_add_right hlt 1
  by_contra hge; have hpref := card_prefix_localMax_eq_card_prefix_localMin η b.1.2.le
  have := (card_filter_mono_lt (localMaxPos η) (not_lt.mp hge)).trans_eq
    (card_filter_lt_orderIsoOfFin (localMaxPos η) rfl k)
  rw [show (⟨b.1.1, by omega⟩ : Fin (L + 1)) = b.1.castSucc from rfl,
    (mem_localMinPos_iff.mp b.2).1, card_filter_lt_orderIsoOfFin (localMinPos η) _ k] at hpref
  simp only [↓reduceIte] at hpref; omega
theorem betaPos_lt_alphaPos_succ {L s : ℕ} (η : BitSeqEps L s 0) (k : Fin (numLocalExtrema η))
    (hk : k.1 + 1 < numLocalExtrema η) : betaPos η k < alphaPos η ⟨k.1 + 1, hk⟩ := by
  set a' := (localMaxPos η).orderIsoOfFin rfl ⟨k.1 + 1, hk⟩
  set b := (localMinPos η).orderIsoOfFin (card_localMaxPos_eq_card_localMinPos η).symm k
  suffices hlt : b.1.1 < a'.1.1 from Nat.add_lt_add_right hlt 1
  by_contra hge; have hpref := card_prefix_localMax_eq_card_prefix_localMin η a'.1.2.le
  have := (card_filter_mono_lt (localMinPos η) (not_lt.mp hge)).trans_eq
    (card_filter_lt_orderIsoOfFin (localMinPos η) (card_localMaxPos_eq_card_localMinPos η).symm k)
  rw [show (⟨a'.1.1, by omega⟩ : Fin (L + 1)) = a'.1.castSucc from rfl,
    (mem_localMaxPos_iff.mp a'.2).1, card_filter_lt_orderIsoOfFin (localMaxPos η) rfl _] at hpref
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hpref; omega
private lemma sum_alphaPos_eq {L s : ℕ} (η : BitSeqEps L s 0) :
    ∑ k : Fin (numLocalExtrema η), alphaPos η k = ∑ j ∈ localMaxPos η, (j.1 + 1) := by
  rw [← Finset.sum_coe_sort (localMaxPos η) (fun j ↦ j.1 + 1)]
  exact Equiv.sum_comp ((localMaxPos η).orderIsoOfFin rfl).toEquiv (fun x ↦ x.1.1 + 1)
private lemma sum_betaPos_eq {L s : ℕ} (η : BitSeqEps L s 0) :
    ∑ k : Fin (numLocalExtrema η), betaPos η k = ∑ j ∈ localMinPos η, (j.1 + 1) := by
  rw [← Finset.sum_coe_sort (localMinPos η) (fun j ↦ j.1 + 1)]
  exact Equiv.sum_comp
    ((localMinPos η).orderIsoOfFin (card_localMaxPos_eq_card_localMinPos η).symm).toEquiv
    (fun x ↦ x.1.1 + 1)
theorem twoAbfEnergy_add_boundary_eq_sum_extrema {L s : ℕ} (η : BitSeqEps L s 0) :
    twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 false =
      (∑ j ∈ localMaxPos η, (j.1 + 1)) + (∑ j ∈ localMinPos η, (j.1 + 1)) := by
  rw [← twoAbfEnergy_snoc, ← abfExtendUp_val]
  change (∑ j : Fin L,
      (j.1 + 1) * twoLocalHAbf ((abfExtendUp η).1.1 j.castSucc) ((abfExtendUp η).1.1 j.succ)) = _
  rw [localMaxPos_def, localMinPos_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases (abfExtendUp η).1.1 j.castSucc <;> cases (abfExtendUp η).1.1 j.succ <;> simp
theorem abfEnergy_add_boundary_eq_half_sum_extrema {L s : ℕ} (η : BitSeqEps L s 0) :
    abfEnergy η.1.1 + abfBoundaryTerm η.1.1 false =
      (∑ k : Fin (numLocalExtrema η), ((alphaPos η k : ℚ) + (betaPos η k : ℚ))) / 2 := by
  rw [abfEnergy_def, abfBoundaryTerm_eq_div, ← add_div, ← Nat.cast_add,
    twoAbfEnergy_add_boundary_eq_sum_extrema, ← sum_alphaPos_eq, ← sum_betaPos_eq, Nat.cast_add,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
theorem bitEnergy_eq_sum_localMaxPos {L s : ℕ} (η : BitSeqEps L s 0) :
    bitEnergy η.1.1 = ∑ j ∈ localMaxPos η, (j.1 + 1) := by
  rw [← bitEnergy_snoc_false η.1.1, ← abfExtendUp_val, bitEnergy_def]
  change (∑ j : Fin L,
      (j.1 + 1) * localH ((abfExtendUp η).1.1 j.castSucc) ((abfExtendUp η).1.1 j.succ)) = _
  rw [localMaxPos_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases (abfExtendUp η).1.1 j.castSucc <;> cases (abfExtendUp η).1.1 j.succ <;> simp
theorem bitEnergy_add_boundary_eq_sum_alphaPos {L s : ℕ} (η : BitSeqEps L s 0) :
    bitEnergy η.1.1 +
        (if hL : 0 < L then L * localH (η.1.1 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) false else 0) =
      ∑ k : Fin (numLocalExtrema η), alphaPos η k := by
  simp [bitEnergy_eq_sum_localMaxPos, sum_alphaPos_eq]
private lemma sum_localMinPos_sub_sum_localMaxPos_int {L s : ℕ} (η : BitSeqEps L s 0) :
    ((∑ j ∈ localMinPos η, (j.1 + 1) : ℕ) : ℤ) -
      ((∑ j ∈ localMaxPos η, (j.1 + 1) : ℕ) : ℤ) = (s : ℤ) := by
  rw [localMinPos_def, localMaxPos_def, Finset.sum_filter, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib]; simp only [Nat.cast_ite, CharP.cast_eq_zero]
  let ξ := (abfExtendUp η).1.1; let f : Fin (L + 1) → ℤ := fun i ↦ if ξ i then 1 else 0
  have hterm : ∀ j : Fin L,
      ((if (ξ j.castSucc && !ξ j.succ) = true then ((j.1 + 1 : ℕ) : ℤ) else 0) -
        (if (!ξ j.castSucc && ξ j.succ) = true then ((j.1 + 1 : ℕ) : ℤ) else 0)) =
        (j.1 : ℤ) * f j.castSucc - ((j.1 + 1 : ℕ) : ℤ) * f j.succ + f j.castSucc := fun j ↦ by
    dsimp only [f]; cases ξ j.castSucc <;> cases ξ j.succ <;> push_cast <;> simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have htele : (∑ i : Fin (L + 1), (i.1 : ℤ) * f i) =
      ∑ j : Fin L, ((j.1 + 1 : ℕ) : ℤ) * f j.succ := by rw [Fin.sum_univ_succ]; simp
  have htele2 : (∑ i : Fin (L + 1), (i.1 : ℤ) * f i) =
      (∑ j : Fin L, (j.1 : ℤ) * f j.castSucc) + (L : ℤ) * f (Fin.last L) := by
    rw [Fin.sum_univ_castSucc]; rfl
  have hf_last : f (Fin.last L) = 0 := by simp [f, ξ, abfExtendUp_last]
  have hw : ∑ j : Fin L, f j.castSucc = (s : ℤ) := by
    have h1 := (abfExtendUp η).1.2; rw [bitWeight_eq_sum, Fin.sum_univ_castSucc] at h1
    simp only [abfExtendUp_last, Bool.false_eq_true, ↓reduceIte, add_zero] at h1
    rw [← h1, Nat.cast_sum]; simp [f, ξ]
  rw [hf_last, mul_zero, add_zero] at htele2; rw [← htele2, htele, sub_self, zero_add, hw]
theorem sum_betaPos_sub_alphaPos_eq {L s : ℕ} (η : BitSeqEps L s 0) :
    ∑ k : Fin (numLocalExtrema η), (betaPos η k - alphaPos η k) = s := by
  apply Nat.cast_injective (R := ℤ); rw [Nat.cast_sum]
  simp_rw [fun k ↦ Int.ofNat_sub (alphaPos_lt_betaPos η k).le]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_betaPos_eq, sum_alphaPos_eq]
  exact sum_localMinPos_sub_sum_localMaxPos_int η
theorem twoAbfEnergy_add_boundary_eq_two_mul_bitEnergy_add {L s : ℕ} (η : BitSeqEps L s 0) :
    twoAbfEnergy η.1.1 + twoAbfBoundaryTerm η.1.1 false = 2 * bitEnergy η.1.1 + s := by
  have := twoAbfEnergy_add_boundary_eq_sum_extrema η; have := bitEnergy_eq_sum_localMaxPos η
  have := sum_localMinPos_sub_sum_localMaxPos_int η; omega
theorem abfEnergy_add_boundary_eq_bitEnergy_add_half {L s : ℕ} (η : BitSeqEps L s 0) :
    abfEnergy η.1.1 + abfBoundaryTerm η.1.1 false - (bitEnergy η.1.1 : ℚ) =
        (∑ k : Fin (numLocalExtrema η), ((betaPos η k : ℚ) - (alphaPos η k : ℚ))) / 2 ∧
      abfEnergy η.1.1 + abfBoundaryTerm η.1.1 false = (bitEnergy η.1.1 : ℚ) + (s : ℚ) / 2 := by
  have hnat := twoAbfEnergy_add_boundary_eq_two_mul_bitEnergy_add η
  have hsum := sum_betaPos_sub_alphaPos_eq η
  have h1 : abfEnergy η.1.1 + abfBoundaryTerm η.1.1 false =
      (bitEnergy η.1.1 : ℚ) + (s : ℚ) / 2 := by
    rw [abfEnergy_def, abfBoundaryTerm_eq_div, ← add_div, ← Nat.cast_add, hnat]; push_cast; ring
  refine ⟨?_, h1⟩; rw [h1, add_sub_cancel_left]; congr 1; conv_lhs => rw [← hsum]
  rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun k _ ↦ Nat.cast_sub (alphaPos_lt_betaPos η k).le
theorem abfZUp_eq_mul_bitZEps (R : Type*) [Semiring R] (L s : ℕ) : abfZUp R L s =
    LaurentPolynomial.T (2 * (s : ℤ)) *
      (bitZEps R L s 0).eval₂ LaurentPolynomial.C (LaurentPolynomial.T 4) := by
  let φ : R[X] →+* R[T;T⁻¹] := Polynomial.eval₂RingHom' LaurentPolynomial.C (LaurentPolynomial.T 4)
    fun a ↦ (LaurentPolynomial.commute_T 4 (LaurentPolynomial.C a)).symm
  change abfZUp R L s = LaurentPolynomial.T (2 * (s : ℤ)) * φ (bitZEps R L s 0)
  rw [abfZUp_def, bitZEps_def, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hφ : φ (Polynomial.X ^ bitEnergy η.1.1) = LaurentPolynomial.T (4 * (bitEnergy η.1.1 : ℤ)) :=
    by simp [φ, Polynomial.eval₂RingHom', LaurentPolynomial.T_pow, mul_comm]
  rw [hφ, ← LaurentPolynomial.T_add, twoAbfEnergy_add_boundary_eq_two_mul_bitEnergy_add η]
  congr 1; push_cast; ring
theorem abfZUpPoly_eq_mul_bitZEps (R : Type*) [Semiring R] (L s : ℕ) : abfZUpPoly R L s =
    Polynomial.X ^ s * (bitZEps R L s 0).eval₂ Polynomial.C (Polynomial.X ^ 2) := by
  let ψ : R[X] →+* R[X] := Polynomial.eval₂RingHom' Polynomial.C (Polynomial.X ^ 2) fun a ↦
    (Polynomial.commute_X (Polynomial.C a)).symm.pow_right 2
  change abfZUpPoly R L s = Polynomial.X ^ s * ψ (bitZEps R L s 0)
  rw [abfZUpPoly_def, bitZEps_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hψ : ψ (Polynomial.X ^ bitEnergy η.1.1) = Polynomial.X ^ (2 * bitEnergy η.1.1) := by
    simp [ψ, Polynomial.eval₂RingHom', ← pow_mul]
  rw [hψ, ← pow_add, twoAbfEnergy_add_boundary_eq_two_mul_bitEnergy_add η, Nat.add_comm]
end LocalExtremaPathIdentity
/-! ### 4. Concrete Intended-Domain Witnesses -/
section ConcreteWitnesses
theorem abfZPoly_five_two (R : Type*) [Ring R] :
    abfZUpPoly R 5 2 = Polynomial.X ^ 6 + Polynomial.X ^ 8 + Polynomial.X ^ 10 +
        Polynomial.X ^ 12 + Polynomial.X ^ 14 ∧
      abfZDownPoly R 5 2 = Polynomial.X ^ 3 + Polynomial.X ^ 7 + Polynomial.X ^ 9 +
        Polynomial.X ^ 11 + Polynomial.X ^ 15 := by
  have hupN : abfZUpPoly ℕ 5 2 = Polynomial.X ^ 6 + Polynomial.X ^ 8 + Polynomial.X ^ 10 +
      Polynomial.X ^ 12 + Polynomial.X ^ 14 := by
    rw [abfZUpPoly_eq_mul_bitZEps ℕ 5 2, (example5_bitZEps_five_two ℕ).2.2.2.1]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]; ring
  have hdnZ : abfZDownPoly ℤ 5 2 = Polynomial.X ^ 3 + Polynomial.X ^ 7 + Polynomial.X ^ 9 +
      Polynomial.X ^ 11 + Polynomial.X ^ 15 := by
    rw [abfZDownPoly_eq_sub_intQBinom ℤ (by omega)]
    have h51 : qBinom (Polynomial.X ^ 2 : ℤ[X]) 5 1 =
        1 + Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 6 + Polynomial.X ^ 8 := by
      rw [qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_succ, qInt_one_right]; ring
    let ψ : ℤ[X] →+* ℤ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
    have h52 : qBinom (Polynomial.X ^ 2 : ℤ[X]) 5 2 =
        1 + Polynomial.X ^ 2 + 2 * (Polynomial.X ^ 2) ^ 2 + 2 * (Polynomial.X ^ 2) ^ 3 +
          2 * (Polynomial.X ^ 2) ^ 4 + (Polynomial.X ^ 2) ^ 5 + (Polynomial.X ^ 2) ^ 6 := by
      simpa [ψ] using (map_qBinom ψ (Polynomial.X : ℤ[X]) 5 2).symm.trans
        (congrArg ψ ((bosonicX_eq_qBinom (by omega : 2 ≤ 5)).symm.trans bosonicX_five_two))
    rw [show ((2 : ℕ) : ℤ) - 1 = Nat.cast 1 from rfl, intQBinom_natCast, intQBinom_natCast, h52,
      h51]; ring
  exact ⟨by rw [← map_abfZUpPoly (Nat.castRingHom R), hupN]; simp,
    by rw [← map_abfZDownPoly (Int.castRingHom R), hdnZ]; simp⟩
/-- Concrete witness $\eta = 01001 \in \mathcal{H}^{(0)}(5, 2)$ with $\alpha = (1, 4)$,
$\beta = (2, 5)$, $E(\eta) = 5$, $E_{\mathrm{ABF}}(\eta) + 5 H_{\mathrm{ABF}}(\eta_5, 0) = 6$. -/
def witnessBitSeq52 : BitSeqEps 5 2 0 :=
  ⟨⟨![false, true, false, false, true], by rw [bitWeight_eq_sum]; decide⟩,
    example5_slices_five_two.2.2.2.1⟩
theorem witnessBitSeq52_extrema_and_energies :
    numLocalExtrema witnessBitSeq52 = 2 ∧
      (localMaxPos witnessBitSeq52).image (fun j : Fin 5 ↦ j.1 + 1) = {1, 4} ∧
      (localMinPos witnessBitSeq52).image (fun j : Fin 5 ↦ j.1 + 1) = {2, 5} ∧
      bitEnergy witnessBitSeq52.1.1 = 5 ∧
      abfEnergy witnessBitSeq52.1.1 + abfBoundaryTerm witnessBitSeq52.1.1 false = 6 := by
  have hb : bitEnergy witnessBitSeq52.1.1 = 5 :=
    example4_bitSeq_five_two_energies.2.2.2.2.2.2.2.2.2.1
  refine ⟨by decide, by decide, by decide, hb, ?_⟩
  rw [(abfEnergy_add_boundary_eq_bitEnergy_add_half witnessBitSeq52).2, hb]; norm_num
end ConcreteWitnesses
end Papers.arxiv_2412_19503
