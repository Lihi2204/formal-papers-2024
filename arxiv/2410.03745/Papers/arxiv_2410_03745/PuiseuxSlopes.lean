module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Bivariate
public import TauCeti.NumberTheory.NewtonPolygon.LaurentSeries
public import TauCeti.NumberTheory.NewtonPolygon.Roots
public import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Residue
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Valuation
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.Analysis.Convex.Sequence.Rationality

/-!
# Puiseux Series Highest Exponents, Abel's Inequalities, and Curve Slopes

Formalization of Section 5.1 (`\ref{Abelgammasec}`) and the Puiseux slope theory of Section 5.2
(`\ref{NewtonPolygon}`) of David A. Cox, *Notes on Three Formulas of Abel* (`arXiv:2410.03745v1`),
verified under standard Lean axioms.

## Main declarations
- `puiseuxX`, `puiseuxHighestExp`, `puiseuxExp`, `puiseuxPi`: variable $x = u^{-1}$, highest
  exponent $h(R) = -\mathrm{ord}_u(R)$, and $1/x$-coefficient functional $\varPi$.
- `HasDistinctHighestTerms`, `puiseuxHighestExp_sub_of_lt`, `puiseuxExp_prod_sub_erase`,
  `abel_ineq_iff_chi_deriv`, `abel_ineq_iff_ordered_sum`: non-cancellation and Abel's inequalities.
- `bivarPoly`, `laurentX`, `laurentEvalPoly`, `curveSlopes`, `antitone_curveSlopes`,
  `sum_curveSlopes_eq_natDegree`, `sum_curveSlopes_pos_of_exists_pos_x`, `exists_puiseux_roots`:
  ordered rational curve slopes $h_1 \ge \cdots \ge h_n$ and Puiseux root factorization.

## Source correspondence
- `\label{Pizero}`, `\label{Abelminus1}` (`main.tex:1215-1234`): `puiseuxPi`,
  `puiseuxPi_eq_zero_of_puiseuxHighestExp_lt`, `puiseuxPi_sum_mul_eq_zero`.
- `\label{Abelminus1simple}`,
  `\label{htmineq}` (`main.tex:1239-1268`): `HasDistinctHighestTerms`,
  `puiseuxHighestExp_sub_of_lt`, `abel_ineq_iff_chi_deriv`, `abel_ineq_iff_ordered_sum`.
- Section 5.2 ordered Puiseux slopes (`main.tex:1344-1352`): `curveSlopes`, `antitone_curveSlopes`,
  `sum_curveSlopes_eq_natDegree`, `exists_puiseux_roots`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial MvPolynomial Set TauCeti
open scoped Polynomial.Bivariate LaurentSeries

/-! ### Section 1: Puiseux Series in $u = 1/x$, Highest Exponent $h(R)$, and Abel's Inequalities -/

section PuiseuxHighestExp

/-- The variable $x = u^{-1}$ in `TauCeti.puiseuxField K` of additive $u$-valuation $-1$. -/
def puiseuxX (K : Type*) [Field K] : puiseuxField K := puiseuxField.single K (-1) 1
theorem puiseuxX_def (K : Type*) [Field K] : puiseuxX K = puiseuxField.single K (-1) 1 := (rfl)

variable {K : Type*} [Field K]

private lemma coe_puiseux_ne_zero {R : puiseuxField K} (hR : R ≠ 0) :
    (R : HahnSeries ℚ K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hR
private lemma algebraMap_puiseux_eq_single_zero {F : Type*} [Field F] (c : F) :
    algebraMap F (puiseuxField F) c = puiseuxField.single F 0 c := by
  have h1 : puiseuxField.single F 0 (1 : F) = 1 := Subtype.ext (by simp [puiseuxField.coe_single])
  simpa [h1] using puiseuxField.algebraMap_mul_single c 0 (1 : F)

@[simp] theorem puiseuxX_ne_zero : puiseuxX K ≠ 0 := by simp [puiseuxX_def]
theorem addVal_puiseuxX : puiseuxField.addVal K (puiseuxX K) = (-1 : ℚ) :=
  puiseuxField.addVal_single (-1) one_ne_zero

/-- The highest exponent $h(R) \in \mathbb{Q} \cup \{\bot\}$ of $x = u^{-1}$ in $R$. -/
def puiseuxHighestExp (R : puiseuxField K) : WithBot ℚ :=
  match puiseuxField.addVal K R with | ⊤ => ⊥ | (q : ℚ) => (-q : ℚ)
theorem puiseuxHighestExp_def (R : puiseuxField K) :
    puiseuxHighestExp R = match puiseuxField.addVal K R with | ⊤ => ⊥ | (q : ℚ) => (-q : ℚ) := (rfl)
/-- The rational highest exponent $h(R) = -\mathrm{ord}_u(R) \in \mathbb{Q}$ for $R \neq 0$. -/
def puiseuxExp {R : puiseuxField K} (_hR : R ≠ 0) : ℚ := -(R : HahnSeries ℚ K).order
theorem puiseuxExp_def {R : puiseuxField K} (hR : R ≠ 0) :
    puiseuxExp hR = -(R : HahnSeries ℚ K).order := (rfl)
@[simp] theorem puiseuxHighestExp_zero : puiseuxHighestExp (0 : puiseuxField K) = ⊥ := by
  simp [puiseuxHighestExp_def]
/-- For nonzero $R$, `puiseuxHighestExp R` is the coercion of `puiseuxExp hR`. -/
theorem puiseuxHighestExp_of_ne_zero {R : puiseuxField K} (hR : R ≠ 0) :
    puiseuxHighestExp R = (puiseuxExp hR : WithBot ℚ) := by
  have htop := (HahnSeries.order_eq_orderTop_of_ne_zero (coe_puiseux_ne_zero hR)).symm
  simp [puiseuxHighestExp_def, puiseuxField.addVal_apply, htop, puiseuxExp_def]
@[simp] theorem puiseuxHighestExp_eq_bot_iff {R : puiseuxField K} :
    puiseuxHighestExp R = ⊥ ↔ R = 0 := by
  by_cases hR : R = 0; · simp [hR]
  rw [puiseuxHighestExp_of_ne_zero hR]; exact iff_of_false WithBot.coe_ne_bot hR
@[simp] theorem puiseuxHighestExp_neg (R : puiseuxField K) :
    puiseuxHighestExp (-R) = puiseuxHighestExp R := by
  simp [puiseuxHighestExp_def, AddValuation.map_neg]
@[simp] theorem puiseuxHighestExp_puiseuxX : puiseuxHighestExp (puiseuxX K) = (1 : ℚ) := by
  rw [puiseuxHighestExp_def, addVal_puiseuxX]; simp
@[simp] theorem puiseuxExp_puiseuxX : puiseuxExp (puiseuxX_ne_zero (K := K)) = 1 :=
  WithBot.coe_injective <| by rw [← puiseuxHighestExp_of_ne_zero, puiseuxHighestExp_puiseuxX]

/-- Every field scalar $c \in K$ has highest exponent $\le 0$ in `puiseuxField K`. -/
theorem puiseuxHighestExp_algebraMap_le_zero (c : K) :
    puiseuxHighestExp (algebraMap K (puiseuxField K) c) ≤ (0 : ℚ) := by
  by_cases hc : c = 0; · simp [hc]
  rw [algebraMap_puiseux_eq_single_zero, puiseuxHighestExp_def, puiseuxField.addVal_single 0 hc]
  simp

/-- Multiplicativity $h(R_1 R_2) = h(R_1) + h(R_2)$ of the highest exponent. -/
theorem puiseuxHighestExp_mul (R₁ R₂ : puiseuxField K) :
    puiseuxHighestExp (R₁ * R₂) = puiseuxHighestExp R₁ + puiseuxHighestExp R₂ := by
  by_cases h1 : R₁ = 0; · simp [h1]
  by_cases h2 : R₂ = 0; · simp [h2]
  rw [puiseuxHighestExp_of_ne_zero (mul_ne_zero h1 h2), puiseuxHighestExp_of_ne_zero h1,
    puiseuxHighestExp_of_ne_zero h2, ← WithBot.coe_add, WithBot.coe_eq_coe, puiseuxExp_def,
    puiseuxExp_def, puiseuxExp_def, MulMemClass.coe_mul,
    HahnSeries.order_mul (coe_puiseux_ne_zero h1) (coe_puiseux_ne_zero h2), neg_add]

@[simp] theorem puiseuxHighestExp_pow (R : puiseuxField K) (m : ℕ) :
    puiseuxHighestExp (R ^ m) = m • puiseuxHighestExp R := by
  induction m with
  | zero => simp [puiseuxHighestExp_def]
  | succ m ih => rw [pow_succ, puiseuxHighestExp_mul, ih, succ_nsmul]

/-- Multiplicativity of `puiseuxExp` on nonzero Puiseux series. -/
theorem puiseuxExp_mul {R₁ R₂ : puiseuxField K} (h₁ : R₁ ≠ 0) (h₂ : R₂ ≠ 0) :
    puiseuxExp (mul_ne_zero h₁ h₂) = puiseuxExp h₁ + puiseuxExp h₂ :=
  WithBot.coe_injective <| by rw [← puiseuxHighestExp_of_ne_zero, puiseuxHighestExp_mul,
    puiseuxHighestExp_of_ne_zero h₁, puiseuxHighestExp_of_ne_zero h₂, WithBot.coe_add]
/-- Inversion rule $h(R^{-1}) = -h(R)$ for nonzero Puiseux series. -/
theorem puiseuxExp_inv {R : puiseuxField K} (hR : R ≠ 0) :
    puiseuxExp (inv_ne_zero hR) = -puiseuxExp hR := by
  have h0 : puiseuxExp hR + puiseuxExp (inv_ne_zero hR) = 0 :=
    (puiseuxExp_mul hR (inv_ne_zero hR)).symm.trans <| WithBot.coe_injective <| by
      rw [← puiseuxHighestExp_of_ne_zero, mul_inv_cancel₀ hR]; simp [puiseuxHighestExp_def]
  linarith
/-- Quotient rule $h(R_1 / R_2) = h(R_1) - h(R_2)$ for nonzero Puiseux series. -/
theorem puiseuxExp_div {R₁ R₂ : puiseuxField K} (h₁ : R₁ ≠ 0) (h₂ : R₂ ≠ 0) :
    puiseuxExp (div_ne_zero h₁ h₂) = puiseuxExp h₁ - puiseuxExp h₂ := by
  rw [show puiseuxExp (div_ne_zero h₁ h₂) = puiseuxExp (mul_ne_zero h₁ (inv_ne_zero h₂)) by
      simp only [puiseuxExp_def, div_eq_mul_inv],
    puiseuxExp_mul h₁ (inv_ne_zero h₂), puiseuxExp_inv h₂, sub_eq_add_neg]
/-- Whenever $h(R_1) \le h(R_2)$, the quotient satisfies $h(R_1 / R_2) \le 0$. -/
theorem puiseuxHighestExp_div_le_zero_of_le {R₁ R₂ : puiseuxField K}
    (hle : puiseuxHighestExp R₁ ≤ puiseuxHighestExp R₂) :
    puiseuxHighestExp (R₁ / R₂) ≤ (0 : ℚ) := by
  by_cases h1 : R₁ = 0; · simp [h1]
  by_cases h2 : R₂ = 0; · simp [h2]
  rw [puiseuxHighestExp_of_ne_zero h1, puiseuxHighestExp_of_ne_zero h2, WithBot.coe_le_coe] at hle
  rw [puiseuxHighestExp_of_ne_zero (div_ne_zero h1 h2), WithBot.coe_le_coe, puiseuxExp_div h1 h2]
  linarith

/-- Ultrametric inequality $h(R_1 + R_2) \le \max(h(R_1), h(R_2))$. -/
theorem puiseuxHighestExp_add_le (R₁ R₂ : puiseuxField K) :
    puiseuxHighestExp (R₁ + R₂) ≤ max (puiseuxHighestExp R₁) (puiseuxHighestExp R₂) := by
  by_cases h12 : R₁ + R₂ = 0; · simp [h12]
  by_cases h1 : R₁ = 0; · subst h1; simp
  by_cases h2 : R₂ = 0; · subst h2; simp
  rw [puiseuxHighestExp_of_ne_zero h12, puiseuxHighestExp_of_ne_zero h1,
    puiseuxHighestExp_of_ne_zero h2, ← WithBot.coe_max, WithBot.coe_le_coe,
    puiseuxExp_def, puiseuxExp_def, puiseuxExp_def, le_max_iff]
  have hne : (R₁ : HahnSeries ℚ K) + (R₂ : HahnSeries ℚ K) ≠ 0 := by
    rw [← IntermediateField.coe_add]; exact coe_puiseux_ne_zero h12
  have hmin : min (R₁ : HahnSeries ℚ K).order (R₂ : HahnSeries ℚ K).order ≤
      (R₁ + R₂ : puiseuxField K).1.order := by
    simpa only [IntermediateField.coe_add] using HahnSeries.min_order_le_order_add hne
  rcases min_le_iff.mp hmin with h | h <;> [left; right] <;> linarith

/-- Ultrametric bound for finite sums of Puiseux series beneath a strict upper bound $q$. -/
theorem puiseuxHighestExp_sum_lt {ι : Type*} (s : Finset ι) (f : ι → puiseuxField K) (q : ℚ)
    (hf : ∀ i ∈ s, puiseuxHighestExp (f i) < (q : WithBot ℚ)) :
    puiseuxHighestExp (∑ i ∈ s, f i) < (q : WithBot ℚ) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (puiseuxHighestExp_add_le _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Ultrametric equality $h(R_1 + R_2) = \max(h(R_1), h(R_2))$ when $h(R_1) \neq h(R_2)$. -/
theorem puiseuxHighestExp_add_eq_max {R₁ R₂ : puiseuxField K}
    (hne : puiseuxHighestExp R₁ ≠ puiseuxHighestExp R₂) :
    puiseuxHighestExp (R₁ + R₂) = max (puiseuxHighestExp R₁) (puiseuxHighestExp R₂) := by
  have haux : ∀ {A B : puiseuxField K}, puiseuxHighestExp A < puiseuxHighestExp B →
      puiseuxHighestExp B ≤ puiseuxHighestExp (A + B) := fun {A B} hlt ↦ by
    by_contra hnot; have hle := puiseuxHighestExp_add_le (A + B) (-A)
    rw [show (A + B) + (-A) = B by abel, puiseuxHighestExp_neg] at hle
    exact (max_lt (lt_of_not_ge hnot) hlt).not_ge hle
  refine le_antisymm (puiseuxHighestExp_add_le R₁ R₂) ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]; exact haux hlt
  · rw [max_eq_left hgt.le, add_comm]; exact haux hgt

/-- For any nonzero univariate polynomial $p \in K[X]$, $h(p(x)) = \deg p$. -/
theorem puiseuxHighestExp_aeval_puiseuxX {p : K[X]} (hp : p ≠ 0) :
    puiseuxHighestExp (Polynomial.aeval (puiseuxX K) p) = (p.natDegree : ℚ) := by
  have hsum : (Polynomial.aeval (puiseuxX K) p : HahnSeries ℚ K) =
      ∑ i ∈ p.support, HahnSeries.single (-(i : ℚ)) (p.coeff i) := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      AddSubmonoidClass.coe_finsetSum, puiseuxX_def, puiseuxField.single_pow,
      puiseuxField.algebraMap_mul_single, puiseuxField.coe_single, mul_one, mul_neg, one_pow]
  have hcd : (Polynomial.aeval (puiseuxX K) p : HahnSeries ℚ K).coeff (-(p.natDegree : ℚ)) =
      p.leadingCoeff := by
    rw [hsum, HahnSeries.coeff_sum, Finset.sum_eq_single p.natDegree]
    · rw [HahnSeries.coeff_single_same, Polynomial.leadingCoeff]
    · exact fun _ _ h ↦
        HahnSeries.coeff_single_of_ne (neg_injective.ne (Nat.cast_injective.ne h.symm))
    · exact fun h ↦ (h (Polynomial.natDegree_mem_support_of_ne_zero hp)).elim
  have haev : Polynomial.aeval (puiseuxX K) p ≠ 0 := fun h0 ↦
    Polynomial.leadingCoeff_ne_zero.mpr hp (by simpa [h0] using hcd.symm)
  rw [puiseuxHighestExp_of_ne_zero haev, WithBot.coe_eq_coe, puiseuxExp_def, neg_eq_iff_eq_neg]
  refine le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (hcd ▸ Polynomial.leadingCoeff_ne_zero.mpr hp))
    ((HahnSeries.le_order_iff_forall (coe_puiseux_ne_zero haev)).mpr fun q hq ↦ by
      rw [hsum, HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun i hi ↦ HahnSeries.coeff_single_of_ne ?_
      have := neg_le_neg (Nat.cast_le (α := ℚ).mpr (Polynomial.le_natDegree_of_mem_supp i hi))
      linarith)

/-- The $K$-linear functional $\varPi$ extracting the coefficient of $1/x = u^1$. -/
def puiseuxPi : puiseuxField K →ₗ[K] K :=
  (puiseuxField.residue K).comp (LinearMap.mulLeft K (puiseuxX K ^ 2))
theorem puiseuxPi_def (R : puiseuxField K) :
    puiseuxPi R = puiseuxField.residue K (puiseuxX K ^ 2 * R) := (rfl)
@[simp] theorem puiseuxPi_apply (R : puiseuxField K) :
    puiseuxPi R = (R : HahnSeries ℚ K).coeff 1 := by
  rw [puiseuxPi_def, puiseuxField.residue_apply, MulMemClass.coe_mul, puiseuxX_def,
    puiseuxField.single_pow, puiseuxField.coe_single, show (2 : ℕ) * (-1 : ℚ) = -2 by norm_num,
    one_pow, HahnSeries.coeff_single_mul, one_mul]; norm_num

/-- Any Puiseux series with $h(R) < -1$ has $\varPi(R) = 0$. -/
theorem puiseuxPi_eq_zero_of_puiseuxHighestExp_lt {R : puiseuxField K}
    (hR : puiseuxHighestExp R < (-1 : ℚ)) : puiseuxPi R = 0 := by
  rw [puiseuxPi_apply]; by_cases h0 : R = 0; · simp [h0]
  rw [puiseuxHighestExp_of_ne_zero h0, WithBot.coe_lt_coe, puiseuxExp_def] at hR
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop <| by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (coe_puiseux_ne_zero h0), WithTop.coe_lt_coe]
    linarith

/-- If $h(F_\ell) < -1$ and $h(Q_\ell) \le 0$ on $s$, then $\varPi(\sum_{\ell \in s} F_\ell Q_\ell)
= 0$. -/
theorem puiseuxPi_sum_mul_eq_zero {ι : Type*} (s : Finset ι) (F Q : ι → puiseuxField K)
    (hF : ∀ ℓ ∈ s, puiseuxHighestExp (F ℓ) < (-1 : ℚ))
    (hQ : ∀ ℓ ∈ s, puiseuxHighestExp (Q ℓ) ≤ (0 : ℚ)) :
    puiseuxPi (∑ ℓ ∈ s, F ℓ * Q ℓ) = 0 := by
  rw [map_sum]; refine Finset.sum_eq_zero fun ℓ hℓ ↦ puiseuxPi_eq_zero_of_puiseuxHighestExp_lt ?_
  by_cases hFQ : F ℓ * Q ℓ = 0; · simp [hFQ]
  obtain ⟨hF0, hQ0⟩ := mul_ne_zero_iff.mp hFQ
  have h1 := hF ℓ hℓ; have h2 := hQ ℓ hℓ
  rw [puiseuxHighestExp_of_ne_zero hF0, WithBot.coe_lt_coe] at h1
  rw [puiseuxHighestExp_of_ne_zero hQ0, WithBot.coe_le_coe] at h2
  rw [puiseuxHighestExp_of_ne_zero hFQ, WithBot.coe_lt_coe, puiseuxExp_mul hF0 hQ0]; linarith

/-- A tuple $y^{(0)}, \dots, y^{(n-1)}$ has **distinct highest terms** if all $y^{(\ell)} \neq 0$
and distinct indices with equal $h$ have distinct leading coefficients. -/
def HasDistinctHighestTerms {n : ℕ} (y : Fin n → puiseuxField K) : Prop :=
  (∀ ℓ, y ℓ ≠ 0) ∧ ∀ ℓ k, ℓ ≠ k → puiseuxHighestExp (y ℓ) = puiseuxHighestExp (y k) →
    (y ℓ : HahnSeries ℚ K).leadingCoeff ≠ (y k : HahnSeries ℚ K).leadingCoeff
theorem hasDistinctHighestTerms_def {n : ℕ} (y : Fin n → puiseuxField K) :
    HasDistinctHighestTerms y ↔ (∀ ℓ, y ℓ ≠ 0) ∧ ∀ ℓ k, ℓ ≠ k →
      puiseuxHighestExp (y ℓ) = puiseuxHighestExp (y k) →
        (y ℓ : HahnSeries ℚ K).leadingCoeff ≠ (y k : HahnSeries ℚ K).leadingCoeff := (Iff.rfl)
theorem HasDistinctHighestTerms.ne_zero {n : ℕ} {y : Fin n → puiseuxField K}
    (hy : HasDistinctHighestTerms y) (ℓ : Fin n) : y ℓ ≠ 0 := hy.1 ℓ

/-- Characterization of `HasDistinctHighestTerms` by $h(y^{(\ell)} - y^{(k)}) = \max(h_\ell, h_k)$
for $\ell \neq k$. -/
theorem hasDistinctHighestTerms_iff_max {n : ℕ} {y : Fin n → puiseuxField K} :
    HasDistinctHighestTerms y ↔ (∀ ℓ, y ℓ ≠ 0) ∧ ∀ ℓ k, ℓ ≠ k →
      puiseuxHighestExp (y ℓ - y k) = max (puiseuxHighestExp (y ℓ)) (puiseuxHighestExp (y k)) := by
  rw [hasDistinctHighestTerms_def]
  refine ⟨fun ⟨hnz, hlead⟩ ↦ ⟨hnz, fun ℓ k hne ↦ ?_⟩,
    fun ⟨hnz, hmax⟩ ↦ ⟨hnz, fun ℓ k hne heq hlc ↦ ?_⟩⟩
  · by_cases heq : puiseuxHighestExp (y ℓ) = puiseuxHighestExp (y k)
    · have hl := hlead ℓ k hne heq
      rw [puiseuxHighestExp_of_ne_zero (hnz ℓ), puiseuxHighestExp_of_ne_zero (hnz k),
        WithBot.coe_eq_coe, puiseuxExp_def, puiseuxExp_def, neg_inj] at heq
      have hcnz : (y ℓ - y k : puiseuxField K).1.coeff (y ℓ : HahnSeries ℚ K).order ≠ 0 := by
        rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, sub_ne_zero]
        simpa [HahnSeries.leadingCoeff_eq, heq] using hl
      have hsub : y ℓ - y k ≠ 0 := fun h0 ↦ hcnz (by simp [h0])
      refine le_antisymm (by simpa [sub_eq_add_neg] using puiseuxHighestExp_add_le (y ℓ) (-y k)) ?_
      rw [puiseuxHighestExp_of_ne_zero hsub, puiseuxHighestExp_of_ne_zero (hnz ℓ),
        puiseuxHighestExp_of_ne_zero (hnz k), puiseuxExp_def, puiseuxExp_def, puiseuxExp_def,
        ← heq, max_self, WithBot.coe_le_coe, neg_le_neg_iff]
      exact HahnSeries.order_le_of_coeff_ne_zero hcnz
    · rw [sub_eq_add_neg, puiseuxHighestExp_add_eq_max (by rwa [puiseuxHighestExp_neg]),
        puiseuxHighestExp_neg]
  · have hm := hmax ℓ k hne; rw [heq, max_self] at hm
    have hsub : y ℓ - y k ≠ 0 := fun h0 ↦
      puiseuxHighestExp_eq_bot_iff.not.mpr (hnz k) (by simpa [h0] using hm.symm)
    rw [puiseuxHighestExp_of_ne_zero (hnz ℓ), puiseuxHighestExp_of_ne_zero (hnz k),
      WithBot.coe_eq_coe, puiseuxExp_def, puiseuxExp_def, neg_inj] at heq
    rw [puiseuxHighestExp_of_ne_zero hsub, puiseuxHighestExp_of_ne_zero (hnz k),
      WithBot.coe_eq_coe, puiseuxExp_def, puiseuxExp_def, neg_inj] at hm
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← heq] at hlc
    have hcz : (y ℓ - y k : puiseuxField K).1.coeff (y k : HahnSeries ℚ K).order = 0 := by
      rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, ← heq]; exact sub_eq_zero.mpr hlc
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (coe_puiseux_ne_zero hsub)) (hm ▸ hcz)

theorem HasDistinctHighestTerms.sub_ne_zero {n : ℕ} {y : Fin n → puiseuxField K}
    (hy : HasDistinctHighestTerms y) {ℓ k : Fin n} (hne : ℓ ≠ k) : y ℓ - y k ≠ 0 := fun h0 ↦ by
  have hm := ((hasDistinctHighestTerms_iff_max.mp hy).2 ℓ k hne).symm
  rw [h0, puiseuxHighestExp_zero, max_eq_bot] at hm
  exact hy.ne_zero ℓ (puiseuxHighestExp_eq_bot_iff.mp hm.1)

/-- For antitone $h$ and $\ell < k$, $h(y^{(\ell)} - y^{(k)}) = h_\ell$. -/
theorem puiseuxHighestExp_sub_of_lt {n : ℕ} {y : Fin n → puiseuxField K}
    (hy : HasDistinctHighestTerms y) (hant : Antitone (fun j ↦ puiseuxExp (hy.ne_zero j)))
    {ℓ k : Fin n} (hℓk : ℓ < k) :
    puiseuxHighestExp (y ℓ - y k) = (puiseuxExp (hy.ne_zero ℓ) : WithBot ℚ) := by
  rw [(hasDistinctHighestTerms_iff_max.mp hy).2 ℓ k hℓk.ne,
    puiseuxHighestExp_of_ne_zero (hy.ne_zero ℓ), puiseuxHighestExp_of_ne_zero (hy.ne_zero k),
    ← WithBot.coe_max, WithBot.coe_eq_coe, max_eq_left (hant hℓk.le)]

/-- Derivative evaluation $(\prod_k (Y - y^{(k)}))'(y^{(\ell)}) = \prod_{k \neq \ell}
(y^{(\ell)} - y^{(k)})$. -/
theorem eval_derivative_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ} (y : Fin n → R) (ℓ : Fin n) :
    (∏ k : Fin n, (Polynomial.X - Polynomial.C (y k))).derivative.eval (y ℓ) =
      ∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k) := by
  change Polynomial.evalRingHom (y ℓ) _ = _
  rw [Polynomial.derivative_prod_finset, map_sum, Finset.sum_eq_single ℓ]
  · simp
  · intro a _ haℓ; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨haℓ.symm, Finset.mem_univ ℓ⟩) (by simp),
      zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ ℓ)).elim

/-- Highest exponent of $\chi'(y^{(\ell)}) = \prod_{k \neq \ell} (y^{(\ell)} - y^{(k)})$ under
antitone ordering and distinct highest terms. -/
theorem puiseuxExp_prod_sub_erase {n : ℕ} {y : Fin n → puiseuxField K}
    (hy : HasDistinctHighestTerms y) (hant : Antitone (fun j ↦ puiseuxExp (hy.ne_zero j)))
    (ℓ : Fin n) :
    ∃ hd : (∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k)) ≠ 0,
      puiseuxExp hd = (∑ k ∈ Finset.Iio ℓ, puiseuxExp (hy.ne_zero k)) +
        ((n - 1 - ℓ.val : ℕ) : ℚ) * puiseuxExp (hy.ne_zero ℓ) := by
  have hd : (∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hy.sub_ne_zero (Finset.ne_of_mem_erase hk).symm
  refine ⟨hd, WithBot.coe_injective ?_⟩
  have hprod : ∀ s : Finset (Fin n), puiseuxHighestExp (∏ k ∈ s, (y ℓ - y k)) =
      ∑ k ∈ s, puiseuxHighestExp (y ℓ - y k) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [puiseuxHighestExp_def]
    | cons a s _ ih => rw [Finset.prod_cons, puiseuxHighestExp_mul, ih, Finset.sum_cons]
  have hcoe : ∀ (s : Finset (Fin n)) (f : Fin n → ℚ),
      ((∑ i ∈ s, f i : ℚ) : WithBot ℚ) = ∑ i ∈ s, (f i : WithBot ℚ) := fun s f ↦ by
    classical induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, WithBot.coe_add, ih]
  rw [← puiseuxHighestExp_of_ne_zero hd, hprod,
    show Finset.univ.erase ℓ = Finset.Iio ℓ ∪ Finset.Ioi ℓ by ext k; simp [ne_comm],
    Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦
      lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)), WithBot.coe_add, hcoe]
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [← neg_sub (y k) (y ℓ), puiseuxHighestExp_neg]
      exact puiseuxHighestExp_sub_of_lt hy hant (Finset.mem_Iio.mp hk)
  · rw [Finset.sum_congr rfl fun k hk ↦ puiseuxHighestExp_sub_of_lt hy hant (Finset.mem_Ioi.mp hk),
      Finset.sum_const, Fin.card_Ioi, ← WithBot.coe_nsmul, nsmul_eq_mul]

/-- Equivalence between $h(x^a y^m / d) < -1$ and $a < h(d) - m\,h(y) - 1$ for nonzero $y, d$. -/
theorem abel_ineq_iff_chi_deriv {y d : puiseuxField K} (hy : y ≠ 0) (hd : d ≠ 0) (a m : ℕ) :
    puiseuxHighestExp (puiseuxX K ^ a * y ^ m / d) < (-1 : ℚ) ↔
      (a : ℚ) < puiseuxExp hd - (m : ℚ) * puiseuxExp hy - 1 := by
  have hnum := mul_ne_zero (pow_ne_zero a (puiseuxX_ne_zero (K := K))) (pow_ne_zero m hy)
  have hmul : puiseuxExp hnum = (a : ℚ) + (m : ℚ) * puiseuxExp hy := WithBot.coe_injective <| by
    rw [← puiseuxHighestExp_of_ne_zero hnum, puiseuxHighestExp_mul, puiseuxHighestExp_pow,
      puiseuxHighestExp_pow, puiseuxHighestExp_puiseuxX, puiseuxHighestExp_of_ne_zero hy,
      ← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, nsmul_eq_mul, nsmul_eq_mul,
      mul_one]
  rw [puiseuxHighestExp_of_ne_zero (div_ne_zero hnum hd), WithBot.coe_lt_coe,
    puiseuxExp_div hnum hd, hmul]; constructor <;> intro h <;> linarith

/-- Equivalence between $h(x^a (y^{(\ell)})^m / \chi'(y^{(\ell)})) < -1$ and the ordered linear
inequality $a < \sum_{k < \ell} h_k + (n - 1 - \ell - m) h_\ell - 1$. -/
theorem abel_ineq_iff_ordered_sum {n : ℕ} {y : Fin n → puiseuxField K}
    (hy : HasDistinctHighestTerms y) (hant : Antitone (fun j ↦ puiseuxExp (hy.ne_zero j)))
    (a m : ℕ) :
    (∀ ℓ : Fin n, puiseuxHighestExp (puiseuxX K ^ a * y ℓ ^ m /
        (∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k))) < (-1 : ℚ)) ↔
      ∀ ℓ : Fin n, (a : ℚ) < (∑ k ∈ Finset.Iio ℓ, puiseuxExp (hy.ne_zero k)) +
        ((n : ℚ) - 1 - ℓ.val - m) * puiseuxExp (hy.ne_zero ℓ) - 1 := by
  refine forall_congr' fun ℓ ↦ ?_
  obtain ⟨hd, hval⟩ := puiseuxExp_prod_sub_erase hy hant ℓ
  have hn : ((n - 1 - ℓ.val : ℕ) : ℚ) = (n : ℚ) - 1 - ℓ.val := by
    have := ℓ.isLt; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [abel_ineq_iff_chi_deriv (hy.ne_zero ℓ) hd a m, hval, hn]
  constructor <;> intro h <;> linarith

end PuiseuxHighestExp

/-! ### Section 2: Bivariate Curve Polynomials, Ordered Slopes $h_\ell$, and Puiseux Roots -/

section CurveSlopesAndRoots

/-- The variable $x = u^{-1}$ in `K⸨X⸩` of valuation $-1$. -/
def laurentX (K : Type*) [Field K] : K⸨X⸩ := HahnSeries.single (-1) 1
theorem laurentX_def (K : Type*) [Field K] : laurentX K = HahnSeries.single (-1) 1 := (rfl)
private def puiseuxRealAddVal (K : Type*) [Field K] : AddValuation (puiseuxField K) (WithTop ℝ) :=
  (puiseuxField.addVal K).map
    { (Rat.castHom ℝ).toAddMonoidHom.withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Rat.cast_le.mpr h } rfl

variable {K : Type*} [Field K]

/-- View $\chi \in K[x, y]$ as a univariate polynomial in $y$ over $K[x]$. -/
def bivarPoly (χ : MvPolynomial (Fin 2) K) : K[X][Y] :=
  (Polynomial.Bivariate.equivMvPolynomial K).symm χ
theorem bivarPoly_def (χ : MvPolynomial (Fin 2) K) :
    bivarPoly χ = (Polynomial.Bivariate.equivMvPolynomial K).symm χ := (rfl)
/-- Evaluate the $x$-coefficients of $\chi(x, y)$ at $x = u^{-1} \in K\⸨u\⸩$. -/
def laurentEvalPoly (χ : MvPolynomial (Fin 2) K) : K⸨X⸩[X] :=
  (bivarPoly χ).map (Polynomial.aeval (laurentX K)).toRingHom
theorem laurentEvalPoly_def (χ : MvPolynomial (Fin 2) K) :
    laurentEvalPoly χ = (bivarPoly χ).map (Polynomial.aeval (laurentX K)).toRingHom := (rfl)

/-- Coefficient compatibility between `bivarPoly χ` and `MvPolynomial.coeff`. -/
theorem coeff_bivarPoly_coeff (χ : MvPolynomial (Fin 2) K) (s : Fin 2 →₀ ℕ) :
    ((bivarPoly χ).coeff (s 1)).coeff (s 0) = χ.coeff s := by
  classical conv_lhs => rw [bivarPoly_def, χ.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ t : Fin 2 →₀ ℕ, (((Polynomial.Bivariate.equivMvPolynomial K).symm
        (MvPolynomial.monomial t (χ.coeff t))).coeff (s 1)).coeff (s 0) =
      if t = s then χ.coeff s else 0 := fun t ↦ by
    rw [Polynomial.Bivariate.equivMvPolynomial_symm_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : s 1 = t 1
    · rw [ite_eq_left h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h0 : s 0 = t 0
      · simp [h0, show t = s from Finsupp.ext fun i ↦ by fin_cases i; exacts [h0.symm, h1.symm]]
      · simp [h0, show t ≠ s from fun h ↦ h0 (h ▸ rfl)]
    · simp [h1, show t ≠ s from fun h ↦ h1 (h ▸ rfl)]
  simp_rw [hterm]; by_cases hs : s ∈ χ.support
  · rw [Finset.sum_ite_eq' _ _ (fun _ ↦ χ.coeff s), ite_eq_left hs]
  · rw [Finset.sum_ite_eq' _ _ (fun _ ↦ χ.coeff s), ite_eq_right hs,
      MvPolynomial.notMem_support_iff.mp hs]

private lemma levelEmbedding_one_laurentX :
    puiseuxField.levelEmbedding K 1 (laurentX K) = puiseuxX K := Subtype.ext <| by
  rw [puiseuxField.coe_levelEmbedding, puiseuxX_def, puiseuxField.coe_single, laurentX_def,
    LaurentSeries.ramifiedEmbedding_single]; simp
private lemma levelEmbedding_one_aeval (p : K[X]) :
    puiseuxField.levelEmbedding K 1 (Polynomial.aeval (laurentX K) p) =
      Polynomial.aeval (puiseuxX K) p := by
  change ((puiseuxField.levelEmbedding K 1).comp (Polynomial.aeval (laurentX K))) p =
    (Polynomial.aeval (puiseuxX K)) p
  exact AlgHom.congr_fun (Polynomial.algHom_ext (by simp [levelEmbedding_one_laurentX])) p
private lemma puiseuxRealAddVal_apply (R : puiseuxField K) :
    puiseuxRealAddVal K R = (puiseuxField.addVal K R).map (Rat.cast : ℚ → ℝ) := rfl
private lemma puiseuxRealAddVal_levelEmbedding_one (f : K⸨X⸩) :
    puiseuxRealAddVal K (puiseuxField.levelEmbedding K 1 f) = LaurentSeries.realAddVal K f := by
  rw [puiseuxRealAddVal_apply, puiseuxField.addVal_levelEmbedding, LaurentSeries.realAddVal_apply,
    WithTop.map_map]; congr 1; ext k; simp
private lemma puiseuxRealAddVal_eq_top_iff {R : puiseuxField K} :
    puiseuxRealAddVal K R = ⊤ ↔ R = 0 := by
  rw [puiseuxRealAddVal_apply, WithTop.map_eq_top_iff, puiseuxField.addVal_apply,
    HahnSeries.orderTop_eq_top, ZeroMemClass.coe_eq_zero]
private lemma neg_untop₀_puiseuxRealAddVal {R : puiseuxField K} (hR : R ≠ 0) :
    -(puiseuxRealAddVal K R).untop₀ = (puiseuxExp hR : ℝ) := by
  rw [puiseuxRealAddVal_apply, puiseuxField.addVal_apply,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (coe_puiseux_ne_zero hR),
    WithTop.map_coe, WithTop.untop₀_coe, puiseuxExp_def, Rat.cast_neg]

/-- Real additive valuation of $p(x) \in K\⸨u\⸩$ at $x = u^{-1}$ equals $-\deg p$. -/
theorem realAddVal_aeval_laurentX {p : K[X]} (hp : p ≠ 0) :
    LaurentSeries.realAddVal K (Polynomial.aeval (laurentX K) p) =
      ((-(p.natDegree : ℤ) : ℝ) : WithTop ℝ) := by
  rw [← puiseuxRealAddVal_levelEmbedding_one, levelEmbedding_one_aeval]
  have h := puiseuxHighestExp_aeval_puiseuxX (K := K) hp
  have hne := puiseuxHighestExp_eq_bot_iff.not.mp (h ▸ WithBot.coe_ne_bot)
  rw [puiseuxHighestExp_of_ne_zero hne, WithBot.coe_eq_coe] at h
  rw [← WithTop.coe_untop₀_of_ne_top (mt puiseuxRealAddVal_eq_top_iff.mp hne), WithTop.coe_eq_coe]
  have hneg := neg_untop₀_puiseuxRealAddVal hne; rw [h] at hneg; push_cast at hneg ⊢; linarith

private lemma aeval_laurentX_ne_zero {p : K[X]} (hp : p ≠ 0) :
    Polynomial.aeval (laurentX K) p ≠ 0 := fun h0 ↦
  WithTop.top_ne_coe ((AddValuation.map_zero (LaurentSeries.realAddVal K)).symm.trans
    (h0 ▸ realAddVal_aeval_laurentX hp))
private lemma laurentEvalPoly_map_levelEmbedding (χ : MvPolynomial (Fin 2) K) :
    (laurentEvalPoly χ).map (puiseuxField.levelEmbedding K 1).toRingHom =
      (bivarPoly χ).map (Polynomial.aeval (puiseuxX K)).toRingHom := by
  rw [laurentEvalPoly_def, Polynomial.map_map]; congr 1; exact RingHom.ext levelEmbedding_one_aeval

/-- Monicity, degree, and vanishing trailing degree of `laurentEvalPoly χ` when $\chi$ is monic in
$y$ with $\chi(0,0) \neq 0$. -/
theorem laurentEvalPoly_monic_props {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) :
    (laurentEvalPoly χ).Monic ∧ (laurentEvalPoly χ).natDegree = (bivarPoly χ).natDegree ∧
      (laurentEvalPoly χ).natTrailingDegree = 0 := by
  have hc0 : (bivarPoly χ).coeff 0 ≠ 0 := fun hz ↦
    h0 (by simpa [hz] using (coeff_bivarPoly_coeff χ 0).symm)
  exact ⟨hmon.map _, hmon.natDegree_map _, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by
    rw [laurentEvalPoly_def, Polynomial.coeff_map]; exact aeval_laurentX_ne_zero hc0))⟩

private lemma curveSlope_isRat {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (k : Fin (bivarPoly χ).natDegree) :
    ∃ q : ℚ, (q : ℝ) = unitSlope ((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K))
      ((bivarPoly χ).natDegree - 1 - k.val) := by
  set f := laurentEvalPoly χ; set v := LaurentSeries.realAddVal K
  set g := f.newtonPolygon v; set j := (bivarPoly χ).natDegree - 1 - k.val
  obtain ⟨hm, hdeg, htr⟩ := laurentEvalPoly_monic_props hmon h0
  have hv : ∀ x, v x = ⊤ → x = 0 := fun _ h ↦ LaurentSeries.realAddVal_eq_top_iff.mp h
  obtain ⟨l, u, hf⟩ :=
    Polynomial.exists_isFiniteFace_newtonPolygon (hm.newtonPolygon_ne_top v) (unitSlope g j)
  have hedge : j ∈ finiteEdges g := by
    rw [Polynomial.finiteEdges_newtonPolygon _ _ hv, hdeg, htr]; exact ⟨Nat.zero_le _, by omega⟩
  have hlj : l ≤ j := by
    by_contra hlt
    exact (hf.unitSlope_lt (f.isConvexSeq_newtonPolygon v) hedge (Nat.lt_of_not_ge hlt)).ne rfl
  have hju : j < u := by
    by_contra hge
    exact (hf.lt_unitSlope (f.isConvexSeq_newtonPolygon v) hedge (Nat.le_of_not_lt hge)).ne' rfl
  have hint : ∀ m, v (f.coeff m) ≠ ⊤ → ∃ z : ℤ, v (f.coeff m) = ((z : ℝ) : WithTop ℝ) :=
    fun m hm' ↦ by
      have hcm : (bivarPoly χ).coeff m ≠ 0 := fun hz ↦ hm' (by simp [f, laurentEvalPoly_def, hz])
      exact ⟨-((bivarPoly χ).coeff m).natDegree, by
        change LaurentSeries.realAddVal K (f.coeff m) = _
        rw [show f.coeff m = Polynomial.aeval (laurentX K) ((bivarPoly χ).coeff m) by
          simp [f, laurentEvalPoly_def], realAddVal_aeval_laurentX hcm]; simp⟩
  obtain ⟨q, hq, _⟩ :=
    (f.isLowerConvexEnvelope_newtonPolygon v).exists_rat_eq_and_den_dvd_of_isFiniteFace hint hf
      (lt_of_le_of_lt hlj hju)
  exact ⟨q, hq⟩

/-- Ordered rational highest exponents $h_0 \ge h_1 \ge \cdots \ge h_{n-1}$ read from the Newton
polygon of $\chi(x, y)$ at $u = 1/x$. -/
def curveSlopes (χ : MvPolynomial (Fin 2) K) (k : Fin (bivarPoly χ).natDegree) : ℚ :=
  @dite _ (∃ q : ℚ, (q : ℝ) = unitSlope
      ((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K))
      ((bivarPoly χ).natDegree - 1 - k.val)) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)
theorem curveSlopes_cast {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (k : Fin (bivarPoly χ).natDegree) :
    (curveSlopes χ k : ℝ) = unitSlope
      ((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K))
      ((bivarPoly χ).natDegree - 1 - k.val) := by
  have h := curveSlope_isRat hmon h0 k; rw [curveSlopes, dite_eq_left h]; exact h.choose_spec

/-- The ordered curve slopes $h_0 \ge \cdots \ge h_{n-1}$ are antitone. -/
theorem antitone_curveSlopes {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) : Antitone (curveSlopes χ) := fun i j hij ↦ by
  obtain ⟨_, hdeg, htr⟩ := laurentEvalPoly_monic_props hmon h0
  have hv : ∀ x, LaurentSeries.realAddVal K x = ⊤ → x = 0 :=
    fun _ h ↦ LaurentSeries.realAddVal_eq_top_iff.mp h
  have hfe : finiteEdges ((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)) =
      Set.Ico 0 (bivarPoly χ).natDegree := by
    rw [Polynomial.finiteEdges_newtonPolygon _ _ hv, hdeg, htr]
  have := i.isLt; have := j.isLt
  have hle : (bivarPoly χ).natDegree - 1 - j.val ≤ (bivarPoly χ).natDegree - 1 - i.val := by
    have : i.val ≤ j.val := hij; omega
  have hreal := ((laurentEvalPoly χ).isConvexSeq_newtonPolygon
    (LaurentSeries.realAddVal K)).monotoneOn
    (hfe ▸ ⟨Nat.zero_le _, by omega⟩) (hfe ▸ ⟨Nat.zero_le _, by omega⟩) hle
  rw [← curveSlopes_cast hmon h0 j, ← curveSlopes_cast hmon h0 i] at hreal; exact_mod_cast hreal

/-- Prefix sum of the first $k$ ordered slopes equals the negated Newton-polygon value at $n-k$. -/
theorem sum_curveSlopes_lt_eq_neg_newtonPolygon {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) {k : ℕ} (hk : k ≤ (bivarPoly χ).natDegree) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (bivarPoly χ).natDegree ↦ j.val < k),
        (curveSlopes χ j : ℝ)) =
      -(((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K))
        ((bivarPoly χ).natDegree - k)).untop₀ := by
  set n := (bivarPoly χ).natDegree
  set g := (laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)
  obtain ⟨hm, hdeg, _⟩ := laurentEvalPoly_monic_props hmon h0
  have hgn : g n = (0 : ℝ) := by
    change (laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)
      (bivarPoly χ).natDegree = (0 : ℝ)
    rw [← hdeg, Polynomial.newtonPolygon_natDegree, hm.leadingCoeff, AddValuation.map_one]; rfl
  have htel := eq_coe_add_sum_unitSlope (hgn ▸ WithTop.coe_ne_top) (Nat.sub_le n k)
  rw [hgn, WithTop.coe_eq_coe] at htel
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (curveSlopes χ j : ℝ) =
      ∑ r ∈ Finset.Ico (n - k) n, unitSlope g r :=
    Finset.sum_bij (fun j _ ↦ n - 1 - j.val)
      (fun j hj ↦ by rw [Finset.mem_filter] at hj; rw [Finset.mem_Ico]; have := j.isLt; omega)
      (fun a ha b hb hab ↦ by
        rw [Finset.mem_filter] at ha hb; ext; have := a.isLt; have := b.isLt; omega)
      (fun r hr ↦ by
        rw [Finset.mem_Ico] at hr; exact ⟨⟨n - 1 - r, by omega⟩, by simp; omega, by dsimp; omega⟩)
      (fun j _ ↦ curveSlopes_cast hmon h0 j)
  rw [hbij]; linarith

/-- The sum of all ordered slopes equals $\deg_x p_0(x)$. -/
theorem sum_curveSlopes_eq_natDegree {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) :
    ∑ j : Fin (bivarPoly χ).natDegree, curveSlopes χ j =
      (((bivarPoly χ).coeff 0).natDegree : ℚ) := by
  have hc0 : (bivarPoly χ).coeff 0 ≠ 0 := fun hz ↦
    h0 (by simpa [hz] using (coeff_bivarPoly_coeff χ 0).symm)
  have h := sum_curveSlopes_lt_eq_neg_newtonPolygon hmon h0 le_rfl
  rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt), Nat.sub_self,
    Polynomial.newtonPolygon_apply_zero,
    show (laurentEvalPoly χ).coeff 0 = Polynomial.aeval (laurentX K) ((bivarPoly χ).coeff 0) by
      simp [laurentEvalPoly_def], realAddVal_aeval_laurentX hc0, WithTop.untop₀_coe] at h
  exact_mod_cast (by simpa using h :
    ((∑ j : Fin (bivarPoly χ).natDegree, curveSlopes χ j : ℚ) : ℝ) =
      (((bivarPoly χ).coeff 0).natDegree : ℚ))

/-- If $\chi$ has a nonzero term with positive $x$-degree, then every strict prefix sum
$\sum_{j < k} h_j$ ($1 \le k < n$) is strictly positive, and in particular $h_0 > 0$. -/
theorem sum_curveSlopes_pos_of_exists_pos_x {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hx : ∃ s ∈ χ.support, 0 < s 0) :
    (∀ (k : ℕ), 1 ≤ k → k < (bivarPoly χ).natDegree →
      0 < ∑ j ∈ Finset.univ.filter (fun j : Fin (bivarPoly χ).natDegree ↦ j.val < k),
        curveSlopes χ j) ∧
    (∀ hpos : 0 < (bivarPoly χ).natDegree, 0 < curveSlopes χ ⟨0, hpos⟩) := by
  set n := (bivarPoly χ).natDegree; have hant := antitone_curveSlopes hmon h0
  have hsum_all : 0 ≤ ∑ j : Fin n, curveSlopes χ j :=
    (sum_curveSlopes_eq_natDegree hmon h0).symm ▸ Nat.cast_nonneg _
  have hpos_one : ∀ hpos : 0 < n, 0 < curveSlopes χ ⟨0, hpos⟩ := fun hpos ↦ by
    obtain ⟨s, hs, hs0⟩ := hx
    have hcs : ((bivarPoly χ).coeff (s 1)).coeff (s 0) ≠ 0 :=
      (coeff_bivarPoly_coeff χ s).symm ▸ MvPolynomial.mem_support_iff.mp hs
    have hcj : (bivarPoly χ).coeff (s 1) ≠ 0 := fun hz ↦ hcs (by simp [hz])
    have hs1_le := Polynomial.le_natDegree_of_ne_zero hcj
    have hs0_le := Polynomial.le_natDegree_of_ne_zero hcs
    have hs1_lt : s 1 < n := lt_of_le_of_ne hs1_le fun heq ↦ by
      rw [heq, hmon.coeff_natDegree, Polynomial.natDegree_one] at hs0_le; omega
    obtain ⟨hm, hdeg, htr⟩ := laurentEvalPoly_monic_props hmon h0
    have hv : ∀ x, LaurentSeries.realAddVal K x = ⊤ → x = 0 :=
      fun _ h ↦ LaurentSeries.realAddVal_eq_top_iff.mp h
    have hg_ne : ((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)) (s 1) ≠ ⊤ := by
      rw [(laurentEvalPoly χ).newtonPolygon_ne_top_iff _ hv hm.ne_zero, hdeg, htr]; omega
    have hg_le := (laurentEvalPoly χ).newtonPolygon_le (LaurentSeries.realAddVal K) (s 1)
    rw [← WithTop.coe_untop₀_of_ne_top hg_ne, show (laurentEvalPoly χ).coeff (s 1) =
        Polynomial.aeval (laurentX K) ((bivarPoly χ).coeff (s 1)) by simp [laurentEvalPoly_def],
      realAddVal_aeval_laurentX hcj, WithTop.coe_le_coe] at hg_le
    have hpref := sum_curveSlopes_lt_eq_neg_newtonPolygon hmon h0 (Nat.sub_le n (s 1))
    rw [Nat.sub_sub_self hs1_le] at hpref
    have h1 : (1 : ℝ) ≤ ((bivarPoly χ).coeff (s 1)).natDegree :=
      Nat.one_le_cast.mpr (lt_of_lt_of_le hs0 hs0_le)
    by_contra hle; push Not at hle
    have hsum_np : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - s 1),
        (curveSlopes χ j : ℝ) ≤ 0 := Finset.sum_nonpos fun j _ ↦ by
      exact_mod_cast (hant (Fin.le_def.mpr (Nat.zero_le j.val) : (⟨0, hpos⟩ : Fin n) ≤ j)).trans hle
    push_cast at hg_le; linarith
  refine ⟨fun k hk1 hkn ↦ ?_, hpos_one⟩
  by_cases hnn : 0 ≤ curveSlopes χ ⟨k, hkn⟩
  · have hmem0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
      simp; omega
    rw [← Finset.add_sum_erase _ _ hmem0]
    have hrest : 0 ≤ ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).erase ⟨0, by omega⟩,
        curveSlopes χ j := Finset.sum_nonneg fun j hj ↦ hnn.trans (hant (Fin.le_def.mpr (by
      dsimp only; have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2; omega)))
    linarith [hpos_one (by omega)]
  · push Not at hnn
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ j.val < k) (curveSlopes χ)
    have hmemk : (⟨k, hkn⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n ↦ ¬j.val < k) := by simp
    have hrest : ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ ¬j.val < k)).erase ⟨k, hkn⟩,
        curveSlopes χ j ≤ 0 := Finset.sum_nonpos fun j hj ↦ (hant (Fin.le_def.mpr (by
      dsimp only; have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2; omega))).trans
      hnn.le
    have := Finset.add_sum_erase _ (curveSlopes χ) hmemk; linarith

/-- Multiset of Newton slopes of `laurentEvalPoly χ` equals `List.ofFn (curveSlopes χ)`. -/
theorem newtonSlopes_laurentEvalPoly {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) :
    (laurentEvalPoly χ).newtonSlopes (LaurentSeries.realAddVal K) =
      List.ofFn (fun k : Fin (bivarPoly χ).natDegree ↦ (curveSlopes χ k : ℝ)) := by
  set f := laurentEvalPoly χ; set v := LaurentSeries.realAddVal K; set n := (bivarPoly χ).natDegree
  obtain ⟨_, hdeg, htr⟩ := laurentEvalPoly_monic_props hmon h0
  have hv : ∀ x, v x = ⊤ → x = 0 := fun _ h ↦ LaurentSeries.realAddVal_eq_top_iff.mp h
  have hfe : finiteEdges (f.newtonPolygon v) = Set.Ico 0 n := by
    rw [Polynomial.finiteEdges_newtonPolygon _ _ hv, hdeg, htr]
  have htoFin : (f.finite_finiteEdges_newtonPolygon v).toFinset =
      Finset.univ.image (fun k : Fin n ↦ n - 1 - k.val) := by
    ext r; simp only [Set.Finite.mem_toFinset, hfe, Set.mem_Ico, zero_le, true_and,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ ⟨⟨n - 1 - r, by omega⟩, by dsimp; omega⟩,
      fun ⟨k, hk⟩ ↦ by have := k.isLt; omega⟩
  have hinj : Function.Injective (fun k : Fin n ↦ n - 1 - k.val) := fun a b hab ↦
    Fin.ext (by dsimp only at hab; have := a.isLt; have := b.isLt; omega)
  rw [Polynomial.newtonSlopes_def, htoFin, Finset.image_val_of_injOn hinj.injOn,
    Multiset.map_map, ← Fin.univ_val_map]
  exact Multiset.map_congr rfl fun k _ ↦ (curveSlopes_cast hmon h0 k).symm

/-- If $y^{(0)}, \dots, y^{(n-1)}$ are the roots of $\chi(x, Y) = 0$ in `puiseuxField K` ordered
with antitone $h(y^{(\ell)})$, then $h(y^{(\ell)}) = \mathrm{curveSlopes}\,\chi\,\ell$. -/
theorem curveSlopes_eq_puiseuxExp_of_prod {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0)
    (y : Fin (bivarPoly χ).natDegree → puiseuxField K)
    (hprod : (bivarPoly χ).map (Polynomial.aeval (puiseuxX K)).toRingHom =
      ∏ ℓ, (Polynomial.X - Polynomial.C (y ℓ)))
    (hy : ∀ ℓ, y ℓ ≠ 0) (hant : Antitone (fun ℓ ↦ puiseuxExp (hy ℓ))) :
    ∀ ℓ, puiseuxExp (hy ℓ) = curveSlopes χ ℓ := by
  have hms : (laurentEvalPoly χ).newtonSlopes (LaurentSeries.realAddVal K) =
      List.ofFn (fun ℓ : Fin (bivarPoly χ).natDegree ↦ (puiseuxExp (hy ℓ) : ℝ)) := by
    rw [← Polynomial.newtonSlopes_map _ _ (puiseuxField.levelEmbedding K 1).toRingHom
        (fun x ↦ puiseuxRealAddVal_levelEmbedding_one x), laurentEvalPoly_map_levelEmbedding, hprod]
    classical
    rw [show (∏ ℓ, (Polynomial.X - Polynomial.C (y ℓ))) =
        ((List.ofFn y : Multiset (puiseuxField K)).map (Polynomial.X - Polynomial.C ·)).prod by
        simp [Multiset.prod_coe, List.prod_ofFn],
      Polynomial.newtonSlopes_multiset_prod_X_sub_C _
        (fun α _ hα ↦ mt puiseuxRealAddVal_eq_top_iff.mp hα),
      Multiset.filter_eq_self.mpr fun α hα ↦ by obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp hα; exact hy ℓ]
    change (((List.ofFn y).map fun α ↦ -(puiseuxRealAddVal K α).untop₀ : List ℝ) : Multiset ℝ) = _
    rw [List.map_ofFn]
    exact congrArg Multiset.ofList (congrArg List.ofFn
      (funext fun ℓ ↦ neg_untop₀_puiseuxRealAddVal (hy ℓ)))
  rw [newtonSlopes_laurentEvalPoly hmon h0] at hms
  have hpw : ∀ g : Fin (bivarPoly χ).natDegree → ℚ, Antitone g →
      (List.ofFn (fun ℓ ↦ (g ℓ : ℝ))).Pairwise (· ≥ ·) := fun g hg ↦
    List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
      simp only [List.getElem_ofFn]; exact Rat.cast_le.mpr (hg (Fin.mk_le_mk.mpr hij.le))
  have heq := (Multiset.coe_eq_coe.mp hms).eq_of_pairwise'
    (hpw _ (antitone_curveSlopes hmon h0)) (hpw _ hant)
  intro ℓ; have hget := congrArg (fun L : List ℝ ↦ L[ℓ.val]?) heq
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left ℓ.isLt, dite_eq_left ℓ.isLt] at hget
  exact Rat.cast_injective (Option.some.inj hget.symm)

/-- Over an algebraically closed field of characteristic zero, $\chi(x, Y) = 0$ splits over
`puiseuxField K` into $n$ nonzero roots with $h(y^{(\ell)}) = \mathrm{curveSlopes}\,\chi\,\ell$. -/
theorem exists_puiseux_roots [IsAlgClosed K] [CharZero K] {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) :
    ∃ y : Fin (bivarPoly χ).natDegree → puiseuxField K,
      (bivarPoly χ).map (Polynomial.aeval (puiseuxX K)).toRingHom =
        ∏ ℓ, (Polynomial.X - Polynomial.C (y ℓ)) ∧
      ∃ hy : ∀ ℓ, y ℓ ≠ 0, ∀ ℓ, puiseuxExp (hy ℓ) = curveSlopes χ ℓ := by
  set F := (bivarPoly χ).map (Polynomial.aeval (puiseuxX K)).toRingHom
  have hFmon : F.Monic := hmon.map _; have hsplits : F.Splits := IsAlgClosed.splits F
  have hcard : F.roots.card = (bivarPoly χ).natDegree :=
    hsplits.natDegree_eq_card_roots.symm.trans (hmon.natDegree_map _)
  obtain ⟨L0, hL0⟩ := Quotient.exists_rep F.roots
  let ble : puiseuxField K → puiseuxField K → Bool :=
    fun a b ↦ decide (puiseuxHighestExp b ≤ puiseuxHighestExp a)
  let L : List (puiseuxField K) := L0.mergeSort ble
  have hLcoe : (L : Multiset (puiseuxField K)) = F.roots :=
    hL0 ▸ Multiset.coe_eq_coe.mpr (List.mergeSort_perm L0 ble)
  have hLlen : L.length = (bivarPoly χ).natDegree := by rw [← Multiset.coe_card, hLcoe, hcard]
  let y : Fin (bivarPoly χ).natDegree → puiseuxField K := fun ℓ ↦ L[ℓ.val]'(by omega)
  have hLofFn : List.ofFn y = L := List.ext_getElem (by simp [hLlen]) fun _ _ _ ↦ by simp [y]
  have hprod : F = ∏ ℓ, (Polynomial.X - Polynomial.C (y ℓ)) := by
    have h1 := hsplits.eq_prod_roots
    rw [hFmon.leadingCoeff, map_one, one_mul, ← hLcoe, ← hLofFn] at h1
    simpa [Multiset.prod_coe, List.prod_ofFn] using h1
  have hy : ∀ ℓ, y ℓ ≠ 0 := fun ℓ hzero ↦ by
    have hmem : (0 : puiseuxField K) ∈ F.roots := by
      rw [← hLcoe, Multiset.mem_coe, ← hzero]; exact List.getElem_mem _
    have hc0 : (bivarPoly χ).coeff 0 ≠ 0 := fun hz ↦
      h0 (by simpa [hz] using (coeff_bivarPoly_coeff χ 0).symm)
    have hne : F.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_map]; change Polynomial.aeval (puiseuxX K) ((bivarPoly χ).coeff 0) ≠ 0
      rw [← levelEmbedding_one_aeval]
      exact (map_ne_zero_iff _ (puiseuxField.levelEmbedding K 1).injective).mpr
        (aeval_laurentX_ne_zero hc0)
    exact hne (Polynomial.coeff_zero_eq_eval_zero F ▸ (Polynomial.mem_roots hFmon.ne_zero).mp hmem)
  have hpw : L.Pairwise (fun a b ↦ ble a b = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 ↦ by
      simp only [ble, decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
      (fun a b ↦ by simp only [ble, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) L0
  have hant : Antitone (fun ℓ ↦ puiseuxExp (hy ℓ)) := fun i j hij ↦
    hij.eq_or_lt.elim (· ▸ le_rfl) fun hlt ↦ by
      have hrel := List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt
      simp only [ble, decide_eq_true_eq] at hrel
      change puiseuxHighestExp (y j) ≤ puiseuxHighestExp (y i) at hrel
      rwa [puiseuxHighestExp_of_ne_zero (hy j), puiseuxHighestExp_of_ne_zero (hy i),
        WithBot.coe_le_coe] at hrel
  exact ⟨y, hprod, hy, curveSlopes_eq_puiseuxExp_of_prod hmon h0 y hprod hy hant⟩

end CurveSlopesAndRoots
end Papers.arxiv_2410_03745
