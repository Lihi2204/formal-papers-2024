module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03836.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Primarily Exceptional Rational Functions, $\Delta_q(d)$, and Point Counts $N_f(\ell, R)$

This module formalizes Definition 3.1, the family $\Delta_q(d)$ of primarily non-exceptional
bivariate rational functions of degree sum $d$, the triple count $N_f(\ell, R)$, and the set
$\mathfrak{B}_f$ of prime powers from Section 3 of Takshak, Kapetanakis, and Sharma
(`arXiv:2410.03836v1`).

## Main declarations

- `Papers.«arxiv-2410.03836».IsExceptionalRatFunc`
- `Papers.«arxiv-2410.03836».evalLastMvPoly`, `Papers.«arxiv-2410.03836».IsPrimarilyExceptional`
- `Papers.«arxiv-2410.03836».evalFirstBivar`, `Papers.«arxiv-2410.03836».evalBivarPoint`
- `Papers.«arxiv-2410.03836».DeltaSet`
- `Papers.«arxiv-2410.03836».isPrimarilyExceptional_C_mul_pow`,
  `Papers.«arxiv-2410.03836».isPrimarilyExceptional_prod_primitive_add_pow`
- `Papers.«arxiv-2410.03836».tripleCount`, `Papers.«arxiv-2410.03836».IsPrimitiveSurfacePoint`,
  `Papers.«arxiv-2410.03836».mathfrakB`,
  `Papers.«arxiv-2410.03836».tripleCount_card_sub_one_pos_imp_mem_mathfrakB`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 3):
- Univariate exceptional rational functions: `IsExceptionalRatFunc`,
  `not_isExceptionalRatFunc_of_squarefree_poly`, `not_isExceptionalRatFunc_C_div_X`.
- Definition 3.1 and Examples 1–2 (lines 171–182): `evalLastMvPoly`, `IsPrimarilyExceptional`,
  `isPrimarilyExceptional_C_mul_pow`, `isPrimarilyExceptional_prod_primitive_add_pow`.
- Definitions of $\Delta_q(d)$, $N_f(\ell, R)$, and $\mathfrak{B}_f$: `DeltaSet`, `tripleCount`,
  `IsPrimitiveSurfacePoint`, `mathfrakB`, `tripleCount_card_sub_one_pos_imp_mem_mathfrakB`.
-/

@[expose] public section

open Polynomial MvPolynomial Finset
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section UnivariateExceptional

variable {F : Type*} [Field F] [Fintype F]

/-- A univariate rational function $g(x) \in \mathbb{F}_q(x)$ is *exceptional* if
$g(x) = \lambda h(x)^s$ for some $\lambda \in \mathbb{F}_q^*$, $h(x) \in \mathbb{F}_q(x)$, and
$s \mid q - 1$ with $s > 1$. -/
def IsExceptionalRatFunc (g : RatFunc F) : Prop :=
  ∃ (c : Fˣ) (h : RatFunc F) (s : ℕ), s ∣ Fintype.card F - 1 ∧ 1 < s ∧ g = RatFunc.C (c : F) * h ^ s

/-- Every square-free polynomial $p \in \mathbb{F}_q[X]$ of positive degree defines a
non-exceptional rational function in $\mathbb{F}_q(X)$. -/
theorem not_isExceptionalRatFunc_of_squarefree_poly {p : F[X]} (hsq : Squarefree p)
    (hdeg : 0 < p.natDegree) :
    ¬ IsExceptionalRatFunc (algebraMap F[X] (RatFunc F) p) := by
  rintro ⟨c, h, s, _, hs1, heq⟩
  have hq_nonempty : ∃ q : F[X], Irreducible q ∧ q ∣ p := by
    refine WfDvdMonoid.exists_irreducible_factor ?_ hsq.ne_zero
    rw [Polynomial.isUnit_iff_degree_eq_zero]
    have : p.degree = (p.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hsq.ne_zero
    rw [this]; exact_mod_cast hdeg.ne'
  obtain ⟨q, hq_irr, hqp⟩ := hq_nonempty
  -- Write `h = h.num / h.denom` with `IsCoprime h.num h.denom`
  have hnum_denom : h = algebraMap F[X] (RatFunc F) h.num / algebraMap F[X] (RatFunc F) h.denom :=
    (RatFunc.num_div_denom h).symm
  rw [hnum_denom, div_pow, ← map_pow, ← map_pow, ← RatFunc.algebraMap_C,
    mul_div_assoc', ← map_mul,
    eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero s h.denom_ne_zero)), ← map_mul] at heq
  have hpoly : h.denom ^ s * p = Polynomial.C (c : F) * h.num ^ s := by
    have hpoly' : p * h.denom ^ s = Polynomial.C (c : F) * h.num ^ s :=
      RatFunc.algebraMap_injective F heq
    linear_combination hpoly'
  -- Since `IsCoprime h.num h.denom`, `h.denom ^ s` divides `C c`, hence `IsUnit h.denom`
  have hcop : IsCoprime (h.denom ^ s) (h.num ^ s) :=
    (RatFunc.isCoprime_num_denom h).symm.pow
  have hdenom_dvd_C : h.denom ^ s ∣ Polynomial.C (c : F) := by
    refine hcop.dvd_of_dvd_mul_right ⟨p, hpoly.symm⟩
  have hdenom_unit : IsUnit h.denom := by
    have hu : IsUnit (h.denom ^ s) :=
      isUnit_of_dvd_unit hdenom_dvd_C (Polynomial.isUnit_C.mpr c.isUnit)
    exact (isUnit_pow_iff (by omega : s ≠ 0)).mp hu
  have hq_dvd_rhs : q ∣ Polynomial.C (c : F) * h.num ^ s := hpoly ▸ dvd_mul_of_dvd_right hqp _
  have hq_dvd_num_pow : q ∣ h.num ^ s :=
    (hq_irr.prime.dvd_mul.mp hq_dvd_rhs).resolve_left fun hqc ↦
      hq_irr.not_isUnit (isUnit_of_dvd_unit hqc (Polynomial.isUnit_C.mpr c.isUnit))
  have hq_dvd_num : q ∣ h.num := hq_irr.prime.dvd_of_dvd_pow hq_dvd_num_pow
  have hq2_dvd_rhs : q ^ 2 ∣ Polynomial.C (c : F) * h.num ^ s :=
    dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow q hs1) (pow_dvd_pow_of_dvd hq_dvd_num s)) _
  rw [← hpoly] at hq2_dvd_rhs
  have hq2_dvd_p : q ^ 2 ∣ p :=
    ((hq_irr.coprime_iff_not_dvd.mpr fun hqd ↦
      hq_irr.not_isUnit
        (isUnit_of_dvd_unit hqd hdenom_unit)).pow_left.pow_right).dvd_of_dvd_mul_left
      hq2_dvd_rhs
  rw [sq] at hq2_dvd_p
  exact hq_irr.not_isUnit (hsq q hq2_dvd_p)

/-- For any $c \in \mathbb{F}_q^\times$, $c / X \in \mathbb{F}_q(X)$ is not exceptional. -/
theorem not_isExceptionalRatFunc_C_div_X (c : Fˣ) :
    ¬ IsExceptionalRatFunc (RatFunc.C (c : F) / RatFunc.X) := by
  rintro ⟨c₀, h, s, _, hs1, heq⟩
  have hnum_denom : h = algebraMap F[X] (RatFunc F) h.num / algebraMap F[X] (RatFunc F) h.denom :=
    (RatFunc.num_div_denom h).symm
  have hX_eq : (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) Polynomial.X := rfl
  rw [hnum_denom, div_pow, ← map_pow, ← map_pow, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C,
    hX_eq, mul_div_assoc', ← map_mul,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero s h.denom_ne_zero)), ← map_mul, ← map_mul] at heq
  have hpoly : Polynomial.C (c : F) * h.denom ^ s =
      Polynomial.C (c₀ : F) * h.num ^ s * Polynomial.X :=
    RatFunc.algebraMap_injective F heq
  have hX_dvd_lhs : (Polynomial.X : F[X]) ∣ Polynomial.C (c : F) * h.denom ^ s :=
    ⟨Polynomial.C (c₀ : F) * h.num ^ s, by linear_combination hpoly⟩
  have hX_dvd_denom : (Polynomial.X : F[X]) ∣ h.denom :=
    Polynomial.prime_X.dvd_of_dvd_pow
      ((Polynomial.prime_X.dvd_mul.mp hX_dvd_lhs).resolve_left fun hXc ↦
        Polynomial.irreducible_X.not_isUnit
          (isUnit_of_dvd_unit hXc (Polynomial.isUnit_C.mpr c.isUnit)))
  have hX_dvd_num : (Polynomial.X : F[X]) ∣ h.num := by
    have hX2_dvd_lhs : (Polynomial.X : F[X]) ^ 2 ∣ Polynomial.C (c : F) * h.denom ^ s :=
      dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow Polynomial.X hs1) (pow_dvd_pow_of_dvd hX_dvd_denom s)) _
    rw [hpoly] at hX2_dvd_lhs
    obtain ⟨q, hq⟩ := hX2_dvd_lhs
    have h1 : Polynomial.C (c₀ : F) * h.num ^ s = Polynomial.X * q := by
      apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := F))
      calc Polynomial.C (c₀ : F) * h.num ^ s * Polynomial.X
          = Polynomial.X ^ 2 * q := hq
        _ = Polynomial.X * q * Polynomial.X := by ring
    exact Polynomial.prime_X.dvd_of_dvd_pow ((Polynomial.prime_X.dvd_mul.mp ⟨q, h1⟩).resolve_left
      fun hXc ↦ Polynomial.irreducible_X.not_isUnit
        (isUnit_of_dvd_unit hXc (Polynomial.isUnit_C.mpr c₀.isUnit)))
  exact Polynomial.irreducible_X.not_isUnit
    ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd' hX_dvd_num hX_dvd_denom)

end UnivariateExceptional

/-! ### 2. Definition 3.1: Primarily exceptional rational functions in $n$ variables -/

section MultivariateExceptional

variable {F : Type*} [Field F]

/-- Specialize the first $m$ variables of $P \in \mathbb{F}_q[x_1, \dots, x_{m+1}]$ to
$\alpha = (\alpha_1, \dots, \alpha_m)$ and keep the last variable $x_{m+1}$ as the indeterminate
$X \in \mathbb{F}_q[X]$. -/
noncomputable def evalLastMvPoly {m : ℕ} (α : Fin m → F)
    (P : MvPolynomial (Fin (m + 1)) F) : F[X] :=
  MvPolynomial.eval₂ Polynomial.C (Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (α i))) P

lemma evalLastMvPoly_def {m : ℕ} (α : Fin m → F) (P : MvPolynomial (Fin (m + 1)) F) :
    evalLastMvPoly α P =
      MvPolynomial.eval₂ Polynomial.C (Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (α i))) P :=
  rfl

variable [Fintype F]

/-- An $n$-variable rational function $f(x_1, \dots, x_n) \in \mathbb{F}_q(x_1, \dots, x_n)$
($n = m + 1 \ge 1$) is *primarily exceptional* if for every primitive $m$-tuple
$(\alpha_1, \dots, \alpha_m)$ over $\mathbb{F}_q$, the specialized univariate rational function
$f(\alpha_1, \dots, \alpha_m, x_{m+1})$ in $\mathbb{F}_q(x_{m+1})$ is exceptional. -/
def IsPrimarilyExceptional {m : ℕ} (f : FractionRing (MvPolynomial (Fin (m + 1)) F)) : Prop :=
  ∀ (α : Fin m → F), (∀ i, IsPrimitive (α i)) →
    ∀ (P Q : MvPolynomial (Fin (m + 1)) F),
      f = algebraMap _ _ P / algebraMap _ _ Q → evalLastMvPoly α Q ≠ 0 →
      IsExceptionalRatFunc
        (algebraMap F[X] (RatFunc F) (evalLastMvPoly α P) /
          algebraMap F[X] (RatFunc F) (evalLastMvPoly α Q))

/-- Every power $c \cdot g(x_1, \dots, x_{m+1})^s$ with $c \in \mathbb{F}_q^*$, $s \mid q - 1$, and
$s > 1$ is primarily exceptional. -/
theorem isPrimarilyExceptional_C_mul_pow {m : ℕ} (c : Fˣ)
    (g : FractionRing (MvPolynomial (Fin (m + 1)) F)) {s : ℕ}
    (hs_dvd : s ∣ Fintype.card F - 1) (hs1 : 1 < s) :
    IsPrimarilyExceptional
      (algebraMap (MvPolynomial (Fin (m + 1)) F) (FractionRing (MvPolynomial (Fin (m + 1)) F))
        (MvPolynomial.C (c : F)) * g ^ s) := by
  intro α _ P Q hfg hQ0
  obtain ⟨⟨g₁₀, g₂₀⟩, hg_eq₀⟩ :=
    IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin (m + 1)) F)) g
  have hg₂₀_ne : g₂₀.1 ≠ 0 := nonZeroDivisors.ne_zero g₂₀.2
  obtain ⟨g₁, g₂, d, hcop, hg1_eq, hg2_eq⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' g₁₀ g₂₀.1 hg₂₀_ne
  have hd_ne : d ≠ 0 := by
    intro hd0; apply hg₂₀_ne; rw [← hg2_eq, hd0, zero_mul]
  have hg₂_ne : g₂ ≠ 0 := by
    intro hg0; apply hg₂₀_ne; rw [← hg2_eq, hg0, mul_zero]
  have hd_alg_ne : algebraMap (MvPolynomial (Fin (m + 1)) F)
      (FractionRing (MvPolynomial (Fin (m + 1)) F)) d ≠ 0 :=
    fun h ↦ hd_ne (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hg_eq : g * algebraMap (MvPolynomial (Fin (m + 1)) F)
      (FractionRing (MvPolynomial (Fin (m + 1)) F)) g₂ =
      algebraMap _ _ g₁ := by
    apply mul_left_cancel₀ hd_alg_ne
    calc algebraMap _ _ d * (g * algebraMap _ _ g₂)
        = g * (algebraMap _ _ d * algebraMap _ _ g₂) := by ring
      _ = g * algebraMap _ _ (d * g₂) := by rw [map_mul]
      _ = g * algebraMap _ _ g₂₀.1 := by rw [hg2_eq]
      _ = algebraMap _ _ g₁₀ := hg_eq₀
      _ = algebraMap _ _ (d * g₁) := by rw [hg1_eq]
      _ = algebraMap _ _ d * algebraMap _ _ g₁ := by rw [map_mul]
  have hQ_ne : algebraMap (MvPolynomial (Fin (m + 1)) F)
      (FractionRing (MvPolynomial (Fin (m + 1)) F)) Q ≠ 0 := by
    intro hQ_alg
    have hQ_zero : Q = 0 := IsFractionRing.injective _ _ (hQ_alg.trans (map_zero _).symm)
    exact hQ0 (by simp [evalLastMvPoly, hQ_zero])
  have hcross : P * g₂ ^ s = Q * (MvPolynomial.C (c : F) * g₁ ^ s) := by
    have h1 : algebraMap (MvPolynomial (Fin (m + 1)) F)
        (FractionRing (MvPolynomial (Fin (m + 1)) F)) (P * g₂ ^ s) =
        algebraMap _ _ (Q * (MvPolynomial.C (c : F) * g₁ ^ s)) := by
      rw [map_mul, map_mul, map_mul, map_pow, map_pow]
      have hfg_mul : algebraMap (MvPolynomial (Fin (m + 1)) F)
          (FractionRing (MvPolynomial (Fin (m + 1)) F)) P *
          (algebraMap _ _ g₂) ^ s =
          algebraMap _ _ Q *
            (algebraMap _ _ (MvPolynomial.C (c : F) : MvPolynomial (Fin (m + 1)) F) * g ^ s *
              (algebraMap _ _ g₂) ^ s) := by
        rw [hfg, ← mul_assoc, mul_div_cancel₀ _ hQ_ne]
      have hg_pow : g ^ s * (algebraMap (MvPolynomial (Fin (m + 1)) F)
          (FractionRing (MvPolynomial (Fin (m + 1)) F)) g₂) ^ s =
          (algebraMap _ _ g₁) ^ s := by
        rw [← mul_pow, hg_eq]
      linear_combination hfg_mul +
        algebraMap _ _ Q *
          algebraMap _ _ (MvPolynomial.C (c : F) : MvPolynomial (Fin (m + 1)) F) * hg_pow
    exact IsFractionRing.injective _ _ h1
  have hcop_pow : IsRelPrime (g₂ ^ s) (MvPolynomial.C (c : F) * g₁ ^ s) := by
    refine IsRelPrime.mul_right ?_
      ((IsRelPrime.pow_left_iff (by omega)).mpr
        ((IsRelPrime.pow_right_iff (by omega)).mpr hcop.symm))
    intro z _ hz_c
    exact isUnit_of_dvd_unit hz_c
      ((MvPolynomial.C : F →+* MvPolynomial (Fin (m + 1)) F).isUnit_map c.isUnit)
  have hg₂s_dvd_Q : g₂ ^ s ∣ Q :=
    hcop_pow.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_left (g₂ ^ s) P)
  have hg₂_spec : evalLastMvPoly α g₂ ≠ 0 := by
    intro hg₂_0
    obtain ⟨H, rfl⟩ := hg₂s_dvd_Q
    apply hQ0
    dsimp only [evalLastMvPoly] at hg₂_0 ⊢
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, hg₂_0, zero_pow (by omega), zero_mul]
  have hev := congrArg (evalLastMvPoly α) hcross
  dsimp only [evalLastMvPoly] at hev
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C] at hev
  refine ⟨c, algebraMap F[X] (RatFunc F) (evalLastMvPoly α g₁) /
    algebraMap F[X] (RatFunc F) (evalLastMvPoly α g₂), s, hs_dvd, hs1, ?_⟩
  rw [div_pow, ← map_pow, ← map_pow, ← RatFunc.algebraMap_C, mul_div_assoc', ← map_mul,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ0)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero s hg₂_spec)), ← map_mul, ← map_mul]
  exact congrArg (algebraMap F[X] (RatFunc F)) (hev.trans (mul_comm _ _))

/-- A bivariate rational function
$f(x, y) = \bigl(\prod_{\alpha \text{ primitive}} (x - \alpha)\bigr) g(x, y) + c h(x, y)^s$
with $c \in \mathbb{F}_q^*$, $s \mid q - 1$, and $s > 1$ is primarily exceptional, because the
first summand vanishes whenever $x = \alpha$ is primitive. -/
theorem isPrimarilyExceptional_prod_primitive_add_pow (c : Fˣ)
    (g h : MvPolynomial (Fin (1 + 1)) F) {s : ℕ}
    (hs_dvd : s ∣ Fintype.card F - 1) (hs1 : 1 < s) :
    let primSet : Finset F := by classical exact Finset.univ.filter IsPrimitive
    let fPoly : MvPolynomial (Fin (1 + 1)) F :=
      (∏ α ∈ primSet, (MvPolynomial.X 0 - MvPolynomial.C α)) * g +
        MvPolynomial.C (c : F) * h ^ s
    IsPrimarilyExceptional (algebraMap (MvPolynomial (Fin (1 + 1)) F)
      (FractionRing (MvPolynomial (Fin (1 + 1)) F)) fPoly) := by
  classical
  intro primSet fPoly α hα P Q hfg hQ0
  have hα0 : IsPrimitive (α 0) := hα 0
  have hα_mem : α 0 ∈ primSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0⟩
  have hprod0 :
      evalLastMvPoly α (∏ a ∈ primSet, (MvPolynomial.X 0 - MvPolynomial.C a)) = 0 := by
    dsimp only [evalLastMvPoly]
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_eq_zero hα_mem ?_
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]
    change Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (α i)) (Fin.castSucc 0) -
      Polynomial.C (α 0) = 0
    rw [Fin.lastCases_castSucc, sub_self]
  have hf_spec : evalLastMvPoly α fPoly =
      Polynomial.C (c : F) * (evalLastMvPoly α h) ^ s := by
    have hprod0' : MvPolynomial.eval₂ Polynomial.C
        (Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (α i)))
        (∏ a ∈ primSet, (MvPolynomial.X 0 - MvPolynomial.C a)) = 0 := hprod0
    dsimp only [fPoly, evalLastMvPoly]
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, hprod0', zero_mul, zero_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow]
  have hcross : P = Q * fPoly := by
    have h1 : algebraMap (MvPolynomial (Fin (1 + 1)) F)
        (FractionRing (MvPolynomial (Fin (1 + 1)) F)) P =
        algebraMap _ _ (Q * fPoly) := by
      rw [map_mul]
      have hQ_ne : algebraMap (MvPolynomial (Fin (1 + 1)) F)
          (FractionRing (MvPolynomial (Fin (1 + 1)) F)) Q ≠ 0 := by
        intro hQ_alg
        have hQ_zero : Q = 0 := IsFractionRing.injective _ _ (hQ_alg.trans (map_zero _).symm)
        exact hQ0 (by simp [evalLastMvPoly, hQ_zero])
      rw [eq_div_iff hQ_ne] at hfg
      linear_combination -hfg
    exact IsFractionRing.injective _ _ h1
  have hev : evalLastMvPoly α P =
      evalLastMvPoly α Q * (Polynomial.C (c : F) * (evalLastMvPoly α h) ^ s) := by
    rw [congrArg (evalLastMvPoly α) hcross]
    dsimp only [evalLastMvPoly]
    rw [MvPolynomial.eval₂_mul]
    exact congrArg (evalLastMvPoly α Q * ·) hf_spec
  refine ⟨c, algebraMap F[X] (RatFunc F) (evalLastMvPoly α h), s, hs_dvd, hs1, ?_⟩
  rw [div_eq_iff (RatFunc.algebraMap_ne_zero hQ0),
    mul_comm (RatFunc.C (c : F) * (algebraMap F[X] (RatFunc F) (evalLastMvPoly α h)) ^ s),
    ← map_pow, ← RatFunc.algebraMap_C, ← map_mul, ← map_mul]
  exact congrArg (algebraMap F[X] (RatFunc F)) hev

end MultivariateExceptional

/-! ### 3. Bivariate specialization, $\Delta_q(d)$, $N_f(\ell, R)$, and $\mathfrak{B}_f$ -/

section BivariateDefs

variable {F : Type*} [Field F]

/-- Specialize the first variable $x$ of a bivariate polynomial $P \in \mathbb{F}_q[x, y]$ to
$a \in \mathbb{F}_q$, yielding a univariate polynomial in $\mathbb{F}_q[y]$. -/
noncomputable def evalFirstBivar (a : F) (P : MvPolynomial (Fin 2) F) : F[X] :=
  evalLastMvPoly ![a] P

lemma evalFirstBivar_def (a : F) (P : MvPolynomial (Fin 2) F) :
    evalFirstBivar a P = evalLastMvPoly ![a] P := rfl

/-- Evaluate a bivariate polynomial $P \in \mathbb{F}_q[x, y]$ at $(a, b) \in \mathbb{F}_q^2$. -/
noncomputable def evalBivarPoint (a b : F) (P : MvPolynomial (Fin 2) F) : F :=
  MvPolynomial.eval ![a, b] P

lemma evalBivarPoint_def (a b : F) (P : MvPolynomial (Fin 2) F) :
    evalBivarPoint a b P = MvPolynomial.eval ![a, b] P := rfl

lemma eval_evalFirstBivar (a b : F) (P : MvPolynomial (Fin 2) F) :
    Polynomial.eval b (evalFirstBivar a P) = evalBivarPoint a b P := by
  simp only [evalFirstBivar, evalLastMvPoly, evalBivarPoint]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq =>
    rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
      MvPolynomial.eval_X, ih]
    fin_cases i
    · change (MvPolynomial.eval ![a, b]) p *
        Polynomial.eval b (Fin.lastCases Polynomial.X (fun j ↦ Polynomial.C ((![a] : Fin 1 → F) j))
          (Fin.castSucc 0)) = _
      rw [Fin.lastCases_castSucc]
      simp
    · change (MvPolynomial.eval ![a, b]) p *
        Polynomial.eval b (Fin.lastCases Polynomial.X (fun j ↦ Polynomial.C ((![a] : Fin 1 → F) j))
          (Fin.last 1)) = _
      rw [Fin.lastCases_last]
      simp

lemma natDegree_evalFirstBivar_le (a : F) (P : MvPolynomial (Fin 2) F) :
    (evalFirstBivar a P).natDegree ≤ P.totalDegree := by
  classical
  simp only [evalFirstBivar, evalLastMvPoly]
  rw [MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun d hd ↦ ?_⟩
  have hdeg_term : (Polynomial.C (P.coeff d) *
      ∏ i : Fin 2, (Fin.lastCases Polynomial.X
        (fun j ↦ Polynomial.C ((![a] : Fin 1 → F) j)) i) ^ d i).natDegree ≤
      d.sum (fun _ e ↦ e) := by
    rw [Fin.prod_univ_two]
    have h0 : Fin.lastCases Polynomial.X
        (fun j ↦ Polynomial.C ((![a] : Fin 1 → F) j)) (0 : Fin 2) = Polynomial.C a := rfl
    have h1 : Fin.lastCases Polynomial.X
        (fun j ↦ Polynomial.C ((![a] : Fin 1 → F) j)) (1 : Fin 2) = Polynomial.X := rfl
    rw [h0, h1, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    calc (Polynomial.C (P.coeff d * a ^ d 0) * Polynomial.X ^ d 1).natDegree
        ≤ (Polynomial.C (P.coeff d * a ^ d 0)).natDegree + (Polynomial.X ^ d 1).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + d 1 :=
          Nat.add_le_add (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le (d 1))
      _ ≤ d 0 + d 1 := by omega
      _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum_fintype, Fin.sum_univ_two]
  exact hdeg_term.trans (MvPolynomial.le_totalDegree hd)

end BivariateDefs

/-- The set $\Delta_q(d)$ of bivariate rational functions $f(x, y) \in \mathbb{F}_q(x, y)$ of
degree sum $d$ that are well-defined at every primitive first coordinate $\alpha$ and are not
primarily exceptional over $\mathbb{F}_q$. -/
def DeltaSet (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Set (FractionRing (MvPolynomial (Fin 2) F)) :=
  { f | ∃ (f₁ f₂ : MvPolynomial (Fin 2) F),
      f₂ ≠ 0 ∧
      (∀ p : MvPolynomial (Fin 2) F, Irreducible p → ¬ (p ∣ f₁ ∧ p ∣ f₂)) ∧
      f = algebraMap _ _ f₁ / algebraMap _ _ f₂ ∧
      f₁.totalDegree + f₂.totalDegree = d ∧
      (∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0) ∧
      ¬ IsPrimarilyExceptional f }

section BivariateDefs

variable {F : Type*} [Field F] [Fintype F]

/-- The number $N_f(\ell, R)$ of triples $(\alpha, \beta, f(\alpha, \beta))$ over $\mathbb{F}_q$
such that $\alpha$ is primitive, $\beta \in \mathbb{F}_q^*$ is $\ell$-free, $(\alpha, \beta)$ is not
a pole of $f$, and $f(\alpha, \beta) \in \mathbb{F}_q^*$ is $(R, r)$-free. -/
noncomputable def tripleCount (r : ℕ) (f₁ f₂ : MvPolynomial (Fin 2) F) (ℓ R : ℕ) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun p : F × F ↦
    IsPrimitive p.1 ∧ IsEFree ℓ p.2 ∧ evalBivarPoint p.1 p.2 f₂ ≠ 0 ∧
      IsRFFree R r (evalBivarPoint p.1 p.2 f₁ / evalBivarPoint p.1 p.2 f₂)).card

/-- Definitional unfolding of `tripleCount` under classical decidability. -/
lemma tripleCount_def (r : ℕ) (f₁ f₂ : MvPolynomial (Fin 2) F) (ℓ R : ℕ) :
    tripleCount r f₁ f₂ ℓ R =
      (by classical exact ((Finset.univ ×ˢ Finset.univ).filter fun p : F × F ↦
        IsPrimitive p.1 ∧ IsEFree ℓ p.2 ∧ evalBivarPoint p.1 p.2 f₂ ≠ 0 ∧
          IsRFFree R r (evalBivarPoint p.1 p.2 f₁ / evalBivarPoint p.1 p.2 f₂)).card) := by
  classical
  rfl

/-- A triple $(\alpha, \beta, \gamma) \in \mathbb{F}_q^3$ is an *$\mathbb{F}_q$-primitive point*
on the surface $z^r = f_1(x, y) / f_2(x, y)$ if $\alpha, \beta, \gamma$ are all primitive elements
of $\mathbb{F}_q$, $f_2(\alpha, \beta) \ne 0$, and
$\gamma^r = f_1(\alpha, \beta) / f_2(\alpha, \beta)$. -/
def IsPrimitiveSurfacePoint (r : ℕ) (f₁ f₂ : MvPolynomial (Fin 2) F) (pt : F × F × F) : Prop :=
  IsPrimitive pt.1 ∧ IsPrimitive pt.2.1 ∧ IsPrimitive pt.2.2 ∧
    evalBivarPoint pt.1 pt.2.1 f₂ ≠ 0 ∧
    pt.2.2 ^ r = evalBivarPoint pt.1 pt.2.1 f₁ / evalBivarPoint pt.1 pt.2.1 f₂

/-- The set $\mathfrak{B}_f$ of prime powers $q$ for which a finite field $\mathbb{F}_q$ of
cardinality $q$ admits an $\mathbb{F}_q$-primitive point on the surface $z^r = f(x, y)$. -/
def mathfrakB (r : ℕ) (f : FractionRing (MvPolynomial (Fin 2) F)) : Set ℕ :=
  { q : ℕ | q = Fintype.card F ∧ ∃ (f₁ f₂ : MvPolynomial (Fin 2) F) (pt : F × F × F),
      f₂ ≠ 0 ∧ f = algebraMap _ _ f₁ / algebraMap _ _ f₂ ∧
      IsPrimitiveSurfacePoint r f₁ f₂ pt }

/-- If $N_f(q - 1, (q - 1)/r) > 0$ for $r \mid q - 1$ ($r > 0$), then there exists an
$\mathbb{F}_q$-primitive point on $z^r = f(x, y)$, so $q \in \mathfrak{B}_f$. -/
theorem tripleCount_card_sub_one_pos_imp_mem_mathfrakB {r : ℕ} (hr_pos : 0 < r)
    (hr_dvd : r ∣ Fintype.card F - 1) {f₁ f₂ : MvPolynomial (Fin 2) F} (hf₂ : f₂ ≠ 0)
    (hpos : 0 < tripleCount r f₁ f₂ (Fintype.card F - 1) ((Fintype.card F - 1) / r)) :
    Fintype.card F ∈ mathfrakB r
      (algebraMap (MvPolynomial (Fin 2) F) (FractionRing (MvPolynomial (Fin 2) F)) f₁ /
        algebraMap (MvPolynomial (Fin 2) F) (FractionRing (MvPolynomial (Fin 2) F)) f₂) := by
  classical
  unfold tripleCount at hpos
  obtain ⟨⟨α, β⟩, hmem⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem
  obtain ⟨hα, hβ_free, hdenom, hval_free⟩ := hmem
  have hβ : IsPrimitive β := (isPrimitive_iff_isEFree β).mpr hβ_free
  have hval_rprim : IsRPrimitive r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) :=
    (isRPrimitive_iff_isRFFree hr_pos hr_dvd _).mpr hval_free
  obtain ⟨γ, hγ, hγ_pow⟩ :=
    (exists_isPrimitive_pow_eq_iff_isRPrimitive hr_pos hr_dvd _).mpr hval_rprim
  exact ⟨rfl, f₁, f₂, (α, β, γ), hf₂, rfl, hα, hβ, hγ, hdenom, hγ_pow⟩

end BivariateDefs

end Papers.arxiv_2410_03836
