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

public import Papers.arxiv_2410_03836.ExplicitThresholds

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Primitive Triples ($r = 1$), the Unit Sphere $z^2 = 1 - x^2 - y^2$, and Conjecture 4.3

This module formalizes Remark 3.4, Remark 4.2, and Conjecture 4.3 of Takshak, Kapetanakis,
and Sharma (`arXiv:2410.03836v1`).

## Main declarations

- `Papers.«arxiv-2410.03836».exists_primitive_triple_of_sufficient_condition` (Remark 3.4)
- `Papers.«arxiv-2410.03836».exists_primitive_triple_of_mem_DeltaSet` (Remark 3.4,
  $\Delta_q(d)$ form)
- `Papers.«arxiv-2410.03836».evalPrefixBivar`
- `Papers.«arxiv-2410.03836».exists_primitive_tuple_of_sufficient_condition` (Remark 3.4,
  multivariate generalization)
- `Papers.«arxiv-2410.03836».exists_primitive_tuple_of_not_primarilyExceptional` (Remark 3.4,
  multivariate specialization via non-primary-exceptionality)
- `Papers.«arxiv-2410.03836».unitSpherePoly`
- `Papers.«arxiv-2410.03836».unitSphereRatFunc`
- `Papers.«arxiv-2410.03836».unitSphereRatFunc_mem_DeltaSet`
- `Papers.«arxiv-2410.03836».unitSphereRatFunc_noPrimMonomialPowerFactor`
- `Papers.«arxiv-2410.03836».unitSphere_mem_mathfrakB_of_gt`
- `Papers.«arxiv-2410.03836».unitSphere_mem_mathfrakB_of_gt_mod4_eq3`
- `Papers.«arxiv-2410.03836».unitSphere_no_primitive_point_q3` (and `q4`, `q5`, `q9`, `q13`, `q25`)
- `Papers.«arxiv-2410.03836».unitSphere_exists_primitive_point_q2` (and `q7`, `q11`, `q17`, `q19`,
  `q23`, `q29`, `q31`)
- `Papers.«arxiv-2410.03836».UnitSpherePrimitivePointConjecture` (Conjecture 4.3)
- `Papers.«arxiv-2410.03836».unitSphere_mem_mathfrakB_of_conjecture`
- `Papers.«arxiv-2410.03836».sufficient_condition_nonvacuous`
- `Papers.«arxiv-2410.03836».improved_sieve_nonvacuous`
- `Papers.«arxiv-2410.03836».unitSphere_mem_mathfrakB_of_gt_nonvacuous`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Sections 3–4, lines 232–276):
- Remark 3.4 (lines 232–234): `exists_primitive_triple_of_sufficient_condition`,
  `exists_primitive_triple_of_mem_DeltaSet`, `evalPrefixBivar`,
  `exists_primitive_tuple_of_sufficient_condition`,
  `exists_primitive_tuple_of_not_primarilyExceptional` (noting that the source remark prints an
  $n$-coordinate list $(\alpha_1, \dots, \alpha_{n-1}, f(\alpha_1, \dots, \alpha_n))$ with
  $\alpha_n$ omitted before $f$).
- Remark 4.2 (lines 268–271): `unitSpherePoly`, `unitSphereRatFunc`,
  `unitSphereRatFunc_mem_DeltaSet`, `unitSphereRatFunc_noPrimMonomialPowerFactor`,
  `unitSphere_mem_mathfrakB_of_gt`, `unitSphere_mem_mathfrakB_of_gt_mod4_eq3`, negative checks
  for $q \in \{3, 4, 5, 9, 13, 25\}$ (`unitSphere_no_primitive_point_q3`..`q25`, including the
  $q = 4$ exception omitted in Remark 4.2), and positive witnesses for
  $q \in \{2, 7, 11, 17, 19, 23, 29, 31\}$ (`unitSphere_exists_primitive_point_q2`..`q31`).
- Conjecture 4.3 (lines 274–276): `UnitSpherePrimitivePointConjecture`,
  `unitSpherePrimitivePointConjecture_def`, `unitSpherePrimitivePointConjecture_iff`,
  `unitSphere_mem_mathfrakB_of_conjecture`.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section Remark34

variable {F : Type*} [Field F] [Fintype F]

/-- Specializing the sufficient condition to $r = 1$ (where $1$-primitivity coincides with
primitivity in $\mathbb{F}_q$) yields a primitive triple $(\alpha, \beta, f(\alpha, \beta))$ over
$\mathbb{F}_q$ whenever $q > 2$, $f = f_1 / f_2 \in \Delta_q(d)$ satisfies
`NoPrimMonomialPowerFactor`, and $q^{1/2} > d \, W(q - 1)^2$. -/
theorem exists_primitive_triple_of_sufficient_condition
    (hq : 2 < Fintype.card F) {d : ℕ}
    {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hf₂ : f₂ ≠ 0)
    (hirred : ∀ p : MvPolynomial (Fin 2) F, Irreducible p → ¬ (p ∣ f₁ ∧ p ∣ f₂))
    (hdeg : f₁.totalDegree + f₂.totalDegree = d)
    (hdenom_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0)
    (hnonexc : ¬ IsPrimarilyExceptional
      (algebraMap _ (FractionRing (MvPolynomial (Fin 2) F)) f₁ / algebraMap _ _ f₂))
    (hnonmon : NoPrimMonomialPowerFactor
      (algebraMap _ (FractionRing (MvPolynomial (Fin 2) F)) f₁ / algebraMap _ _ f₂))
    (hbound : (d : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) ^ 2 <
      Real.sqrt (Fintype.card F)) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      evalBivarPoint α β f₂ ≠ 0 ∧
      γ = evalBivarPoint α β f₁ / evalBivarPoint α β f₂ := by
  have hDelta : algebraMap _ (FractionRing (MvPolynomial (Fin 2) F)) f₁ / algebraMap _ _ f₂ ∈
      DeltaSet F d :=
    ⟨f₁, f₂, hf₂, hirred, rfl, hdeg, hdenom_ne, hnonexc⟩
  have hbound' : ((1 : ℕ) : ℝ) * (d : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) *
      (squarefreeDivisorCount ((Fintype.card F - 1) / 1) : ℝ) < Real.sqrt (Fintype.card F) := by
    rw [Nat.div_one, Nat.cast_one]
    linarith [sq (squarefreeDivisorCount (Fintype.card F - 1) : ℝ)]
  obtain ⟨hpos_of, _⟩ := sufficient_condition hq one_pos (one_dvd _) hDelta hnonmon hbound'
  have hpos := hpos_of f₁ f₂ hf₂ rfl hdeg hdenom_ne
  rw [tripleCount_def, Finset.card_pos] at hpos
  obtain ⟨⟨α, β⟩, hp⟩ := hpos
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
  obtain ⟨hα, hβ, hf₂_ab, hrf⟩ := hp
  have hγ_prim : IsPrimitive (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) :=
    isRPrimitive_one_iff.mp ((isRPrimitive_iff_isRFFree one_pos (one_dvd _) _).mpr hrf)
  exact ⟨α, β, evalBivarPoint α β f₁ / evalBivarPoint α β f₂,
    hα, (isPrimitive_iff_isEFree β).mpr hβ, hγ_prim, hf₂_ab, rfl⟩

/-- Specialize the first $m$ variables of $P \in F[x_0, \dots, x_{m+1}]$ to
$\alpha_0 : \mathrm{Fin}\ m \to F$, keeping the last two variables as bivariate coordinates. -/
noncomputable def evalPrefixBivar {R : Type*} [CommRing R] {m : ℕ} (α₀ : Fin m → R)
    (P : MvPolynomial (Fin (m + 2)) R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Fin.addCases (fun i ↦ MvPolynomial.C (α₀ i)) MvPolynomial.X) P

private lemma evalPrefixBivar_totalDegree_le {R : Type*} [CommRing R] {m : ℕ} (α₀ : Fin m → R)
    (P : MvPolynomial (Fin (m + 2)) R) :
    (evalPrefixBivar α₀ P).totalDegree ≤ P.totalDegree := by
  classical
  unfold evalPrefixBivar
  let φ : Fin (m + 2) → MvPolynomial (Fin 2) R :=
    Fin.addCases (fun j ↦ MvPolynomial.C (α₀ j)) MvPolynomial.X
  change (MvPolynomial.eval₂ MvPolynomial.C φ P).totalDegree ≤ P.totalDegree
  rw [MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hterm :
      (MvPolynomial.C (P.coeff s) * ∏ i : Fin (m + 2), (φ i) ^ s i).totalDegree ≤
        s.sum (fun _ e ↦ e) := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin (m + 2), ((φ i) ^ s i).totalDegree
        ≤ ∑ i : Fin (m + 2), s i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : (φ i).totalDegree ≤ 1 := by
            by_cases hi : (i : ℕ) < m
            · have hi_eq : i = Fin.castAdd 2 ⟨i.1, hi⟩ := Fin.ext rfl
              dsimp only [φ]
              rw [hi_eq, Fin.addCases_left, MvPolynomial.totalDegree_C]
              exact zero_le_one
            · have hi_eq : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              dsimp only [φ]
              rw [hi_eq, Fin.addCases_right]
              rcases subsingleton_or_nontrivial R with hsub | hnt
              · rw [Subsingleton.elim
                  (MvPolynomial.X (⟨i.1 - m, by omega⟩ : Fin 2) : MvPolynomial (Fin 2) R) 0,
                  MvPolynomial.totalDegree_zero]
                exact zero_le_one
              · simp [MvPolynomial.totalDegree_X]
          exact (MvPolynomial.totalDegree_pow _ _).trans
            (by simpa [mul_one] using Nat.mul_le_mul_left (s i) h1)
      _ = s.sum (fun _ e ↦ e) := by simp [Finsupp.sum_fintype]
  exact hterm.trans (MvPolynomial.le_totalDegree hs)

private lemma evalBivarPoint_evalPrefixBivar {R : Type*} [Field R] {m : ℕ} (α₀ : Fin m → R)
    (β γ : R) (P : MvPolynomial (Fin (m + 2)) R) :
    evalBivarPoint β γ (evalPrefixBivar α₀ P) = MvPolynomial.eval (Fin.append α₀ ![β, γ]) P := by
  rw [evalBivarPoint_def]
  unfold evalPrefixBivar
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval_mul, ih, MvPolynomial.eval₂_X,
      MvPolynomial.eval_X]
    congr 1
    refine Fin.addCases (m := m) (n := 2) (fun j ↦ ?_) (fun k ↦ ?_) i
    · simp [Fin.append_left]
    · simp only [Fin.addCases_right, Fin.append_right]
      fin_cases k <;> simp

/-- Multivariate extension for $n = m + 2 \ge 2$ variables: given a rational function
$f(x_0, \dots, x_{m+1}) = f_1 / f_2$ of total degree sum $d$ and a primitive prefix
$\alpha_0 = (\alpha_0, \dots, \alpha_{m-1}) \in \mathbb{F}_q^m$ whose reduced bivariate
specialization $g = g_1 / g_2 = f(\alpha_0, x_m, x_{m+1})$ has coprime numerator and denominator,
no poles at primitive first coordinates, and satisfies the non-primarily-exceptional and
non-monomial-power hypotheses, if $q > 2$ and $q^{1/2} > d \, W(q - 1)^2$ then there exists a
primitive $(n + 1)$-tuple $(\alpha_0, \dots, \alpha_{m+1}, f(\alpha_0, \dots, \alpha_{m+1}))$ over
$\mathbb{F}_q$. -/
theorem exists_primitive_tuple_of_sufficient_condition
    (hq : 2 < Fintype.card F) {m d : ℕ}
    (α₀ : Fin m → F) (hα₀ : ∀ i, IsPrimitive (α₀ i))
    {f₁ f₂ : MvPolynomial (Fin (m + 2)) F}
    (hdeg : f₁.totalDegree + f₂.totalDegree = d)
    (hg₂ : evalPrefixBivar α₀ f₂ ≠ 0)
    (hirred : ∀ p : MvPolynomial (Fin 2) F, Irreducible p →
      ¬ (p ∣ evalPrefixBivar α₀ f₁ ∧ p ∣ evalPrefixBivar α₀ f₂))
    (hdenom_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α (evalPrefixBivar α₀ f₂) ≠ 0)
    (hnonexc : ¬ IsPrimarilyExceptional
      (algebraMap _ (FractionRing (MvPolynomial (Fin 2) F)) (evalPrefixBivar α₀ f₁) /
        algebraMap _ _ (evalPrefixBivar α₀ f₂)))
    (hnonmon : NoPrimMonomialPowerFactor
      (algebraMap _ (FractionRing (MvPolynomial (Fin 2) F)) (evalPrefixBivar α₀ f₁) /
        algebraMap _ _ (evalPrefixBivar α₀ f₂)))
    (hbound : (d : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) ^ 2 <
      Real.sqrt (Fintype.card F)) :
    ∃ (α : Fin (m + 2) → F) (γ : F),
      (∀ i, IsPrimitive (α i)) ∧ IsPrimitive γ ∧
      MvPolynomial.eval α f₂ ≠ 0 ∧
      γ = MvPolynomial.eval α f₁ / MvPolynomial.eval α f₂ := by
  set g₁ := evalPrefixBivar α₀ f₁
  set g₂ := evalPrefixBivar α₀ f₂
  set d' := g₁.totalDegree + g₂.totalDegree
  have hd'_le : d' ≤ d :=
    (Nat.add_le_add (evalPrefixBivar_totalDegree_le α₀ f₁)
      (evalPrefixBivar_totalDegree_le α₀ f₂)).trans hdeg.le
  have hbound' : (d' : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) ^ 2 <
      Real.sqrt (Fintype.card F) := by
    have hd'_r : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'_le
    have hW_nn : 0 ≤ (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) ^ 2 := sq_nonneg _
    exact (mul_le_mul_of_nonneg_right hd'_r hW_nn).trans_lt hbound
  obtain ⟨β, δ, γ, hβ, hδ, hγ, hg₂_ne, hγ_eq⟩ :=
    exists_primitive_triple_of_sufficient_condition hq hg₂ hirred rfl hdenom_ne hnonexc hnonmon
      hbound'
  refine ⟨Fin.append α₀ ![β, δ], γ, fun i ↦ ?_, hγ, ?_, ?_⟩
  · refine Fin.addCases (m := m) (n := 2) (fun j ↦ ?_) (fun k ↦ ?_) i
    · simpa [Fin.append_left] using hα₀ j
    · simp only [Fin.append_right]
      fin_cases k <;> assumption
  · rwa [← evalBivarPoint_evalPrefixBivar]
  · rwa [← evalBivarPoint_evalPrefixBivar, ← evalBivarPoint_evalPrefixBivar]

/-- Rational-function formulation of the $r = 1$ sufficient condition: whenever $q > 2$,
$f \in \Delta_q(d)$ satisfies `NoPrimMonomialPowerFactor f`, and
$q^{1/2} > d \, W(q - 1)^2$, we have $q \in \mathfrak{B}_f$, i.e., $f$ admits a reduced
representation $f = f_1 / f_2$ and a primitive triple $(\alpha, \beta, \gamma)$ over
$\mathbb{F}_q$ with $\gamma = f_1(\alpha, \beta) / f_2(\alpha, \beta)$. -/
theorem exists_primitive_triple_of_mem_DeltaSet
    (hq : 2 < Fintype.card F) {d : ℕ}
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F d)
    (hnonmon : NoPrimMonomialPowerFactor f)
    (hbound : (d : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) ^ 2 <
      Real.sqrt (Fintype.card F)) :
    Fintype.card F ∈ mathfrakB 1 f := by
  have hbound' : ((1 : ℕ) : ℝ) * (d : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) *
      (squarefreeDivisorCount ((Fintype.card F - 1) / 1) : ℝ) < Real.sqrt (Fintype.card F) := by
    rw [Nat.div_one, Nat.cast_one]
    linarith [sq (squarefreeDivisorCount (Fintype.card F - 1) : ℝ)]
  exact (sufficient_condition hq one_pos (one_dvd _) hDelta hnonmon hbound').2

private noncomputable def liftSecondBivar {R : Type*} [CommRing R] (P : R[X]) :
    MvPolynomial (Fin 2) R :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) P

private lemma evalFirstBivar_liftSecondBivar {R : Type*} [Field R] (a : R) (P : R[X]) :
    evalFirstBivar a (liftSecondBivar P) = P := by
  rw [evalFirstBivar_def, evalLastMvPoly_def, liftSecondBivar]
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.eval₂_add, MvPolynomial.eval₂_add, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
    have h1 : Fin.lastCases Polynomial.X (fun j : Fin 1 ↦ Polynomial.C (![a] j)) (1 : Fin 2) =
        Polynomial.X := rfl
    rw [h1, Polynomial.C_mul_X_pow_eq_monomial]

private lemma totalDegree_liftSecondBivar_le {R : Type*} [Field R] (P : R[X]) :
    (liftSecondBivar P).totalDegree ≤ P.natDegree := by
  classical
  unfold liftSecondBivar
  rw [Polynomial.eval₂_eq_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn ↦ ?_)
  dsimp only
  let x1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  calc (MvPolynomial.C (P.coeff n) * x1 ^ n).totalDegree
      ≤ (MvPolynomial.C (P.coeff n)).totalDegree + (x1 ^ n).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + n * x1.totalDegree := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_pow x1 n) 0
    _ = n := by simp [x1, MvPolynomial.totalDegree_X]
    _ ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp n hn

private lemma natDegree_evalLastMvPoly_le {R : Type*} [Field R] {m : ℕ} (α₀ : Fin m → R)
    (P : MvPolynomial (Fin (m + 1)) R) :
    (evalLastMvPoly α₀ P).natDegree ≤ P.totalDegree := by
  classical
  rw [evalLastMvPoly_def, MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun d hd ↦ ?_⟩
  refine ((Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add (Polynomial.natDegree_C _).le ?_)).trans
    (by simpa using MvPolynomial.le_totalDegree hd)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i ↦ d i) fun i _ ↦ ?_).trans_eq
    (by simp [Finsupp.sum_fintype])
  refine Fin.lastCases (by simp) (fun _ ↦ by simp) i

private lemma eval_evalLastMvPoly {R : Type*} [Field R] {m : ℕ} (α₀ : Fin m → R) (β : R)
    (P : MvPolynomial (Fin (m + 1)) R) :
    Polynomial.eval β (evalLastMvPoly α₀ P) = MvPolynomial.eval (Fin.snoc α₀ β) P := by
  rw [evalLastMvPoly_def]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
      MvPolynomial.eval_X, ih]
    congr 1
    refine Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Multivariate extension of the $r = 1$ sufficient condition for $n = m + 1 \ge 1$ variables:
given $f = f_1 / f_2 \in \mathbb{F}_q(x_0, \dots, x_m)$ of degree sum $d$ that is well-defined at
every primitive $m$-tuple, is not primarily exceptional, and avoids monomial powers after
specializing the first $m$ variables to any primitive $m$-tuple, if $q > 2$ and
$q^{1/2} > d \, W(q - 1)^2$ then there exists a primitive $(n + 1)$-tuple
$(\alpha_0, \dots, \alpha_m, f(\alpha_0, \dots, \alpha_m))$ over $\mathbb{F}_q$. -/
theorem exists_primitive_tuple_of_not_primarilyExceptional
    (hq : 2 < Fintype.card F) {m d : ℕ}
    {f₁ f₂ : MvPolynomial (Fin (m + 1)) F}
    (hf₂ : f₂ ≠ 0)
    (hdeg : f₁.totalDegree + f₂.totalDegree = d)
    (hdenom_ne : ∀ α₀ : Fin m → F, (∀ i, IsPrimitive (α₀ i)) → evalLastMvPoly α₀ f₂ ≠ 0)
    (hnonexc : ¬ IsPrimarilyExceptional
      (algebraMap _ (FractionRing (MvPolynomial (Fin (m + 1)) F)) f₁ / algebraMap _ _ f₂))
    (hnonmon : ∀ α₀ : Fin m → F, (∀ i, IsPrimitive (α₀ i)) →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalLastMvPoly α₀ f₁) /
            algebraMap F[X] (RatFunc F) (evalLastMvPoly α₀ f₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s)
    (hbound : (d : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) ^ 2 <
      Real.sqrt (Fintype.card F)) :
    ∃ (α : Fin (m + 1) → F) (γ : F),
      (∀ i, IsPrimitive (α i)) ∧ IsPrimitive γ ∧
      MvPolynomial.eval α f₂ ≠ 0 ∧
      γ = MvPolynomial.eval α f₁ / MvPolynomial.eval α f₂ := by
  change ¬ (∀ (α : Fin m → F), (∀ i, IsPrimitive (α i)) →
    ∀ (P Q : MvPolynomial (Fin (m + 1)) F),
      algebraMap _ (FractionRing (MvPolynomial (Fin (m + 1)) F)) f₁ / algebraMap _ _ f₂ =
        algebraMap _ _ P / algebraMap _ _ Q →
      evalLastMvPoly α Q ≠ 0 →
      IsExceptionalRatFunc
        (algebraMap F[X] (RatFunc F) (evalLastMvPoly α P) /
          algebraMap F[X] (RatFunc F) (evalLastMvPoly α Q))) at hnonexc
  push Not at hnonexc
  obtain ⟨α₀, hα₀, P, Q, hf_eq, hQ0, _⟩ := hnonexc
  have hQ_fr : algebraMap (MvPolynomial (Fin (m + 1)) F)
      (FractionRing (MvPolynomial (Fin (m + 1)) F)) Q ≠ 0 := fun h0 ↦
    hQ0 (by simp [evalLastMvPoly_def, IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)])
  have hcross : f₁ * Q = P * f₂ :=
    IsFractionRing.injective (MvPolynomial (Fin (m + 1)) F)
      (FractionRing (MvPolynomial (Fin (m + 1)) F)) <| by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr hf₂))
        hQ_fr).mp hf_eq
  have hnot_exc : ¬ IsExceptionalRatFunc
      (algebraMap F[X] (RatFunc F) (evalLastMvPoly α₀ f₁) /
        algebraMap F[X] (RatFunc F) (evalLastMvPoly α₀ f₂)) := by
    have hspec : evalLastMvPoly α₀ f₁ * evalLastMvPoly α₀ Q =
        evalLastMvPoly α₀ P * evalLastMvPoly α₀ f₂ := by
      have h := congrArg (evalLastMvPoly α₀) hcross
      simpa only [evalLastMvPoly_def, MvPolynomial.eval₂_mul] using h
    have hrat_eq : algebraMap F[X] (RatFunc F) (evalLastMvPoly α₀ f₁) /
        algebraMap F[X] (RatFunc F) (evalLastMvPoly α₀ f₂) =
        algebraMap F[X] (RatFunc F) (evalLastMvPoly α₀ P) /
          algebraMap F[X] (RatFunc F) (evalLastMvPoly α₀ Q) := by
      rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (hdenom_ne α₀ hα₀))
        (RatFunc.algebraMap_ne_zero hQ0), ← map_mul, ← map_mul, hspec]
    rwa [hrat_eq]
  set P₁ : F[X] := evalLastMvPoly α₀ f₁
  set P₂ : F[X] := evalLastMvPoly α₀ f₂
  set g₁ : MvPolynomial (Fin 2) F := liftSecondBivar P₁
  set g₂ : MvPolynomial (Fin 2) F := liftSecondBivar P₂
  set d' : ℕ := g₁.totalDegree + g₂.totalDegree
  have hP₂_ne0 : P₂ ≠ 0 := hdenom_ne α₀ hα₀
  have hd'_le : d' ≤ d :=
    (Nat.add_le_add
      ((totalDegree_liftSecondBivar_le P₁).trans (natDegree_evalLastMvPoly_le α₀ f₁))
      ((totalDegree_liftSecondBivar_le P₂).trans (natDegree_evalLastMvPoly_le α₀ f₂))).trans
      hdeg.le
  have hdenom_g : ∀ a : F, IsPrimitive a → evalFirstBivar a g₂ ≠ 0 := fun a _ ↦ by
    dsimp only [g₂]; rw [evalFirstBivar_liftSecondBivar]; exact hP₂_ne0
  have hnonmon_g : ∀ a : F, IsPrimitive a →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalFirstBivar a g₁) /
            algebraMap F[X] (RatFunc F) (evalFirstBivar a g₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s := fun a _ s hs_dvd hs1 c t G ↦ by
    dsimp only [g₁, g₂]
    rw [evalFirstBivar_liftSecondBivar, evalFirstBivar_liftSecondBivar]
    exact hnonmon α₀ hα₀ s hs_dvd hs1 c t G
  have hbound' : (d' : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) ^ 2 <
      Real.sqrt (Fintype.card F) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd'_le) (sq_nonneg _)).trans_lt hbound
  obtain ⟨hd'_pos, _⟩ := noPrimMonomialPowerFactor_props hq rfl hdenom_g hnonmon_g
  have hq5 : Fintype.card F ≠ 5 := by
    intro hq5
    have hW4 : squarefreeDivisorCount (Fintype.card F - 1) = 2 := by
      have hpf4 : (4 : ℕ).primeFactors = {2} := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.primeFactors_prime_pow (by decide) (by decide)
      simp [squarefreeDivisorCount_def, hq5, hpf4]
    have hd'1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_pos
    have hsqrt_lt4 : Real.sqrt (Fintype.card F) < 4 := by
      have hsq : (Real.sqrt (Fintype.card F)) ^ 2 < 4 ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        have hq5_r : (Fintype.card F : ℝ) = 5 := by exact_mod_cast hq5
        linarith
      nlinarith [Real.sqrt_nonneg (Fintype.card F)]
    rw [hW4] at hbound'
    norm_num at hbound'
    linarith
  have hbound_r1 : ((1 : ℕ) : ℝ) * (d' : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) *
      (squarefreeDivisorCount ((Fintype.card F - 1) / 1) : ℝ) < Real.sqrt (Fintype.card F) := by
    rw [Nat.div_one, Nat.cast_one]
    linarith [sq (squarefreeDivisorCount (Fintype.card F - 1) : ℝ)]
  have hpos := tripleCount_pos_of_bound hq one_pos (one_dvd _) (by omega) (dvd_refl _)
    (by rw [Nat.div_one]; omega) (dvd_refl _) rfl hdenom_g hnonmon_g hq5 hbound_r1
  rw [tripleCount_def, Finset.card_pos] at hpos
  obtain ⟨⟨a, β⟩, hp⟩ := hpos
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
  obtain ⟨_, hβ_free, hg₂_ab, hrf⟩ := hp
  have hβ : IsPrimitive β := (isPrimitive_iff_isEFree β).mpr hβ_free
  have hg₁_ab : evalBivarPoint a β g₁ = MvPolynomial.eval (Fin.snoc α₀ β) f₁ := by
    rw [← eval_evalFirstBivar, show evalFirstBivar a g₁ =
      P₁ from evalFirstBivar_liftSecondBivar a P₁,
      eval_evalLastMvPoly]
  have hg₂_ab_eq : evalBivarPoint a β g₂ = MvPolynomial.eval (Fin.snoc α₀ β) f₂ := by
    rw [← eval_evalFirstBivar, show evalFirstBivar a g₂ =
      P₂ from evalFirstBivar_liftSecondBivar a P₂,
      eval_evalLastMvPoly]
  have hγ : IsPrimitive
      (MvPolynomial.eval (Fin.snoc α₀ β) f₁ / MvPolynomial.eval (Fin.snoc α₀ β) f₂) := by
    rw [← hg₁_ab, ← hg₂_ab_eq]
    exact isRPrimitive_one_iff.mp ((isRPrimitive_iff_isRFFree one_pos (one_dvd _) _).mpr hrf)
  refine ⟨Fin.snoc α₀ β,
    MvPolynomial.eval (Fin.snoc α₀ β) f₁ / MvPolynomial.eval (Fin.snoc α₀ β) f₂,
    fun i ↦ Fin.lastCases (by simpa using hβ) (fun j ↦ by simpa using hα₀ j) i,
    hγ, by rwa [← hg₂_ab_eq], rfl⟩

end Remark34

section UnitSphereAndConjecture

/-- The defining polynomial $1 - x^2 - y^2 \in F[x, y]$ of the unit sphere $z^2 = 1 - x^2 - y^2$. -/
noncomputable def unitSpherePoly (F : Type*) [CommRing F] : MvPolynomial (Fin 2) F :=
  1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2

/-- The rational function $(1 - x^2 - y^2)/1 \in \mathrm{Frac}(F[x, y])$. -/
noncomputable def unitSphereRatFunc (F : Type*) [Field F] :
    FractionRing (MvPolynomial (Fin 2) F) :=
  algebraMap (MvPolynomial (Fin 2) F) _ (unitSpherePoly F) /
    algebraMap (MvPolynomial (Fin 2) F) _ 1

private lemma evalFirstBivar_unitSpherePoly {F : Type*} [Field F] (a : F) :
    evalFirstBivar a (unitSpherePoly F) = Polynomial.C (1 - a ^ 2) - Polynomial.X ^ 2 := by
  rw [evalFirstBivar_def, evalLastMvPoly_def]
  simp only [unitSpherePoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
  have h0 : Fin.lastCases Polynomial.X (fun j : Fin 1 ↦ Polynomial.C (![a] j)) (0 : Fin 2) =
      Polynomial.C a := rfl
  have h1 : Fin.lastCases Polynomial.X (fun j : Fin 1 ↦ Polynomial.C (![a] j)) (1 : Fin 2) =
      Polynomial.X := rfl
  rw [h0, h1, Polynomial.C_sub, Polynomial.C_1, Polynomial.C_pow]

private lemma rootMultiplicity_pow_zero {R : Type*} [CommRing R] [IsDomain R] {Q : R[X]}
    (hQ : Q ≠ 0) (s : ℕ) :
    Polynomial.rootMultiplicity 0 (Q ^ s) = s * Polynomial.rootMultiplicity 0 Q := by
  induction s with
  | zero => simp [Polynomial.rootMultiplicity_eq_zero (by simp : Polynomial.eval 0 (1 : R[X]) ≠ 0)]
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hQ) hQ), ih,
      add_mul, one_mul]

private lemma rootMultiplicity_X_pow_zero {F : Type*} [Field F] (t : ℕ) :
    Polynomial.rootMultiplicity (0 : F) (Polynomial.X ^ t) = t := by
  classical
  rw [rootMultiplicity_pow_zero Polynomial.X_ne_zero]
  have hXsub : Polynomial.rootMultiplicity (0 : F) (Polynomial.X - Polynomial.C 0) =
      if (0 : F) = 0 then 1 else 0 :=
    Polynomial.rootMultiplicity_X_sub_C
  have hX1 : Polynomial.rootMultiplicity (0 : F) Polynomial.X = 1 := by simpa using hXsub
  rw [hX1, mul_one]

private lemma unitSphere_specialized_not_mon_pow {F : Type*} [Field F] [Fintype F]
    (hq_odd : Odd (Fintype.card F)) {a : F} (ha_sq : a ^ 2 ≠ 1)
    {s : ℕ} (hs1 : 1 < s)
    (c : Fˣ) (t : ℕ) (G : RatFunc F) :
    algebraMap F[X] (RatFunc F) (evalFirstBivar a (unitSpherePoly F)) /
      algebraMap F[X] (RatFunc F) (1 : F[X]) ≠
      RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s := by
  intro heq
  rw [map_one, div_one, evalFirstBivar_unitSpherePoly] at heq
  have h2_ne0 : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h2)
    have hrc : ringChar F = 2 := by
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
      · exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one
      · rw [h0, zero_dvd_iff] at hdvd; omega
    obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
    rw [hrc] at hn
    have hn0 : (n : ℕ) ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hn
      exact absurd hn Fintype.one_lt_card.ne'
    have h2dvd : 2 ∣ Fintype.card F := hn ▸ dvd_pow_self 2 hn0
    rcases hq_odd with ⟨m, hm⟩
    omega
  have h1a : 1 - a ^ 2 ≠ 0 := sub_ne_zero.mpr ha_sq.symm
  set P : F[X] := Polynomial.C (1 - a ^ 2) - Polynomial.X ^ 2
  have hP_deg : P.natDegree = 2 := by
    have : P = -Polynomial.X ^ 2 + Polynomial.C (1 - a ^ 2) := by ring
    rw [this, Polynomial.natDegree_add_C, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  have hP0 : Polynomial.eval 0 P ≠ 0 := by simp [P, h1a]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hP_sqfree : Squarefree P := by
    have hP_eq : P = -(Polynomial.X ^ 2 - Polynomial.C (1 - a ^ 2)) := by
      dsimp only [P]; ring
    have hassoc : Associated (Polynomial.X ^ 2 - Polynomial.C (1 - a ^ 2)) P :=
      ⟨-1, by rw [hP_eq]; simp⟩
    exact hassoc.squarefree_iff.mp
      ((Polynomial.X_pow_sub_C_separable_iff two_pos h1a).mpr h2_ne0).squarefree
  have hnum_denom :
      P * G.denom ^ s = Polynomial.C (c : F) * Polynomial.X ^ t * G.num ^ s := by
    have hG_eq : G = algebraMap F[X] (RatFunc F) G.num / algebraMap F[X] (RatFunc F) G.denom :=
      (RatFunc.num_div_denom G).symm
    have hGd_ne0 : algebraMap F[X] (RatFunc F) G.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G)
    rw [hG_eq, div_pow, ← map_pow, ← map_pow] at heq
    have hcross : algebraMap F[X] (RatFunc F) (P * G.denom ^ s) =
        algebraMap F[X] (RatFunc F) (Polynomial.C (c : F) * Polynomial.X ^ t * G.num ^ s) := by
      simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [heq, map_pow, map_pow, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero s hGd_ne0)]
    exact RatFunc.algebraMap_injective F hcross
  have hGd_ne0 : G.denom ≠ 0 := RatFunc.denom_ne_zero G
  have hGn_ne0 : G.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero] at hnum_denom
    exact mul_ne_zero hP_ne0 (pow_ne_zero s hGd_ne0) hnum_denom
  set r₀ := Polynomial.rootMultiplicity 0 G.num
  set m := Polynomial.rootMultiplicity 0 G.denom
  obtain ⟨N', hGn_eq⟩ := Polynomial.pow_rootMultiplicity_dvd G.num 0
  obtain ⟨D', hGd_eq⟩ := Polynomial.pow_rootMultiplicity_dvd G.denom 0
  rw [Polynomial.C_0, sub_zero] at hGn_eq hGd_eq
  change G.num = Polynomial.X ^ r₀ * N' at hGn_eq
  change G.denom = Polynomial.X ^ m * D' at hGd_eq
  have hmult_eq : m * s = t + r₀ * s := by
    have hrm_l : Polynomial.rootMultiplicity 0 (P * G.denom ^ s) = m * s := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hP_ne0 (pow_ne_zero s hGd_ne0)),
        rootMultiplicity_pow_zero hGd_ne0,
        Polynomial.rootMultiplicity_eq_zero hP0, zero_add, mul_comm]
    have hrm_r : Polynomial.rootMultiplicity 0
        (Polynomial.C (c : F) * Polynomial.X ^ t * G.num ^ s) = t + r₀ * s := by
      have hc_ne0 : Polynomial.C (c : F) ≠ 0 := Polynomial.C_ne_zero.mpr c.ne_zero
      rw [Polynomial.rootMultiplicity_mul
            (mul_ne_zero (mul_ne_zero hc_ne0 (pow_ne_zero t Polynomial.X_ne_zero))
              (pow_ne_zero s hGn_ne0)),
        Polynomial.rootMultiplicity_mul (mul_ne_zero hc_ne0 (pow_ne_zero t Polynomial.X_ne_zero)),
        Polynomial.rootMultiplicity_C, zero_add,
        rootMultiplicity_X_pow_zero, rootMultiplicity_pow_zero hGn_ne0, mul_comm]
    rw [← hrm_l, hnum_denom, hrm_r]
  have hclean : P * D' ^ s = Polynomial.C (c : F) * N' ^ s := by
    have hpow_eq : Polynomial.X ^ (m * s) * (P * D' ^ s) =
        Polynomial.X ^ (m * s) * (Polynomial.C (c : F) * N' ^ s) := by
      calc Polynomial.X ^ (m * s) * (P * D' ^ s)
          = P * (Polynomial.X ^ m * D') ^ s := by rw [mul_pow, ← pow_mul]; ring
        _ = P * G.denom ^ s := by rw [← hGd_eq]
        _ = Polynomial.C (c : F) * Polynomial.X ^ t * G.num ^ s := hnum_denom
        _ = Polynomial.C (c : F) * Polynomial.X ^ t * (Polynomial.X ^ r₀ * N') ^ s := by
            rw [hGn_eq]
        _ = Polynomial.X ^ (t + r₀ * s) * (Polynomial.C (c : F) * N' ^ s) := by
            rw [mul_pow, ← pow_mul, pow_add]; ring
        _ = Polynomial.X ^ (m * s) * (Polynomial.C (c : F) * N' ^ s) := by rw [hmult_eq]
    exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hpow_eq
  have hcop_N'D' : IsCoprime N' D' := by
    have hcop_orig : IsCoprime G.num G.denom := RatFunc.isCoprime_num_denom G
    rw [hGn_eq, hGd_eq] at hcop_orig
    exact hcop_orig.of_mul_left_right.of_mul_right_right
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨p, hp_irred, hp_dvd_P⟩ := WfDvdMonoid.exists_irreducible_factor hP_not_unit hP_ne0
  have hp_prime : Prime p := hp_irred.prime
  have hp_dvd_N' : p ∣ N' := by
    have hp_rhs : p ∣ Polynomial.C (c : F) * N' ^ s := by
      rw [← hclean]
      exact dvd_mul_of_dvd_left hp_dvd_P _
    rcases hp_prime.dvd_mul.mp hp_rhs with hpc | hpNs
    · exfalso
      exact hp_irred.not_isUnit (isUnit_of_dvd_unit hpc (isUnit_C.mpr c.isUnit))
    · exact hp_prime.dvd_of_dvd_pow hpNs
  have hcop_ps_D's : IsCoprime (p ^ s) (D' ^ s) :=
    (hp_irred.coprime_iff_not_dvd.mpr fun hpD ↦
      hp_irred.not_isUnit (hcop_N'D'.isUnit_of_dvd' hp_dvd_N' hpD)).pow
  have hps_dvd_P : p ^ s ∣ P := by
    have hps_rhs : p ^ s ∣ P * D' ^ s := by
      rw [hclean]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp_dvd_N' s) _
    exact hcop_ps_D's.dvd_of_dvd_mul_right hps_rhs
  have hp2_dvd_P : p * p ∣ P := by
    rw [← sq]
    exact (pow_dvd_pow p hs1).trans hps_dvd_P
  exact hp_irred.not_isUnit (hP_sqfree p hp2_dvd_P)

/-- Over any finite field $\mathbb{F}_q$ with odd $q > 3$, the unit sphere rational function
$1 - x^2 - y^2$ lies in $\Delta_q(2)$. -/
theorem unitSphereRatFunc_mem_DeltaSet
    {F : Type*} [Field F] [Fintype F]
    (hq_odd : Odd (Fintype.card F)) (hq_gt3 : 3 < Fintype.card F) :
    unitSphereRatFunc F ∈ DeltaSet F 2 := by
  have hdeg : (unitSpherePoly F).totalDegree + (1 : MvPolynomial (Fin 2) F).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_one, add_zero]
    refine le_antisymm ?_ ?_
    · unfold unitSpherePoly
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le _
        · exact (MvPolynomial.totalDegree_pow _ _).trans
            (by rw [MvPolynomial.totalDegree_X, mul_one])
      · exact (MvPolynomial.totalDegree_pow _ _).trans
          (by rw [MvPolynomial.totalDegree_X, mul_one])
    · have hcoeff : (unitSpherePoly F).coeff (Finsupp.single 1 2) = -1 := by
        simp only [unitSpherePoly, MvPolynomial.coeff_sub, MvPolynomial.coeff_one,
          MvPolynomial.coeff_X_pow]
        have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := by
          intro h
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
          simp at this
        have h1 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := by
          intro h
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
          simp at this
        simp [h0, h1]
      have hmem : Finsupp.single 1 2 ∈ (unitSpherePoly F).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact neg_ne_zero.mpr one_ne_zero)
      simpa using MvPolynomial.le_totalDegree hmem
  refine ⟨unitSpherePoly F, 1, one_ne_zero,
    fun p hp ⟨_, hp1⟩ ↦ hp.not_isUnit (isUnit_of_dvd_unit hp1 isUnit_one),
    rfl, hdeg, fun α _ ↦ by rw [evalFirstBivar_def, evalLastMvPoly_def]; simp, ?_⟩
  intro hprim_exc
  obtain ⟨α, hα⟩ := exists_primitive_in_field (F := F)
  have ha_sq : α ^ 2 ≠ 1 := by
    intro hsq
    have hord : orderOf (Units.mk0 α hα.ne_zero) = Fintype.card F - 1 := hα.orderOf_units
    have hdvd : orderOf (Units.mk0 α hα.ne_zero) ∣ 2 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      exact Units.ext hsq
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hQ0 : evalLastMvPoly ![α] (1 : MvPolynomial (Fin 2) F) ≠ 0 := by
    rw [evalLastMvPoly_def]; simp
  obtain ⟨c, G, s, _, hs1, heq⟩ :=
    hprim_exc ![α] (fun i ↦ by fin_cases i; exact hα) (unitSpherePoly F) 1 rfl hQ0
  have h1_eq : evalLastMvPoly ![α] (1 : MvPolynomial (Fin 2) F) = 1 := by
    rw [evalLastMvPoly_def]; simp
  have hrat_eq : algebraMap F[X] (RatFunc F) (evalFirstBivar α (unitSpherePoly F)) /
      algebraMap F[X] (RatFunc F) (1 : F[X]) =
      RatFunc.C (c : F) * RatFunc.X ^ 0 * G ^ s := by
    rw [evalFirstBivar_def, ← h1_eq, heq, pow_zero, mul_one]
  exact unitSphere_specialized_not_mon_pow hq_odd ha_sq hs1 c 0 G hrat_eq

/-- Over any finite field $\mathbb{F}_q$ with odd $q > 3$, `unitSphereRatFunc` satisfies
`NoPrimMonomialPowerFactor`. -/
theorem unitSphereRatFunc_noPrimMonomialPowerFactor
    {F : Type*} [Field F] [Fintype F]
    (hq_odd : Odd (Fintype.card F)) (hq_gt3 : 3 < Fintype.card F) :
    NoPrimMonomialPowerFactor (unitSphereRatFunc F) := by
  intro f₁ f₂ hf_eq hdenom α hα s _ hs1 c t G
  have hP2_ne0 : evalFirstBivar α f₂ ≠ 0 := hdenom α hα
  have hf₂ : f₂ ≠ 0 := fun h0 ↦
    hP2_ne0 (by rw [h0, evalFirstBivar_def, evalLastMvPoly_def, MvPolynomial.eval₂_zero])
  have ha_sq : α ^ 2 ≠ 1 := by
    intro hsq
    have hord : orderOf (Units.mk0 α hα.ne_zero) = Fintype.card F - 1 := hα.orderOf_units
    have hdvd : orderOf (Units.mk0 α hα.ne_zero) ∣ 2 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      exact Units.ext hsq
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hf_cross : unitSpherePoly F * f₂ = f₁ * 1 := by
    have hf₂_fr : algebraMap (MvPolynomial (Fin 2) F)
        (FractionRing (MvPolynomial (Fin 2) F)) f₂ ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hf₂)
    have h1_fr : algebraMap (MvPolynomial (Fin 2) F)
        (FractionRing (MvPolynomial (Fin 2) F)) 1 ≠ 0 := by
      rw [map_one]
      exact one_ne_zero
    have heq' : algebraMap (MvPolynomial (Fin 2) F)
        (FractionRing (MvPolynomial (Fin 2) F)) (unitSpherePoly F * f₂) =
        algebraMap _ _ (f₁ * 1) := by
      rw [map_mul, map_mul]
      dsimp only [unitSphereRatFunc] at hf_eq
      exact (div_eq_div_iff h1_fr hf₂_fr).mp hf_eq
    exact IsFractionRing.injective (MvPolynomial (Fin 2) F) _ heq'
  have hspec_eq :
      evalFirstBivar α (unitSpherePoly F) * evalFirstBivar α f₂ = evalFirstBivar α f₁ := by
    have h := congrArg (evalFirstBivar α) hf_cross
    rw [evalFirstBivar_def, evalFirstBivar_def, evalLastMvPoly_def, evalLastMvPoly_def,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_one, mul_one] at h
    rw [evalFirstBivar_def, evalFirstBivar_def, evalFirstBivar_def,
      evalLastMvPoly_def, evalLastMvPoly_def, evalLastMvPoly_def]
    exact h
  intro heq
  have hrat_eq : algebraMap F[X] (RatFunc F) (evalFirstBivar α (unitSpherePoly F)) /
      algebraMap F[X] (RatFunc F) (1 : F[X]) =
      RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s := by
    rw [map_one, div_one, ← heq, ← hspec_eq, map_mul,
      mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hP2_ne0)]
  exact unitSphere_specialized_not_mon_pow hq_odd ha_sq hs1 c t G hrat_eq

/-- For every odd prime power $q > 4.072 \times 10^9$, $q \in \mathfrak{B}_{1 - x^2 - y^2}$. -/
theorem unitSphere_mem_mathfrakB_of_gt
    {F : Type*} [Field F] [Fintype F]
    (hq_odd : Odd (Fintype.card F))
    (hq_gt : (4.072e9 : ℝ) < (Fintype.card F : ℝ)) :
    Fintype.card F ∈ mathfrakB 2 (unitSphereRatFunc F) := by
  have hq_gt3 : 3 < Fintype.card F := by
    have : (4072000000 : ℝ) < (Fintype.card F : ℝ) := by linarith
    have : 4072000000 < Fintype.card F := by exact_mod_cast this
    omega
  have hDelta := unitSphereRatFunc_mem_DeltaSet hq_odd hq_gt3
  have hnonmon := unitSphereRatFunc_noPrimMonomialPowerFactor hq_odd hq_gt3
  have hmod2 : Fintype.card F % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hmod4 : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · exact mem_mathfrakB_of_r2_d2_mod4_eq1 h1 hq_gt hDelta hnonmon
  · exact mem_mathfrakB_of_r2_d2_mod4_eq3 h3 (by linarith) hDelta hnonmon

/-- For every prime power $q \equiv 3 \pmod 4$ with $q > 9.026 \times 10^8$,
$q \in \mathfrak{B}_{1 - x^2 - y^2}$. -/
theorem unitSphere_mem_mathfrakB_of_gt_mod4_eq3
    {F : Type*} [Field F] [Fintype F]
    (hq_mod : Fintype.card F % 4 = 3)
    (hq_gt : (9.026e8 : ℝ) < (Fintype.card F : ℝ)) :
    Fintype.card F ∈ mathfrakB 2 (unitSphereRatFunc F) := by
  have hq_odd : Odd (Fintype.card F) := Nat.odd_iff.mpr (by omega)
  have hq_gt3 : 3 < Fintype.card F := by
    have : (902600000 : ℝ) < (Fintype.card F : ℝ) := by linarith
    have : 902600000 < Fintype.card F := by exact_mod_cast this
    omega
  exact mem_mathfrakB_of_r2_d2_mod4_eq3 hq_mod hq_gt
    (unitSphereRatFunc_mem_DeltaSet hq_odd hq_gt3)
    (unitSphereRatFunc_noPrimMonomialPowerFactor hq_odd hq_gt3)

private lemma ringChar_eq_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hq : Fintype.card F = p ^ k) :
    ringChar F = p := by
  obtain ⟨n, hrc_prime, hn⟩ := FiniteField.card F (ringChar F)
  rw [hq] at hn
  have hp_dvd : p ∣ ringChar F ^ (n : ℕ) := by
    rw [← hn]
    exact dvd_pow_self p hk.ne'
  exact (((Nat.dvd_prime hrc_prime).mp (hp.dvd_of_dvd_pow hp_dvd)).resolve_left hp.ne_one).symm

private lemma natCast_ne_zero_of_ringChar {F : Type*} [Field F] {p : ℕ} (a : ℕ)
    (hrc : ringChar F = p) (ha0 : 0 < a) (hap : a < p) : (a : F) ≠ 0 := by
  intro h
  have hdvd : p ∣ a := hrc ▸ (ringChar.spec F a).mp h
  exact Nat.not_dvd_of_pos_of_lt ha0 hap hdvd

private lemma natCast_eq_zero_of_ringChar {F : Type*} [Field F] {p : ℕ}
    (hrc : ringChar F = p) : (p : F) = 0 :=
  (ringChar.spec F p).mpr (hrc ▸ dvd_refl p)

/-- Over any finite field $\mathbb{F}_2$ of cardinality $2$, $(1, 1, 1)$ is an
$\mathbb{F}_2$-primitive point on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_exists_primitive_point_q2
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 2) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  have hrc : ringChar F = 2 :=
    ringChar_eq_of_card_eq_prime_pow (by decide) one_pos (by simpa using hq)
  have h2 : (2 : F) = 0 := natCast_eq_zero_of_ringChar hrc
  have h1_prim : IsPrimitive (1 : F) := by
    rw [isPrimitive_iff, hq]
    simp
  have heq : (1 : F) ^ 2 + 1 ^ 2 + 1 ^ 2 = 1 := by
    have hsum : (1 : F) ^ 2 + 1 ^ 2 + 1 ^ 2 = (2 : F) + 1 := by ring
    rw [hsum, h2, zero_add]
  exact ⟨1, 1, 1, h1_prim, h1_prim, h1_prim, heq⟩

/-- Over any finite field $\mathbb{F}_4$ of cardinality $4$, there is no $\mathbb{F}_4$-primitive
point on $x^2 + y^2 + z^2 = 1$ (documenting the $q = 4$ exception omitted in Remark 4.2 of the
source paper). -/
theorem unitSphere_no_primitive_point_q4
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 4) :
    ¬ ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  have hrc : ringChar F = 2 :=
    ringChar_eq_of_card_eq_prime_pow (by decide) two_pos (by norm_num; exact hq)
  have h2 : (2 : F) = 0 := natCast_eq_zero_of_ringChar hrc
  have hquad : ∀ {x : F}, IsPrimitive x → x ^ 2 + x + 1 = 0 := by
    intro x hx
    have hx3 : x ^ 3 = 1 := by
      have h := hx.pow_eq_one
      rwa [hq] at h
    have hx1 : x ≠ 1 := hx.ne_one (by rw [hq]; decide)
    have hfac : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx1)
  rintro ⟨α, β, γ, hα, hβ, hγ, heq⟩
  set s : F := α + β + γ
  have hs_sq : s ^ 2 = α ^ 2 + β ^ 2 + γ ^ 2 := by
    dsimp only [s]
    linear_combination (α * β + α * γ + β * γ) * h2
  have hs_quad : s ^ 2 + s + 1 = 0 := by
    rw [hs_sq]
    linear_combination hquad hα + hquad hβ + hquad hγ - h2
  have hs0 : s = 0 := by
    linear_combination hs_quad - (hs_sq.trans heq) - h2
  have h01 : (0 : F) = 1 := by
    linear_combination hs_sq.trans heq - (s * hs0)
  exact zero_ne_one h01

/-- Over any finite field $\mathbb{F}_3$ of cardinality $3$, there is no $\mathbb{F}_3$-primitive
point on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_no_primitive_point_q3
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 3) :
    ¬ ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  have hrc : ringChar F = 3 :=
    ringChar_eq_of_card_eq_prime_pow (by decide) one_pos (by simpa using hq)
  have h3 : (3 : F) = 0 := natCast_eq_zero_of_ringChar hrc
  have hneg_one_of_prim : ∀ {x : F}, IsPrimitive x → x = -1 := by
    intro x hx
    have hx2 : x ^ 2 = 1 := by
      have h := hx.pow_eq_one
      rwa [hq] at h
    have hx1 : x ≠ 1 := hx.ne_one (by rw [hq]; decide)
    exact (sq_eq_one_iff.mp hx2).resolve_left hx1
  rintro ⟨α, β, γ, hα, hβ, hγ, heq⟩
  rw [hneg_one_of_prim hα, hneg_one_of_prim hβ, hneg_one_of_prim hγ] at heq
  have hsum : (-1 : F) ^ 2 + (-1 : F) ^ 2 + (-1 : F) ^ 2 = (3 : F) := by ring
  rw [hsum, h3] at heq
  exact zero_ne_one heq

/-- Over any finite field $\mathbb{F}_5$ of cardinality $5$, there is no $\mathbb{F}_5$-primitive
point on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_no_primitive_point_q5
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 5) :
    ¬ ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  have hrc : ringChar F = 5 :=
    ringChar_eq_of_card_eq_prime_pow (by decide) one_pos (by simpa using hq)
  have h4_ne0 : (4 : F) ≠ 0 := natCast_ne_zero_of_ringChar 4 hrc (by decide) (by decide)
  have hsq_eq_neg_one : ∀ {x : F}, IsPrimitive x → x ^ 2 = -1 := by
    intro x hx
    have hx4 : (x ^ 2) ^ 2 = 1 := by
      rw [← pow_mul]
      have h := hx.pow_eq_one
      rwa [hq] at h
    have hx2 : x ^ 2 ≠ 1 := by
      intro h1
      have hdvd := hx.dvd_of_pow_eq_one 2 h1
      rw [hq] at hdvd
      omega
    exact (sq_eq_one_iff.mp hx4).resolve_left hx2
  rintro ⟨α, β, γ, hα, hβ, hγ, heq⟩
  rw [hsq_eq_neg_one hα, hsq_eq_neg_one hβ, hsq_eq_neg_one hγ] at heq
  have h4 : (4 : F) = 0 := by linear_combination -heq
  exact h4_ne0 h4

/-- Over any finite field $\mathbb{F}_9$ of cardinality $9$, there is no $\mathbb{F}_9$-primitive
point on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_no_primitive_point_q9
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 9) :
    ¬ ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  have hrc : ringChar F = 3 :=
    ringChar_eq_of_card_eq_prime_pow (by decide) two_pos (by norm_num; exact hq)
  have h3 : (3 : F) = 0 := natCast_eq_zero_of_ringChar hrc
  have h2_ne0 : (2 : F) ≠ 0 := natCast_ne_zero_of_ringChar 2 hrc (by decide) (by decide)
  have hfourth : ∀ {x : F}, IsPrimitive x → (x ^ 2) ^ 2 = -1 := by
    intro x hx
    have hx8 : ((x ^ 2) ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_mul]
      have h := hx.pow_eq_one
      rwa [hq] at h
    have hx4 : (x ^ 2) ^ 2 ≠ 1 := by
      intro h1
      rw [← pow_mul] at h1
      have hdvd := hx.dvd_of_pow_eq_one 4 h1
      rw [hq] at hdvd
      omega
    exact (sq_eq_one_iff.mp hx8).resolve_left hx4
  rintro ⟨α, β, γ, hα, hβ, hγ, heq⟩
  set u := α ^ 2
  set v := β ^ 2
  set w := γ ^ 2
  have hu : u ^ 2 = -1 := hfourth hα
  have hv : v ^ 2 = -1 := hfourth hβ
  have hw : w ^ 2 = -1 := hfourth hγ
  have hvu : v = u ∨ v = -u := by
    have hmul : (v - u) * (v + u) = 0 := by linear_combination hv - hu
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hwu : w = u ∨ w = -u := by
    have hmul : (w - u) * (w + u) = 0 := by linear_combination hw - hu
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hpm_ne1 : ∀ {s : F}, s = u ∨ s = -u → s ≠ 1 := by
    intro s hs h1
    have h1sq : s ^ 2 = 1 := by rw [h1, one_pow]
    have husq : u ^ 2 = 1 := by
      rcases hs with rfl | rfl
      · exact h1sq
      · simpa [neg_sq] using h1sq
    have h2 : (2 : F) = 0 := by linear_combination hu - husq
    exact h2_ne0 h2
  rcases hvu with hvu | hvu <;> rcases hwu with hwu | hwu <;> rw [hvu, hwu] at heq
  · exact zero_ne_one (by linear_combination heq - u * h3)
  · exact hpm_ne1 (Or.inl rfl) (by linear_combination heq)
  · exact hpm_ne1 (Or.inl rfl) (by linear_combination heq)
  · exact hpm_ne1 (Or.inr rfl) (by linear_combination heq)

/-- Over any finite field $\mathbb{F}_{13}$ of cardinality $13$, there is no
$\mathbb{F}_{13}$-primitive point on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_no_primitive_point_q13
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 13) :
    ¬ ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  have hrc : ringChar F = 13 :=
    ringChar_eq_of_card_eq_prime_pow (by decide) one_pos (by simpa using hq)
  have h7_ne0 : (7 : F) ≠ 0 := natCast_ne_zero_of_ringChar 7 hrc (by decide) (by decide)
  have hquad : ∀ {x : F}, IsPrimitive x → (x ^ 2) ^ 2 - x ^ 2 + 1 = 0 := by
    intro x hx
    have hx6 : (x ^ 2) ^ 3 = -1 := by
      have hx12 : (x ^ 6) ^ 2 = 1 := by
        rw [← pow_mul]
        have h := hx.pow_eq_one
        rwa [hq] at h
      have hx6_ne1 : x ^ 6 ≠ 1 := by
        intro h1
        have hdvd := hx.dvd_of_pow_eq_one 6 h1
        rw [hq] at hdvd
        omega
      rw [← pow_mul]
      exact (sq_eq_one_iff.mp hx12).resolve_left hx6_ne1
    have hx2_ne_neg1 : x ^ 2 + 1 ≠ 0 := by
      intro h0
      have hx2_eq : x ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
      have hx4 : x ^ 4 = 1 := by linear_combination (x ^ 2 - 1) * hx2_eq
      have hdvd := hx.dvd_of_pow_eq_one 4 hx4
      rw [hq] at hdvd
      omega
    have hfac : (x ^ 2 + 1) * ((x ^ 2) ^ 2 - x ^ 2 + 1) = 0 := by
      linear_combination hx6
    exact (mul_eq_zero.mp hfac).resolve_left hx2_ne_neg1
  rintro ⟨α, β, γ, hα, hβ, hγ, heq⟩
  set u := α ^ 2
  set v := β ^ 2
  set w := γ ^ 2
  have hu : u ^ 2 - u + 1 = 0 := hquad hα
  have hv : v ^ 2 - v + 1 = 0 := hquad hβ
  have hw : w ^ 2 - w + 1 = 0 := hquad hγ
  have hvu : v = u ∨ v = 1 - u := by
    have hmul : (v - u) * (v + u - 1) = 0 := by linear_combination hv - hu
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  have hwu : w = u ∨ w = 1 - u := by
    have hmul : (w - u) * (w + u - 1) = 0 := by linear_combination hw - hu
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  have hu_ne0 : u ≠ 0 := pow_ne_zero 2 hα.ne_zero
  rcases hvu with hvu | hvu <;> rcases hwu with hwu | hwu <;> rw [hvu, hwu] at heq
  · exact h7_ne0 (by linear_combination 9 * hu - (3 * u - 2) * heq)
  · exact hu_ne0 (by linear_combination heq)
  · exact hu_ne0 (by linear_combination heq)
  · exact one_ne_zero (by linear_combination hu + u * heq)

private lemma unitSphere_q25_contradiction {F : Type*} [Field F] [Fintype F]
    (h5 : (5 : F) = 0)
    (h1_ne0 : (1 : F) ≠ 0) (h2_ne0 : (2 : F) ≠ 0) (h3_ne0 : (3 : F) ≠ 0)
    (hpm_sq2 : ∀ {x : F}, IsPrimitive x → (x ^ 2 - 1) ^ 2 = 2 ∨ (x ^ 2 + 1) ^ 2 = 2)
    {s : F} (hs2 : s ^ 2 = 2)
    {α β γ : F} (hα : IsPrimitive α) (hβ : IsPrimitive β) (hγ : IsPrimitive γ)
    (heq : α ^ 2 + β ^ 2 + γ ^ 2 = 1) : False := by
  have hsplit : ∀ {x : F}, IsPrimitive x →
      ∃ a b : F, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ x ^ 2 = a + b * s := by
    intro x hx
    have hpm : ∀ y : F, y ^ 2 = 2 → y = s ∨ y = -s := fun y hy ↦
      (mul_eq_zero.mp (by linear_combination hy - hs2 : (y - s) * (y + s) = 0)).elim
        (fun h ↦ Or.inl (sub_eq_zero.mp h)) (fun h ↦ Or.inr (eq_neg_of_add_eq_zero_left h))
    rcases hpm_sq2 hx with hx1 | hx2
    · rcases hpm _ hx1 with h | h
      · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by linear_combination h⟩
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by linear_combination h⟩
    · rcases hpm _ hx2 with h | h
      · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by linear_combination h⟩
      · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by linear_combination h⟩
  obtain ⟨a₁, b₁, ha₁, hb₁, hx₁⟩ := hsplit hα
  obtain ⟨a₂, b₂, ha₂, hb₂, hx₂⟩ := hsplit hβ
  obtain ⟨a₃, b₃, ha₃, hb₃, hx₃⟩ := hsplit hγ
  set A : F := 1 - (a₁ + a₂ + a₃)
  set B : F := b₁ + b₂ + b₃
  have hAB : 2 * B ^ 2 = A ^ 2 := by
    have hlin : B * s = A := by linear_combination heq - hx₁ - hx₂ - hx₃
    linear_combination B ^ 2 * (-hs2) + (B * s + A) * hlin
  have hB_cases : 2 * B ^ 2 = 2 ∨ 2 * B ^ 2 = 3 := by
    rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> rcases hb₃ with rfl | rfl <;>
      first | (left; norm_num; done) | (right; linear_combination 3 * h5)
  have hA_cases : A ^ 2 = 0 ∨ A ^ 2 = 1 ∨ A ^ 2 = 4 := by
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> rcases ha₃ with rfl | rfl <;>
      dsimp only [A] <;>
      first | (left; ring; done) | (right; right; ring; done) |
        (right; left; linear_combination 3 * h5)
  rcases hB_cases with hB2 | hB3 <;> rcases hA_cases with hA0 | hA1 | hA4
  · rw [hB2, hA0] at hAB; exact h2_ne0 hAB
  · rw [hB2, hA1] at hAB; exact h1_ne0 (by linear_combination hAB)
  · rw [hB2, hA4] at hAB; exact h2_ne0 (by linear_combination -hAB)
  · rw [hB3, hA0] at hAB; exact h3_ne0 hAB
  · rw [hB3, hA1] at hAB; exact h2_ne0 (by linear_combination hAB)
  · rw [hB3, hA4] at hAB; exact h1_ne0 (by linear_combination -hAB)

/-- Over any finite field $\mathbb{F}_{25}$ of cardinality $25$, there is no
$\mathbb{F}_{25}$-primitive point on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_no_primitive_point_q25
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 25) :
    ¬ ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  have hrc : ringChar F = 5 :=
    ringChar_eq_of_card_eq_prime_pow (by decide) two_pos (by norm_num; exact hq)
  have h5 : (5 : F) = 0 := natCast_eq_zero_of_ringChar hrc
  have h1_ne0 : (1 : F) ≠ 0 := one_ne_zero
  have h2_ne0 : (2 : F) ≠ 0 := natCast_ne_zero_of_ringChar 2 hrc (by decide) (by decide)
  have h3_ne0 : (3 : F) ≠ 0 := natCast_ne_zero_of_ringChar 3 hrc (by decide) (by decide)
  have hpm_sq2 : ∀ {x : F}, IsPrimitive x → (x ^ 2 - 1) ^ 2 = 2 ∨ (x ^ 2 + 1) ^ 2 = 2 := by
    intro x hx
    set u := x ^ 2
    have hu_ne0 : u ≠ 0 := pow_ne_zero 2 hx.ne_zero
    have hu6 : u ^ 6 = -1 := by
      have hx12 : (x ^ 12) ^ 2 = 1 := by
        rw [← pow_mul]
        have h := hx.pow_eq_one
        rwa [hq] at h
      have hx12_ne1 : x ^ 12 ≠ 1 := by
        intro h1
        have hdvd := hx.dvd_of_pow_eq_one 12 h1
        rw [hq] at hdvd
        omega
      rw [show u ^ 6 = x ^ 12 by dsimp only [u]; ring]
      exact (sq_eq_one_iff.mp hx12).resolve_left hx12_ne1
    have hu2_ne_neg1 : u ^ 2 + 1 ≠ 0 := by
      intro h0
      have hu2_eq : u ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
      have hx8 : x ^ 8 = 1 := by
        have h4 : u ^ 4 = 1 := by linear_combination (u ^ 2 - 1) * hu2_eq
        simpa [u, ← pow_mul] using h4
      have hdvd := hx.dvd_of_pow_eq_one 8 hx8
      rw [hq] at hdvd
      omega
    have hu4 : u ^ 4 - u ^ 2 + 1 = 0 := by
      have hfac : (u ^ 2 + 1) * (u ^ 4 - u ^ 2 + 1) = 0 := by linear_combination hu6
      exact (mul_eq_zero.mp hfac).resolve_left hu2_ne_neg1
    set c := u - u⁻¹
    have hc2 : c ^ 2 = 2 ^ 2 := by
      have hinv2 : (u * u⁻¹) = 1 := mul_inv_cancel₀ hu_ne0
      have hu_inv : u ^ 2 + u⁻¹ ^ 2 = 1 := by
        field_simp
        linear_combination hu4
      have hc_id : c ^ 2 = u ^ 2 + u⁻¹ ^ 2 - 2 := by
        dsimp only [c]; rw [sub_sq]; linear_combination -2 * hinv2
      rw [hc_id, hu_inv]
      linear_combination -h5
    have hc_pm : c = 2 ∨ c = -2 :=
      (mul_eq_zero.mp (by linear_combination hc2 : (c - 2) * (c + 2) = 0)).elim
        (fun h ↦ Or.inl (sub_eq_zero.mp h)) (fun h ↦ Or.inr (eq_neg_of_add_eq_zero_left h))
    rcases hc_pm with hc2_eq | hc_neg2_eq
    · left; have hm := congrArg (u * ·) hc2_eq; dsimp only [c] at hm
      rw [mul_sub, mul_inv_cancel₀ hu_ne0] at hm; linear_combination hm
    · right; have hm := congrArg (u * ·) hc_neg2_eq; dsimp only [c] at hm
      rw [mul_sub, mul_inv_cancel₀ hu_ne0] at hm; linear_combination hm
  rintro ⟨α, β, γ, hα, hβ, hγ, heq⟩
  rcases hpm_sq2 hα with hs_sub | hs_add
  · exact unitSphere_q25_contradiction h5 h1_ne0 h2_ne0 h3_ne0 hpm_sq2 hs_sub hα hβ hγ heq
  · exact unitSphere_q25_contradiction h5 h1_ne0 h2_ne0 h3_ne0 hpm_sq2 hs_add hα hβ hγ heq

private lemma zmod_isPrimitive_of_check {p : ℕ} (hp : p.Prime) (a : ZMod p)
    (ha0 : a ≠ 0) (hdiv : ∀ d ∈ (p - 1).divisors.erase (p - 1), a ^ d ≠ 1) :
    let _ : Fact p.Prime := ⟨hp⟩
    IsPrimitive a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  let u := Units.mk0 a ha0
  have hu_pow : u ^ (p - 1) = 1 := by
    have hcu : Fintype.card (ZMod p)ˣ = p - 1 := by rw [Fintype.card_units, ZMod.card]
    rw [← hcu]
    exact pow_card_eq_one
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hmem : orderOf u ∈ (p - 1).divisors.erase (p - 1) :=
      Finset.mem_erase.mpr ⟨hne, Nat.mem_divisors.mpr ⟨hord_dvd, hp1_pos.ne'⟩⟩
    exact hdiv (orderOf u) hmem (congrArg Units.val (pow_orderOf_eq_one u))
  have hprim_u : IsPrimitiveRoot u (p - 1) := hord_eq ▸ IsPrimitiveRoot.orderOf u
  rw [isPrimitive_iff, hcard]
  exact IsPrimitiveRoot.coe_units_iff.mpr hprim_u

private lemma exists_primitive_unitSphere_of_zmod {p : ℕ} (hp : p.Prime)
    (α₀ β₀ γ₀ : ZMod p)
    (hα₀ : α₀ ≠ 0) (hdα : ∀ d ∈ (p - 1).divisors.erase (p - 1), α₀ ^ d ≠ 1)
    (hβ₀ : β₀ ≠ 0) (hdβ : ∀ d ∈ (p - 1).divisors.erase (p - 1), β₀ ^ d ≠ 1)
    (hγ₀ : γ₀ ≠ 0) (hdγ : ∀ d ∈ (p - 1).divisors.erase (p - 1), γ₀ ^ d ≠ 1)
    (heq₀ : α₀ ^ 2 + β₀ ^ 2 + γ₀ ^ 2 = 1)
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = p) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hα := zmod_isPrimitive_of_check hp α₀ hα₀ hdα
  have hβ := zmod_isPrimitive_of_check hp β₀ hβ₀ hdβ
  have hγ := zmod_isPrimitive_of_check hp γ₀ hγ₀ hdγ
  have hrc : ringChar F = p := ringChar_eq_of_card_eq_prime_pow hp one_pos (by simpa using hq)
  let _ : CharP F p := ringChar.eq_iff.mp hrc
  let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  refine ⟨f α₀, f β₀, f γ₀, ?_, ?_, ?_, ?_⟩
  · rw [isPrimitive_iff, hq]
    rw [isPrimitive_iff, ZMod.card p] at hα
    exact hα.map_of_injective f.injective
  · rw [isPrimitive_iff, hq]
    rw [isPrimitive_iff, ZMod.card p] at hβ
    exact hβ.map_of_injective f.injective
  · rw [isPrimitive_iff, hq]
    rw [isPrimitive_iff, ZMod.card p] at hγ
    exact hγ.map_of_injective f.injective
  · have heq' := congrArg f heq₀
    simpa [map_add, map_pow, map_one] using heq'

/-- Positive witness over $\mathbb{F}_7$: $(3, 3, 5)$ is an $\mathbb{F}_7$-primitive point on
$x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_exists_primitive_point_q7
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 7) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 :=
  exists_primitive_unitSphere_of_zmod (by decide) (3 : ZMod 7) 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

/-- Positive witness over $\mathbb{F}_{11}$: $(2, 2, 2)$ is an $\mathbb{F}_{11}$-primitive point on
$x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_exists_primitive_point_q11
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 11) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 :=
  exists_primitive_unitSphere_of_zmod (by decide) (2 : ZMod 11) 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

/-- Positive witness over $\mathbb{F}_{17}$: $(6, 5, 5)$ is an $\mathbb{F}_{17}$-primitive point on
$x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_exists_primitive_point_q17
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 17) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 :=
  exists_primitive_unitSphere_of_zmod (by decide) (6 : ZMod 17) 5 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

/-- Positive witness over $\mathbb{F}_{19}$: $(10, 14, 3)$ is an $\mathbb{F}_{19}$-primitive point
on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_exists_primitive_point_q19
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 19) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 :=
  exists_primitive_unitSphere_of_zmod (by decide) (10 : ZMod 19) 14 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

/-- Positive witness over $\mathbb{F}_{23}$: $(11, 11, 14)$ is an $\mathbb{F}_{23}$-primitive point
on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_exists_primitive_point_q23
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 23) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 :=
  exists_primitive_unitSphere_of_zmod (by decide) (11 : ZMod 23) 11 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

/-- Positive witness over $\mathbb{F}_{29}$: $(2, 10, 10)$ is an $\mathbb{F}_{29}$-primitive point
on $x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_exists_primitive_point_q29
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 29) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 :=
  exists_primitive_unitSphere_of_zmod (by decide) (2 : ZMod 29) 10 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

/-- Positive witness over $\mathbb{F}_{31}$: $(3, 3, 13)$ is an $\mathbb{F}_{31}$-primitive point on
$x^2 + y^2 + z^2 = 1$. -/
theorem unitSphere_exists_primitive_point_q31
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 31) :
    ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
      α ^ 2 + β ^ 2 + γ ^ 2 = 1 :=
  exists_primitive_unitSphere_of_zmod (by decide) (3 : ZMod 31) 3 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

/-- For every prime power $q > 25$ and every finite field $\mathbb{F}_q$ of cardinality $q$, there
exists an $\mathbb{F}_q$-primitive point $(\alpha, \beta, \gamma)$ on the unit sphere
$x^2 + y^2 + z^2 = 1$. -/
def UnitSpherePrimitivePointConjecture.{u} : Prop :=
  ∀ (q : ℕ), 25 < q →
    ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F = q →
      ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
        α ^ 2 + β ^ 2 + γ ^ 2 = 1

/-- Definitional unfolding of `UnitSpherePrimitivePointConjecture`. -/
lemma unitSpherePrimitivePointConjecture_def.{u} :
    UnitSpherePrimitivePointConjecture.{u} =
      (∀ (q : ℕ), 25 < q →
        ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F = q →
          ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
            α ^ 2 + β ^ 2 + γ ^ 2 = 1) :=
  rfl

/-- Unfolding equivalence for `UnitSpherePrimitivePointConjecture`. -/
@[simp]
lemma unitSpherePrimitivePointConjecture_iff.{u} :
    UnitSpherePrimitivePointConjecture.{u} ↔
      ∀ (q : ℕ), 25 < q →
        ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F = q →
          ∃ (α β γ : F), IsPrimitive α ∧ IsPrimitive β ∧ IsPrimitive γ ∧
            α ^ 2 + β ^ 2 + γ ^ 2 = 1 :=
  Iff.rfl

/-- Conditional consequence: for any finite field $\mathbb{F}_q$ with $q > 25$,
`UnitSpherePrimitivePointConjecture` implies $q \in \mathfrak{B}_{1 - x^2 - y^2}$. -/
theorem unitSphere_mem_mathfrakB_of_conjecture.{u}
    (hconj : UnitSpherePrimitivePointConjecture.{u})
    {F : Type u} [Field F] [Fintype F] (hq : 25 < Fintype.card F) :
    Fintype.card F ∈ mathfrakB 2 (unitSphereRatFunc F) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, heq⟩ := hconj (Fintype.card F) hq F rfl
  refine ⟨rfl, unitSpherePoly F, 1, (α, β, γ), one_ne_zero,
    (show unitSphereRatFunc F = algebraMap _ _ (unitSpherePoly F) / algebraMap _ _ 1 from rfl),
    hα, hβ, hγ, by rw [evalBivarPoint_def]; simp, ?_⟩
  rw [evalBivarPoint_def, evalBivarPoint_def]
  simp only [unitSpherePoly, map_sub, map_one, map_pow, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
  linear_combination heq

end UnitSphereAndConjecture

section NonVacuityWitnesses

private lemma X_add_C_not_mon_pow {F : Type*} [Field F] {a : F} (ha : a ≠ 0)
    {s : ℕ} (hs1 : 1 < s) (c : Fˣ) (t : ℕ) (G : RatFunc F) :
    algebraMap F[X] (RatFunc F) (Polynomial.X + Polynomial.C a) /
      algebraMap F[X] (RatFunc F) (1 : F[X]) ≠
      RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s := by
  intro heq
  set P : F[X] := Polynomial.X + Polynomial.C a
  have hp_irred : Irreducible P :=
    Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C a)
  have hp_prime : Prime P := hp_irred.prime
  have hP_not_dvd_X : ¬ P ∣ Polynomial.X := fun ⟨Q, hQ⟩ ↦
    ha <| by simpa [P] using congrArg (Polynomial.eval (-a)) hQ
  have hGd_alg_ne0 : algebraMap F[X] (RatFunc F) G.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G)
  have hnum_denom :
      P * G.denom ^ s = Polynomial.C (c : F) * Polynomial.X ^ t * G.num ^ s := by
    rw [(RatFunc.num_div_denom G).symm, div_pow, ← map_pow, ← map_pow, map_one, div_one] at heq
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_pow, heq]
    simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero s hGd_alg_ne0)]
  have hp_dvd_num : P ∣ G.num := by
    have hp_rhs : P ∣ (Polynomial.C (c : F) * Polynomial.X ^ t) * G.num ^ s :=
      hnum_denom ▸ dvd_mul_right P (G.denom ^ s)
    rcases hp_prime.dvd_mul.mp hp_rhs with hcx | hpns
    · rcases hp_prime.dvd_mul.mp hcx with hpc | hpxt
      · exact absurd (isUnit_of_dvd_unit hpc (Polynomial.isUnit_C.mpr c.isUnit))
          hp_irred.not_isUnit
      · exact absurd (hp_prime.dvd_of_dvd_pow hpxt) hP_not_dvd_X
    · exact hp_prime.dvd_of_dvd_pow hpns
  obtain ⟨M, hM⟩ : P ^ s ∣ P * G.denom ^ s :=
    hnum_denom ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp_dvd_num s) _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s - 1 ≠ 0)
  have hGds : G.denom ^ s = P ^ (k + 1) * M := by
    apply mul_left_cancel₀ hp_irred.ne_zero
    calc P * G.denom ^ s = P ^ s * M := hM
      _ = P ^ ((k + 1) + 1) * M := by rw [show s = (k + 1) + 1 by omega]
      _ = P * (P ^ (k + 1) * M) := by rw [pow_succ']; ring
  have hp_dvd_denom : P ∣ G.denom := by
    have h1 : P ∣ G.denom ^ s := by
      rw [hGds, pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_left P (P ^ k)) M
    exact hp_prime.dvd_of_dvd_pow h1
  exact hp_irred.not_isUnit ((RatFunc.isCoprime_num_denom G).isUnit_of_dvd' hp_dvd_num hp_dvd_denom)

private lemma evalFirstBivar_X_add_X {F : Type*} [Field F] (a : F) :
    evalFirstBivar a (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) =
      Polynomial.X + Polynomial.C a := by
  rw [evalFirstBivar_def, evalLastMvPoly_def, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  exact add_comm _ _

private lemma linearSum_mem_DeltaSet {F : Type*} [Field F] [Fintype F] :
    (algebraMap (MvPolynomial (Fin 2) F)
      (FractionRing (MvPolynomial (Fin 2) F)) (MvPolynomial.X 0 + MvPolynomial.X 1) /
      algebraMap (MvPolynomial (Fin 2) F) _ 1) ∈ DeltaSet F 1 := by
  set num : MvPolynomial (Fin 2) F := MvPolynomial.X 0 + MvPolynomial.X 1
  have hdeg : num.totalDegree + (1 : MvPolynomial (Fin 2) F).totalDegree = 1 := by
    rw [MvPolynomial.totalDegree_one, add_zero]
    refine le_antisymm ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_X]))) ?_
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈ num.support := by
      simp only [MvPolynomial.mem_support_iff, num, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, MvPolynomial.coeff_X]
      have h10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h ↦ by
        have := Finsupp.ext_iff.mp h 0; simp at this
      simp [h10]
    simpa using MvPolynomial.le_totalDegree hmem
  refine ⟨num, 1, one_ne_zero,
    fun p hp ⟨_, hp1⟩ ↦ hp.not_isUnit (isUnit_of_dvd_unit hp1 isUnit_one),
    rfl, hdeg, fun α _ ↦ by rw [evalFirstBivar_def, evalLastMvPoly_def]; simp, ?_⟩
  intro hprim_exc
  obtain ⟨α, hα⟩ := exists_primitive_in_field (F := F)
  obtain ⟨c, G, s, _, hs1, heq⟩ := hprim_exc ![α] (fun i ↦ by fin_cases i; exact hα)
    num 1 rfl (by rw [evalLastMvPoly_def]; simp)
  have h1_eq : evalLastMvPoly ![α] (1 : MvPolynomial (Fin 2) F) = 1 := by
    rw [evalLastMvPoly_def]; simp
  refine X_add_C_not_mon_pow hα.ne_zero hs1 c 0 G ?_
  rw [← evalFirstBivar_X_add_X α, evalFirstBivar_def, ← h1_eq, heq, pow_zero, mul_one]

private lemma linearSum_noPrimMonomialPowerFactor {F : Type*} [Field F] [Fintype F] :
    NoPrimMonomialPowerFactor
      (algebraMap (MvPolynomial (Fin 2) F)
        (FractionRing (MvPolynomial (Fin 2) F)) (MvPolynomial.X 0 + MvPolynomial.X 1) /
        algebraMap (MvPolynomial (Fin 2) F) _ 1) := by
  set num : MvPolynomial (Fin 2) F := MvPolynomial.X 0 + MvPolynomial.X 1
  intro f₁ f₂ hf_eq hdenom α hα s _ hs1 c t G heq
  have hP2_ne0 : evalFirstBivar α f₂ ≠ 0 := hdenom α hα
  have hf₂ : f₂ ≠ 0 := fun h0 ↦
    hP2_ne0 (by rw [h0, evalFirstBivar_def, evalLastMvPoly_def, MvPolynomial.eval₂_zero])
  have hf_cross : num * f₂ = f₁ * 1 := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) F)
      (FractionRing (MvPolynomial (Fin 2) F)) ?_
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (by rw [map_one]; exact one_ne_zero)
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr hf₂))).mp hf_eq
  have hspec_eq : evalFirstBivar α num * evalFirstBivar α f₂ = evalFirstBivar α f₁ := by
    have h := congrArg (evalFirstBivar α) hf_cross
    rw [evalFirstBivar_def, evalFirstBivar_def, evalLastMvPoly_def, evalLastMvPoly_def,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_one, mul_one] at h
    simpa only [evalFirstBivar_def, evalLastMvPoly_def] using h
  refine X_add_C_not_mon_pow hα.ne_zero hs1 c t G ?_
  rw [← evalFirstBivar_X_add_X α, map_one, div_one, ← heq, ← hspec_eq, map_mul,
    mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hP2_ne0)]

/-- Non-vacuity witness for `sufficient_condition`: over $\mathbb{F}_{17}$ with $r = 1$, $d = 1$,
and $f(x, y) = x + y$, all hypotheses of `sufficient_condition` hold simultaneously and
$17 \in \mathfrak{B}_f$. -/
theorem sufficient_condition_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (r d : ℕ) (f : FractionRing (MvPolynomial (Fin 2) F)),
      2 < Fintype.card F ∧ 0 < r ∧ r ∣ Fintype.card F - 1 ∧
      f ∈ DeltaSet F d ∧ NoPrimMonomialPowerFactor f ∧
      (r : ℝ) * (d : ℝ) * (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) *
        (squarefreeDivisorCount ((Fintype.card F - 1) / r) : ℝ) <
        Real.sqrt (Fintype.card F : ℝ) ∧
      Fintype.card F ∈ mathfrakB r f := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  set f : FractionRing (MvPolynomial (Fin 2) (ZMod 17)) :=
    algebraMap (MvPolynomial (Fin 2) (ZMod 17)) _ (MvPolynomial.X 0 + MvPolynomial.X 1) /
      algebraMap (MvPolynomial (Fin 2) (ZMod 17)) _ 1
  have hq : 2 < Fintype.card (ZMod 17) := by rw [ZMod.card]; decide
  have hDelta : f ∈ DeltaSet (ZMod 17) 1 := linearSum_mem_DeltaSet
  have hnonmon : NoPrimMonomialPowerFactor f := linearSum_noPrimMonomialPowerFactor
  have hbound : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
      (squarefreeDivisorCount (Fintype.card (ZMod 17) - 1) : ℝ) *
      (squarefreeDivisorCount ((Fintype.card (ZMod 17) - 1) / 1) : ℝ) <
      Real.sqrt (Fintype.card (ZMod 17) : ℝ) := by
    have hW16 : squarefreeDivisorCount 16 = 2 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
      exact squarefreeDivisorCount_primePow (by decide) (by decide)
    rw [ZMod.card]; norm_num [hW16]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  exact ⟨ZMod 17, inferInstance, inferInstance, 1, 1, f,
    hq, one_pos, one_dvd _, hDelta, hnonmon, hbound,
    (sufficient_condition hq one_pos (one_dvd _) hDelta hnonmon hbound).2⟩

/-- Non-vacuity witness for `improved_sieve`: over $\mathbb{F}_{17}$ with $r = 1$, $d = 1$,
$\ell = 2$, $\ell' = 2$, and $f(x, y) = x + y$, all hypotheses of `improved_sieve` hold
simultaneously ($P_1 = P_2 = \emptyset$, $\delta = 1$, $\mathcal{S} = 1$) and
$17 \in \mathfrak{B}_f$. -/
theorem improved_sieve_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (r d ℓ ℓ' : ℕ) (f : FractionRing (MvPolynomial (Fin 2) F)),
      2 < Fintype.card F ∧ 0 < r ∧ r ∣ Fintype.card F - 1 ∧
      0 < ℓ ∧ ℓ ∣ Fintype.card F - 1 ∧ 0 < ℓ' ∧ ℓ' ∣ (Fintype.card F - 1) / r ∧
      f ∈ DeltaSet F d ∧ NoPrimMonomialPowerFactor f ∧
      (0 < 1 -
        (∑ p ∈ (Fintype.card F - 1).primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ ((Fintype.card F - 1) / r).primeFactors \ ℓ'.primeFactors,
          (1 : ℝ) / (p : ℝ))) ∧
      (let P₁ := (Fintype.card F - 1).primeFactors \ ℓ.primeFactors
       let P₂ := ((Fintype.card F - 1) / r).primeFactors \ ℓ'.primeFactors
       let δ : ℝ := 1 - (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
       let S_sieve : ℝ := (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ + 2
       (r : ℝ) * (d : ℝ) * S_sieve * (squarefreeDivisorCount ℓ : ℝ) *
         (squarefreeDivisorCount ℓ' : ℝ) < Real.sqrt (Fintype.card F : ℝ)) ∧
      Fintype.card F ∈ mathfrakB r f := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  set f : FractionRing (MvPolynomial (Fin 2) (ZMod 17)) :=
    algebraMap (MvPolynomial (Fin 2) (ZMod 17)) _ (MvPolynomial.X 0 + MvPolynomial.X 1) /
      algebraMap (MvPolynomial (Fin 2) (ZMod 17)) _ 1
  have hq : 2 < Fintype.card (ZMod 17) := by rw [ZMod.card]; decide
  have hℓ_dvd : 2 ∣ Fintype.card (ZMod 17) - 1 := by rw [ZMod.card]; decide
  have hℓ'_dvd : 2 ∣ (Fintype.card (ZMod 17) - 1) / 1 := by rw [ZMod.card]; decide
  have hDelta : f ∈ DeltaSet (ZMod 17) 1 := linearSum_mem_DeltaSet
  have hnonmon : NoPrimMonomialPowerFactor f := linearSum_noPrimMonomialPowerFactor
  have hP1 : (Fintype.card (ZMod 17) - 1).primeFactors \ (2 : ℕ).primeFactors = ∅ := by
    rw [ZMod.card, show 17 - 1 = 2 ^ 4 by norm_num,
      Nat.primeFactors_prime_pow (by decide) (by decide),
      Nat.Prime.primeFactors (by decide)]; simp
  have hP2 : ((Fintype.card (ZMod 17) - 1) / 1).primeFactors \ (2 : ℕ).primeFactors = ∅ := by
    rw [Nat.div_one]; exact hP1
  have hδ : 0 < 1 -
      (∑ p ∈ (Fintype.card (ZMod 17) - 1).primeFactors \ (2 : ℕ).primeFactors,
        (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ ((Fintype.card (ZMod 17) - 1) / 1).primeFactors \ (2 : ℕ).primeFactors,
        (1 : ℝ) / (p : ℝ)) := by rw [hP1, hP2]; norm_num
  have hbound :
      let P₁ := (Fintype.card (ZMod 17) - 1).primeFactors \ (2 : ℕ).primeFactors
      let P₂ := ((Fintype.card (ZMod 17) - 1) / 1).primeFactors \ (2 : ℕ).primeFactors
      let δ : ℝ := 1 - (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
      let S_sieve : ℝ := (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ + 2
      ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * S_sieve * (squarefreeDivisorCount 2 : ℝ) *
        (squarefreeDivisorCount 2 : ℝ) < Real.sqrt (Fintype.card (ZMod 17) : ℝ) := by
    dsimp only
    have hW2 : squarefreeDivisorCount 2 = 2 := by
      rw [show (2 : ℕ) = 2 ^ 1 by norm_num]
      exact squarefreeDivisorCount_primePow (by decide) (by decide)
    rw [hP1, hP2, ZMod.card, hW2]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  exact ⟨ZMod 17, inferInstance, inferInstance, 1, 1, 2, 2, f,
    hq, one_pos, one_dvd _, by decide, hℓ_dvd, by decide, hℓ'_dvd,
    hDelta, hnonmon, hδ, hbound,
    (improved_sieve hq one_pos (one_dvd _) (by decide) hℓ_dvd (by decide) hℓ'_dvd
      hDelta hnonmon hδ hbound).2⟩

/-- Non-vacuity witness for `unitSphere_mem_mathfrakB_of_gt`: by Euclid's theorem on the
infinitude of primes, there exists a prime $p > 4.072 \times 10^9$ such that $\mathbb{F}_p$
has odd cardinality $> 4.072 \times 10^9$ and $p \in \mathfrak{B}_{1 - x^2 - y^2}$. -/
theorem unitSphere_mem_mathfrakB_of_gt_nonvacuous :
    ∃ (p : ℕ) (hp : p.Prime),
      let _ : Fact p.Prime := ⟨hp⟩
      Odd (Fintype.card (ZMod p)) ∧
      (4.072e9 : ℝ) < (Fintype.card (ZMod p) : ℝ) ∧
      Fintype.card (ZMod p) ∈ mathfrakB 2 (unitSphereRatFunc (ZMod p)) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes 4072000002
  let _ : Fact p.Prime := ⟨hp⟩
  have hq_odd : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card]; exact hp.odd_of_ne_two (by omega)
  have hq_gt : (4.072e9 : ℝ) < (Fintype.card (ZMod p) : ℝ) := by
    rw [ZMod.card]
    have hp_r : (4072000002 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    linarith
  exact ⟨p, hp, hq_odd, hq_gt, unitSphere_mem_mathfrakB_of_gt hq_odd hq_gt⟩

end NonVacuityWitnesses

end Papers.arxiv_2410_03836
