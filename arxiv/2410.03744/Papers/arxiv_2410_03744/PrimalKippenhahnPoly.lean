module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.CovalsAndConics
public import Papers.arxiv_2410_03744.KippenhahnDualBase

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-!
# Primal Kippenhahn Polynomial for `3 × 3` Matrices

Formalization of the binary-cubic decomposition of $F_A(u, v, -(ux + vy))$ and the resulting
degree-$\le 6$ primal Kippenhahn polynomial `primalKippenhahnPoly A` for $3 \times 3$ complex
matrices $A$, including $\mathrm{GL}_2$-covariance of the binary cubic discriminant, the degree
bound $\deg(\mathrm{primalKippenhahnPoly}\,A) \le 6$, and non-vanishing for simple spectrum.

## Main declarations

- `Papers.arxiv_2410_03744.primalKippenhahnCoeff3` through `primalKippenhahnCoeff0`,
  `Papers.arxiv_2410_03744.kippenhahnPolyEval_neg_linear_eq_cubic`,
  `Papers.arxiv_2410_03744.aeval_kippenhahnPoly_neg_linear_eq_cubic`:
  binary-cubic coefficients of $F_A(u, v, -(ux + vy))$ over $\mathbb{R}$ and $\mathbb{C}$.
- `Papers.arxiv_2410_03744.primalKippenhahnPoly`,
  `Papers.arxiv_2410_03744.primalKippenhahnPoly_def`,
  `Papers.arxiv_2410_03744.eval_primalKippenhahnPoly`:
  the primal Kippenhahn polynomial and its evaluation as `cubicDiscriminant`.
- `Papers.arxiv_2410_03744.cubicDiscriminant_linear_transform`,
  `Papers.arxiv_2410_03744.primalKippenhahnPoly_totalDegree_le_six`,
  `Papers.arxiv_2410_03744.primalKippenhahnPoly_ne_zero`:
  discriminant covariance, degree bound $\le 6$, and non-vanishing for simple spectrum.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix

section PrimalKippenhahnPolySection

/-- Monomial exponent `(a, b, c)` in `Fin 3 →₀ ℕ`. -/
def mono3 (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]

theorem mono3_def (a b c : ℕ) : mono3 a b c = Finsupp.equivFunOnFinite.symm ![a, b, c] := by rfl

@[simp] theorem mono3_apply_0 (a b c : ℕ) : mono3 a b c 0 = a := by rfl
@[simp] theorem mono3_apply_1 (a b c : ℕ) : mono3 a b c 1 = b := by rfl
@[simp] theorem mono3_apply_2 (a b c : ℕ) : mono3 a b c 2 = c := by rfl

theorem mono3_eval {R : Type*} [CommSemiring R] (a b c : ℕ) (f : Fin 3 → R) (r : R) :
    MvPolynomial.eval f (MvPolynomial.monomial (mono3 a b c) r) =
      r * f 0 ^ a * f 1 ^ b * f 2 ^ c := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp only [mono3_apply_0, mono3_apply_1, mono3_apply_2]; ring

theorem mono3_aeval {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (a b c : ℕ) (f : Fin 3 → S) (r : R) :
    MvPolynomial.aeval f (MvPolynomial.monomial (mono3 a b c) r) =
      algebraMap R S r * f 0 ^ a * f 1 ^ b * f 2 ^ c := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp only [mono3_apply_0, mono3_apply_1, mono3_apply_2]; ring

private def deg3Monos : Finset (Fin 3 →₀ ℕ) :=
  {mono3 3 0 0, mono3 2 1 0, mono3 1 2 0, mono3 0 3 0, mono3 2 0 1,
   mono3 1 1 1, mono3 0 2 1, mono3 1 0 2, mono3 0 1 2, mono3 0 0 3}

private lemma mem_deg3Monos_of_sum_eq_three {m : Fin 3 →₀ ℕ} (hm : m 0 + m 1 + m 2 = 3) :
    m ∈ deg3Monos := by
  have heq : m = mono3 (m 0) (m 1) (m 2) := by ext k; fin_cases k <;> rfl
  rw [heq]
  have h0 : m 0 ≤ 3 := by omega
  have h1 : m 1 ≤ 3 := by omega
  have h2 : m 2 ≤ 3 := by omega
  interval_cases (m 0) <;> interval_cases (m 1) <;> interval_cases (m 2) <;>
    first | omega | simp [deg3Monos]

/-- Explicit 10-monomial expansion of `homogeneousKippenhahnPoly A` for a $3 \times 3$ matrix. -/
theorem kippenhahnPoly_fin_three_eq_sum (A : Matrix (Fin 3) (Fin 3) ℂ) :
    homogeneousKippenhahnPoly A =
      let F := homogeneousKippenhahnPoly A
      MvPolynomial.monomial (mono3 3 0 0) (F.coeff (mono3 3 0 0)) +
      MvPolynomial.monomial (mono3 2 1 0) (F.coeff (mono3 2 1 0)) +
      MvPolynomial.monomial (mono3 1 2 0) (F.coeff (mono3 1 2 0)) +
      MvPolynomial.monomial (mono3 0 3 0) (F.coeff (mono3 0 3 0)) +
      MvPolynomial.monomial (mono3 2 0 1) (F.coeff (mono3 2 0 1)) +
      MvPolynomial.monomial (mono3 1 1 1) (F.coeff (mono3 1 1 1)) +
      MvPolynomial.monomial (mono3 0 2 1) (F.coeff (mono3 0 2 1)) +
      MvPolynomial.monomial (mono3 1 0 2) (F.coeff (mono3 1 0 2)) +
      MvPolynomial.monomial (mono3 0 1 2) (F.coeff (mono3 0 1 2)) +
      MvPolynomial.monomial (mono3 0 0 3) (F.coeff (mono3 0 0 3)) := by
  set F := homogeneousKippenhahnPoly A
  have hsub : F.support ⊆ deg3Monos := fun m hm ↦ by
    have hdeg := isHomogeneous_homogeneousKippenhahnPoly A (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hdeg
    simp only [Fintype.card_fin, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    exact mem_deg3Monos_of_sum_eq_three hdeg
  conv_lhs => rw [F.as_sum]
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
  simp only [deg3Monos]
  repeat rw [Finset.sum_insert (by simp [mono3])]
  rw [Finset.sum_singleton]; ring

/-- Coefficient of $u^3$ in $F_A(u, v, -(ux + vy))$ as a polynomial in $(x, y)$. -/
def primalKippenhahnCoeff3 (A : Matrix (Fin 3) (Fin 3) ℂ) : MvPolynomial (Fin 2) ℝ :=
  let F := homogeneousKippenhahnPoly A
  MvPolynomial.C (F.coeff (mono3 3 0 0)) -
    MvPolynomial.C (F.coeff (mono3 2 0 1)) * MvPolynomial.X 0 +
    MvPolynomial.C (F.coeff (mono3 1 0 2)) * MvPolynomial.X 0 ^ 2 -
    MvPolynomial.C (F.coeff (mono3 0 0 3)) * MvPolynomial.X 0 ^ 3

/-- Coefficient of $u^2 v$ in $F_A(u, v, -(ux + vy))$ as a polynomial in $(x, y)$. -/
def primalKippenhahnCoeff2 (A : Matrix (Fin 3) (Fin 3) ℂ) : MvPolynomial (Fin 2) ℝ :=
  let F := homogeneousKippenhahnPoly A
  MvPolynomial.C (F.coeff (mono3 2 1 0)) -
    MvPolynomial.C (F.coeff (mono3 2 0 1)) * MvPolynomial.X 1 -
    MvPolynomial.C (F.coeff (mono3 1 1 1)) * MvPolynomial.X 0 +
    MvPolynomial.C (2 * F.coeff (mono3 1 0 2)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (F.coeff (mono3 0 1 2)) * MvPolynomial.X 0 ^ 2 -
    MvPolynomial.C (3 * F.coeff (mono3 0 0 3)) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

/-- Coefficient of $u v^2$ in $F_A(u, v, -(ux + vy))$ as a polynomial in $(x, y)$. -/
def primalKippenhahnCoeff1 (A : Matrix (Fin 3) (Fin 3) ℂ) : MvPolynomial (Fin 2) ℝ :=
  let F := homogeneousKippenhahnPoly A
  MvPolynomial.C (F.coeff (mono3 1 2 0)) -
    MvPolynomial.C (F.coeff (mono3 1 1 1)) * MvPolynomial.X 1 -
    MvPolynomial.C (F.coeff (mono3 0 2 1)) * MvPolynomial.X 0 +
    MvPolynomial.C (F.coeff (mono3 1 0 2)) * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C (2 * F.coeff (mono3 0 1 2)) * MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.C (3 * F.coeff (mono3 0 0 3)) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2

/-- Coefficient of $v^3$ in $F_A(u, v, -(ux + vy))$ as a polynomial in $(x, y)$. -/
def primalKippenhahnCoeff0 (A : Matrix (Fin 3) (Fin 3) ℂ) : MvPolynomial (Fin 2) ℝ :=
  let F := homogeneousKippenhahnPoly A
  MvPolynomial.C (F.coeff (mono3 0 3 0)) -
    MvPolynomial.C (F.coeff (mono3 0 2 1)) * MvPolynomial.X 1 +
    MvPolynomial.C (F.coeff (mono3 0 1 2)) * MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C (F.coeff (mono3 0 0 3)) * MvPolynomial.X 1 ^ 3

/-- Real binary-cubic expansion of $F_A(u, v, -(ux + vy))$. -/
theorem kippenhahnPolyEval_neg_linear_eq_cubic (A : Matrix (Fin 3) (Fin 3) ℂ) (x y u v : ℝ) :
    homogeneousKippenhahnPolyEval A u v (-(u * x + v * y)) =
      MvPolynomial.eval ![x, y] (primalKippenhahnCoeff3 A) * u ^ 3 +
      MvPolynomial.eval ![x, y] (primalKippenhahnCoeff2 A) * u ^ 2 * v +
      MvPolynomial.eval ![x, y] (primalKippenhahnCoeff1 A) * u * v ^ 2 +
      MvPolynomial.eval ![x, y] (primalKippenhahnCoeff0 A) * v ^ 3 := by
  rw [← eval_homogeneousKippenhahnPoly, kippenhahnPoly_fin_three_eq_sum]
  simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
    primalKippenhahnCoeff0, map_add, map_sub, map_mul, map_pow, mono3_eval,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Complexified binary-cubic expansion of $F_A(u, v, -(ux + vy))$. -/
theorem aeval_kippenhahnPoly_neg_linear_eq_cubic (A : Matrix (Fin 3) (Fin 3) ℂ) (x y u v : ℂ) :
    MvPolynomial.aeval ![u, v, -(u * x + v * y)] (homogeneousKippenhahnPoly A) =
      MvPolynomial.aeval ![x, y] (primalKippenhahnCoeff3 A) * u ^ 3 +
      MvPolynomial.aeval ![x, y] (primalKippenhahnCoeff2 A) * u ^ 2 * v +
      MvPolynomial.aeval ![x, y] (primalKippenhahnCoeff1 A) * u * v ^ 2 +
      MvPolynomial.aeval ![x, y] (primalKippenhahnCoeff0 A) * v ^ 3 := by
  conv_lhs => rw [kippenhahnPoly_fin_three_eq_sum]
  simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
    primalKippenhahnCoeff0, map_add, map_sub, map_mul, map_pow, mono3_aeval,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.coe_algebraMap]
  push_cast; ring

/-- The primal Kippenhahn polynomial of a $3 \times 3$ complex matrix $A$: the binary-cubic
discriminant of $(u, v) \mapsto F_A(u, v, -(ux + vy))$. -/
def primalKippenhahnPoly (A : Matrix (Fin 3) (Fin 3) ℂ) : MvPolynomial (Fin 2) ℝ :=
  let C3 := primalKippenhahnCoeff3 A
  let C2 := primalKippenhahnCoeff2 A
  let C1 := primalKippenhahnCoeff1 A
  let C0 := primalKippenhahnCoeff0 A
  C2 ^ 2 * C1 ^ 2 - 4 * C3 * C1 ^ 3 - 4 * C2 ^ 3 * C0 -
    27 * C3 ^ 2 * C0 ^ 2 + 18 * C3 * C2 * C1 * C0

/-- Definitional expansion of `primalKippenhahnPoly`. -/
theorem primalKippenhahnPoly_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    primalKippenhahnPoly A =
      primalKippenhahnCoeff2 A ^ 2 * primalKippenhahnCoeff1 A ^ 2 -
        4 * primalKippenhahnCoeff3 A * primalKippenhahnCoeff1 A ^ 3 -
        4 * primalKippenhahnCoeff2 A ^ 3 * primalKippenhahnCoeff0 A -
        27 * primalKippenhahnCoeff3 A ^ 2 * primalKippenhahnCoeff0 A ^ 2 +
        18 * primalKippenhahnCoeff3 A * primalKippenhahnCoeff2 A *
          primalKippenhahnCoeff1 A * primalKippenhahnCoeff0 A := by rfl

/-- Evaluating `primalKippenhahnPoly A` at `![x, y]` gives `cubicDiscriminant` of the four
binary-cubic coefficients. -/
@[simp]
theorem eval_primalKippenhahnPoly (A : Matrix (Fin 3) (Fin 3) ℂ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (primalKippenhahnPoly A) =
      cubicDiscriminant
        (MvPolynomial.eval ![x, y] (primalKippenhahnCoeff3 A))
        (MvPolynomial.eval ![x, y] (primalKippenhahnCoeff2 A))
        (MvPolynomial.eval ![x, y] (primalKippenhahnCoeff1 A))
        (MvPolynomial.eval ![x, y] (primalKippenhahnCoeff0 A)) := by
  rw [primalKippenhahnPoly_def, cubicDiscriminant_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Covariance of the binary cubic discriminant under a linear change of variables
$(u, v) = (\alpha u' + \beta v', \gamma u' + \delta v')$: the discriminant multiplies by
$(\alpha \delta - \beta \gamma)^6$. -/
theorem cubicDiscriminant_linear_transform {R : Type*} [CommRing R]
    (c3 c2 c1 c0 α β γ δ : R) :
    let d3 := c3 * α ^ 3 + c2 * α ^ 2 * γ + c1 * α * γ ^ 2 + c0 * γ ^ 3
    let d2 := 3 * c3 * α ^ 2 * β + c2 * (2 * α * β * γ + α ^ 2 * δ) +
      c1 * (β * γ ^ 2 + 2 * α * γ * δ) + 3 * c0 * γ ^ 2 * δ
    let d1 := 3 * c3 * α * β ^ 2 + c2 * (β ^ 2 * γ + 2 * α * β * δ) +
      c1 * (2 * β * γ * δ + α * δ ^ 2) + 3 * c0 * γ * δ ^ 2
    let d0 := c3 * β ^ 3 + c2 * β ^ 2 * δ + c1 * β * δ ^ 2 + c0 * δ ^ 3
    d2 ^ 2 * d1 ^ 2 - 4 * d3 * d1 ^ 3 - 4 * d2 ^ 3 * d0 -
      27 * d3 ^ 2 * d0 ^ 2 + 18 * d3 * d2 * d1 * d0 =
      (α * δ - β * γ) ^ 6 *
        (c2 ^ 2 * c1 ^ 2 - 4 * c3 * c1 ^ 3 - 4 * c2 ^ 3 * c0 -
          27 * c3 ^ 2 * c0 ^ 2 + 18 * c3 * c2 * c1 * c0) := by
  dsimp only; ring

/-- Two univariate polynomials over an infinite field that agree on all nonzero points are equal. -/
theorem poly_eq_of_forall_ne_zero {K : Type*} [Field K] [Infinite K] {P Q : Polynomial K}
    (h : ∀ s : K, s ≠ 0 → P.eval s = Q.eval s) : P = Q := by
  classical
  apply sub_eq_zero.mp; by_contra hne
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert (0 : K) (P - Q).roots.toFinset)
  have hs0 : s ≠ 0 := fun h0 ↦ hs (h0.symm ▸ Finset.mem_insert_self 0 _)
  exact hs (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hne).mpr (by simp [h s hs0]))))

/-- A $3 \times 3$ complex matrix with simple spectrum has characteristic polynomial splitting
into three distinct linear factors. -/
theorem fin_three_charpoly_splits_distinct {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hnd : A.charpoly.roots.Nodup) :
    ∃ a b c : ℂ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      A.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c) := by
  have hcard : A.charpoly.roots.card = 3 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits A.charpoly),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨a, b, c, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hcp : A.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq A.charpoly_monic
      (by rw [hcard, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    rw [← hprod, hroots]; simp [mul_assoc]
  rw [hroots] at hnd
  have h1 := Multiset.nodup_cons.mp hnd
  have h2 := Multiset.nodup_cons.mp h1.2
  have hab : a ≠ b := fun h ↦ h1.1 (by simp [h])
  have hac : a ≠ c := fun h ↦ h1.1 (by simp [h])
  have hbc : b ≠ c := fun h ↦ h2.1 (by simp [h])
  exact ⟨a, b, c, hab, hac, hbc, hcp⟩

/-- Coefficient matching for cubic polynomials in `K[X]`. -/
theorem cubic_poly_coeffs_eq {K : Type*} [CommRing K] {a3 a2 a1 a0 b3 b2 b1 b0 : K}
    (h : Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a2 * Polynomial.X ^ 2 +
        Polynomial.C a1 * Polynomial.X + Polynomial.C a0 =
      Polynomial.C b3 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
        Polynomial.C b1 * Polynomial.X + Polynomial.C b0) :
    a3 = b3 ∧ a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  have hcoeff (n : ℕ) := congrArg (fun p : Polynomial K ↦ p.coeff n) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C] using hcoeff 3
  · simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C] using hcoeff 2
  · simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C] using hcoeff 1
  · simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C] using hcoeff 0

/-- The primal Kippenhahn polynomial of a $3 \times 3$ matrix has total degree at most $6$. -/
theorem primalKippenhahnPoly_totalDegree_le_six (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (primalKippenhahnPoly A).totalDegree ≤ 6 := by
  let P := primalKippenhahnPoly A
  let c (i j k : ℕ) : ℝ := (homogeneousKippenhahnPoly A).coeff (mono3 i j k)
  have hcomp0 : ∀ k : ℕ, 6 < k → MvPolynomial.homogeneousComponent k P = 0 := by
    intro k hk
    have hne0 (x y : ℝ) (hx : x ≠ 0) :
        MvPolynomial.eval ![x, y] (MvPolynomial.homogeneousComponent k P) = 0 := by
      let R : Polynomial ℝ := ∑ j ∈ Finset.range (P.totalDegree + 1),
        Polynomial.C (MvPolynomial.eval ![x, y] (MvPolynomial.homogeneousComponent j P)) *
          Polynomial.X ^ j
      have hReval (t : ℝ) : R.eval t = MvPolynomial.eval ![t * x, t * y] P := by
        change (Polynomial.evalRingHom t) R = _
        simp only [R, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous j P).eval_smul t ![x, y]
        rw [show t • ![x, y] = ![t * x, t * y] by ext i; fin_cases i <;> simp] at hhom
        rw [hhom]; ring
      let D3 : Polynomial ℝ := Polynomial.C (c 3 0 0 * y ^ 3 - c 2 1 0 * x * y ^ 2 +
        c 1 2 0 * x ^ 2 * y - c 0 3 0 * x ^ 3)
      let D2 : Polynomial ℝ :=
        Polynomial.C (3 * c 3 0 0 * y ^ 2 - 2 * c 2 1 0 * x * y + c 1 2 0 * x ^ 2) * Polynomial.X +
        Polynomial.C (-c 2 0 1 * x * y ^ 2 + c 1 1 1 * x ^ 2 * y - c 0 2 1 * x ^ 3)
      let D1 : Polynomial ℝ :=
        Polynomial.C (3 * c 3 0 0 * y - c 2 1 0 * x) * Polynomial.X ^ 2 +
        Polynomial.C (-2 * c 2 0 1 * x * y + c 1 1 1 * x ^ 2) * Polynomial.X +
        Polynomial.C (c 1 0 2 * x ^ 2 * y - c 0 1 2 * x ^ 3)
      let D0 : Polynomial ℝ :=
        Polynomial.C (c 3 0 0) * Polynomial.X ^ 3 - Polynomial.C (c 2 0 1 * x) * Polynomial.X ^ 2 +
        Polynomial.C (c 1 0 2 * x ^ 2) * Polynomial.X - Polynomial.C (c 0 0 3 * x ^ 3)
      let Q : Polynomial ℝ := D2 ^ 2 * D1 ^ 2 - 4 * D3 * D1 ^ 3 - 4 * D2 ^ 3 * D0 -
        27 * D3 ^ 2 * D0 ^ 2 + 18 * D3 * D2 * D1 * D0
      have hQeq (s : ℝ) (hs : s ≠ 0) : (x * s) ^ 6 * R.eval s⁻¹ = Q.eval s := by
        rw [hReval, show s⁻¹ * x = x / s by ring, show s⁻¹ * y = y / s by ring]
        have htr := cubicDiscriminant_linear_transform
          (MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff3 A))
          (MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff2 A))
          (MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff1 A))
          (MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff0 A)) y s (-x) 0
        rw [show y * 0 - s * (-x) = x * s by ring] at htr; dsimp only at htr
        have hd3 : MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff3 A) * y ^ 3 +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff2 A) * y ^ 2 * (-x) +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff1 A) * y * (-x) ^ 2 +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff0 A) * (-x) ^ 3 =
            D3.eval s := by
          simp only [D3, Polynomial.eval_C]
          simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
            primalKippenhahnCoeff0, c, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hs]; ring
        have hd2 : 3 * MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff3 A) * y ^ 2 * s +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff2 A) *
              (2 * y * s * (-x) + y ^ 2 * 0) +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff1 A) *
              (s * (-x) ^ 2 + 2 * y * (-x) * 0) +
            3 * MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff0 A) * (-x) ^ 2 * 0 =
            D2.eval s := by
          simp only [D2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
            primalKippenhahnCoeff0, c, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hs]; ring
        have hd1 : 3 * MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff3 A) * y * s ^ 2 +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff2 A) *
              (s ^ 2 * (-x) + 2 * y * s * 0) +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff1 A) *
              (2 * s * (-x) * 0 + y * 0 ^ 2) +
            3 * MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff0 A) * (-x) * 0 ^ 2 =
            D1.eval s := by
          simp only [D1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
            primalKippenhahnCoeff0, c, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hs]; ring
        have hd0 : MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff3 A) * s ^ 3 +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff2 A) * s ^ 2 * 0 +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff1 A) * s * 0 ^ 2 +
            MvPolynomial.eval ![x / s, y / s] (primalKippenhahnCoeff0 A) * 0 ^ 3 = D0.eval s := by
          simp only [D0, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
            primalKippenhahnCoeff0, c, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hs]; ring
        rw [hd3, hd2, hd1, hd0] at htr
        rw [show MvPolynomial.eval ![x / s, y / s] P = _ from eval_primalKippenhahnPoly A _ _,
          cubicDiscriminant_def, ← htr]
        simp [Q]
      have hdegR : R.natDegree ≤ 6 := by
        by_contra hgt; push Not at hgt
        have hRne : R ≠ 0 := fun h0 ↦ by simp [h0] at hgt
        let Rrev : Polynomial ℝ := ∑ j ∈ Finset.range (R.natDegree + 1),
          Polynomial.C (R.coeff j) * Polynomial.X ^ (R.natDegree - j)
        have hRrev_eval (s : ℝ) (hs : s ≠ 0) : Rrev.eval s = s ^ R.natDegree * R.eval s⁻¹ := by
          change (Polynomial.evalRingHom s) Rrev = _
          simp only [Rrev, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [inv_pow, ← mul_assoc, mul_comm (s ^ R.natDegree), mul_assoc,
            show s ^ R.natDegree * (s ^ j)⁻¹ = s ^ (R.natDegree - j) by
              rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero j hs), ← pow_add,
                Nat.sub_add_cancel hjle]]
        have hRrev_zero : Rrev.eval 0 = R.leadingCoeff := by
          change (Polynomial.evalRingHom 0) Rrev = _
          simp only [Rrev, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rw [Finset.sum_eq_single R.natDegree (fun j hj hne ↦ by
            have hlt : j < R.natDegree := lt_of_le_of_ne
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
            simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]) (by simp)]
          rw [Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
        have hpoly : Polynomial.C (x ^ 6) * Rrev = Polynomial.X ^ (R.natDegree - 6) * Q := by
          apply poly_eq_of_forall_ne_zero; intro s hs
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            hRrev_eval s hs]
          rw [← hQeq s hs]
          have hpow : s ^ (R.natDegree - 6) * (x * s) ^ 6 = x ^ 6 * s ^ R.natDegree := by
            rw [mul_pow, ← mul_assoc, mul_comm (s ^ (R.natDegree - 6)), mul_assoc, ← pow_add,
              Nat.sub_add_cancel hgt.le]
          linear_combination R.eval s⁻¹ * hpow.symm
        have h0 := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) hpoly
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (Nat.sub_ne_zero_of_lt hgt), zero_mul, hRrev_zero] at h0
        exact mul_ne_zero (pow_ne_zero 6 hx) (Polynomial.leadingCoeff_ne_zero.mpr hRne) h0
      by_cases hkle : k < P.totalDegree + 1
      · have hcoeff : R.coeff k =
            MvPolynomial.eval ![x, y] (MvPolynomial.homogeneousComponent k P) := by
          change (Polynomial.lcoeff ℝ k) R = _
          simp only [R, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
            Finset.sum_ite_eq, Finset.mem_range, hkle, ↓reduceIte]
        rw [← hcoeff]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegR hk)
      · exact (MvPolynomial.homogeneousComponent_eq_zero k P (by omega)).symm ▸ by simp
    apply MvPolynomial.funext; intro v; rw [map_zero]
    rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
    let L : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)]
      (MvPolynomial.homogeneousComponent k P)
    have hL (x : ℝ) : L.eval x =
        MvPolynomial.eval ![x, v 1] (MvPolynomial.homogeneousComponent k P) := by
      simp only [L, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
      have hcomp : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℝ := by ext r; simp
      rw [hcomp]
      exact congrArg (fun g ↦ MvPolynomial.eval₂ (RingHom.id ℝ) g _)
        (by ext i; fin_cases i <;> simp)
    have hL0 : L = 0 := poly_eq_of_forall_ne_zero fun x hx ↦ by
      rw [hL, hne0 x (v 1) hx, Polynomial.eval_zero]
    rw [← hL, hL0, Polynomial.eval_zero]
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]; intro m hm
  by_contra hgt; push Not at hgt
  have hm0 := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff m) (hcomp0 (Finsupp.degree m) hgt)
  simp only [MvPolynomial.coeff_homogeneousComponent, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hm0
  exact MvPolynomial.mem_support_iff.mp hm hm0

/-- For a $3 \times 3$ matrix with simple spectrum (`A.charpoly.roots.Nodup`), the primal
Kippenhahn polynomial is nonzero. -/
theorem primalKippenhahnPoly_ne_zero {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hnd : A.charpoly.roots.Nodup) : primalKippenhahnPoly A ≠ 0 := by
  intro hzero
  obtain ⟨a, b, c, hab, hac, hbc, hcp⟩ := fin_three_charpoly_splits_distinct hnd
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  let k (i j l : ℕ) : ℂ := ((homogeneousKippenhahnPoly A).coeff (mono3 i j l) : ℂ)
  let D3 : Polynomial ℂ := Polynomial.C (k 3 0 0 + k 2 1 0 * I - k 1 2 0 - k 0 3 0 * I)
  let D2 : Polynomial ℂ := Polynomial.C (3 * k 3 0 0 + 2 * k 2 1 0 * I - k 1 2 0) * Polynomial.X +
    Polynomial.C (k 2 0 1 * I - k 1 1 1 - k 0 2 1 * I)
  let D1 : Polynomial ℂ := Polynomial.C (3 * k 3 0 0 + k 2 1 0 * I) * Polynomial.X ^ 2 +
    Polynomial.C (2 * k 2 0 1 * I - k 1 1 1) * Polynomial.X + Polynomial.C (-k 1 0 2 - k 0 1 2 * I)
  let D0 : Polynomial ℂ := Polynomial.C (k 3 0 0) * Polynomial.X ^ 3 +
    Polynomial.C (k 2 0 1 * I) * Polynomial.X ^ 2 - Polynomial.C (k 1 0 2) * Polynomial.X -
    Polynomial.C (k 0 0 3 * I)
  let Q : Polynomial ℂ := D2 ^ 2 * D1 ^ 2 - 4 * D3 * D1 ^ 3 - 4 * D2 ^ 3 * D0 -
    27 * D3 ^ 2 * D0 ^ 2 + 18 * D3 * D2 * D1 * D0
  have hQ0 : Q = 0 := poly_eq_of_forall_ne_zero fun s hs ↦ by
    rw [Polynomial.eval_zero]
    have hae0 : MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnPoly A) = 0 := by
      rw [hzero, map_zero]
    have htr := cubicDiscriminant_linear_transform
      (MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff3 A))
      (MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff2 A))
      (MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff1 A))
      (MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff0 A)) (1 : ℂ) s I 0
    dsimp only at htr
    have hd3 : MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff3 A) * 1 ^ 3 +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff2 A) * 1 ^ 2 * I +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff1 A) * 1 * I ^ 2 +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff0 A) * I ^ 3 = D3.eval s := by
      simp only [D3, Polynomial.eval_C]
      simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
        primalKippenhahnCoeff0, k, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_algebraMap]
      push_cast; field_simp [hs]; ring_nf; simp only [Complex.I_sq, hI3]; ring
    have hd2 : 3 * MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff3 A) * 1 ^ 2 * s +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff2 A) * (2 * 1 * s * I +
          1 ^ 2 * 0) +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff1 A) * (s * I ^ 2 +
          2 * 1 * I * 0) +
        3 * MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff0 A) * I ^ 2 * 0 =
        D2.eval s := by
      simp only [D2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
        primalKippenhahnCoeff0, k, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_algebraMap]
      push_cast; field_simp [hs]; ring_nf; simp only [Complex.I_sq, hI3]; ring
    have hd1 : 3 * MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff3 A) * 1 * s ^ 2 +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff2 A) * (s ^ 2 * I +
          2 * 1 * s * 0) +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff1 A) * (2 * s * I * 0 +
          1 * 0 ^ 2) +
        3 * MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff0 A) * I * 0 ^ 2 =
        D1.eval s := by
      simp only [D1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
        primalKippenhahnCoeff0, k, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_algebraMap]
      push_cast; field_simp [hs]; ring_nf; simp only [Complex.I_sq, hI3]; ring
    have hd0 : MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff3 A) * s ^ 3 +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff2 A) * s ^ 2 * 0 +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff1 A) * s * 0 ^ 2 +
        MvPolynomial.aeval ![-I / s, 1 / s] (primalKippenhahnCoeff0 A) * 0 ^ 3 = D0.eval s := by
      simp only [D0, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      simp only [primalKippenhahnCoeff3, primalKippenhahnCoeff2, primalKippenhahnCoeff1,
        primalKippenhahnCoeff0, k, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_algebraMap]
      push_cast; field_simp [hs]; ring_nf; simp only [Complex.I_sq, hI3]; ring
    rw [hd3, hd2, hd1, hd0] at htr
    rw [primalKippenhahnPoly_def] at hae0
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hae0
    rw [hae0, mul_zero] at htr; simpa [Q] using htr
  have hPeq : Polynomial.C (D0.eval 0) * Polynomial.X ^ 3 +
      Polynomial.C (D1.eval 0) * Polynomial.X ^ 2 +
      Polynomial.C (D2.eval 0) * Polynomial.X + Polynomial.C (D3.eval 0) =
      Polynomial.C (-I) * Polynomial.X ^ 3 + Polynomial.C (-(a + b + c)) * Polynomial.X ^ 2 +
      Polynomial.C (I * (a * b + b * c + c * a)) * Polynomial.X + Polynomial.C (a * b * c) := by
    apply Polynomial.funext; intro t
    have h1 : (Polynomial.C (D0.eval 0) * Polynomial.X ^ 3 +
        Polynomial.C (D1.eval 0) * Polynomial.X ^ 2 +
        Polynomial.C (D2.eval 0) * Polynomial.X + Polynomial.C (D3.eval 0)).eval t =
        MvPolynomial.aeval ![1, I, I * t] (homogeneousKippenhahnPoly A) := by
      rw [kippenhahnPoly_fin_three_eq_sum]
      simp only [D0, D1, D2, D3, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      simp only [k, map_add, mono3_aeval, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.coe_algebraMap]
      ring_nf; simp only [Complex.I_sq, hI3]; ring
    rw [h1, aeval_homogeneousKippenhahnPoly_complex]
    have hmat : (1 : ℂ) • realPartMatrix A + I • imagPartMatrix A +
        (I * t) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = -(Matrix.scalar (Fin 3) (-I * t) - A) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [realPartMatrix_def, imagPartMatrix_def, Matrix.add_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.scalar_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring
      · simp only [realPartMatrix_def, imagPartMatrix_def, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.scalar_apply,
          Matrix.diagonal_apply_ne _ hij, smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring
    rw [hmat, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly, hcp]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring_nf; simp only [Complex.I_sq, hI3]; ring
  obtain ⟨hc3, hc2, hc1, hc0⟩ := cubic_poly_coeffs_eq hPeq
  have hQ0_val : Q.eval 0 = -((a - b) ^ 2 * (b - c) ^ 2 * (c - a) ^ 2) := by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat, hc3, hc2, hc1, hc0]
    ring_nf; simp only [Complex.I_sq, hI4]; ring
  rw [hQ0, Polynomial.eval_zero, eq_comm, neg_eq_zero] at hQ0_val
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hab))
    (pow_ne_zero 2 (sub_ne_zero.mpr hbc))) (pow_ne_zero 2 (sub_ne_zero.mpr hac.symm)) hQ0_val

end PrimalKippenhahnPolySection

end Papers.arxiv_2410_03744
