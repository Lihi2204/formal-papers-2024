module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy G. Bardakov, Nafaa Chbili, Tatyana
   A. Kozlovskaya, "Extensions of braid group representations to the monoid of singular braids",
   arXiv:2403.00516, https://arxiv.org/abs/2403.00516v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Papers.arxiv_2403_00516.KrammerRep
public import Papers.arxiv_2403_00516.SingularBraid

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extensions of the Lawrence–Krammer–Bigelow and Burau Representations

This module formalizes Section 3 of Valeriy G. Bardakov, Nafaa Chbili, and Tatyana A. Kozlovskaya,
*Extensions of braid group representations to the monoid of singular braids* (`arXiv:2403.00516v1`),
under standard Lean axioms (the uniqueness counterexamples and sharp three-parameter
classification are in `Papers/arxiv_2403_00516/KrammerClassification.lean`):

1. **Transcendental complex parameters and Laurent subring**: existence of algebraically
   independent `t, q : ℂ` over `ℚ`, transcendence witnesses
   `transcendental_left_of_algebraicIndependent` and `transcendental_right_of_algebraicIndependent`,
   non-collision lemmas for `{1, -q, t q^2}` and `t q^3 = -1`, and the Laurent subring
   `ℤ[t^{±1}, q^{±1}] ≤ ℂ` with its injective inclusion into `ℂ`.
2. **Forward LKB singular extensions and `SB_n` promotion**: three-parameter family
   `lkbSingularExtThreeParam`, two-parameter family `lkbSingularExt`, group promotion
   `lkbSingularGroupExt`, and the five explicit `3 × 3` and `6 × 6` singular generator matrices.
3. **Determinant formulas for `n = 3, 4`**: strand invariance `det_lkbSingularExt_tau_eq`, the
   `n = 3` determinant `det_lkbSingularExt_three_tau`, the `n = 4` determinant in factored
   (`det_lkbSingularExt_four_tau_factored`) and 24-term (`det_lkbSingularExt_four_tau`) forms, and
   complex counterexample `not_det_lkbSingularExt_four_paper_formula`.
4. **Burau singular extension and determinant**: `burauSingularExt`, `det_burauSingularExt_tau`
   (`= a (1 + t) - t`), `burauSingularGroupExt`, and transcendental complex counterexample
   `exists_transcendental_burau_singular_not_invertible`.

## Main declarations

- `Papers.arxiv_2403_00516.exists_algebraicIndependent_complex`,
  `Papers.arxiv_2403_00516.transcendental_left_of_algebraicIndependent`,
  `Papers.arxiv_2403_00516.transcendental_right_of_algebraicIndependent`,
  `Papers.arxiv_2403_00516.laurentSubring`,
  `Papers.arxiv_2403_00516.exists_injective_laurentSubring_hom`.
- `Papers.arxiv_2403_00516.lkbSingularExtThreeParam`,
  `Papers.arxiv_2403_00516.lkbSingularExt`, `Papers.arxiv_2403_00516.lkbSingularGroupExt`,
  `Papers.arxiv_2403_00516.lkbSingularExtThree`, `Papers.arxiv_2403_00516.lkbSingularExtFour`.
- `Papers.arxiv_2403_00516.det_lkbSingularExt_tau_eq`,
  `Papers.arxiv_2403_00516.det_lkbSingularExt_three_tau`,
  `Papers.arxiv_2403_00516.det_lkbSingularExt_four_tau_factored`,
  `Papers.arxiv_2403_00516.det_lkbSingularExt_four_tau`,
  `Papers.arxiv_2403_00516.not_det_lkbSingularExt_four_paper_formula`.
- `Papers.arxiv_2403_00516.burauSingularExt`,
  `Papers.arxiv_2403_00516.det_burauSingularExt_tau`,
  `Papers.arxiv_2403_00516.burauSingularGroupExt`,
  `Papers.arxiv_2403_00516.exists_transcendental_burau_singular_not_invertible`.

## Source correspondence

- `LBKR17.tex` (`arXiv:2403.00516v1`):
  - Section 3, line 365: `exists_algebraicIndependent_complex`, `laurentSubring`.
  - Section 3, Theorem 3.2 (, lines 367–434): `lkbSingularExt`, `lkbSingularGroupExt`,
    `lkbSingularExtThree_tau_zero`, `lkbSingularExtThree_tau_one`,
    `lkbSingularExtFour_tau_zero`, `lkbSingularExtFour_tau_one`, `lkbSingularExtFour_tau_two`.
  - Section 3, Remark 3.3 (lines 438–461): `det_lkbSingularExt_tau_eq`,
    `det_lkbSingularExt_three_tau`, `det_lkbSingularExt_four_tau_factored`,
    `det_lkbSingularExt_four_tau`.
  - Section 3.1 (Proposition 3.5, lines 469–533): `burauSingularExt`, `burauSingularExt_tau`,
    `det_burauSingularExt_tau`, `burauSingularGroupExt`, `forall_isUnit_burauSingularExt_tau_iff`.

## Formalization Notes

1. **Remark 3.3 (`LBKR17.tex` lines 455–459, `arXiv:2403.00516v1`)**: The leading `u^6` term of
   `det(Φ^{u,v}_{LKB}(τ_i))` for `B_4` is printed as `4 t u^6` instead of `q^4 t u^6`
   (`not_det_lkbSingularExt_four_paper_formula`, `det_lkbSingularExt_four_tau`).
2. **Subsection 3.1 (`LBKR17.tex` line 518, `arXiv:2403.00516v1`)**: For transcendental `t ∈ ℂ`,
   `det(Φ_B(τ_i)) = a (1 + t) - t` (`det_burauSingularExt_tau`), which vanishes at
   `a = t / (1 + t) ≠ 1 / 2` (`exists_transcendental_burau_singular_not_invertible`), while
   `a ≠ 1 / 2` characterizes invertibility at `t = 1`
   (`forall_isUnit_burauSingularExt_one_tau_iff`).
-/

@[expose] public section

open Matrix TauCeti.BraidGroup

namespace Papers.arxiv_2403_00516

/-! ### 1. Transcendental Complex Parameters and the Laurent Subring -/

/-- There exist complex numbers `t, q : ℂ` that are algebraically independent over `ℚ`. -/
theorem exists_algebraicIndependent_complex : ∃ t q : ℂ, AlgebraicIndependent ℚ ![t, q] := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hne : Nonempty s := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have halg : Algebra.IsAlgebraic ℚ ℂ := (hs.isEmpty_iff_isAlgebraic).mp hemp
    have hle : Cardinal.continuum ≤ Cardinal.aleph0 := by
      simpa only [Cardinal.mk_complex, sup_eq_right.mpr Cardinal.mk_le_aleph0] using
        Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  have hinf_card : Cardinal.aleph0 ≤ Cardinal.mk s := by
    by_contra hlt
    rw [not_le] at hlt
    have hcard := hs.lift_cardinalMk_eq_max_lift
    simp only [Cardinal.lift_id, Cardinal.mk_complex] at hcard
    have hmax : Cardinal.mk ℚ ⊔ Cardinal.mk s ⊔ Cardinal.aleph0 ≤ Cardinal.aleph0 :=
      sup_le (sup_le Cardinal.mk_le_aleph0 hlt.le) le_rfl
    rw [← hcard] at hmax
    exact not_lt_of_ge hmax Cardinal.aleph0_lt_continuum
  have hinf : Infinite s := Cardinal.infinite_iff.mpr hinf_card
  let e := Infinite.natEmbedding s
  refine ⟨(e 0 : ℂ), (e 1 : ℂ), ?_⟩
  let f : Fin 2 → s := fun i ↦ e i.1
  have hind := hs.1.comp f (fun i j hij ↦ Fin.ext (e.injective hij))
  have heq : ((↑) : s → ℂ) ∘ f = ![(e 0 : ℂ), (e 1 : ℂ)] := by ext i; fin_cases i <;> rfl
  rwa [heq] at hind

section ComplexTranscendenceCorollaries

/-- If `![t, q]` is algebraically independent over `ℚ`, then `t` is transcendental over `ℚ`. -/
theorem transcendental_left_of_algebraicIndependent {t q : ℂ}
    (h : AlgebraicIndependent ℚ ![t, q]) : Transcendental ℚ t := by
  simpa using h.transcendental (0 : Fin 2)

/-- If `![t, q]` is algebraically independent over `ℚ`, then `q` is transcendental over `ℚ`. -/
theorem transcendental_right_of_algebraicIndependent {t q : ℂ}
    (h : AlgebraicIndependent ℚ ![t, q]) : Transcendental ℚ q := by
  simpa using h.transcendental (1 : Fin 2)

private lemma aeval_ne_zero_of_eval_ne_zero {t q : ℂ} (h : AlgebraicIndependent ℚ ![t, q])
    (p : MvPolynomial (Fin 2) ℚ) {x : Fin 2 → ℚ} (hx : MvPolynomial.eval x p ≠ 0) :
    MvPolynomial.aeval ![t, q] p ≠ 0 := by
  intro haeval
  have hp0 : p = 0 := (algebraicIndependent_iff.mp h) p haeval
  subst hp0; exact hx (map_zero _)

/-- If `![t, q]` is algebraically independent over `ℚ`, then `t ≠ 0`. -/
theorem ne_zero_left_of_algebraicIndependent {t q : ℂ} (h : AlgebraicIndependent ℚ ![t, q]) :
    t ≠ 0 := (transcendental_left_of_algebraicIndependent h).ne_zero

/-- If `![t, q]` is algebraically independent over `ℚ`, then `q ≠ 0`. -/
theorem ne_zero_right_of_algebraicIndependent {t q : ℂ} (h : AlgebraicIndependent ℚ ![t, q]) :
    q ≠ 0 := (transcendental_right_of_algebraicIndependent h).ne_zero

/-- If `![t, q]` is algebraically independent over `ℚ`, then `q ≠ 1`. -/
theorem ne_one_right_of_algebraicIndependent {t q : ℂ} (h : AlgebraicIndependent ℚ ![t, q]) :
    q ≠ 1 := by
  have hne := aeval_ne_zero_of_eval_ne_zero h (MvPolynomial.X 1 - 1) (x := ![0, 0]) (by norm_num)
  intro hq; apply hne; simp [hq]

/-- If `![t, q]` is algebraically independent over `ℚ`, then `(1 : ℂ) ≠ -q`. -/
theorem one_ne_neg_right_of_algebraicIndependent {t q : ℂ}
    (h : AlgebraicIndependent ℚ ![t, q]) : (1 : ℂ) ≠ -q := by
  have hne := aeval_ne_zero_of_eval_ne_zero h (MvPolynomial.X 1 + 1) (x := ![0, 0]) (by norm_num)
  intro hq; apply hne
  simp only [map_add, map_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination hq

/-- If `![t, q]` is algebraically independent over `ℚ`, then `(1 : ℂ) ≠ t * q ^ 2`. -/
theorem one_ne_mul_sq_of_algebraicIndependent {t q : ℂ}
    (h : AlgebraicIndependent ℚ ![t, q]) : (1 : ℂ) ≠ t * q ^ 2 := by
  have hne := aeval_ne_zero_of_eval_ne_zero h (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 - 1)
    (x := ![0, 0]) (by norm_num)
  intro htq; apply hne
  simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -htq

/-- If `![t, q]` is algebraically independent over `ℚ`, then `-q ≠ t * q ^ 2`. -/
theorem neg_ne_mul_sq_of_algebraicIndependent {t q : ℂ}
    (h : AlgebraicIndependent ℚ ![t, q]) : -q ≠ t * q ^ 2 := by
  have hne := aeval_ne_zero_of_eval_ne_zero h
    (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1) (x := ![0, 1]) (by norm_num)
  intro htq; apply hne
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -htq

/-- If `![t, q]` is algebraically independent over `ℚ`, then `t * q ^ 3 ≠ -1`. -/
theorem mul_cube_ne_neg_one_of_algebraicIndependent {t q : ℂ}
    (h : AlgebraicIndependent ℚ ![t, q]) : t * q ^ 3 ≠ -1 := by
  have hne := aeval_ne_zero_of_eval_ne_zero h (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + 1)
    (x := ![0, 0]) (by norm_num)
  intro htq; apply hne
  simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination htq

/-- The Laurent subring `ℤ[t^{±1}, q^{±1}]` inside `ℂ` generated by `{t, t⁻¹, q, q⁻¹}`. -/
noncomputable def laurentSubring (t q : ℂ) : Subring ℂ := Subring.closure {t, t⁻¹, q, q⁻¹}

/-- Definitional unfolding of `laurentSubring`. -/
theorem laurentSubring_def (t q : ℂ) : laurentSubring t q = Subring.closure {t, t⁻¹, q, q⁻¹} := rfl

/-- Membership of `t` in `laurentSubring t q`. -/
@[simp]
theorem left_mem_laurentSubring (t q : ℂ) : t ∈ laurentSubring t q :=
  Subring.subset_closure (by simp)

/-- Membership of `t⁻¹` in `laurentSubring t q`. -/
@[simp]
theorem inv_left_mem_laurentSubring (t q : ℂ) : t⁻¹ ∈ laurentSubring t q :=
  Subring.subset_closure (by simp)

/-- Membership of `q` in `laurentSubring t q`. -/
@[simp]
theorem right_mem_laurentSubring (t q : ℂ) : q ∈ laurentSubring t q :=
  Subring.subset_closure (by simp)

/-- Membership of `q⁻¹` in `laurentSubring t q`. -/
@[simp]
theorem inv_right_mem_laurentSubring (t q : ℂ) : q⁻¹ ∈ laurentSubring t q :=
  Subring.subset_closure (by simp)

/-- Unit witness for `t` in `(laurentSubring t q)ˣ` when `t ≠ 0`. -/
noncomputable def laurentSubringUnitLeft {t : ℂ} (ht : t ≠ 0) (q : ℂ) : (laurentSubring t q)ˣ :=
  ⟨⟨t, left_mem_laurentSubring t q⟩, ⟨t⁻¹, inv_left_mem_laurentSubring t q⟩,
    Subtype.ext (mul_inv_cancel₀ ht), Subtype.ext (inv_mul_cancel₀ ht)⟩

/-- Unit witness for `q` in `(laurentSubring t q)ˣ` when `q ≠ 0`. -/
noncomputable def laurentSubringUnitRight (t : ℂ) {q : ℂ} (hq : q ≠ 0) : (laurentSubring t q)ˣ :=
  ⟨⟨q, right_mem_laurentSubring t q⟩, ⟨q⁻¹, inv_right_mem_laurentSubring t q⟩,
    Subtype.ext (mul_inv_cancel₀ hq), Subtype.ext (inv_mul_cancel₀ hq)⟩

/-- Existence of an injective ring homomorphism from `laurentSubring t q` into `ℂ` mapping the
unit generators `q, t` to `Units.mk0 q hq` and `Units.mk0 t ht`, compatible with `lkbRep`. -/
theorem exists_injective_laurentSubring_hom {t q : ℂ} (ht : t ≠ 0) (hq : q ≠ 0) :
    ∃ ι : laurentSubring t q →+* ℂ,
      Function.Injective ι ∧
        Units.map ι.toMonoidHom (laurentSubringUnitLeft ht q) = Units.mk0 t ht ∧
        Units.map ι.toMonoidHom (laurentSubringUnitRight t hq) = Units.mk0 q hq :=
  ⟨(laurentSubring t q).subtype, Subring.subtype_injective _, Units.ext rfl, Units.ext rfl⟩

end ComplexTranscendenceCorollaries

/-! ### 2. LKB Singular Extensions, `SB_n` Promotion, and Explicit Low-Strand Matrices -/

section LKBExtensions

variable {R : Type*} [CommRing R]

/-- General three-parameter singular extension of the Lawrence–Krammer–Bigelow representation over
a commutative ring `R`, mapping `sigma i ↦ lkbMatrix q t i` and
`tau i ↦ a • lkbMatrix q t i + b • lkbInvMatrix q t i + c • 1`. -/
def lkbSingularExtThreeParam (q t : Rˣ) {n : ℕ} (a b c : R) :
    SingularBraidMonoid n →* Matrix (StrandPair n) (StrandPair n) R :=
  algebraThreeTermExt (lkbRep q t) a b c

/-- Definitional unfolding of `lkbSingularExtThreeParam`. -/
theorem lkbSingularExtThreeParam_def (q t : Rˣ) {n : ℕ} (a b c : R) :
    lkbSingularExtThreeParam q t (n := n) a b c = algebraThreeTermExt (lkbRep q t) a b c := rfl

/-- `lkbSingularExtThreeParam` evaluates on `sigma i` to `lkbMatrix (q : R) (t : R) i`. -/
@[simp, grind =]
theorem lkbSingularExtThreeParam_sigma (q t : Rˣ) {n : ℕ} (a b c : R) (i : Fin (n - 1)) :
    lkbSingularExtThreeParam q t a b c (SingularBraidMonoid.sigma i) =
      lkbMatrix (q : R) (t : R) i := by
  rw [lkbSingularExtThreeParam_def, algebraThreeTermExt_sigma, coe_lkbRep_sigma]

/-- `lkbSingularExtThreeParam` evaluates on `sigmaInv i` to `lkbInvMatrix q t i`. -/
@[simp, grind =]
theorem lkbSingularExtThreeParam_sigmaInv (q t : Rˣ) {n : ℕ} (a b c : R) (i : Fin (n - 1)) :
    lkbSingularExtThreeParam q t a b c (SingularBraidMonoid.sigmaInv i) = lkbInvMatrix q t i := by
  rw [lkbSingularExtThreeParam_def, algebraThreeTermExt_sigmaInv, lkbRep_sigma, coe_lkbGL_inv]

/-- `lkbSingularExtThreeParam` evaluates on `tau i` to
`a • lkbMatrix (q : R) (t : R) i + b • lkbInvMatrix q t i + c • 1`. -/
@[simp, grind =]
theorem lkbSingularExtThreeParam_tau (q t : Rˣ) {n : ℕ} (a b c : R) (i : Fin (n - 1)) :
    lkbSingularExtThreeParam q t a b c (SingularBraidMonoid.tau i) =
      a • lkbMatrix (q : R) (t : R) i + b • lkbInvMatrix q t i + c • 1 := by
  rw [lkbSingularExtThreeParam_def, algebraThreeTermExt_tau, coe_lkbRep_sigma, lkbRep_sigma,
    coe_lkbGL_inv]

/-- Pointwise evaluation of `lkbSingularExtThreeParam` on an embedded braid `ofBraid g`. -/
@[simp, grind =]
theorem lkbSingularExtThreeParam_ofBraid (q t : Rˣ) {n : ℕ} (a b c : R)
    (g : TauCeti.BraidGroup n) :
    lkbSingularExtThreeParam q t a b c (SingularBraidMonoid.ofBraid g) =
      (lkbRep q t g : Matrix (StrandPair n) (StrandPair n) R) :=
  algebraThreeTermExt_ofBraid (lkbRep q t) a b c g

/-- `lkbSingularExtThreeParam q t a b c` extends `lkbRep q t`. -/
theorem isBraidRepExtension_lkbSingularExtThreeParam (q t : Rˣ) {n : ℕ} (a b c : R) :
    IsBraidRepExtension (lkbRep q t) (lkbSingularExtThreeParam q t (n := n) a b c) :=
  isBraidRepExtension_algebraThreeTermExt (lkbRep q t) a b c

/-- Two-parameter singular extension `Φ^{u,v}_{LKB}` of the Lawrence–Krammer–Bigelow
representation, mapping `sigma i ↦ lkbMatrix q t i` and `tau i ↦ u • lkbMatrix q t i + v • 1`. -/
def lkbSingularExt (q t : Rˣ) {n : ℕ} (u v : R) :
    SingularBraidMonoid n →* Matrix (StrandPair n) (StrandPair n) R :=
  lkbSingularExtThreeParam q t u 0 v

/-- Definitional unfolding of `lkbSingularExt`. -/
theorem lkbSingularExt_def (q t : Rˣ) {n : ℕ} (u v : R) :
    lkbSingularExt q t (n := n) u v = lkbSingularExtThreeParam q t u 0 v := rfl

/-- `lkbSingularExt` evaluates on `sigma i` to `lkbMatrix (q : R) (t : R) i`. -/
@[simp, grind =]
theorem lkbSingularExt_sigma (q t : Rˣ) {n : ℕ} (u v : R) (i : Fin (n - 1)) :
    lkbSingularExt q t u v (SingularBraidMonoid.sigma i) = lkbMatrix (q : R) (t : R) i :=
  lkbSingularExtThreeParam_sigma q t u 0 v i

/-- `lkbSingularExt` evaluates on `sigmaInv i` to `lkbInvMatrix q t i`. -/
@[simp, grind =]
theorem lkbSingularExt_sigmaInv (q t : Rˣ) {n : ℕ} (u v : R) (i : Fin (n - 1)) :
    lkbSingularExt q t u v (SingularBraidMonoid.sigmaInv i) = lkbInvMatrix q t i :=
  lkbSingularExtThreeParam_sigmaInv q t u 0 v i

/-- `lkbSingularExt` evaluates on `tau i` to `u • lkbMatrix (q : R) (t : R) i + v • 1`. -/
@[simp, grind =]
theorem lkbSingularExt_tau (q t : Rˣ) {n : ℕ} (u v : R) (i : Fin (n - 1)) :
    lkbSingularExt q t u v (SingularBraidMonoid.tau i) =
      u • lkbMatrix (q : R) (t : R) i + v • 1 := by simp [lkbSingularExt_def]

/-- Pointwise evaluation of `lkbSingularExt` on an embedded braid `ofBraid g`. -/
@[simp, grind =]
theorem lkbSingularExt_ofBraid (q t : Rˣ) {n : ℕ} (u v : R) (g : TauCeti.BraidGroup n) :
    lkbSingularExt q t u v (SingularBraidMonoid.ofBraid g) =
      (lkbRep q t g : Matrix (StrandPair n) (StrandPair n) R) :=
  lkbSingularExtThreeParam_ofBraid q t u 0 v g

/-- Composing `lkbSingularExt q t u v` with `ofBraid` recovers `lkbRep q t`. -/
@[simp, grind =]
theorem lkbSingularExt_comp_ofBraid (q t : Rˣ) {n : ℕ} (u v : R) :
    (lkbSingularExt q t (n := n) u v).comp SingularBraidMonoid.ofBraid =
      (Units.coeHom (Matrix (StrandPair n) (StrandPair n) R)).comp (lkbRep q t) :=
  algebraThreeTermExt_comp_ofBraid (lkbRep q t) u 0 v

/-- `lkbSingularExt q t u v` is an extension of `lkbRep q t` to `SingularBraidMonoid n`. -/
theorem isBraidRepExtension_lkbSingularExt (q t : Rˣ) {n : ℕ} (u v : R) :
    IsBraidRepExtension (lkbRep q t) (lkbSingularExt q t (n := n) u v) :=
  isBraidRepExtension_lkbSingularExtThreeParam q t u 0 v

/-- Promotion of `lkbSingularExt q t u v` to a group representation of `SingularBraidGroup n` into
`Matrix.GeneralLinearGroup (StrandPair n) R` when all singular generator images have unit
determinants. -/
noncomputable def lkbSingularGroupExt (q t : Rˣ) {n : ℕ} (u v : R)
    (h : ∀ i : Fin (n - 1), IsUnit ((lkbSingularExt q t u v (SingularBraidMonoid.tau i)).det)) :
    SingularBraidGroup n →* Matrix.GeneralLinearGroup (StrandPair n) R :=
  SingularBraidMonoid.promoteMatrixToGL (lkbSingularExt q t u v) h

/-- Definitional unfolding of `lkbSingularGroupExt`. -/
theorem lkbSingularGroupExt_def (q t : Rˣ) {n : ℕ} (u v : R)
    (h : ∀ i : Fin (n - 1), IsUnit ((lkbSingularExt q t u v (SingularBraidMonoid.tau i)).det)) :
    lkbSingularGroupExt q t u v h =
      SingularBraidMonoid.promoteMatrixToGL (lkbSingularExt q t u v) h := rfl

/-- `lkbSingularGroupExt` evaluates on `SingularBraidGroup.sigma i` to `lkbMatrix q t i`. -/
@[simp, grind =]
theorem coe_lkbSingularGroupExt_sigma (q t : Rˣ) {n : ℕ} (u v : R)
    (h : ∀ i : Fin (n - 1), IsUnit ((lkbSingularExt q t u v (SingularBraidMonoid.tau i)).det))
    (i : Fin (n - 1)) :
    (lkbSingularGroupExt q t u v h (SingularBraidGroup.sigma i) :
        Matrix (StrandPair n) (StrandPair n) R) = lkbMatrix (q : R) (t : R) i := by
  rw [lkbSingularGroupExt_def, SingularBraidMonoid.coe_promoteMatrixToGL_sigma,
    lkbSingularExt_sigma]

/-- `lkbSingularGroupExt` evaluates on `SingularBraidGroup.tau i` to
`u • lkbMatrix q t i + v • 1`. -/
@[simp, grind =]
theorem coe_lkbSingularGroupExt_tau (q t : Rˣ) {n : ℕ} (u v : R)
    (h : ∀ i : Fin (n - 1), IsUnit ((lkbSingularExt q t u v (SingularBraidMonoid.tau i)).det))
    (i : Fin (n - 1)) :
    (lkbSingularGroupExt q t u v h (SingularBraidGroup.tau i) :
        Matrix (StrandPair n) (StrandPair n) R) = u • lkbMatrix (q : R) (t : R) i + v • 1 := by
  rw [lkbSingularGroupExt_def, SingularBraidMonoid.coe_promoteMatrixToGL_tau, lkbSingularExt_tau]

/-- `lkbSingularGroupExt` agrees with `lkbSingularExt` along `SingularBraidMonoid.toGroup`. -/
@[simp, grind =]
theorem coe_lkbSingularGroupExt_toGroup (q t : Rˣ) {n : ℕ} (u v : R)
    (h : ∀ i : Fin (n - 1), IsUnit ((lkbSingularExt q t u v (SingularBraidMonoid.tau i)).det))
    (x : SingularBraidMonoid n) :
    (lkbSingularGroupExt q t u v h (SingularBraidMonoid.toGroup x) :
        Matrix (StrandPair n) (StrandPair n) R) = lkbSingularExt q t u v x :=
  SingularBraidMonoid.coe_promoteMatrixToGL_toGroup (lkbSingularExt q t u v) h x

/-- Reindexed `3 × 3` two-parameter LKB singular extension on `3` strands in lexicographic
coordinates `Fin 3`. -/
def lkbSingularExtThree (q t : Rˣ) (u v : R) :
    SingularBraidMonoid 3 →* Matrix (Fin 3) (Fin 3) R :=
  (Matrix.reindexRingEquiv R strandPairThreeEquiv.symm).toMonoidHom.comp (lkbSingularExt q t u v)

/-- Definitional unfolding of `lkbSingularExtThree`. -/
theorem lkbSingularExtThree_def (q t : Rˣ) (u v : R) :
    lkbSingularExtThree q t u v =
      (Matrix.reindexRingEquiv R strandPairThreeEquiv.symm).toMonoidHom.comp
        (lkbSingularExt q t u v) := rfl

/-- Pointwise reindexing formula for `lkbSingularExtThree`. -/
@[simp, grind =]
theorem lkbSingularExtThree_apply (q t : Rˣ) (u v : R) (x : SingularBraidMonoid 3) :
    lkbSingularExtThree q t u v x =
      Matrix.reindex strandPairThreeEquiv.symm strandPairThreeEquiv.symm
        (lkbSingularExt q t u v x) := rfl

/-- `lkbSingularExtThree` evaluates on `sigma i` to `lkbMatrixThree (q : R) (t : R) i`. -/
@[grind =]
theorem lkbSingularExtThree_sigma (q t : Rˣ) (u v : R) (i : Fin 2) :
    lkbSingularExtThree q t u v (SingularBraidMonoid.sigma i) =
      lkbMatrixThree (q : R) (t : R) i := by
  rw [lkbSingularExtThree_apply, lkbSingularExt_sigma, lkbMatrixThree_def]

/-- `lkbSingularExtThree` evaluates on `tau i` to `u • lkbMatrixThree (q : R) (t : R) i + v • 1`. -/
@[grind =]
theorem lkbSingularExtThree_tau (q t : Rˣ) (u v : R) (i : Fin 2) :
    lkbSingularExtThree q t u v (SingularBraidMonoid.tau i) =
      u • lkbMatrixThree (q : R) (t : R) i + v • 1 := by
  ext a b; simp [lkbSingularExtThree_apply, Matrix.one_apply, strandPairThreeEquiv.injective.eq_iff]

/-- Explicit `3 × 3` matrix of the first singular generator `tau 0` under `lkbSingularExtThree`. -/
theorem lkbSingularExtThree_tau_zero (q t : Rˣ) (u v : R) :
    lkbSingularExtThree q t u v (SingularBraidMonoid.tau 0) =
      Matrix.of ![![u * (q : R) ^ 2 * (t : R) + v, 0, 0],
                  ![u * (t : R) * (q : R) * ((q : R) - 1), u * (1 - (q : R)) + v, u * (q : R)],
                  ![0, u, v]] := by
  rw [lkbSingularExtThree_tau, lkbMatrixThree_zero]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Explicit `3 × 3` matrix of the second singular generator `tau 1` under
`lkbSingularExtThree`. -/
theorem lkbSingularExtThree_tau_one (q t : Rˣ) (u v : R) :
    lkbSingularExtThree q t u v (SingularBraidMonoid.tau 1) =
      Matrix.of ![![u * (1 - (q : R)) + v, u * (q : R), u * (q : R) * ((q : R) - 1)],
                  ![u, v, 0],
                  ![0, 0, u * (q : R) ^ 2 * (t : R) + v]] := by
  rw [lkbSingularExtThree_tau, lkbMatrixThree_one]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Reindexed `6 × 6` two-parameter LKB singular extension on `4` strands in lexicographic
coordinates `Fin 6`. -/
def lkbSingularExtFour (q t : Rˣ) (u v : R) :
    SingularBraidMonoid 4 →* Matrix (Fin 6) (Fin 6) R :=
  (Matrix.reindexRingEquiv R strandPairFourEquiv.symm).toMonoidHom.comp (lkbSingularExt q t u v)

/-- Definitional unfolding of `lkbSingularExtFour`. -/
theorem lkbSingularExtFour_def (q t : Rˣ) (u v : R) :
    lkbSingularExtFour q t u v =
      (Matrix.reindexRingEquiv R strandPairFourEquiv.symm).toMonoidHom.comp
        (lkbSingularExt q t u v) := rfl

/-- Pointwise reindexing formula for `lkbSingularExtFour`. -/
@[simp, grind =]
theorem lkbSingularExtFour_apply (q t : Rˣ) (u v : R) (x : SingularBraidMonoid 4) :
    lkbSingularExtFour q t u v x =
      Matrix.reindex strandPairFourEquiv.symm strandPairFourEquiv.symm
        (lkbSingularExt q t u v x) := rfl

/-- `lkbSingularExtFour` evaluates on `sigma i` to `lkbMatrixFour (q : R) (t : R) i`. -/
@[grind =]
theorem lkbSingularExtFour_sigma (q t : Rˣ) (u v : R) (i : Fin 3) :
    lkbSingularExtFour q t u v (SingularBraidMonoid.sigma i) =
      lkbMatrixFour (q : R) (t : R) i := by
  rw [lkbSingularExtFour_apply, lkbSingularExt_sigma, lkbMatrixFour_def]

/-- `lkbSingularExtFour` evaluates on `tau i` to `u • lkbMatrixFour (q : R) (t : R) i + v • 1`. -/
@[grind =]
theorem lkbSingularExtFour_tau (q t : Rˣ) (u v : R) (i : Fin 3) :
    lkbSingularExtFour q t u v (SingularBraidMonoid.tau i) =
      u • lkbMatrixFour (q : R) (t : R) i + v • 1 := by
  ext a b; simp [lkbSingularExtFour_apply, Matrix.one_apply, strandPairFourEquiv.injective.eq_iff]

/-- Explicit `6 × 6` matrix of the first singular generator `tau 0` under `lkbSingularExtFour`. -/
theorem lkbSingularExtFour_tau_zero (q t : Rˣ) (u v : R) :
    lkbSingularExtFour q t u v (SingularBraidMonoid.tau 0) =
      Matrix.of ![![u * (t : R) * (q : R) ^ 2 + v, 0, 0, 0, 0, 0],
                  ![u * (t : R) * (q : R) * ((q : R) - 1), u * (1 - (q : R)) + v, 0,
                    u * (q : R), 0, 0],
                  ![u * (t : R) * (q : R) * ((q : R) - 1), 0, u * (1 - (q : R)) + v, 0,
                    u * (q : R), 0],
                  ![0, u, 0, v, 0, 0],
                  ![0, 0, u, 0, v, 0],
                  ![0, 0, 0, 0, 0, u + v]] := by
  rw [lkbSingularExtFour_tau, lkbMatrixFour_zero]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Explicit `6 × 6` matrix of the second singular generator `tau 1` under `lkbSingularExtFour`. -/
theorem lkbSingularExtFour_tau_one (q t : Rˣ) (u v : R) :
    lkbSingularExtFour q t u v (SingularBraidMonoid.tau 1) =
      Matrix.of ![![u * (1 - (q : R)) + v, u * (q : R), 0, u * (q : R) * ((q : R) - 1), 0, 0],
                  ![u, v, 0, 0, 0, 0],
                  ![0, 0, u + v, 0, 0, 0],
                  ![0, 0, 0, u * (t : R) * (q : R) ^ 2 + v, 0, 0],
                  ![0, 0, 0, u * (t : R) * (q : R) * ((q : R) - 1), u * (1 - (q : R)) + v,
                    u * (q : R)],
                  ![0, 0, 0, 0, u, v]] := by
  rw [lkbSingularExtFour_tau, lkbMatrixFour_one]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Explicit `6 × 6` matrix of the third singular generator `tau 2` under `lkbSingularExtFour`. -/
theorem lkbSingularExtFour_tau_two (q t : Rˣ) (u v : R) :
    lkbSingularExtFour q t u v (SingularBraidMonoid.tau 2) =
      Matrix.of ![![u + v, 0, 0, 0, 0, 0],
                  ![0, u * (1 - (q : R)) + v, u * (q : R), 0, 0, u * (q : R) * ((q : R) - 1)],
                  ![0, u, v, 0, 0, 0],
                  ![0, 0, 0, u * (1 - (q : R)) + v, u * (q : R), u * (q : R) * ((q : R) - 1)],
                  ![0, 0, 0, u, v, 0],
                  ![0, 0, 0, 0, 0, u * (t : R) * (q : R) ^ 2 + v]] := by
  rw [lkbSingularExtFour_tau, lkbMatrixFour_two]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

end LKBExtensions

/-! ### 3. Determinant Invariance, Explicit Determinants for `n = 3, 4`, and Leading-Term Check -/

section LKBDeterminants

variable {R : Type*} [CommRing R]

/-- Determinant invariance across singular generators for `lkbSingularExt`:
`det(Φ^{u,v}_{LKB}(τ_i)) = det(Φ^{u,v}_{LKB}(τ_j))` for all `i, j : Fin (n - 1)`. -/
theorem det_lkbSingularExt_tau_eq (q t : Rˣ) {n : ℕ} (u v : R) (i j : Fin (n - 1)) :
    (lkbSingularExt q t u v (SingularBraidMonoid.tau i)).det =
      (lkbSingularExt q t u v (SingularBraidMonoid.tau j)).det :=
  SingularBraidMonoid.det_map_tau_eq (lkbSingularExt q t u v) i j

/-- Determinant formula for `lkbSingularExt` on `3` strands:
`det(Φ^{u,v}_{LKB}(τ_i)) = (u q^2 t + v)(v^2 + v u (1 - q) - u^2 q)`. -/
theorem det_lkbSingularExt_three_tau (q t : Rˣ) (u v : R) (i : Fin 2) :
    (lkbSingularExt q t (n := 3) u v (SingularBraidMonoid.tau i)).det =
      (u * (q : R) ^ 2 * (t : R) + v) *
        (v ^ 2 + v * u * (1 - (q : R)) - u ^ 2 * (q : R)) := by
  rw [det_lkbSingularExt_tau_eq q t u v (n := 3) i 0,
    ← Matrix.det_reindex_self strandPairThreeEquiv.symm, ← lkbSingularExtThree_apply,
    lkbSingularExtThree_tau_zero, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private def blockMapFour : Fin 6 → Fin 4 := ![0, 1, 1, 2, 2, 3]

private def blockFourEquiv0 : {k : Fin 6 // blockMapFour k = 0} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨0, rfl⟩
  left_inv := fun ⟨k, hk⟩ ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  right_inv x := by fin_cases x; rfl

private def blockFourEquiv1 : {k : Fin 6 // blockMapFour k = 1} ≃ Fin 2 where
  toFun x := if x.1 = 1 then 0 else 1
  invFun | ⟨0, _⟩ => ⟨1, rfl⟩ | ⟨1, _⟩ => ⟨2, rfl⟩
  left_inv := fun ⟨k, hk⟩ ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  right_inv x := by fin_cases x <;> rfl

private def blockFourEquiv2 : {k : Fin 6 // blockMapFour k = 2} ≃ Fin 2 where
  toFun x := if x.1 = 3 then 0 else 1
  invFun | ⟨0, _⟩ => ⟨3, rfl⟩ | ⟨1, _⟩ => ⟨4, rfl⟩
  left_inv := fun ⟨k, hk⟩ ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  right_inv x := by fin_cases x <;> rfl

private def blockFourEquiv3 : {k : Fin 6 // blockMapFour k = 3} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨5, rfl⟩
  left_inv := fun ⟨k, hk⟩ ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  right_inv x := by fin_cases x; rfl

/-- Factored determinant formula for `lkbSingularExt` on `4` strands:
`det(Φ^{u,v}_{LKB}(τ_i)) = (u t q^2 + v)(u + v)^3 (v - u q)^2`. -/
theorem det_lkbSingularExt_four_tau_factored (q t : Rˣ) (u v : R) (i : Fin 3) :
    (lkbSingularExt q t (n := 4) u v (SingularBraidMonoid.tau i)).det =
      (u * (t : R) * (q : R) ^ 2 + v) * (u + v) ^ 3 * (v - u * (q : R)) ^ 2 := by
  rw [det_lkbSingularExt_tau_eq q t u v (n := 4) i 2,
    ← Matrix.det_reindex_self strandPairFourEquiv.symm, ← lkbSingularExtFour_apply]
  set M := lkbSingularExtFour q t u v (SingularBraidMonoid.tau 2)
  have hM := lkbSingularExtFour_tau_two q t u v
  have hbt : M.BlockTriangular blockMapFour := by
    intro r s hrs; dsimp only [M]; rw [hM]; fin_cases r <;> fin_cases s <;> simp_all [blockMapFour]
  rw [hbt.det_fintype, Fin.prod_univ_four]
  have hd0 : (M.toSquareBlock blockMapFour 0).det = u + v := by
    rw [← Matrix.det_reindex_self blockFourEquiv0, Matrix.det_fin_one]
    simp [M, hM, Matrix.toSquareBlock_def, blockFourEquiv0]
  have hd1 : (M.toSquareBlock blockMapFour 1).det =
      (u * (1 - (q : R)) + v) * v - u * (q : R) * u := by
    rw [← Matrix.det_reindex_self blockFourEquiv1, Matrix.det_fin_two]
    simp [M, hM, Matrix.toSquareBlock_def, blockFourEquiv1]
  have hd2 : (M.toSquareBlock blockMapFour 2).det =
      (u * (1 - (q : R)) + v) * v - u * (q : R) * u := by
    rw [← Matrix.det_reindex_self blockFourEquiv2, Matrix.det_fin_two]
    simp [M, hM, Matrix.toSquareBlock_def, blockFourEquiv2]
  have hd3 : (M.toSquareBlock blockMapFour 3).det = u * (t : R) * (q : R) ^ 2 + v := by
    rw [← Matrix.det_reindex_self blockFourEquiv3, Matrix.det_fin_one]
    simp [M, hM, Matrix.toSquareBlock_def, blockFourEquiv3]
  rw [hd0, hd1, hd2, hd3]; ring

/-- Expanded 24-term polynomial determinant formula for `lkbSingularExt` on `4` strands, with
leading `u^6` term `q^4 t u^6`. -/
theorem det_lkbSingularExt_four_tau (q t : Rˣ) (u v : R) (i : Fin 3) :
    (lkbSingularExt q t (n := 4) u v (SingularBraidMonoid.tau i)).det =
      (q : R) ^ 4 * (t : R) * u ^ 6 + v ^ 6 - 2 * (q : R) * u * v ^ 5 +
        (q : R) ^ 2 * (t : R) * u * v ^ 5 + 3 * u * v ^ 5 +
        (q : R) ^ 2 * u ^ 2 * v ^ 4 - 6 * (q : R) * u ^ 2 * v ^ 4 -
        2 * (q : R) ^ 3 * (t : R) * u ^ 2 * v ^ 4 +
        3 * (q : R) ^ 2 * (t : R) * u ^ 2 * v ^ 4 + 3 * u ^ 2 * v ^ 4 +
        3 * (q : R) ^ 2 * u ^ 3 * v ^ 3 - 6 * (q : R) * u ^ 3 * v ^ 3 +
        (q : R) ^ 4 * (t : R) * u ^ 3 * v ^ 3 - 6 * (q : R) ^ 3 * (t : R) * u ^ 3 * v ^ 3 +
        3 * (q : R) ^ 2 * (t : R) * u ^ 3 * v ^ 3 + u ^ 3 * v ^ 3 +
        3 * (q : R) ^ 2 * u ^ 4 * v ^ 2 - 2 * (q : R) * u ^ 4 * v ^ 2 +
        3 * (q : R) ^ 4 * (t : R) * u ^ 4 * v ^ 2 - 6 * (q : R) ^ 3 * (t : R) * u ^ 4 * v ^ 2 +
        (q : R) ^ 2 * (t : R) * u ^ 4 * v ^ 2 + (q : R) ^ 2 * u ^ 5 * v +
        3 * (q : R) ^ 4 * (t : R) * u ^ 5 * v - 2 * (q : R) ^ 3 * (t : R) * u ^ 5 * v := by
  rw [det_lkbSingularExt_four_tau_factored]; ring

/-- Over `ℂ`, there exist algebraically independent transcendental parameters `t, q : ℂ` over `ℚ`
and scalars `u, v : ℂ` for which `det(Φ^{u,v}_{LKB}(τ_0))` differs from the printed expression
having `4 t u^6` in place of `q^4 t u^6`. -/
theorem not_det_lkbSingularExt_four_paper_formula :
    ∃ (t q : ℂ) (ht : t ≠ 0) (hq : q ≠ 0) (u v : ℂ),
      Transcendental ℚ t ∧ Transcendental ℚ q ∧ AlgebraicIndependent ℚ ![t, q] ∧
        (lkbSingularExt (Units.mk0 q hq) (Units.mk0 t ht) (n := 4) u v
            (SingularBraidMonoid.tau (0 : Fin 3))).det ≠
          4 * t * u ^ 6 + v ^ 6 - 2 * q * u * v ^ 5 + q ^ 2 * t * u * v ^ 5 + 3 * u * v ^ 5 +
            q ^ 2 * u ^ 2 * v ^ 4 - 6 * q * u ^ 2 * v ^ 4 - 2 * q ^ 3 * t * u ^ 2 * v ^ 4 +
            3 * q ^ 2 * t * u ^ 2 * v ^ 4 + 3 * u ^ 2 * v ^ 4 + 3 * q ^ 2 * u ^ 3 * v ^ 3 -
            6 * q * u ^ 3 * v ^ 3 + q ^ 4 * t * u ^ 3 * v ^ 3 - 6 * q ^ 3 * t * u ^ 3 * v ^ 3 +
            3 * q ^ 2 * t * u ^ 3 * v ^ 3 + u ^ 3 * v ^ 3 + 3 * q ^ 2 * u ^ 4 * v ^ 2 -
            2 * q * u ^ 4 * v ^ 2 + 3 * q ^ 4 * t * u ^ 4 * v ^ 2 -
            6 * q ^ 3 * t * u ^ 4 * v ^ 2 + q ^ 2 * t * u ^ 4 * v ^ 2 + q ^ 2 * u ^ 5 * v +
            3 * q ^ 4 * t * u ^ 5 * v - 2 * q ^ 3 * t * u ^ 5 * v := by
  obtain ⟨t, q, hind⟩ := exists_algebraicIndependent_complex
  have ht0 := ne_zero_left_of_algebraicIndependent hind
  have hq0 := ne_zero_right_of_algebraicIndependent hind
  refine ⟨t, q, ht0, hq0, 1, 0, transcendental_left_of_algebraicIndependent hind,
    transcendental_right_of_algebraicIndependent hind, hind, ?_⟩
  rw [det_lkbSingularExt_four_tau_factored]
  simp only [Units.val_mk0]
  intro heq
  have hq4 : q ^ 4 - 4 = 0 :=
    (mul_eq_zero.mp (by linear_combination heq : (q ^ 4 - 4) * t = 0)).resolve_right ht0
  exact aeval_ne_zero_of_eval_ne_zero hind (MvPolynomial.X 1 ^ 4 - 4) (x := ![0, 0])
    (by norm_num) (by simpa using hq4)

end LKBDeterminants

/-! ### 4. Burau Singular Extension, Generator Relation, Determinant, and Invertibility -/

section BurauExtension

variable {R : Type*} [CommRing R]

/-- One-parameter singular extension `Φ_B` of the unreduced Burau representation over a commutative
ring `R`, mapping `sigma i ↦ burauMatrix t i` and `tau i ↦ (1 - a) • burauMatrix t i + a • 1`. -/
def burauSingularExt (t : Rˣ) {n : ℕ} (a : R) :
    SingularBraidMonoid n →* Matrix (Fin n) (Fin n) R :=
  algebraThreeTermExt (TauCeti.KnotTheory.burau n t) (1 - a) 0 a

/-- Definitional unfolding of `burauSingularExt`. -/
theorem burauSingularExt_def (t : Rˣ) {n : ℕ} (a : R) :
    burauSingularExt t (n := n) a =
      algebraThreeTermExt (TauCeti.KnotTheory.burau n t) (1 - a) 0 a := rfl

/-- `burauSingularExt` evaluates on `sigma i` to `TauCeti.KnotTheory.burauMatrix (t : R) i`. -/
@[simp, grind =]
theorem burauSingularExt_sigma (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1)) :
    burauSingularExt t a (SingularBraidMonoid.sigma i) =
      TauCeti.KnotTheory.burauMatrix (t : R) i := by
  rw [burauSingularExt_def, algebraThreeTermExt_sigma, TauCeti.KnotTheory.burau_sigma,
    TauCeti.KnotTheory.coe_burauGL]

/-- `burauSingularExt` evaluates on `sigmaInv i` to `(burauMatrix (t : R) i)⁻¹`. -/
@[simp, grind =]
theorem burauSingularExt_sigmaInv (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1)) :
    burauSingularExt t a (SingularBraidMonoid.sigmaInv i) =
      (TauCeti.KnotTheory.burauMatrix (t : R) i)⁻¹ := by
  rw [burauSingularExt_def, algebraThreeTermExt_sigmaInv]
  set u := TauCeti.KnotTheory.burau n t (TauCeti.BraidGroup.sigma i)
  have hu : (u : Matrix (Fin n) (Fin n) R) = TauCeti.KnotTheory.burauMatrix (t : R) i := by
    simp [u]
  symm; rw [← hu]; exact Matrix.inv_eq_right_inv (Units.mul_inv u)

/-- Generator relation for the Burau singular extension: `Φ_B(τ_i) = (1 - a) • φ_B(σ_i) + a • 1`. -/
@[simp, grind =]
theorem burauSingularExt_tau (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1)) :
    burauSingularExt t a (SingularBraidMonoid.tau i) =
      (1 - a) • TauCeti.KnotTheory.burauMatrix (t : R) i + a • 1 := by simp [burauSingularExt_def]

/-- Pointwise evaluation of `burauSingularExt` on an embedded braid `ofBraid b`. -/
@[simp, grind =]
theorem burauSingularExt_ofBraid (t : Rˣ) {n : ℕ} (a : R) (b : TauCeti.BraidGroup n) :
    burauSingularExt t a (SingularBraidMonoid.ofBraid b) =
      (TauCeti.KnotTheory.burau n t b : Matrix (Fin n) (Fin n) R) :=
  algebraThreeTermExt_ofBraid (TauCeti.KnotTheory.burau n t) (1 - a) 0 a b

/-- `burauSingularExt t a` is an extension of `TauCeti.KnotTheory.burau n t`. -/
theorem isBraidRepExtension_burauSingularExt (t : Rˣ) {n : ℕ} (a : R) :
    IsBraidRepExtension (TauCeti.KnotTheory.burau n t) (burauSingularExt t (n := n) a) :=
  isBraidRepExtension_algebraThreeTermExt (TauCeti.KnotTheory.burau n t) (1 - a) 0 a

/-- Upper-left crossed-strand entry `(strand i, strand i)` of `burauSingularExt t a (tau i)`. -/
@[simp, grind =]
theorem burauSingularExt_tau_apply_strand_strand (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1)) :
    burauSingularExt t a (SingularBraidMonoid.tau i) (strand i) (strand i) =
      1 - (t : R) + a * (t : R) := by
  rw [burauSingularExt_tau, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    TauCeti.KnotTheory.burauMatrix_apply_strand_strand, Matrix.one_apply_eq, smul_eq_mul,
    smul_eq_mul]; ring

/-- Upper-right crossed-strand entry `(strand i, strandSucc i)` of
`burauSingularExt t a (tau i)`. -/
@[simp, grind =]
theorem burauSingularExt_tau_apply_strand_strandSucc (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1)) :
    burauSingularExt t a (SingularBraidMonoid.tau i) (strand i) (strandSucc i) =
      (t : R) - a * (t : R) := by
  rw [burauSingularExt_tau, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    TauCeti.KnotTheory.burauMatrix_apply_strand_strandSucc,
    Matrix.one_apply_ne (strand_ne_strandSucc i), smul_eq_mul, smul_eq_mul]; ring

/-- Lower-left crossed-strand entry `(strandSucc i, strand i)` of
`burauSingularExt t a (tau i)`. -/
@[simp, grind =]
theorem burauSingularExt_tau_apply_strandSucc_strand (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1)) :
    burauSingularExt t a (SingularBraidMonoid.tau i) (strandSucc i) (strand i) = 1 - a := by
  rw [burauSingularExt_tau, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    TauCeti.KnotTheory.burauMatrix_apply_strandSucc_strand,
    Matrix.one_apply_ne (strand_ne_strandSucc i).symm, smul_eq_mul, smul_eq_mul]; ring

/-- Lower-right crossed-strand entry `(strandSucc i, strandSucc i)` of
`burauSingularExt t a (tau i)`. -/
@[simp, grind =]
theorem burauSingularExt_tau_apply_strandSucc_strandSucc (t : Rˣ) {n : ℕ} (a : R)
    (i : Fin (n - 1)) :
    burauSingularExt t a (SingularBraidMonoid.tau i) (strandSucc i) (strandSucc i) = a := by
  rw [burauSingularExt_tau, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    TauCeti.KnotTheory.burauMatrix_apply_strandSucc_strandSucc, Matrix.one_apply_eq, smul_eq_mul,
    smul_eq_mul]; ring

/-- Outside rows `{strand i, strandSucc i}`, `burauSingularExt t a (tau i)` coincides with `1`. -/
theorem burauSingularExt_tau_apply_of_ne_row (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1))
    {r : Fin n} (hr0 : r ≠ strand i) (hr1 : r ≠ strandSucc i) (c : Fin n) :
    burauSingularExt t a (SingularBraidMonoid.tau i) r c = if r = c then 1 else 0 := by
  rw [burauSingularExt_tau, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    TauCeti.KnotTheory.burauMatrix_apply_of_ne (t : R) i hr0 hr1 c, Matrix.one_apply]
  split_ifs <;> simp

/-- Outside columns `{strand i, strandSucc i}`, `burauSingularExt t a (tau i)` coincides with
`1`. -/
theorem burauSingularExt_tau_apply_of_ne_col (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1))
    (r : Fin n) {c : Fin n} (hc0 : c ≠ strand i) (hc1 : c ≠ strandSucc i) :
    burauSingularExt t a (SingularBraidMonoid.tau i) r c = if r = c then 1 else 0 := by
  rw [burauSingularExt_tau, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    TauCeti.KnotTheory.burauMatrix_apply, TauCeti.KnotTheory.burauRow_apply, Matrix.one_apply]
  simp only [hc0, hc1, ↓reduceIte, sub_zero, mul_zero, sub_zero, smul_eq_mul]
  split_ifs <;> ring

/-- Exact determinant formula for every singular generator under `burauSingularExt`:
`det(Φ_B(τ_i)) = a (1 + t) - t`. -/
@[grind =]
theorem det_burauSingularExt_tau (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1)) :
    (burauSingularExt t a (SingularBraidMonoid.tau i)).det = a * (1 + (t : R)) - (t : R) := by
  have hrk : burauSingularExt t a (SingularBraidMonoid.tau i) =
      1 + Matrix.vecMulVec (-((1 - a) • TauCeti.KnotTheory.burauCol (t : R) i))
        (TauCeti.KnotTheory.burauRow R i) := by
    rw [burauSingularExt_tau, TauCeti.KnotTheory.burauMatrix_def]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hrk, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_neg, dotProduct_smul, TauCeti.KnotTheory.burauRow_dotProduct_burauCol_self,
    smul_eq_mul]; ring

/-- `burauSingularExt t a (tau i)` is invertible iff `a * (1 + t) - t` is a unit in `R`. -/
theorem isUnit_burauSingularExt_tau_iff (t : Rˣ) {n : ℕ} (a : R) (i : Fin (n - 1)) :
    IsUnit (burauSingularExt t a (SingularBraidMonoid.tau i)) ↔
      IsUnit (a * (1 + (t : R)) - (t : R)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_burauSingularExt_tau]

/-- For `2 ≤ n`, every `burauSingularExt t a (tau i)` is invertible iff `a * (1 + t) - t` is a
unit in `R`. -/
theorem forall_isUnit_burauSingularExt_tau_iff (t : Rˣ) {n : ℕ} (hn : 2 ≤ n) (a : R) :
    (∀ i : Fin (n - 1), IsUnit (burauSingularExt t a (SingularBraidMonoid.tau i))) ↔
      IsUnit (a * (1 + (t : R)) - (t : R)) :=
  ⟨fun h ↦ (isUnit_burauSingularExt_tau_iff t a ⟨0, by omega⟩).mp (h ⟨0, by omega⟩),
    fun ha i ↦ (isUnit_burauSingularExt_tau_iff t a i).mpr ha⟩

/-- At `t = 1` over a field `K` of characteristic not `2` with `2 ≤ n`, every singular generator
image `burauSingularExt 1 a (tau i)` is invertible if and only if `a ≠ 1 / 2`. -/
theorem forall_isUnit_burauSingularExt_one_tau_iff {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (a : K) :
    (∀ i : Fin (n - 1), IsUnit (burauSingularExt (1 : Kˣ) a (SingularBraidMonoid.tau i))) ↔
      a ≠ 1 / 2 := by
  rw [forall_isUnit_burauSingularExt_tau_iff (1 : Kˣ) hn a, Units.val_one, isUnit_iff_ne_zero,
    show a * (1 + (1 : K)) - 1 = 2 * (a - 1 / 2) by field_simp; ring, mul_ne_zero_iff]
  exact ⟨fun h ↦ sub_ne_zero.mp h.2, fun h ↦ ⟨hchar, sub_ne_zero.mpr h⟩⟩

/-- Promotion of `burauSingularExt t a` to a group representation
`SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R` when `a * (1 + t) - t` is a unit. -/
noncomputable def burauSingularGroupExt (t : Rˣ) {n : ℕ} (a : R)
    (ha : IsUnit (a * (1 + (t : R)) - (t : R))) :
    SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  SingularBraidMonoid.promoteMatrixToGL (burauSingularExt t a)
    (fun i ↦ by rwa [det_burauSingularExt_tau])

/-- Definitional unfolding of `burauSingularGroupExt`. -/
theorem burauSingularGroupExt_def (t : Rˣ) {n : ℕ} (a : R)
    (ha : IsUnit (a * (1 + (t : R)) - (t : R))) :
    burauSingularGroupExt t (n := n) a ha =
      SingularBraidMonoid.promoteMatrixToGL (burauSingularExt t a)
        (fun i ↦ by rwa [det_burauSingularExt_tau]) := rfl

/-- `burauSingularGroupExt` evaluates on `SingularBraidGroup.sigma i` to `burauMatrix t i`. -/
@[simp, grind =]
theorem coe_burauSingularGroupExt_sigma (t : Rˣ) {n : ℕ} (a : R)
    (ha : IsUnit (a * (1 + (t : R)) - (t : R))) (i : Fin (n - 1)) :
    (burauSingularGroupExt t a ha (SingularBraidGroup.sigma i) : Matrix (Fin n) (Fin n) R) =
      TauCeti.KnotTheory.burauMatrix (t : R) i := by
  rw [burauSingularGroupExt_def, SingularBraidMonoid.coe_promoteMatrixToGL_sigma,
    burauSingularExt_sigma]

/-- `burauSingularGroupExt` evaluates on `SingularBraidGroup.tau i` to
`(1 - a) • burauMatrix t i + a • 1`. -/
@[simp, grind =]
theorem coe_burauSingularGroupExt_tau (t : Rˣ) {n : ℕ} (a : R)
    (ha : IsUnit (a * (1 + (t : R)) - (t : R))) (i : Fin (n - 1)) :
    (burauSingularGroupExt t a ha (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) R) =
      (1 - a) • TauCeti.KnotTheory.burauMatrix (t : R) i + a • 1 := by
  rw [burauSingularGroupExt_def, SingularBraidMonoid.coe_promoteMatrixToGL_tau,
    burauSingularExt_tau]

/-- `burauSingularGroupExt` agrees with `burauSingularExt` along
`SingularBraidMonoid.toGroup`. -/
@[simp, grind =]
theorem coe_burauSingularGroupExt_toGroup (t : Rˣ) {n : ℕ} (a : R)
    (ha : IsUnit (a * (1 + (t : R)) - (t : R))) (x : SingularBraidMonoid n) :
    (burauSingularGroupExt t a ha (SingularBraidMonoid.toGroup x) : Matrix (Fin n) (Fin n) R) =
      burauSingularExt t a x :=
  SingularBraidMonoid.coe_promoteMatrixToGL_toGroup (burauSingularExt t a) _ x

/-- For every `n ≥ 2`, there exist a transcendental complex parameter `t : ℂ` over `ℚ` and a
complex scalar `a : ℂ` (`a = t / (1 + t)`) satisfying `a ≠ 1 / 2` such that `Φ_B(τ_0)` is not
invertible in `Matrix (Fin n) (Fin n) ℂ` and hence does not promote to `SingularBraidGroup n`. -/
theorem exists_transcendental_burau_singular_not_invertible {n : ℕ} (hn : 2 ≤ n) :
    ∃ (t : ℂ) (ht : Transcendental ℚ t) (a : ℂ),
      a ≠ 1 / 2 ∧
        ¬ IsUnit (burauSingularExt (Units.mk0 t ht.ne_zero) a
          (SingularBraidMonoid.tau (⟨0, by omega⟩ : Fin (n - 1)))) := by
  obtain ⟨t, q, hind⟩ := exists_algebraicIndependent_complex
  have ht : Transcendental ℚ t := transcendental_left_of_algebraicIndependent hind
  have h1pt : 1 + t ≠ 0 := by
    have hne := aeval_ne_zero_of_eval_ne_zero hind (MvPolynomial.X 0 + 1)
      (x := ![0, 0]) (by norm_num)
    intro h0; apply hne; simpa [add_comm] using h0
  have ht1 : t ≠ 1 := by
    have hne := aeval_ne_zero_of_eval_ne_zero hind (MvPolynomial.X 0 - 1)
      (x := ![0, 0]) (by norm_num)
    intro h1; apply hne; simp [h1]
  refine ⟨t, ht, t / (1 + t), ?_, ?_⟩
  · intro ha
    apply ht1
    have hmul : t / (1 + t) * (2 * (1 + t)) = (1 / 2 : ℂ) * (2 * (1 + t)) :=
      congrArg (· * (2 * (1 + t))) ha
    have hl : t / (1 + t) * (2 * (1 + t)) = 2 * t := by field_simp
    have hr : (1 / 2 : ℂ) * (2 * (1 + t)) = 1 + t := by ring
    rw [hl, hr] at hmul; linear_combination hmul
  · rw [isUnit_burauSingularExt_tau_iff, Units.val_mk0, div_mul_cancel₀ t h1pt, sub_self]
    exact not_isUnit_zero

end BurauExtension

end Papers.arxiv_2403_00516
