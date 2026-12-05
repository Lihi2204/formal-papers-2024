module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Csajbók, "Extending a result of
   Carlitz and McConnel to polynomials which are not permutations", arXiv:2409.04045 (v1),
   https://arxiv.org/abs/2409.04045v1. Original paper copyright (c) 2024 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/
public import PaperLib.FieldTheory.FiniteDirection.CarlitzMcConnel

/-!
# Preliminaries and Background Results for Direction Sets over Finite Fields

This module formalizes Section 1 (Preliminaries and Background Results) of Bence Csajbók,
*"Extending a result of Carlitz and McConnel to polynomials which are not permutations"*
(`arXiv:2409.04045v1`, `main.tex`), over the finite-field
direction and linearized-polynomial infrastructure in `PaperLib.FieldTheory.FiniteDirection`.

## Main declarations

* `Papers.arxiv_2409_04045.existsUnique_poly_natDegree_lt_eval_eq`: every function
  `f : F → F` on a finite field is uniquely represented by a polynomial of degree `< Nat.card F`.
* `Papers.arxiv_2409_04045.IsAdditiveFun`,
  `Papers.arxiv_2409_04045.isAdditiveFun_def`,
  `Papers.arxiv_2409_04045.isAdditiveFun_iff`,
  `Papers.arxiv_2409_04045.IsAdditiveFun.map_zero`,
  `Papers.arxiv_2409_04045.IsAdditiveFun.map_neg`,
  `Papers.arxiv_2409_04045.IsAdditiveFun.map_sub`,
  `Papers.arxiv_2409_04045.IsAdditiveFun.toAddMonoidHom`,
  `Papers.arxiv_2409_04045.IsAdditiveFun.toAddMonoidHom_def`,
  `Papers.arxiv_2409_04045.IsAdditiveFun.toAddMonoidHom_apply`,
  `Papers.arxiv_2409_04045.IsAdditiveFun.directionSet_eq`,
  `Papers.arxiv_2409_04045.isAdditiveFun_iff_exists_pLinearized_poly`,
  `Papers.arxiv_2409_04045.isAdditiveFun_iff_exists_frobenius_sum`:
  additive functions `F → F`, their direction sets `{f x / x | x ≠ 0}`, and their equivalence
  with `ringChar F`-linearized polynomials of degree `≤ Nat.card F / ringChar F` and Frobenius
  sums.
* `Papers.arxiv_2409_04045.IsAffinePolyFun`,
  `Papers.arxiv_2409_04045.isAffinePolyFun_def`,
  `Papers.arxiv_2409_04045.isAffinePolyFun_iff`,
  `Papers.arxiv_2409_04045.IsAdditiveFun.isAffinePolyFun`,
  `Papers.arxiv_2409_04045.IsAffinePolyFun.directionSet_eq`,
  `Papers.arxiv_2409_04045.IsAffinePolyFun.exists_poly_natDegree_le`:
  affine polynomial functions `x ↦ g x + α` (with `g` additive), direction-set invariance, and
  polynomial degree bounds `≤ Nat.card F / ringChar F`.
* `Papers.arxiv_2409_04045.carlitz_mcconnel`: Carlitz--McConnel theorem for functions
  with `FiniteField.directionSet f ⊆ FiniteField.powSet F d`.
* `Papers.arxiv_2409_04045.bbbssz_ball_affine`,
  `Papers.arxiv_2409_04045.bbbssz_ball_affine_poly`: BBBSSz--Ball affine-polynomial
  theorems for `(FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2`.

## Source correspondence

* `main.tex` (`Section 1: Introduction`, `arXiv:2409.04045v1`):
  * Polynomial representation of degree `< q`:
    `Papers.arxiv_2409_04045.existsUnique_poly_natDegree_lt_eval_eq`.
  * Additive functions and linearized polynomials:
    `Papers.arxiv_2409_04045.IsAdditiveFun`,
    `Papers.arxiv_2409_04045.isAdditiveFun_def`,
    `Papers.arxiv_2409_04045.isAdditiveFun_iff`,
    `Papers.arxiv_2409_04045.IsAdditiveFun.map_zero`,
    `Papers.arxiv_2409_04045.IsAdditiveFun.toAddMonoidHom`,
    `Papers.arxiv_2409_04045.IsAdditiveFun.directionSet_eq`,
    `Papers.arxiv_2409_04045.isAdditiveFun_iff_exists_pLinearized_poly`,
    `Papers.arxiv_2409_04045.isAdditiveFun_iff_exists_frobenius_sum`.
  * Affine polynomial functions and direction-set invariance:
    `Papers.arxiv_2409_04045.IsAffinePolyFun`,
    `Papers.arxiv_2409_04045.isAffinePolyFun_def`,
    `Papers.arxiv_2409_04045.isAffinePolyFun_iff`,
    `Papers.arxiv_2409_04045.IsAffinePolyFun.directionSet_eq`,
    `Papers.arxiv_2409_04045.IsAffinePolyFun.exists_poly_natDegree_le`.
  * `\label{res1}` (Carlitz--McConnel):
    `Papers.arxiv_2409_04045.carlitz_mcconnel`.
  * `\label{res2}` (BBBSSz--Ball):
    `Papers.arxiv_2409_04045.bbbssz_ball_affine`,
    `Papers.arxiv_2409_04045.bbbssz_ball_affine_poly`.
-/

@[expose] public section

namespace Papers.arxiv_2409_04045

/-! ### 1. Unique Polynomial Representation -/

section PolynomialRepresentation

/-- Every function `f : F → F` on a finite field `F` is uniquely represented by a polynomial
`P : Polynomial F` of natural degree strictly less than `Nat.card F`. -/
theorem existsUnique_poly_natDegree_lt_eval_eq {F : Type*} [Field F] [Finite F] (f : F → F) :
    ∃! P : Polynomial F, P.natDegree < Nat.card F ∧ ∀ x : F, P.eval x = f x := by
  classical
  let _ := Fintype.ofFinite F
  let P : Polynomial F := Lagrange.interpolate Finset.univ id f
  have hP_deg : P.natDegree < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.natDegree_zero]
      exact Fintype.card_pos
    · rw [Polynomial.natDegree_lt_iff_degree_lt hP0, ← Finset.card_univ]
      exact Lagrange.degree_interpolate_lt f Function.injective_id.injOn
  have hP_eval : ∀ x : F, P.eval x = f x := fun x ↦
    Lagrange.eval_interpolate_at_node f Function.injective_id.injOn (Finset.mem_univ x)
  refine ⟨P, ⟨hP_deg, hP_eval⟩, ?_⟩
  rintro Q ⟨hQ_deg, hQ_eval⟩
  by_contra hQP
  have hsub_ne : Q - P ≠ 0 := sub_ne_zero.mpr hQP
  have hsub_deg : (Q - P).degree < ((Finset.univ : Finset F).card : ℕ) := by
    rw [← Polynomial.natDegree_lt_iff_degree_lt hsub_ne, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    exact (Polynomial.natDegree_sub_le Q P).trans_lt (max_lt hQ_deg hP_deg)
  have hsub_eval : ∀ x ∈ (Finset.univ : Finset F), (Q - P).eval x = 0 := fun x _ ↦ by
    rw [Polynomial.eval_sub, hQ_eval x, hP_eval x, sub_self]
  exact hsub_ne (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
    Finset.univ hsub_deg hsub_eval)

end PolynomialRepresentation

/-! ### 2. Additive and Affine Functions -/

section AdditiveAndAffine

section Field

variable {F : Type*} [Field F]

/-- A function `f : F → F` over a field `F` is additive if `f (a + b) = f a + f b` for all
`a, b : F`. -/
def IsAdditiveFun (f : F → F) : Prop :=
  ∀ a b : F, f (a + b) = f a + f b

/-- Definitional unfolding of `Papers.arxiv_2409_04045.IsAdditiveFun`. -/
theorem isAdditiveFun_def (f : F → F) :
    IsAdditiveFun f = (∀ a b : F, f (a + b) = f a + f b) := rfl

/-- Equivalence characterization of `Papers.arxiv_2409_04045.IsAdditiveFun`. -/
@[simp, grind =]
theorem isAdditiveFun_iff {f : F → F} :
    IsAdditiveFun f ↔ ∀ a b : F, f (a + b) = f a + f b := Iff.rfl

/-- An additive function `f : F → F` sends `0` to `0`. -/
theorem IsAdditiveFun.map_zero {f : F → F} (hf : IsAdditiveFun f) : f 0 = 0 := by
  simpa using (hf 0 0).symm

/-- Package an additive function `f : F → F` as an `AddMonoidHom` `F →+ F`. -/
def IsAdditiveFun.toAddMonoidHom {f : F → F} (hf : IsAdditiveFun f) : F →+ F where
  toFun := f
  map_zero' := hf.map_zero
  map_add' := hf

/-- Definitional unfolding of `IsAdditiveFun.toAddMonoidHom`. -/
theorem IsAdditiveFun.toAddMonoidHom_def {f : F → F} (hf : IsAdditiveFun f) :
    hf.toAddMonoidHom = { toFun := f, map_zero' := hf.map_zero, map_add' := hf } := rfl

/-- Evaluation of `IsAdditiveFun.toAddMonoidHom`. -/
@[simp, grind =]
theorem IsAdditiveFun.toAddMonoidHom_apply {f : F → F} (hf : IsAdditiveFun f) (x : F) :
    hf.toAddMonoidHom x = f x := rfl

/-- An additive function `f : F → F` commutes with negation. -/
theorem IsAdditiveFun.map_neg {f : F → F} (hf : IsAdditiveFun f) (x : F) : f (-x) = -f x :=
  hf.toAddMonoidHom.map_neg x

/-- An additive function `f : F → F` commutes with subtraction. -/
theorem IsAdditiveFun.map_sub {f : F → F} (hf : IsAdditiveFun f) (x y : F) :
    f (x - y) = f x - f y :=
  hf.toAddMonoidHom.map_sub x y

/-- Over any field `F`, the direction set of an additive function `f : F → F` is
`{f x / x | x ≠ 0}`. -/
theorem IsAdditiveFun.directionSet_eq {f : F → F} (hf : IsAdditiveFun f) :
    FiniteField.directionSet f = {d : F | ∃ x : F, x ≠ 0 ∧ f x / x = d} := by
  ext d
  simp only [FiniteField.mem_directionSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨x - y, sub_ne_zero.mpr hxy, by rw [hf.map_sub]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, 0, hx, by rw [hf.map_zero, sub_zero, sub_zero]⟩

/-- A function `f : F → F` over a field `F` is an affine polynomial function if it has the form
`x ↦ g x + α` for an additive function `g : F → F` and a constant `α : F`. -/
def IsAffinePolyFun (f : F → F) : Prop :=
  ∃ (g : F → F) (α : F), IsAdditiveFun g ∧ ∀ x : F, f x = g x + α

/-- Definitional unfolding of `Papers.arxiv_2409_04045.IsAffinePolyFun`. -/
theorem isAffinePolyFun_def (f : F → F) :
    IsAffinePolyFun f =
      (∃ (g : F → F) (α : F), IsAdditiveFun g ∧ ∀ x : F, f x = g x + α) := rfl

/-- Equivalence characterization of `Papers.arxiv_2409_04045.IsAffinePolyFun`. -/
@[simp, grind =]
theorem isAffinePolyFun_iff {f : F → F} :
    IsAffinePolyFun f ↔ ∃ (g : F → F) (α : F), IsAdditiveFun g ∧ ∀ x : F, f x = g x + α :=
  Iff.rfl

/-- Every additive function `f : F → F` is an affine polynomial function. -/
theorem IsAdditiveFun.isAffinePolyFun {f : F → F} (hf : IsAdditiveFun f) :
    IsAffinePolyFun f :=
  ⟨f, 0, hf, fun x ↦ (add_zero (f x)).symm⟩

/-- For an additive function `g : F → F` and constant `α : F`, any affine translate
`f x = g x + α` determines the same direction set as `g`. -/
theorem IsAffinePolyFun.directionSet_eq {f g : F → F} {α : F}
    (hg : IsAdditiveFun g) (hfg : ∀ x : F, f x = g x + α) :
    FiniteField.directionSet f = FiniteField.directionSet g := by
  have hdiv : FiniteField.directionSet f = {d : F | ∃ x : F, x ≠ 0 ∧ g x / x = d} := by
    ext d
    simp only [FiniteField.mem_directionSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
      rw [hfg x, hfg y, add_sub_add_right_eq_sub, hg.map_sub]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, 0, hx, ?_⟩
      rw [hfg x, hfg 0, hg.map_zero, zero_add, add_sub_cancel_right, sub_zero]
  exact hdiv.trans hg.directionSet_eq.symm

end Field

section FiniteField

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F` of characteristic `p = ringChar F`, a function `f : F → F` is
additive if and only if it is represented by a `p`-linearized polynomial `P : Polynomial F` of
degree at most `Nat.card F / p`. -/
theorem isAdditiveFun_iff_exists_pLinearized_poly {f : F → F} :
    IsAdditiveFun f ↔
      ∃ P : Polynomial F, P.IsQLinearized (ringChar F) ∧
        P.natDegree ≤ Nat.card F / ringChar F ∧ ∀ x : F, P.eval x = f x := by
  constructor
  · intro hf
    exact FiniteField.exists_pLinearized_poly_of_addMonoidHom hf.toAddMonoidHom
  · rintro ⟨P, hPlin, _, hPeval⟩ a b
    rw [← hPeval (a + b), ← hPeval a, ← hPeval b]
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have _ : Fact (ringChar F).Prime := ⟨hp⟩
    simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨i, rfl⟩ := hPlin m (Polynomial.mem_support_iff.mp hm)
    rw [add_pow_char_pow, mul_add]

/-- Over a finite field `F` equipped with its prime-field algebra `[Algebra (ZMod (ringChar F)) F]`
of characteristic `p = ringChar F` and degree `n = Module.finrank (ZMod p) F`, a function
`f : F → F` is additive if and only if it is a Frobenius-power linear combination
`x ↦ ∑ i : Fin n, a i * x ^ (p ^ (i : ℕ))`. -/
theorem isAdditiveFun_iff_exists_frobenius_sum [Algebra (ZMod (ringChar F)) F] {f : F → F} :
    IsAdditiveFun f ↔
      ∃ a : Fin (Module.finrank (ZMod (ringChar F)) F) → F,
        ∀ x : F, f x = ∑ i, a i * x ^ (ringChar F ^ (i : ℕ)) := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have _ : Fact (ringChar F).Prime := ⟨hp⟩
  constructor
  · intro hf
    obtain ⟨P, hPlin, hPdeg, hPeval⟩ := isAdditiveFun_iff_exists_pLinearized_poly.mp hf
    let p := ringChar F
    let n := Module.finrank (ZMod (ringChar F)) F
    have hn_pos : 0 < n := Module.finrank_pos
    have hcard : Nat.card F = p ^ n := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), Nat.card_zmod]
    have hcard_div : Nat.card F / p = p ^ (n - 1) := by
      rw [hcard, ← Nat.pow_div hn_pos hp.pos, pow_one]
    have hPdeg' : P.natDegree ≤ p ^ (n - 1) := hcard_div ▸ hPdeg
    refine ⟨fun i ↦ P.coeff (p ^ (i : ℕ)), fun x ↦ ?_⟩
    let Q : Polynomial F :=
      ∑ i : Fin n, Polynomial.C (P.coeff (p ^ (i : ℕ))) * Polynomial.X ^ (p ^ (i : ℕ))
    have hQP : Q = P := by
      ext m
      by_cases hm : ∃ i : Fin n, m = p ^ (i : ℕ)
      · obtain ⟨i, rfl⟩ := hm
        dsimp only [Q]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne : p ^ (j : ℕ) ≠ p ^ (i : ℕ) :=
            fun h ↦ hji (Fin.ext (Nat.pow_right_injective hp.one_lt h))
          simp [hne.symm]
        · intro hnot
          exact absurd (Finset.mem_univ i) hnot
      · have hQm : Q.coeff m = 0 := by
          dsimp only [Q]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : m ≠ p ^ (j : ℕ) := fun h ↦ hm ⟨j, h⟩
          simp [hne]
        have hPm : P.coeff m = 0 := by
          by_contra hc0
          obtain ⟨k, rfl⟩ := hPlin m hc0
          have hk_pow : p ^ k ≤ p ^ (n - 1) :=
            (Polynomial.le_natDegree_of_ne_zero hc0).trans hPdeg'
          have hk_le : k ≤ n - 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hk_pow
          have hk_lt : k < n := by omega
          exact hm ⟨⟨k, hk_lt⟩, rfl⟩
        rw [hQm, hPm]
    have hev : Q.eval x = ∑ i : Fin n, P.coeff (p ^ (i : ℕ)) * x ^ (p ^ (i : ℕ)) := by
      dsimp only [Q]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    calc f x = P.eval x := (hPeval x).symm
      _ = Q.eval x := by rw [hQP]
      _ = ∑ i : Fin n, P.coeff (p ^ (i : ℕ)) * x ^ (p ^ (i : ℕ)) := hev
  · rintro ⟨a, ha⟩ x y
    rw [ha (x + y), ha x, ha y, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_pow_char_pow, mul_add]

/-- Over a finite field `F` of characteristic `p = ringChar F`, every affine polynomial function
`f : F → F` is represented by a polynomial `P : Polynomial F` of degree at most `Nat.card F / p`
whose evaluation map is an affine polynomial function. -/
theorem IsAffinePolyFun.exists_poly_natDegree_le {f : F → F} (hf : IsAffinePolyFun f) :
    ∃ P : Polynomial F, P.natDegree ≤ Nat.card F / ringChar F ∧
      (∀ x : F, P.eval x = f x) ∧ IsAffinePolyFun (fun x ↦ P.eval x) := by
  obtain ⟨g, α, hg, hfg⟩ := hf
  obtain ⟨Q, _, hQdeg, hQeval⟩ := isAdditiveFun_iff_exists_pLinearized_poly.mp hg
  refine ⟨Q + Polynomial.C α, ?_, fun x ↦ ?_, ⟨g, α, hg, fun x ↦ ?_⟩⟩
  · exact (Polynomial.natDegree_add_le Q (Polynomial.C α)).trans
      (by simpa [Polynomial.natDegree_C] using hQdeg)
  · simp [hQeval x, hfg x]
  · simp [hQeval x]

end FiniteField

end AdditiveAndAffine

/-! ### 3. Section 1 Background Results -/

section BackgroundResults

variable {F : Type*} [Field F] [Finite F]

/-- **Carlitz (1960) and McConnel (1963) Theorem**: over a finite field `F` of characteristic
`p = ringChar F`, if `1 < d` divides `Nat.card F - 1` and
`FiniteField.directionSet f ⊆ FiniteField.powSet F d`, then `f x = a + b * x ^ (p ^ k)` for some
`k : ℕ` and `a, b : F`. -/
theorem carlitz_mcconnel {d : ℕ} (hd1 : 1 < d) (hdvd : d ∣ Nat.card F - 1) {f : F → F}
    (hsub : FiniteField.directionSet f ⊆ FiniteField.powSet F d) :
    ∃ (k : ℕ) (a b : F), ∀ x : F, f x = a + b * x ^ (ringChar F ^ k) :=
  FiniteField.exists_const_add_mul_pow_char_of_directionSet_subset_powSet hd1 hdvd hsub

/-- **BBBSSz (1999) and Ball (2003) Direction Theorem**: over a finite field `F`, any function
`f : F → F` satisfying `(FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2` is an affine
polynomial function. -/
theorem bbbssz_ball_affine {f : F → F}
    (hle : (FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2) :
    IsAffinePolyFun f := by
  obtain ⟨L, b, hf⟩ :=
    FiniteField.exists_addMonoidHom_add_const_of_ncard_directionSet_le_div hle
  exact ⟨L, b, fun x y ↦ L.map_add x y, hf⟩

/-- Polynomial-degree form of the BBBSSz--Ball Direction Theorem: over a finite field `F` of
characteristic `p = ringChar F`, if
`(FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2`, then `f x = P.eval x + b` for some
constant `b : F` and a `p`-linearized polynomial `P : Polynomial F` of degree at most
`Nat.card F / p`. -/
theorem bbbssz_ball_affine_poly {f : F → F}
    (hle : (FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2) :
    ∃ (P : Polynomial F) (b : F), P.IsQLinearized (ringChar F) ∧
      P.natDegree ≤ Nat.card F / ringChar F ∧ ∀ x : F, f x = P.eval x + b :=
  FiniteField.exists_linearized_poly_add_const_of_ncard_directionSet_le (by omega)

end BackgroundResults

end Papers.arxiv_2409_04045
