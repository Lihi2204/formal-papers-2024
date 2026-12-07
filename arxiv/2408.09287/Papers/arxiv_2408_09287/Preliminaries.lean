module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Tasbihi, Frank R. Kschischang, "On
   Binary Shadow Codes", arXiv:2408.09287 (v3), https://arxiv.org/abs/2408.09287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.Polynomial.Bivariate
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.Kummer.Extension

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Preliminaries: Affine Varieties, Absolute Irreducibility, and Delsarte–Goethals Parameters

This module formalizes Section 2 (through Theorem 1 and Subsection 2.2) of Amir Tasbihi and
Frank R. Kschischang, *"On Binary Shadow Codes"* (`arXiv:2408.09287v3`):

1. **Affine varieties over finite fields** (Eq. (1)): `affineVariety`, `affineVarietyFinset`,
   and their specialization to single-polynomial hypersurfaces via
   `MvPolynomial.affineHypersurfaceZeroFinset` and `MvPolynomial.affineHypersurfaceCard`.
2. **Example 1** (Subsection 2.1): Over $\mathbb{F}_3$ (`ZMod 3`), $P(x, y) = x^2 + y$ is
   absolutely irreducible (`isAbsolutelyIrreducible_example1PolyP`), whereas
   $G(x, y) = x^2 + y^2$ is irreducible in $\mathbb{F}_3[x, y]$ (`irreducible_example1PolyG`),
   factors as $(x - \alpha^2 y)(x + \alpha^2 y)$ over $\mathbb{F}_9$ for every primitive element
   $\alpha \in \mathbb{F}_9^\times$ (`example1PolyG_factorization_gf9`), and is not absolutely
   irreducible (`not_isAbsolutelyIrreducible_example1PolyG`).
3. **Lemma 1 (`lem:distinct roots`)**: Any irreducible polynomial in $\mathbb{F}_q[x]$ is separable
   and has distinct roots in $\overline{\mathbb{F}}_q$, distinct monic (or non-associate)
   irreducible polynomials in $\mathbb{F}_q[x]$ have no common root in $\overline{\mathbb{F}}_q$
   (with non-monic associate counterexample `counterexample_lem_distinct_roots_non_monic`), and a
   product $\gamma \prod_{i \in s} P_i(x)$ of pairwise distinct monic irreducible polynomials has
   exactly $\sum_{i \in s} \deg(P_i)$ distinct roots in $\overline{\mathbb{F}}_q$.
4. **Theorem 1 (`thm:absolute irreducibility`)**: For any finite field $\mathbb{F}_q$, any nonempty
   finite family of pairwise distinct monic irreducible polynomials $P_1, \dots, P_m \in
   \mathbb{F}_q[x]$, and any $\gamma \in \mathbb{F}_q^\times$, the bivariate polynomial
   $Q(x, y) = y^2 - \gamma \prod_{i=1}^m P_i(x)$ is absolutely irreducible.
5. **Delsarte–Goethals code parameters** (Subsection 2.2): Block length $2^{2t+2}$, codebook size
   $2^{(2t+1)(t-d+2)+2t+3}$, minimum Hamming distance $2^{2t+1} - 2^{2t+1-d}$, and relative
   distance $\frac{1}{2} - \frac{1}{2^{d+1}}$ for $DG(m, d)$ with $m = 2t + 2 \ge 4$ and
   $1 \le d \le t + 1$.

## Source correspondence
- Section 1 Eq. (1) (`main.tex` lines 91–98), Subsection 2.1 (`main.tex` lines 108–170: Example 1,
  Lemma 1 `lem:distinct roots`, Theorem 1 `thm:absolute irreducibility`), and Subsection 2.2
  (`main.tex` lines 211–226), `arXiv:2408.09287v3`.

## Formalization Notes
- In Lemma 1 (`lem:distinct roots`, `main.tex` lines 134–135), the second sentence omits the word
  *monic* (or non-associate): over $\mathbb{F}_q$ with $q \ge 3$, scalar-multiple irreducible
  polynomials such as $x$ and $2x$ in $\mathbb{F}_3[x]$ are distinct yet share the root
  $0 \in \overline{\mathbb{F}}_3$ (`counterexample_lem_distinct_roots_non_monic`). Both the monic
  statement (`lem_distinct_roots_disjoint`, matching Theorem 1's monic hypothesis) and the
  up-to-associates statement (`lem_distinct_roots_disjoint_of_not_associated`) are proved here;
  see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators Polynomial.Bivariate

namespace Papers.arxiv_2408_09287

/-! ### 1. Affine varieties over finite fields (Equation (1)) -/

/-- The affine variety $\mathcal{V}_q(S) = \{\beta \in F^\sigma : \forall P \in S,\ P(\beta) = 0\}$
cut out by a set $S$ of multivariate polynomials over $F$ (Eq. (1)). -/
def affineVariety {F σ : Type*} [CommSemiring F] (S : Set (MvPolynomial σ F)) : Set (σ → F) :=
  {β : σ → F | ∀ P ∈ S, MvPolynomial.eval β P = 0}

theorem affineVariety_def {F σ : Type*} [CommSemiring F] (S : Set (MvPolynomial σ F)) :
    affineVariety S = {β : σ → F | ∀ P ∈ S, MvPolynomial.eval β P = 0} := by rfl

@[simp]
theorem mem_affineVariety_iff {F σ : Type*} [CommSemiring F] {S : Set (MvPolynomial σ F)}
    {β : σ → F} :
    β ∈ affineVariety S ↔ ∀ P ∈ S, MvPolynomial.eval β P = 0 := by rfl

/-- Finite-set version of the affine variety $\mathcal{V}_q(S) \subseteq F^\sigma$ over a finite
field $F$ (Eq. (1)). -/
def affineVarietyFinset {F σ : Type*} [Field F] [Fintype F] [Fintype σ] [DecidableEq F]
    [DecidableEq σ] (S : Finset (MvPolynomial σ F)) : Finset (σ → F) :=
  Finset.univ.filter fun β : σ → F ↦ ∀ P ∈ S, MvPolynomial.eval β P = 0

theorem affineVarietyFinset_def {F σ : Type*} [Field F] [Fintype F] [Fintype σ] [DecidableEq F]
    [DecidableEq σ] (S : Finset (MvPolynomial σ F)) :
    affineVarietyFinset S =
      Finset.univ.filter fun β : σ → F ↦ ∀ P ∈ S, MvPolynomial.eval β P = 0 := by rfl

@[simp]
theorem mem_affineVarietyFinset_iff {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    [DecidableEq F] [DecidableEq σ] {S : Finset (MvPolynomial σ F)} {β : σ → F} :
    β ∈ affineVarietyFinset S ↔ ∀ P ∈ S, MvPolynomial.eval β P = 0 := by
  simp [affineVarietyFinset]

@[simp]
theorem coe_affineVarietyFinset {F σ : Type*} [Field F] [Fintype F] [Fintype σ] [DecidableEq F]
    [DecidableEq σ] (S : Finset (MvPolynomial σ F)) :
    (affineVarietyFinset S : Set (σ → F)) = affineVariety (S : Set (MvPolynomial σ F)) := by
  ext β; simp [affineVariety]

/-- For a single polynomial $P \in F[X_\sigma]$, `affineVarietyFinset {P}` coincides with the
canonical hypersurface zero locus `MvPolynomial.affineHypersurfaceZeroFinset F P`. -/
@[simp]
theorem affineVarietyFinset_singleton {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    [DecidableEq F] [DecidableEq σ] (P : MvPolynomial σ F) :
    affineVarietyFinset ({P} : Finset (MvPolynomial σ F)) =
      MvPolynomial.affineHypersurfaceZeroFinset F P := by
  ext β
  simp [MvPolynomial.mem_affineHypersurfaceZeroFinset_iff]

/-- The cardinality $|\mathcal{V}_q(P)|$ of a single-polynomial affine variety equals
`MvPolynomial.affineHypersurfaceCard F P`. -/
theorem card_affineVarietyFinset_singleton {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    [DecidableEq F] [DecidableEq σ] (P : MvPolynomial σ F) :
    (affineVarietyFinset ({P} : Finset (MvPolynomial σ F))).card =
      MvPolynomial.affineHypersurfaceCard F P := by
  rw [affineVarietyFinset_singleton, MvPolynomial.affineHypersurfaceCard_eq_card_zeroFinset]

/-! ### 2. Bivariate Kummer polynomials $y^k - P(x)$ and bridge to `R[X][Y]` -/

/-- The bivariate polynomial $R(x, y) = y^k - P(x) \in R[X_0, X_1]$ where $X_0 = x$ and $X_1 = y$
(Eqs. in Theorem 1 and Theorem 2). -/
def kummerBivariate {R : Type*} [CommRing R] (k : ℕ) (P : R[X]) : MvPolynomial (Fin 2) R :=
  (MvPolynomial.X 1) ^ k - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) P

theorem kummerBivariate_def {R : Type*} [CommRing R] (k : ℕ) (P : R[X]) :
    kummerBivariate k P =
      (MvPolynomial.X 1) ^ k - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) P := by
  rfl

@[simp]
theorem eval_kummerBivariate {R : Type*} [CommRing R] (k : ℕ) (P : R[X]) (v : Fin 2 → R) :
    MvPolynomial.eval v (kummerBivariate k P) = (v 1) ^ k - P.eval (v 0) := by
  rw [kummerBivariate_def, map_sub, map_pow, MvPolynomial.eval_X]
  congr 1
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

@[simp]
theorem aeval_kummerBivariate {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (k : ℕ) (P : R[X]) (x y : S) :
    MvPolynomial.aeval ![x, y] (kummerBivariate k P) = y ^ k - Polynomial.aeval x P := by
  rw [kummerBivariate_def, map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 1
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

@[simp]
theorem map_kummerBivariate {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) (P : R[X]) :
    (kummerBivariate k P).map f = kummerBivariate k (P.map f) := by
  rw [kummerBivariate_def, kummerBivariate_def, map_sub, map_pow, MvPolynomial.map_X]
  congr 1
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

/-- Under `Polynomial.Bivariate.equivMvPolynomial`, `Y ^ k - C P` in `R[X][Y]` corresponds to
`kummerBivariate k P` in `MvPolynomial (Fin 2) R`. -/
theorem equivMvPolynomial_Y_pow_sub_C {R : Type*} [CommRing R] (k : ℕ) (P : R[X]) :
    Polynomial.Bivariate.equivMvPolynomial R (Y ^ k - Polynomial.C P) = kummerBivariate k P := by
  rw [map_sub, map_pow, Bivariate.equivMvPolynomial_X, kummerBivariate_def]
  congr 1
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

@[simp]
theorem equivMvPolynomial_symm_kummerBivariate {R : Type*} [CommRing R] (k : ℕ) (P : R[X]) :
    (Polynomial.Bivariate.equivMvPolynomial R).symm (kummerBivariate k P) =
      Y ^ k - Polynomial.C P := by
  rw [← equivMvPolynomial_Y_pow_sub_C, AlgEquiv.symm_apply_apply]

/-- A monic polynomial `Φ ∈ K[X][Y]` over a field `K` is irreducible in `K[X][Y]` if and only if its
image in `(RatFunc K)[Y]` is irreducible. -/
private theorem irreducible_bivariate_iff_ratFunc {K : Type*} [Field K] {Φ : K[X][Y]}
    (hmon : Φ.Monic) :
    Irreducible Φ ↔ Irreducible (Φ.map (algebraMap K[X] (RatFunc K))) :=
  hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map

/-- For `k ≥ 1`, `kummerBivariate k P` is irreducible over a field `K` if and only if
`X ^ k - C (algebraMap K[X] (RatFunc K) P)` is irreducible in `(RatFunc K)[X]`. -/
theorem irreducible_kummerBivariate_iff_ratFunc {K : Type*} [Field K] {k : ℕ} (hk : 0 < k)
    (P : K[X]) :
    Irreducible (kummerBivariate k P) ↔
      Irreducible (X ^ k - C (algebraMap K[X] (RatFunc K) P) : (RatFunc K)[X]) := by
  have heq : Irreducible (kummerBivariate k P) ↔
      Irreducible (Y ^ k - Polynomial.C P : K[X][Y]) := by
    rw [← equivMvPolynomial_Y_pow_sub_C]
    exact MulEquiv.irreducible_iff
      (Polynomial.Bivariate.equivMvPolynomial K).toRingEquiv.toMulEquiv
  rw [heq, irreducible_bivariate_iff_ratFunc (monic_X_pow_sub_C P hk.ne')]
  simp

/-! ### 3. Subsection 2.1, Example 1 ($x^2 + y$ and $x^2 + y^2$ over $\mathbb{F}_3$) -/

/-- The polynomial $P(x, y) = x^2 + y \in \mathbb{F}_3[x, y]$ from Example 1. -/
def example1PolyP : MvPolynomial (Fin 2) (ZMod 3) :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1

theorem example1PolyP_def :
    example1PolyP = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 := by rfl

/-- Example 1 (first claim): $P(x, y) = x^2 + y \in \mathbb{F}_3[x, y]$ is absolutely
irreducible. -/
theorem isAbsolutelyIrreducible_example1PolyP : example1PolyP.IsAbsolutelyIrreducible := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff]
  have hrew : example1PolyP.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) =
      kummerBivariate 1 (-(X ^ 2) : (AlgebraicClosure (ZMod 3))[X]) := by
    rw [example1PolyP, map_add, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
      kummerBivariate_def, pow_one, map_neg, map_pow, aeval_X]
    ring
  rw [hrew, irreducible_kummerBivariate_iff_ratFunc Nat.one_pos, pow_one]
  exact irreducible_X_sub_C (algebraMap (AlgebraicClosure (ZMod 3))[X]
    (RatFunc (AlgebraicClosure (ZMod 3))) (-(X ^ 2)))

/-- The polynomial $G(x, y) = x^2 + y^2 \in \mathbb{F}_3[x, y]$ from Example 1. -/
def example1PolyG : MvPolynomial (Fin 2) (ZMod 3) :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

theorem example1PolyG_def :
    example1PolyG = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by rfl

/-- Example 1 (second claim): $G(x, y) = x^2 + y^2 \in \mathbb{F}_3[x, y]$ is irreducible over
$\mathbb{F}_3$. -/
theorem irreducible_example1PolyG : Irreducible example1PolyG := by
  have hrew : example1PolyG = kummerBivariate 2 (-(X ^ 2) : (ZMod 3)[X]) := by
    rw [example1PolyG, kummerBivariate_def, map_neg, map_pow, aeval_X]
    ring
  rw [hrew, irreducible_kummerBivariate_iff_ratFunc (by decide : 0 < 2)]
  set u : RatFunc (ZMod 3) := algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (-(X ^ 2))
  have hmon_u : (X ^ 2 - C u : (RatFunc (ZMod 3))[X]).Monic :=
    monic_X_pow_sub_C u (by decide : (2 : ℕ) ≠ 0)
  have hdeg_u : (X ^ 2 - C u : (RatFunc (ZMod 3))[X]).natDegree = 2 :=
    natDegree_X_pow_sub_C (n := 2) (a := u)
  refine (Monic.irreducible_iff_natDegree' hmon_u).mpr ⟨fun h1 ↦ by
    have := congrArg natDegree h1
    rw [hdeg_u, natDegree_one] at this
    exact absurd this (by decide), ?_⟩
  intro f g hfm hgm hfg hdeg
  rw [hdeg_u, Finset.mem_Ioc] at hdeg
  have hg_deg : g.natDegree = 1 := by omega
  have hg_eq : g = X - C (-g.coeff 0) := by
    ext (_ | _ | n)
    · simp
    · rw [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero,
        show 0 + 1 = g.natDegree from hg_deg.symm, hgm.coeff_natDegree]
    · rw [coeff_sub, coeff_X_of_ne_one (by omega), coeff_C_succ, sub_self,
        coeff_eq_zero_of_natDegree_lt (by omega)]
  have hdvd : g ∣ X ^ 2 - C u := ⟨f, by rw [← hfg, mul_comm]⟩
  rw [hg_eq, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hdvd
  set r : RatFunc (ZMod 3) := -g.coeff 0
  have hX0 : (RatFunc.X : RatFunc (ZMod 3)) ≠ 0 := RatFunc.X_ne_zero
  have hu_eq : u = -(RatFunc.X ^ 2) := by
    simp [u, map_neg, map_pow, RatFunc.algebraMap_X]
  have hq_sq : (r / RatFunc.X) ^ 2 = -1 := by
    rw [div_pow, hdvd, hu_eq, neg_div_self (pow_ne_zero 2 hX0)]
  have h_int : IsIntegral (ZMod 3)[X] (r / RatFunc.X) :=
    ⟨X ^ 2 + 1, (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; decide), by
      rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, hq_sq, neg_add_cancel]⟩
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_int
  have hA_sq : A ^ 2 = -1 := (RatFunc.algebraMap_injective (ZMod 3)) (by
    rw [map_pow, hA, hq_sq, map_neg, map_one])
  have hA0 : (A.eval 0) ^ 2 = -1 := by
    have := congrArg (Polynomial.eval 0) hA_sq
    simpa using this
  generalize A.eval 0 = c at hA0
  revert c
  decide

/-- Example 1 ($\mathbb{F}_9$ primitive-element factorization, `main.tex` lines 124–125): for every
primitive element $\alpha$ of $\mathbb{F}_9$ (`GaloisField 3 2`), $G(x, y) = x^2 + y^2$ factors as
$(x - \alpha^2 y)(x + \alpha^2 y)$ in $\mathbb{F}_9[x, y]$. -/
theorem example1PolyG_factorization_gf9 {α : (GaloisField 3 2)ˣ}
    (hα : ∀ u : (GaloisField 3 2)ˣ, u ∈ Subgroup.zpowers α) :
    example1PolyG.map (algebraMap (ZMod 3) (GaloisField 3 2)) =
      (MvPolynomial.X 0 - MvPolynomial.C ((α : GaloisField 3 2) ^ 2) * MvPolynomial.X 1) *
        (MvPolynomial.X 0 + MvPolynomial.C ((α : GaloisField 3 2) ^ 2) * MvPolynomial.X 1) := by
  classical
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard_F : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card]
    simpa using GaloisField.card 3 2 (by decide)
  have hcard_U : Fintype.card (GaloisField 3 2)ˣ = 8 := by
    rw [Fintype.card_units, hcard_F]
  have hpow8 : α ^ 8 = 1 := hcard_U ▸ pow_card_eq_one
  have hpow4_ne1 : α ^ 4 ≠ 1 := by
    intro h4
    have hsub : (Finset.univ : Finset (GaloisField 3 2)ˣ) ⊆
        (Finset.range 4).image (fun k : ℕ ↦ α ^ k) := by
      intro u _
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hα u)
      have hmod : z = 4 * (z / 4) + z % 4 := by omega
      have hrem_nn : 0 ≤ z % 4 := Int.emod_nonneg z (by decide)
      have hrem_lt : z % 4 < 4 := Int.emod_lt_of_pos z (by decide)
      set r : ℕ := (z % 4).toNat
      have hr_lt : r < 4 := by omega
      have hr_eq : (r : ℤ) = z % 4 := Int.toNat_of_nonneg hrem_nn
      rw [mem_image]
      refine ⟨r, mem_range.mpr hr_lt, ?_⟩
      rw [hmod, zpow_add, zpow_mul, zpow_ofNat, h4, one_zpow, one_mul,
        ← hr_eq, zpow_natCast]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_image_le)
    rw [Finset.card_univ, hcard_U, Finset.card_range] at hle
    omega
  have hα4_sq : ((α : GaloisField 3 2) ^ 4) ^ 2 = 1 := by
    have hval := congrArg (fun u : (GaloisField 3 2)ˣ ↦ (u : GaloisField 3 2)) hpow8
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
    calc ((α : GaloisField 3 2) ^ 4) ^ 2 = (α : GaloisField 3 2) ^ 8 := by ring
      _ = 1 := hval
  have hα4_ne1 : (α : GaloisField 3 2) ^ 4 ≠ 1 := fun h1 ↦
    hpow4_ne1 (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1))
  have hα4_eq : (α : GaloisField 3 2) ^ 4 = -1 :=
    (sq_eq_one_iff.mp hα4_sq).resolve_left hα4_ne1
  rw [example1PolyG_def, map_add, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X]
  calc (MvPolynomial.X 0 : MvPolynomial (Fin 2) (GaloisField 3 2)) ^ 2 + MvPolynomial.X 1 ^ 2
      = MvPolynomial.X 0 ^ 2 - MvPolynomial.C (-1 : GaloisField 3 2) * MvPolynomial.X 1 ^ 2 := by
        rw [map_neg, map_one]; ring
    _ = MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C (((α : GaloisField 3 2) ^ 2) ^ 2) * MvPolynomial.X 1 ^ 2 := by
        rw [← hα4_eq]; congr 3; ring
    _ = (MvPolynomial.X 0 - MvPolynomial.C ((α : GaloisField 3 2) ^ 2) * MvPolynomial.X 1) *
          (MvPolynomial.X 0 + MvPolynomial.C ((α : GaloisField 3 2) ^ 2) * MvPolynomial.X 1) := by
        rw [map_pow]; ring

/-- Example 1 (existence of primitive $\alpha \in \mathbb{F}_9^\times$ giving the factorization):
there exists a primitive element $\alpha$ of $\mathbb{F}_9$ witnessing
$G(x, y) = (x - \alpha^2 y)(x + \alpha^2 y)$. -/
theorem exists_primitive_gf9_factorization :
    ∃ α : (GaloisField 3 2)ˣ, (∀ u : (GaloisField 3 2)ˣ, u ∈ Subgroup.zpowers α) ∧
      example1PolyG.map (algebraMap (ZMod 3) (GaloisField 3 2)) =
        (MvPolynomial.X 0 - MvPolynomial.C ((α : GaloisField 3 2) ^ 2) * MvPolynomial.X 1) *
          (MvPolynomial.X 0 + MvPolynomial.C ((α : GaloisField 3 2) ^ 2) * MvPolynomial.X 1) := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
  exact ⟨α, hα, example1PolyG_factorization_gf9 hα⟩

/-- Example 1 (third claim): $G(x, y) = x^2 + y^2 \in \mathbb{F}_3[x, y]$ is *not* absolutely
irreducible, because it splits as $(y - i x)(y + i x)$ over $\overline{\mathbb{F}}_3$. -/
theorem not_isAbsolutelyIrreducible_example1PolyG :
    ¬ example1PolyG.IsAbsolutelyIrreducible := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff]
  have hrew : example1PolyG.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) =
      kummerBivariate 2 (-(X ^ 2) : (AlgebraicClosure (ZMod 3))[X]) := by
    rw [example1PolyG, map_add, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
      kummerBivariate_def, map_neg, map_pow, aeval_X]
    ring
  rw [hrew, irreducible_kummerBivariate_iff_ratFunc (by decide : 0 < 2)]
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod 3))
    (by decide : 0 < 2)
  set a : RatFunc (AlgebraicClosure (ZMod 3)) :=
    algebraMap (AlgebraicClosure (ZMod 3))[X] (RatFunc (AlgebraicClosure (ZMod 3)))
      (C i * X)
  have ha_sq : a ^ 2 =
      algebraMap (AlgebraicClosure (ZMod 3))[X] (RatFunc (AlgebraicClosure (ZMod 3)))
        (-(X ^ 2)) := by
    dsimp only [a]
    rw [← map_pow, mul_pow, ← C_pow, hi, map_neg, map_one, neg_one_mul]
  rw [← ha_sq, show (X ^ 2 - C (a ^ 2) : (RatFunc (AlgebraicClosure (ZMod 3)))[X]) =
      (X - C a) * (X - C (-a)) by rw [map_pow, map_neg]; ring]
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact not_isUnit_X_sub_C a hu
  · exact not_isUnit_X_sub_C (-a) hu

/-! ### 4. Lemma 1 (`lem:distinct roots`) and Theorem 1 (`thm:absolute irreducibility`) -/

/-- **Lemma 1, Part 1 (`lem:distinct roots`)**: Any irreducible polynomial in $\mathbb{F}_q[x]$ over
a finite field $\mathbb{F}_q$ is separable and has distinct roots in $\overline{\mathbb{F}}_q$
(`nodup_roots`), with exactly $\deg(P)$ distinct roots in $\overline{\mathbb{F}}_q$. -/
theorem lem_distinct_roots_single {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : Irreducible P) :
    (P.map (algebraMap F (AlgebraicClosure F))).Separable ∧
      (P.map (algebraMap F (AlgebraicClosure F))).roots.Nodup ∧
      (P.map (algebraMap F (AlgebraicClosure F))).roots.card = P.natDegree := by
  have hsep : (P.map (algebraMap F (AlgebraicClosure F))).Separable :=
    (PerfectField.separable_of_irreducible hP).map
  have hnodup : (P.map (algebraMap F (AlgebraicClosure F))).roots.Nodup :=
    nodup_roots hsep
  have hsp : (P.map (algebraMap F (AlgebraicClosure F))).Splits :=
    IsAlgClosed.splits _
  have hcard : (P.map (algebraMap F (AlgebraicClosure F))).roots.card = P.natDegree := by
    rw [← hsp.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap F (AlgebraicClosure F)).injective]
  exact ⟨hsep, hnodup, hcard⟩

/-- **Lemma 1, Part 2 (`lem:distinct roots`)**: Any two distinct monic irreducible polynomials
$P_1, P_2 \in \mathbb{F}_q[x]$ are coprime and share no common root in $\overline{\mathbb{F}}_q$. -/
theorem lem_distinct_roots_disjoint {F : Type*} [Field F] {P₁ P₂ : F[X]}
    (hm₁ : P₁.Monic) (hm₂ : P₂.Monic) (hi₁ : Irreducible P₁) (hi₂ : Irreducible P₂)
    (hne : P₁ ≠ P₂) (α : AlgebraicClosure F) :
    ¬ (Polynomial.aeval α P₁ = 0 ∧ Polynomial.aeval α P₂ = 0) := by
  rintro ⟨hα₁, hα₂⟩
  have hndvd : ¬ P₁ ∣ P₂ := fun hdvd ↦
    hne (eq_of_monic_of_associated hm₁ hm₂ (hi₁.associated_of_dvd hi₂ hdvd))
  obtain ⟨u, v, huv⟩ := (hi₁.coprime_iff_not_dvd).mpr hndvd
  have hev := congrArg (Polynomial.aeval α) huv
  simp [hα₁, hα₂] at hev

/-- **Lemma 1, Part 2 (up to associates)**: Any two non-associate irreducible polynomials
$P_1, P_2 \in F[x]$ share no common root in $\overline{F}$. -/
theorem lem_distinct_roots_disjoint_of_not_associated {F : Type*} [Field F] {P₁ P₂ : F[X]}
    (hi₁ : Irreducible P₁) (hi₂ : Irreducible P₂) (hnass : ¬ Associated P₁ P₂)
    (α : AlgebraicClosure F) :
    ¬ (Polynomial.aeval α P₁ = 0 ∧ Polynomial.aeval α P₂ = 0) := by
  rintro ⟨hα₁, hα₂⟩
  have hndvd : ¬ P₁ ∣ P₂ := fun hdvd ↦ hnass (hi₁.associated_of_dvd hi₂ hdvd)
  obtain ⟨u, v, huv⟩ := (hi₁.coprime_iff_not_dvd).mpr hndvd
  have hev := congrArg (Polynomial.aeval α) huv
  simp [hα₁, hα₂] at hev

/-- Counterexample showing why `Monic` (or `¬ Associated P₁ P₂`) is needed in the second sentence
of Lemma 1 (`main.tex` lines 134–135): over $\mathbb{F}_3$, $P_1(x) = x$ and $P_2(x) = 2x$ are
distinct irreducible polynomials ($P_1 \ne P_2$), yet both vanish at $0 \in \overline{\mathbb{F}}_3$
(see `README.md#formalization-notes`). -/
theorem counterexample_lem_distinct_roots_non_monic :
    let P₁ : (ZMod 3)[X] := X
    let P₂ : (ZMod 3)[X] := C 2 * X
    Irreducible P₁ ∧ Irreducible P₂ ∧ P₁ ≠ P₂ ∧
      Polynomial.aeval (0 : AlgebraicClosure (ZMod 3)) P₁ = 0 ∧
      Polynomial.aeval (0 : AlgebraicClosure (ZMod 3)) P₂ = 0 := by
  intro P₁ P₂
  have hu2 : IsUnit (C (2 : ZMod 3)) :=
    (Units.mk0 (2 : ZMod 3) (by decide)).isUnit.map C
  have hass : Associated P₁ P₂ := ⟨hu2.unit, by
    dsimp only [P₁, P₂]
    rw [IsUnit.unit_spec]
    ring⟩
  have hi₁ : Irreducible P₁ := irreducible_X
  have hi₂ : Irreducible P₂ := (Associated.irreducible_iff hass).mp hi₁
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have hc := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 1) h
    simp only [P₁, P₂, coeff_X_one, coeff_C_mul, mul_one] at hc
    revert hc; decide
  exact ⟨hi₁, hi₂, hne, by simp [P₁], by simp [P₂]⟩

/-- Pairwise distinct monic irreducible polynomials have a separable product. -/
theorem separable_prod_of_monic_irreducible {F ι : Type*} [Field F] [Finite F]
    {s : Finset ι} {P : ι → F[X]} (hmon : ∀ i ∈ s, (P i).Monic)
    (hirr : ∀ i ∈ s, Irreducible (P i)) (hinj : Set.InjOn P s) :
    (∏ i ∈ s, P i).Separable := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [separable_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hmon_a : (P a).Monic := hmon a (mem_insert_self a t)
    have hirr_a : Irreducible (P a) := hirr a (mem_insert_self a t)
    have hmon_t : ∀ i ∈ t, (P i).Monic := fun i hi ↦ hmon i (mem_insert_of_mem hi)
    have hirr_t : ∀ i ∈ t, Irreducible (P i) := fun i hi ↦ hirr i (mem_insert_of_mem hi)
    have hinj_t : Set.InjOn P t := hinj.mono (subset_insert a t)
    have hcop : IsCoprime (P a) (∏ i ∈ t, P i) := by
      refine IsCoprime.prod_right fun i hi ↦ (hirr_a.coprime_iff_not_dvd).mpr fun hdvd ↦ ha ?_
      have heq : P a = P i :=
        eq_of_monic_of_associated hmon_a (hmon_t i hi)
          (hirr_a.associated_of_dvd (hirr_t i hi) hdvd)
      exact hinj (mem_insert_self a t) (mem_insert_of_mem hi) heq ▸ hi
    exact (PerfectField.separable_of_irreducible hirr_a).mul (ih hmon_t hirr_t hinj_t) hcop

private theorem separable_C_mul_of_ne_zero {F : Type*} [Field F] {f : F[X]} {γ : F}
    (hγ : γ ≠ 0) (hf : f.Separable) : (C γ * f).Separable := by
  have hcop : IsCoprime (C γ) f :=
    ⟨C γ⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hγ, map_one, zero_mul, add_zero]⟩
  exact ((separable_C γ).mpr hγ.isUnit).mul hf hcop

/-- **Lemma 1, Product Form (`lem:distinct roots`)**: For pairwise distinct monic irreducible
polynomials $\{P_i\}_{i \in s}$ in $\mathbb{F}_q[x]$ and $\gamma \in \mathbb{F}_q^\times$, the
polynomial $\gamma \prod_{i \in s} P_i(x)$ is separable and has $\sum_{i \in s} \deg(P_i)$
distinct roots in $\overline{\mathbb{F}}_q$. -/
theorem lem_distinct_roots_prod_card {F ι : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)] {s : Finset ι} {P : ι → F[X]}
    (hmon : ∀ i ∈ s, (P i).Monic) (hirr : ∀ i ∈ s, Irreducible (P i))
    (hinj : Set.InjOn P s) {γ : F} (hγ : γ ≠ 0) :
    ((C γ * ∏ i ∈ s, P i).map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card =
      ∑ i ∈ s, (P i).natDegree := by
  set f := C γ * ∏ i ∈ s, P i
  have hsep_f : f.Separable :=
    separable_C_mul_of_ne_zero hγ (separable_prod_of_monic_irreducible hmon hirr hinj)
  have hsep_map : (f.map (algebraMap F (AlgebraicClosure F))).Separable := hsep_f.map
  have hsp : (f.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep_map), ← hsp.natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (algebraMap F (AlgebraicClosure F)).injective,
    natDegree_C_mul hγ, natDegree_prod_of_monic s P hmon]

/-- **Theorem 1 (`thm:absolute irreducibility`)**: For any finite field $\mathbb{F}_q$, any nonempty
finite family of pairwise distinct monic irreducible polynomials $P_1, \dots, P_m \in
\mathbb{F}_q[x]$, and any $\gamma \in \mathbb{F}_q^\times$, the polynomial
$Q(x, y) = y^2 - \gamma \prod_{i=1}^m P_i(x)$ is absolutely irreducible. -/
theorem thm_absolute_irreducibility {F ι : Type*} [Field F] [Finite F]
    {s : Finset ι} (hs : s.Nonempty) {P : ι → F[X]}
    (hmon : ∀ i ∈ s, (P i).Monic) (hirr : ∀ i ∈ s, Irreducible (P i))
    (hinj : Set.InjOn P s) {γ : F} (hγ : γ ≠ 0) :
    (kummerBivariate 2 (C γ * ∏ i ∈ s, P i)).IsAbsolutelyIrreducible := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff, map_kummerBivariate,
    irreducible_kummerBivariate_iff_ratFunc (by decide : 0 < 2)]
  set K := AlgebraicClosure F
  set f : F[X] := C γ * ∏ i ∈ s, P i
  set fK : K[X] := f.map (algebraMap F K)
  have hsep : fK.Separable :=
    (separable_C_mul_of_ne_zero hγ (separable_prod_of_monic_irreducible hmon hirr hinj)).map
  have hsqf : Squarefree fK := hsep.squarefree
  have hdeg_pos : 0 < fK.natDegree := by
    have hf_deg : f.natDegree = ∑ i ∈ s, (P i).natDegree := by
      dsimp only [f]
      rw [natDegree_C_mul hγ, natDegree_prod_of_monic s P hmon]
    rw [natDegree_map_eq_of_injective (algebraMap F K).injective, hf_deg]
    obtain ⟨i₀, hi₀⟩ := hs
    exact lt_of_lt_of_le
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hirr i₀ hi₀)))
      (Finset.single_le_sum (f := fun i ↦ (P i).natDegree) (fun _ _ ↦ Nat.zero_le _) hi₀)
  obtain ⟨q, hq, hqdvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos fK hdeg_pos) hsqf.ne_zero
  set Pq := Place.adicOfIrreducible hq
  have hord : Pq.ord (algebraMap K[X] (RatFunc K) fK) = 1 := by
    rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hsqf, ite_eq_left hqdvd]
  exact Pq.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one (by decide : 2 ≠ 0)
    (by rw [Valuation.ord_def, ← Place.ord_def, hord]; rfl)

/-! ### 5. Subsection 2.2: Delsarte–Goethals Code Parameters -/

/-- Block length $n = 2^{2t+2}$ of the Delsarte–Goethals code $DG(m, d)$ with $m = 2t + 2$. -/
def dgLength (t : ℕ) : ℕ :=
  2 ^ (2 * t + 2)

theorem dgLength_def (t : ℕ) : dgLength t = 2 ^ (2 * t + 2) := by rfl

/-- Base-2 logarithm $(2t + 1)(t - d + 2) + 2t + 3$ of the codebook size of $DG(2t + 2, d)$. -/
def dgLogSize (t d : ℕ) : ℕ :=
  (2 * t + 1) * (t + 2 - d) + 2 * t + 3

theorem dgLogSize_def (t d : ℕ) :
    dgLogSize t d = (2 * t + 1) * (t + 2 - d) + 2 * t + 3 := by rfl

/-- Signed-integer formula `(2t + 1)(t - d + 2) + 2t + 3` for `dgLogSize t d` when `d ≤ t + 2`
(in particular for $1 \le d \le t + 1$, guarding `ℕ` subtraction; Subsection 2.2, line 219). -/
theorem dgLogSize_cast_int {t d : ℕ} (hd : d ≤ t + 2) :
    (dgLogSize t d : ℤ) = (2 * (t : ℤ) + 1) * ((t : ℤ) - (d : ℤ) + 2) + 2 * (t : ℤ) + 3 := by
  rw [dgLogSize_def]
  push_cast [hd]
  ring

/-- Codebook size $|DG(2t + 2, d)| = 2^{(2t+1)(t-d+2)+2t+3}$ of the Delsarte–Goethals code. -/
def dgSize (t d : ℕ) : ℕ :=
  2 ^ dgLogSize t d

theorem dgSize_def (t d : ℕ) : dgSize t d = 2 ^ dgLogSize t d := by rfl

/-- Minimum Hamming distance $2^{2t+1} - 2^{2t+1-d}$ of the Delsarte–Goethals code
$DG(2t + 2, d)$. -/
def dgMinDist (t d : ℕ) : ℕ :=
  2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - d)

theorem dgMinDist_def (t d : ℕ) :
    dgMinDist t d = 2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - d) := by rfl

/-- Relative minimum distance $\delta_{DG}(t, d) = \frac{1}{2} - \frac{1}{2^{d+1}}$ of
$DG(2t + 2, d)$ for $1 \le d \le t + 1$ (Subsection 2.2 and Appendix A, line 706). -/
theorem dgMinDist_div_dgLength (t d : ℕ) (hd : d ≤ 2 * t + 1) :
    (dgMinDist t d : ℝ) / (dgLength t : ℝ) = 1 / 2 - 1 / (2 : ℝ) ^ (d + 1) := by
  have hle : 2 ^ (2 * t + 1 - d) ≤ 2 ^ (2 * t + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  simp only [dgMinDist, dgLength, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  rw [sub_div]
  have h2ne : ∀ k : ℕ, (2 : ℝ) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (by norm_num)
  have h1 : (2 : ℝ) ^ (2 * t + 1) / (2 : ℝ) ^ (2 * t + 2) = 1 / 2 := by
    rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega, pow_succ,
      div_eq_iff (h2ne _)]
    ring
  have h2 : (2 : ℝ) ^ (2 * t + 1 - d) / (2 : ℝ) ^ (2 * t + 2) = 1 / (2 : ℝ) ^ (d + 1) := by
    rw [show 2 * t + 2 = (2 * t + 1 - d) + (d + 1) by omega, pow_add,
      div_eq_iff (mul_ne_zero (h2ne _) (h2ne _)), one_div,
      mul_comm ((2 : ℝ) ^ (2 * t + 1 - d)), ← mul_assoc, inv_mul_cancel₀ (h2ne _), one_mul]
  rw [h1, h2]

/-- At $d = t + 1$, $DG(2t + 2, t + 1)$ has size $2^{4t+4}$ and minimum distance
$2^{2t+1} - 2^t$ (matching the first-order Reed–Muller / Kerdock subcode boundary in
Subsection 2.2). -/
theorem dgSize_at_top (t : ℕ) :
    dgLogSize t (t + 1) = 4 * t + 4 ∧ dgMinDist t (t + 1) = 2 ^ (2 * t + 1) - 2 ^ t := by
  refine ⟨?_, ?_⟩
  · simp only [dgLogSize, show t + 2 - (t + 1) = 1 by omega, mul_one]; omega
  · simp only [dgMinDist, show 2 * t + 1 - (t + 1) = t by omega]

/-- At $d = 1$, $DG(2t + 2, 1)$ has log-size $(2t + 1)(t + 1) + 2t + 3 = 1 + (2t+2) +
\binom{2t+2}{2}$, coinciding with the dimension of the second-order binary Reed–Muller code
$\mathrm{RM}(2, 2t + 2)$ (Subsection 2.2 and Appendix A, lines 708–711). -/
theorem dgLogSize_one_eq_rm2_dim (t : ℕ) :
    dgLogSize t 1 = 1 + (2 * t + 2) + (2 * t + 2) * (2 * t + 1) / 2 := by
  have hprod : (2 * t + 2) * (2 * t + 1) = 2 * ((t + 1) * (2 * t + 1)) := by ring
  rw [hprod, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  simp only [dgLogSize, show t + 2 - 1 = t + 1 by omega]
  ring

/-- Binomial-coefficient phrasing of `dgLogSize_one_eq_rm2_dim` matching Appendix A line 710:
for $m = 2t + 2$, $\log_2 |DG(m, 1)| = 1 + \binom{m}{1} + \binom{m}{2}$. -/
theorem dgLogSize_one_eq_choose (t : ℕ) :
    dgLogSize t 1 = 1 + (2 * t + 2).choose 1 + (2 * t + 2).choose 2 := by
  rw [dgLogSize_one_eq_rm2_dim, Nat.choose_one_right, Nat.choose_two_right]
  simp

/-- For $1 \le d$, the Delsarte–Goethals code $DG(2t + 2, d)$ has log-size at most that of
$DG(2t + 2, 1) = \mathrm{RM}(2, 2t + 2)$ (Subsection 2.2 and Appendix A, lines 708–711). -/
theorem dgLogSize_le_rm2_dim {t d : ℕ} (hd : 1 ≤ d) :
    dgLogSize t d ≤ 1 + (2 * t + 2).choose 1 + (2 * t + 2).choose 2 := by
  rw [← dgLogSize_one_eq_choose t]
  simp only [dgLogSize]
  have hsub : t + 2 - d ≤ t + 2 - 1 := Nat.sub_le_sub_left hd (t + 2)
  have hmul : (2 * t + 1) * (t + 2 - d) ≤ (2 * t + 1) * (t + 2 - 1) :=
    Nat.mul_le_mul_left _ hsub
  omega

end Papers.arxiv_2408_09287
