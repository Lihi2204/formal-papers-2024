module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Tactic.Ring

/-!
# The Noncommutative Polynomial Algebra $\mathbb{Z}[y]\langle\mathbf{a},\mathbf{b}\rangle$

This module formalizes the noncommutative algebra $\mathbb{Z}[y]\langle\mathbf{a},\mathbf{b}\rangle$
(`AbAlgebra := FreeAlgebra (ℤ[X]) Bool`), its generators `varA` (`a`) and `varB` (`b`), monomial
words `abWord`, word coefficient extraction `abWordCoeff`, the variable-deletion operator `iotaLin`
($\iota$), commutative ring specialization `abEval`, `y = 0` specialization `zeroEval`, and the
`omegaSub` ($\omega$) substitution operator together with its specialization at $(y, \mathbf{a},
\mathbf{b}) = (-x, 1, x)$.

## Main declarations

- `Papers.«arxiv-2406.18932».AbAlgebra`, `Papers.«arxiv-2406.18932».varA`,
  `Papers.«arxiv-2406.18932».varB`, `Papers.«arxiv-2406.18932».abWord`,
  `Papers.«arxiv-2406.18932».abWordCoeff`: the noncommutative algebra
  $\mathbb{Z}[y]\langle \mathbf{a}, \mathbf{b}\rangle$ and its monomial basis.
- `Papers.«arxiv-2406.18932».iotaLin`, `Papers.«arxiv-2406.18932».abEval`,
  `Papers.«arxiv-2406.18932».zeroEval`, `Papers.«arxiv-2406.18932».omegaSub`: the linear and ring
  operators $\iota$, $(y, a, b)$ evaluation, $y \mapsto 0$ specialization, and $\omega$.
- `Papers.«arxiv-2406.18932».hasAdjTrue`,
  `Papers.«arxiv-2406.18932».two_mul_count_true_le_of_not_hasAdjTrue`,
  `Papers.«arxiv-2406.18932».abEval_neg_X_omegaSub_abWord`: specialization of $\omega(\mathbf{w})$
  at $(y, \mathbf{a}, \mathbf{b}) = (-x, 1, x)$ in terms of adjacent `true` pairs.

## Source correspondence

In `24-06_Stu.tex`:

- Lines 331--332, 370 ($\mathbb{Z}[y]\langle\mathbf{a},\mathbf{b}\rangle$ and $\iota$):
  `AbAlgebra`, `varA`, `varB`, `iotaLin`.
- Line 358 ($y \mapsto 0$ specialization): `zeroEval`.
- Lines 407--414 ($\omega$ substitution in Corollary 2.5): `omegaSub`.
- Lines 440--496 (specialization of $\omega$ and $\iota \circ \omega$ at $(-x, 1, x)$):
  `iotaLin_omegaSub_varA_mul`, `abEval_neg_X_omegaSub_abWord`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. The Noncommutative Algebra `ℤ[y]⟨a, b⟩` and Monomial Basis -/

section AbAlgebraOps

/-- The noncommutative polynomial ring $\mathbb{Z}[y]\langle \mathbf{a}, \mathbf{b}\rangle$,
modeled as `FreeAlgebra (ℤ[X]) Bool` where `false` is $\mathbf{a}$ and `true` is $\mathbf{b}$. -/
abbrev AbAlgebra : Type := FreeAlgebra (ℤ[X]) Bool

/-- The noncommuting generator $\mathbf{a}$ in `AbAlgebra`. -/
noncomputable def varA : AbAlgebra := FreeAlgebra.ι (ℤ[X]) false

/-- The noncommuting generator $\mathbf{b}$ in `AbAlgebra`. -/
noncomputable def varB : AbAlgebra := FreeAlgebra.ι (ℤ[X]) true

/-- Unfolding equation for `varA`. -/
theorem varA_def : varA = FreeAlgebra.ι (ℤ[X]) false := by rw [varA]

/-- Unfolding equation for `varB`. -/
theorem varB_def : varB = FreeAlgebra.ι (ℤ[X]) true := by rw [varB]

/-- The generators `varA` and `varB` are distinct. -/
theorem varA_ne_varB : varA ≠ varB := by
  rw [varA_def, varB_def]
  exact fun h ↦ Bool.false_ne_true (FreeAlgebra.ι_injective h)

/-- Monomial word in `varA` (`false`) and `varB` (`true`) indexed by `List Bool`. -/
noncomputable def abWord (w : List Bool) : AbAlgebra :=
  (w.map (FreeAlgebra.ι (ℤ[X]))).prod

/-- Unfolding equation for `abWord`. -/
theorem abWord_def (w : List Bool) : abWord w = (w.map (FreeAlgebra.ι (ℤ[X]))).prod := by
  rw [abWord]

/-- Empty word evaluates to `1`. -/
@[simp]
theorem abWord_nil : abWord [] = 1 := by
  rw [abWord_def]; rfl

/-- Consing `false` multiplies on the left by `varA`. -/
@[simp]
theorem abWord_cons_false (w : List Bool) : abWord (false :: w) = varA * abWord w := by
  simp only [abWord_def, List.map_cons, List.prod_cons, varA_def]

/-- Consing `true` multiplies on the left by `varB`. -/
@[simp]
theorem abWord_cons_true (w : List Bool) : abWord (true :: w) = varB * abWord w := by
  simp only [abWord_def, List.map_cons, List.prod_cons, varB_def]

/-- Singleton `false` evaluates to `varA`. -/
theorem abWord_singleton_false : abWord [false] = varA := by
  simp

/-- Singleton `true` evaluates to `varB`. -/
theorem abWord_singleton_true : abWord [true] = varB := by
  simp

/-- Word concatenation corresponds to multiplication in `AbAlgebra`. -/
@[simp]
theorem abWord_append (u v : List Bool) : abWord (u ++ v) = abWord u * abWord v := by
  simp only [abWord_def, List.map_append, List.prod_append]

private lemma equivMonoidAlgebra_abWord (w : List Bool) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (abWord w) =
      MonoidAlgebra.single (FreeMonoid.ofList w) (1 : ℤ[X]) := by
  induction w with
  | nil =>
    rw [abWord_nil, map_one, FreeMonoid.ofList_nil]
    rfl
  | cons c t ih =>
    have hmap : abWord (c :: t) = FreeAlgebra.ι (ℤ[X]) c * abWord t := by
      cases c <;> simp [varA_def, varB_def]
    rw [hmap, map_mul, ih, FreeMonoid.ofList_cons]
    have hι : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι (ℤ[X]) c) =
        MonoidAlgebra.single (FreeMonoid.of c) (1 : ℤ[X]) := by
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
    rw [hι, MonoidAlgebra.single_mul_single, mul_one]

private lemma basisFreeMonoid_apply (w : FreeMonoid Bool) :
    FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool w = abWord w.toList := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  rw [equivMonoidAlgebra_abWord, FreeMonoid.ofList_toList]
  simp [FreeAlgebra.basisFreeMonoid, Finsupp.basisSingleOne]

/-- Coefficient of the word `w : List Bool` in `f : AbAlgebra`, as a polynomial in `ℤ[X]`. -/
noncomputable def abWordCoeff (f : AbAlgebra) (w : List Bool) : ℤ[X] :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff (FreeMonoid.ofList w)

/-- Unfolding equation for `abWordCoeff`. -/
theorem abWordCoeff_def (f : AbAlgebra) (w : List Bool) :
    abWordCoeff f w = (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff (FreeMonoid.ofList w) := by
  rw [abWordCoeff]

/-- `abWordCoeff` preserves addition. -/
@[simp]
theorem abWordCoeff_add (f g : AbAlgebra) (w : List Bool) :
    abWordCoeff (f + g) w = abWordCoeff f w + abWordCoeff g w := by
  simp [abWordCoeff_def, map_add]

/-- `abWordCoeff` commutes with finite sums. -/
@[simp]
theorem abWordCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → AbAlgebra) (w : List Bool) :
    abWordCoeff (∑ i ∈ s, f i) w = ∑ i ∈ s, abWordCoeff (f i) w := by
  simp [abWordCoeff_def, map_sum, MonoidAlgebra.coeff_sum]

/-- `abWordCoeff` preserves `ℤ[X]`-scalar multiplication. -/
@[simp]
theorem abWordCoeff_smul (p : ℤ[X]) (f : AbAlgebra) (w : List Bool) :
    abWordCoeff (p • f) w = p * abWordCoeff f w := by
  simp [abWordCoeff_def, map_smul, smul_eq_mul]

/-- Word coefficient of `abWord u` at `v` is `1` if `u = v` and `0` otherwise. -/
@[simp]
theorem abWordCoeff_abWord (u v : List Bool) :
    abWordCoeff (abWord u) v = if u = v then 1 else 0 := by
  classical
  rw [abWordCoeff_def, equivMonoidAlgebra_abWord]
  change (Finsupp.single (FreeMonoid.ofList u) (1 : ℤ[X])) (FreeMonoid.ofList v) = _
  rw [Finsupp.single_apply]
  have heq : (FreeMonoid.ofList u = FreeMonoid.ofList v) ↔ (u = v) :=
    FreeMonoid.toListEquiv.symm.injective.eq_iff
  simp [heq]

/-- Extensionality of elements in `AbAlgebra` via word coefficients. -/
theorem abAlgebra_ext_wordCoeff {f g : AbAlgebra}
    (h : ∀ w : List Bool, abWordCoeff f w = abWordCoeff g w) : f = g := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun m ↦ ?_
  simpa [abWordCoeff_def, FreeMonoid.ofList_toList] using h m.toList

/-! ### 2. The Operators `iotaLin`, `abEval`, `zeroEval`, and `omegaSub` -/

/-- The `ℤ[X]`-linear map deleting the first variable of each non-empty monomial word
and fixing `1`. -/
noncomputable def iotaLin : AbAlgebra →ₗ[ℤ[X]] AbAlgebra :=
  (FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool).constr (ℤ[X]) fun w ↦ abWord w.toList.tail

/-- Evaluation of `iotaLin` on a basis word `abWord w`. -/
@[simp]
theorem iotaLin_abWord (w : List Bool) : iotaLin (abWord w) = abWord w.tail := by
  have hw : abWord w = FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool (FreeMonoid.ofList w) := by
    rw [basisFreeMonoid_apply, FreeMonoid.toList_ofList]
  rw [hw, iotaLin, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

/-- `iotaLin 1 = 1`. -/
@[simp]
theorem iotaLin_one : iotaLin 1 = 1 := by
  simpa using iotaLin_abWord []

/-- `iotaLin (algebraMap ℤ[X] AbAlgebra p) = algebraMap ℤ[X] AbAlgebra p`. -/
@[simp]
theorem iotaLin_algebraMap (p : ℤ[X]) :
    iotaLin (algebraMap ℤ[X] AbAlgebra p) = algebraMap ℤ[X] AbAlgebra p := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, iotaLin_one]

/-- `iotaLin varA = 1`. -/
@[simp]
theorem iotaLin_varA : iotaLin varA = 1 := by
  simpa using iotaLin_abWord [false]

/-- `iotaLin varB = 1`. -/
@[simp]
theorem iotaLin_varB : iotaLin varB = 1 := by
  simpa using iotaLin_abWord [true]

/-- Left-multiplication by `varA` followed by `iotaLin` is the identity. -/
@[simp]
theorem iotaLin_varA_mul (f : AbAlgebra) : iotaLin (varA * f) = f := by
  have h : iotaLin.comp (LinearMap.mulLeft (ℤ[X]) varA) = LinearMap.id := by
    apply (FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool).ext
    intro w
    simp [basisFreeMonoid_apply, ← abWord_cons_false]
  exact LinearMap.congr_fun h f

/-- Left-multiplication by `varB` followed by `iotaLin` is the identity. -/
@[simp]
theorem iotaLin_varB_mul (f : AbAlgebra) : iotaLin (varB * f) = f := by
  have h : iotaLin.comp (LinearMap.mulLeft (ℤ[X]) varB) = LinearMap.id := by
    apply (FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool).ext
    intro w
    simp [basisFreeMonoid_apply, ← abWord_cons_true]
  exact LinearMap.congr_fun h f

/-- Left-multiplication by `varA - varB` is annihilated by `iotaLin`. -/
@[simp]
theorem iotaLin_varA_sub_varB_mul (f : AbAlgebra) : iotaLin ((varA - varB) * f) = 0 := by
  rw [sub_mul, map_sub, iotaLin_varA_mul, iotaLin_varB_mul, sub_self]

/-- Evaluation ring homomorphism `AbAlgebra →+* R` sending `y ↦ y`, `a ↦ a`, `b ↦ b` for any
commutative ring `R`. -/
noncomputable def abEval {R : Type*} [CommRing R] (y a b : R) : AbAlgebra →+* R :=
  (MonoidAlgebra.liftNCRingHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)
    (FreeMonoid.lift fun c : Bool ↦ if c then b else a)
    (fun _ _ ↦ Commute.all _ _)).comp
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingEquiv :
      AbAlgebra ≃+* MonoidAlgebra ℤ[X] (FreeMonoid Bool)).toRingHom

/-- Evaluation of `algebraMap ℤ[X] AbAlgebra p` under `abEval y a b`. -/
@[simp]
theorem abEval_algebraMap {R : Type*} [CommRing R] (y a b : R) (p : ℤ[X]) :
    abEval y a b (algebraMap ℤ[X] AbAlgebra p) = p.eval₂ (Int.castRingHom R) y := by
  dsimp only [abEval]
  rw [RingHom.comp_apply]
  change MonoidAlgebra.liftNCRingHom (Polynomial.eval₂RingHom (Int.castRingHom R) y) _ _
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (algebraMap ℤ[X] AbAlgebra p)) = _
  rw [AlgEquiv.commutes, MonoidAlgebra.coe_algebraMap, Function.comp_apply]
  change MonoidAlgebra.liftNCRingHom _ _ _ (MonoidAlgebra.single 1 p) = _
  rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one, coe_eval₂RingHom]

/-- Evaluation of `ℤ[X]`-scalar multiplication under `abEval y a b`. -/
@[simp]
theorem abEval_smul {R : Type*} [CommRing R] (y a b : R) (p : ℤ[X]) (f : AbAlgebra) :
    abEval y a b (p • f) = p.eval₂ (Int.castRingHom R) y * abEval y a b f := by
  rw [Algebra.smul_def, map_mul, abEval_algebraMap]

private lemma abEval_ι {R : Type*} [CommRing R] (y a b : R) (c : Bool) :
    abEval y a b (FreeAlgebra.ι (ℤ[X]) c) = if c then b else a := by
  dsimp only [abEval]; rw [RingHom.comp_apply]
  have hι : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℤ[X] c) =
      MonoidAlgebra.single (FreeMonoid.of c) (1 : ℤ[X]) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  change MonoidAlgebra.liftNCRingHom _ _ _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid _) = _
  rw [hι, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul, FreeMonoid.lift_eval_of]

/-- Evaluation of `varA` under `abEval y a b`. -/
@[simp]
theorem abEval_varA {R : Type*} [CommRing R] (y a b : R) : abEval y a b varA = a := by
  rw [varA_def, abEval_ι]; rfl

/-- Evaluation of `varB` under `abEval y a b`. -/
@[simp]
theorem abEval_varB {R : Type*} [CommRing R] (y a b : R) : abEval y a b varB = b := by
  rw [varB_def, abEval_ι]; rfl

/-- Evaluation of `(X : ℤ[X]) ^ k • f` under `abEval y a b`. -/
theorem abEval_X_pow_smul {R : Type*} [CommRing R] (y a b : R) (k : ℕ) (f : AbAlgebra) :
    abEval y a b (((X : ℤ[X]) ^ k) • f) = y ^ k * abEval y a b f := by
  rw [abEval_smul, eval₂_pow, eval₂_X]

/-- Evaluating `(p : ℤ[X]) • f` via `abEval (-X) 1 X` multiplies by `p.comp (-X)`. -/
theorem abEval_neg_X_smul (p : ℤ[X]) (f : AbAlgebra) :
    abEval (-X) 1 X (p • f) = p.comp (-X) * abEval (-X) 1 X f := by
  rw [abEval_smul, eval₂_eq_eval_map, show p.map (Int.castRingHom ℤ[X]) = p.map C from rfl,
    ← eval₂_eq_eval_map]
  rfl

private noncomputable def zeroCoeffRingHom : ℤ[X] →+* AbAlgebra :=
  (algebraMap ℤ[X] AbAlgebra).comp (Polynomial.C.comp (Polynomial.evalRingHom (0 : ℤ)))

private lemma zeroCoeffRingHom_comm (p : ℤ[X]) (w : FreeMonoid Bool) :
    Commute (zeroCoeffRingHom p) (FreeMonoid.lift (FreeAlgebra.ι (ℤ[X])) w) := by
  rw [zeroCoeffRingHom, RingHom.comp_apply, RingHom.comp_apply]
  exact Algebra.commute_algebraMap_left _ _

/-- Ring homomorphism `AbAlgebra →+* AbAlgebra` setting `y = 0` in every polynomial
coefficient while fixing `varA` and `varB`. -/
noncomputable def zeroEval : AbAlgebra →+* AbAlgebra :=
  (MonoidAlgebra.liftNCRingHom zeroCoeffRingHom
    (FreeMonoid.lift (FreeAlgebra.ι (ℤ[X])))
    zeroCoeffRingHom_comm).comp
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingEquiv :
      AbAlgebra ≃+* MonoidAlgebra ℤ[X] (FreeMonoid Bool)).toRingHom

/-- `zeroEval` evaluates scalar polynomials at `0`. -/
@[simp]
theorem zeroEval_algebraMap (p : ℤ[X]) :
    zeroEval (algebraMap ℤ[X] AbAlgebra p) = algebraMap ℤ[X] AbAlgebra (C (p.eval 0)) := by
  dsimp only [zeroEval]; rw [RingHom.comp_apply]
  change MonoidAlgebra.liftNCRingHom zeroCoeffRingHom _ _
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (algebraMap ℤ[X] AbAlgebra p)) = _
  rw [AlgEquiv.commutes, MonoidAlgebra.coe_algebraMap, Function.comp_apply]
  change MonoidAlgebra.liftNCRingHom zeroCoeffRingHom _ _ (MonoidAlgebra.single 1 p) = _
  rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]; rfl

/-- `zeroEval` on scalar multiplication evaluates the scalar polynomial at `0`. -/
@[simp]
theorem zeroEval_smul (p : ℤ[X]) (f : AbAlgebra) :
    zeroEval (p • f) = (C (p.eval 0)) • zeroEval f := by
  rw [Algebra.smul_def, map_mul, zeroEval_algebraMap, ← Algebra.smul_def]

private lemma zeroEval_ι (c : Bool) :
    zeroEval (FreeAlgebra.ι (ℤ[X]) c) = FreeAlgebra.ι (ℤ[X]) c := by
  dsimp only [zeroEval]; rw [RingHom.comp_apply]
  have hι : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℤ[X] c) =
      MonoidAlgebra.single (FreeMonoid.of c) (1 : ℤ[X]) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  change MonoidAlgebra.liftNCRingHom zeroCoeffRingHom _ _
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid _) = _
  rw [hι, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul, FreeMonoid.lift_eval_of]

/-- `zeroEval` fixes `varA`. -/
@[simp]
theorem zeroEval_varA : zeroEval varA = varA := by
  rw [varA_def, zeroEval_ι]

/-- `zeroEval` fixes `varB`. -/
@[simp]
theorem zeroEval_varB : zeroEval varB = varB := by
  rw [varB_def, zeroEval_ι]

/-- `zeroEval` fixes any `abWord w`. -/
@[simp]
theorem zeroEval_abWord (w : List Bool) : zeroEval (abWord w) = abWord w := by
  rw [abWord_def, map_list_prod]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun c _ ↦ ?_
  cases c
  · simpa [varA_def] using zeroEval_varA
  · simpa [varB_def] using zeroEval_varB

/-- Evaluating `zeroEval f` at `(y, a, b)` equals evaluating `f` at `(0, a, b)`. -/
@[simp]
theorem abEval_zeroEval {R : Type*} [CommRing R] (y a b : R) (f : AbAlgebra) :
    abEval y a b (zeroEval f) = abEval (0 : R) a b f := by
  induction f using FreeAlgebra.induction with
  | grade0 p =>
    rw [zeroEval_algebraMap, abEval_algebraMap, abEval_algebraMap, eval₂_C]
    change (Int.castRingHom R) (p.eval₂ (RingHom.id ℤ) 0) = p.eval₂ (Int.castRingHom R) 0
    rw [Polynomial.hom_eval₂]
    simp
  | grade1 c =>
    cases c
    · rw [← varA_def, zeroEval_varA, abEval_varA, abEval_varA]
    · rw [← varB_def, zeroEval_varB, abEval_varB, abEval_varB]
  | mul u v hu hv =>
    rw [map_mul, map_mul, map_mul, hu, hv]
  | add u v hu hv =>
    rw [map_add, map_add, map_add, hu, hv]

private noncomputable def omegaWord : List Bool → AbAlgebra
  | [] => 1
  | false :: true :: rest =>
    ((1 + (X : ℤ[X])) • (varA * varB) +
      ((X : ℤ[X]) * (1 + (X : ℤ[X]))) • (varB * varA)) * omegaWord rest
  | false :: rest => (varA + (X : ℤ[X]) • varB) * omegaWord rest
  | true :: rest => (varB + (X : ℤ[X]) • varA) * omegaWord rest

/-- The `ℤ[X]`-linear substitution operator $\omega$, replacing every non-overlapping `ab` by
`(1 + y) ab + y(1 + y) ba` and every remaining `a`, `b` by `a + y b` and `b + y a`. -/
noncomputable def omegaSub : AbAlgebra →ₗ[ℤ[X]] AbAlgebra :=
  (FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool).constr (ℤ[X]) fun w ↦ omegaWord w.toList

private lemma omegaSub_abWord (w : List Bool) : omegaSub (abWord w) = omegaWord w := by
  have hw : abWord w = FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool (FreeMonoid.ofList w) := by
    rw [basisFreeMonoid_apply, FreeMonoid.toList_ofList]
  rw [hw, omegaSub, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

/-- `omegaSub 1 = 1`. -/
@[simp]
theorem omegaSub_one : omegaSub 1 = 1 := by
  simpa [omegaWord] using omegaSub_abWord []

/-- `omegaSub varA = varA + (X : ℤ[X]) • varB`. -/
@[simp]
theorem omegaSub_varA : omegaSub varA = varA + (X : ℤ[X]) • varB := by
  simpa [omegaWord] using omegaSub_abWord [false]

/-- `omegaSub varB = varB + (X : ℤ[X]) • varA`. -/
@[simp]
theorem omegaSub_varB : omegaSub varB = varB + (X : ℤ[X]) • varA := by
  simpa [omegaWord] using omegaSub_abWord [true]

/-- Left-multiplying any element by `varB` pulls out `varB + (X : ℤ[X]) • varA` under
`omegaSub`. -/
theorem omegaSub_varB_mul (f : AbAlgebra) :
    omegaSub (varB * f) = (varB + (X : ℤ[X]) • varA) * omegaSub f := by
  have h : omegaSub.comp (LinearMap.mulLeft (ℤ[X]) varB) =
      (LinearMap.mulLeft (ℤ[X]) (varB + (X : ℤ[X]) • varA)).comp omegaSub := by
    apply (FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool).ext
    intro w
    simp [basisFreeMonoid_apply, ← abWord_cons_true, omegaSub_abWord, omegaWord]
  exact LinearMap.congr_fun h f

/-- Left-multiplying `varA * f` by `varA` pulls out `varA + (X : ℤ[X]) • varB` under
`omegaSub`. -/
theorem omegaSub_varA_mul_varA_mul (f : AbAlgebra) :
    omegaSub (varA * (varA * f)) = (varA + (X : ℤ[X]) • varB) * omegaSub (varA * f) := by
  have h : (omegaSub.comp (LinearMap.mulLeft (ℤ[X]) varA)).comp (LinearMap.mulLeft (ℤ[X]) varA) =
      (LinearMap.mulLeft (ℤ[X]) (varA + (X : ℤ[X]) • varB)).comp
        (omegaSub.comp (LinearMap.mulLeft (ℤ[X]) varA)) := by
    apply (FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool).ext
    intro w
    simp [basisFreeMonoid_apply, ← abWord_cons_false, omegaSub_abWord, omegaWord]
  exact LinearMap.congr_fun h f

/-- Left-multiplying `varB * f` by `varA` applies the `ab` substitution rule under `omegaSub`. -/
theorem omegaSub_varA_mul_varB_mul (f : AbAlgebra) :
    omegaSub (varA * (varB * f)) =
      ((1 + (X : ℤ[X])) • (varA * varB) +
        ((X : ℤ[X]) * (1 + (X : ℤ[X]))) • (varB * varA)) * omegaSub f := by
  have h : (omegaSub.comp (LinearMap.mulLeft (ℤ[X]) varA)).comp (LinearMap.mulLeft (ℤ[X]) varB) =
      (LinearMap.mulLeft (ℤ[X])
        ((1 + (X : ℤ[X])) • (varA * varB) +
          ((X : ℤ[X]) * (1 + (X : ℤ[X]))) • (varB * varA))).comp omegaSub := by
    apply (FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool).ext
    intro w
    simp [basisFreeMonoid_apply, ← abWord_cons_true, ← abWord_cons_false,
      omegaSub_abWord, omegaWord]
  exact LinearMap.congr_fun h f

/-- Evaluation of `omegaSub (varA * varA)`. -/
@[simp]
theorem omegaSub_varA_mul_varA :
    omegaSub (varA * varA) = (varA + (X : ℤ[X]) • varB) * (varA + (X : ℤ[X]) • varB) := by
  simpa using omegaSub_varA_mul_varA_mul 1

/-- Evaluation of `omegaSub (varA * varB)`. -/
@[simp]
theorem omegaSub_varA_mul_varB :
    omegaSub (varA * varB) =
      (1 + (X : ℤ[X])) • (varA * varB) +
        ((X : ℤ[X]) * (1 + (X : ℤ[X]))) • (varB * varA) := by
  simpa using omegaSub_varA_mul_varB_mul 1

/-- Applying `iotaLin` after `omegaSub` on `varA * f` pulls out `1 + (X : ℤ[X])`. -/
theorem iotaLin_omegaSub_varA_mul (f : AbAlgebra) :
    iotaLin (omegaSub (varA * f)) = (1 + (X : ℤ[X])) • omegaSub f := by
  have h : (iotaLin.comp omegaSub).comp (LinearMap.mulLeft (ℤ[X]) varA) =
      ((1 + (X : ℤ[X])) • (LinearMap.id : AbAlgebra →ₗ[ℤ[X]] AbAlgebra)).comp omegaSub := by
    apply (FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool).ext
    intro w
    rcases hw : w.toList with _ | ⟨c, t⟩
    · have hw1 : FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool w = 1 := by
        rw [basisFreeMonoid_apply, hw, abWord_nil]
      simp [hw1, add_smul]
    · cases c
      · have hw' : FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool w = varA * abWord t := by
          rw [basisFreeMonoid_apply, hw, abWord_cons_false]
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.smul_apply, LinearMap.id_apply, hw']
        rw [omegaSub_varA_mul_varA_mul, add_mul, map_add, smul_mul_assoc, map_smul,
          iotaLin_varA_mul, iotaLin_varB_mul, add_smul, one_smul]
      · have hw' : FreeAlgebra.basisFreeMonoid (ℤ[X]) Bool w = varB * abWord t := by
          rw [basisFreeMonoid_apply, hw, abWord_cons_true]
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.smul_apply, LinearMap.id_apply, hw']
        rw [omegaSub_varA_mul_varB_mul, omegaSub_varB_mul, add_mul, smul_mul_assoc,
          smul_mul_assoc, mul_assoc, mul_assoc, map_add, map_smul, map_smul,
          iotaLin_varA_mul, iotaLin_varB_mul]
        rw [show ((1 + (X : ℤ[X])) • (varB * omegaSub (abWord t)) +
            ((X : ℤ[X]) * (1 + (X : ℤ[X]))) • (varA * omegaSub (abWord t))) =
            (1 + (X : ℤ[X])) • ((varB + (X : ℤ[X]) • varA) * omegaSub (abWord t)) by
          rw [add_mul, smul_mul_assoc, smul_add, smul_smul, mul_comm (X : ℤ[X])]]
  exact LinearMap.congr_fun h f

/-! ### 3. Specialization of `omegaSub` at `(-X, 1, X)` -/

/-- Whether a `Bool` list contains two adjacent `true` entries. -/
def hasAdjTrue : List Bool → Bool
  | [] => false
  | false :: rest => hasAdjTrue rest
  | true :: [] => false
  | true :: false :: rest => hasAdjTrue (false :: rest)
  | true :: true :: _ => true

/-- Empty list has no adjacent `true` entries. -/
@[simp]
theorem hasAdjTrue_nil : hasAdjTrue [] = false := by rw [hasAdjTrue]

/-- Singleton list has no adjacent `true` entries. -/
@[simp]
theorem hasAdjTrue_singleton (a : Bool) : hasAdjTrue [a] = false := by
  cases a <;> simp [hasAdjTrue]

/-- Adjacent `true :: true` triggers `hasAdjTrue`. -/
@[simp]
theorem hasAdjTrue_true_true (rest : List Bool) : hasAdjTrue (true :: true :: rest) = true := by
  rw [hasAdjTrue]

/-- Prepending `false` preserves `hasAdjTrue`. -/
@[simp]
theorem hasAdjTrue_false_cons (w : List Bool) : hasAdjTrue (false :: w) = hasAdjTrue w := by
  rw [hasAdjTrue]

/-- `hasAdjTrue (true :: false :: rest) = hasAdjTrue (false :: rest)`. -/
@[simp]
theorem hasAdjTrue_true_false (rest : List Bool) :
    hasAdjTrue (true :: false :: rest) = hasAdjTrue (false :: rest) := by
  simp [hasAdjTrue]

/-- If `w` does not start with `true` and has no adjacent `true` entries, then
`2 * w.count true ≤ w.length`. -/
theorem two_mul_count_true_le_of_not_hasAdjTrue :
    ∀ (w : List Bool), w.head? ≠ some true → hasAdjTrue w = false → 2 * w.count true ≤ w.length
  | [], _, _ => by simp
  | true :: _, hhead, _ => absurd rfl hhead
  | false :: [], _, _ => by simp
  | false :: false :: rest, _, hadj => by
    have ih := two_mul_count_true_le_of_not_hasAdjTrue (false :: rest) (by simp)
      (by simpa using hadj)
    simp only [List.length_cons, List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero] at ih ⊢
    omega
  | false :: true :: rest, _, hadj => by
    cases rest with
    | nil => simp
    | cons c t =>
      cases c with
      | true => simp at hadj
      | false =>
        have ih := two_mul_count_true_le_of_not_hasAdjTrue (false :: t) (by simp)
          (by simpa using hadj)
        simp only [List.length_cons, List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero] at ih ⊢
        omega

/-- Under `(y, a, b) ↦ (-X, 1, X)`, any `omegaSub (varB * f)` vanishes. -/
@[simp]
theorem abEval_neg_X_omegaSub_varB_mul (f : AbAlgebra) :
    abEval (-X : ℤ[X]) 1 X (omegaSub (varB * f)) = 0 := by
  rw [omegaSub_varB_mul, map_mul, map_add, abEval_varB, abEval_neg_X_smul, abEval_varA]
  have hzero : (X : ℤ[X]) + (X : ℤ[X]).comp (-X) * 1 = 0 := by simp
  rw [hzero, zero_mul]

private lemma abEval_neg_X_omegaWord :
    ∀ (w : List Bool), w.head? ≠ some true →
      abEval (-X : ℤ[X]) 1 X (omegaWord w) =
        if hasAdjTrue w then 0
        else (1 - X) ^ w.length * X ^ w.count true * (1 + X) ^ (w.length - 2 * w.count true)
  | [], _ => by simp [omegaWord]
  | true :: _, hhead => absurd rfl hhead
  | false :: [], _ => by
    have hw : omegaWord [false] = varA + (X : ℤ[X]) • varB := by simp [omegaWord]
    rw [hw, map_add, abEval_varA, abEval_neg_X_smul, abEval_varB, X_comp]
    simp only [hasAdjTrue_false_cons, hasAdjTrue_nil, Bool.false_eq_true, ↓reduceIte,
      List.length_singleton, List.count_cons, beq_iff_eq, List.count_nil, Nat.zero_add,
      Nat.mul_zero, Nat.sub_zero, pow_one, pow_zero, mul_one]
    ring
  | false :: false :: rest, _ => by
    have ih := abEval_neg_X_omegaWord (false :: rest) (by simp)
    have hstep : omegaWord (false :: false :: rest) =
        (varA + (X : ℤ[X]) • varB) * omegaWord (false :: rest) := rfl
    rw [hstep, map_mul, ih]
    simp only [hasAdjTrue_false_cons]
    have hfactor : abEval (-X : ℤ[X]) 1 X (varA + (X : ℤ[X]) • varB) = (1 - X) * (1 + X) := by
      rw [map_add, abEval_varA, abEval_neg_X_smul, abEval_varB, X_comp]; ring
    rw [hfactor]
    by_cases hadj : hasAdjTrue rest = true
    · simp [hadj]
    · have hadj' : hasAdjTrue rest = false := Bool.eq_false_of_not_eq_true hadj
      have hcnt : 2 * (false :: rest).count true ≤ (false :: rest).length :=
        two_mul_count_true_le_of_not_hasAdjTrue (false :: rest) (by simp) (by simpa using hadj')
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        List.length_cons] at hcnt
      have hexp :
          rest.length + 2 - 2 * rest.count true = (rest.length + 1 - 2 * rest.count true) + 1 := by
        omega
      simp only [hadj', Bool.false_eq_true, ↓reduceIte, List.length_cons, List.count_cons,
        beq_iff_eq, Nat.add_zero, hexp, pow_succ]
      ring
  | false :: true :: rest, _ => by
    have hstep : omegaWord (false :: true :: rest) =
        ((1 + (X : ℤ[X])) • (varA * varB) +
          ((X : ℤ[X]) * (1 + (X : ℤ[X]))) • (varB * varA)) * omegaWord rest := rfl
    have hfactor :
        abEval (-X : ℤ[X]) 1 X
          ((1 + (X : ℤ[X])) • (varA * varB) +
            ((X : ℤ[X]) * (1 + (X : ℤ[X]))) • (varB * varA)) = X * (1 - X) ^ 2 := by
      rw [map_add, abEval_neg_X_smul, abEval_neg_X_smul, map_mul, map_mul, abEval_varA,
        abEval_varB]
      have h1 : ((1 + X : ℤ[X])).comp (-X) = 1 - X := by simp [sub_eq_add_neg]
      have h2 : ((X * (1 + X) : ℤ[X])).comp (-X) = -X * (1 - X) := by
        simp [mul_comp, sub_eq_add_neg]
      rw [h1, h2]
      ring
    rw [hstep, map_mul, hfactor]
    cases rest with
    | nil =>
      simp only [omegaWord, map_one, mul_one, hasAdjTrue_false_cons, hasAdjTrue_singleton,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil, List.count_cons,
        beq_iff_eq, List.count_nil, Nat.zero_add, Nat.sub_self, pow_zero, mul_one]
      ring
    | cons c t =>
      cases c with
      | true =>
        have hzero : abEval (-X : ℤ[X]) 1 X (omegaWord (true :: t)) = 0 := by
          rw [← omegaSub_abWord, abWord_cons_true, abEval_neg_X_omegaSub_varB_mul]
        simp [hzero]
      | false =>
        have ih := abEval_neg_X_omegaWord (false :: t) (by simp)
        rw [ih]
        simp only [hasAdjTrue_false_cons, hasAdjTrue_true_false]
        by_cases hadj : hasAdjTrue t = true
        · simp [hadj]
        · have hadj' : hasAdjTrue t = false := Bool.eq_false_of_not_eq_true hadj
          have hcnt : 2 * (false :: t).count true ≤ (false :: t).length :=
            two_mul_count_true_le_of_not_hasAdjTrue (false :: t) (by simp) (by simpa using hadj')
          simp only [hadj', Bool.false_eq_true, ↓reduceIte]
          have hlen : (false :: true :: false :: t).length = (false :: t).length + 2 := by simp
          have hct : (false :: true :: false :: t).count true = (false :: t).count true + 1 := by
            simp
          rw [hlen, hct]
          have hsub : (false :: t).length + 2 - 2 * ((false :: t).count true + 1) =
              (false :: t).length - 2 * (false :: t).count true := by omega
          rw [hsub, pow_add, pow_succ _ ((false :: t).count true)]
          ring

/-- Specialization of `omegaSub (abWord w)` at `(y, a, b) = (-X, 1, X)` when `w` does not start
with `true`. -/
theorem abEval_neg_X_omegaSub_abWord {w : List Bool} (hhead : w.head? ≠ some true) :
    abEval (-X : ℤ[X]) 1 X (omegaSub (abWord w)) =
      if hasAdjTrue w then 0
      else (1 - X) ^ w.length * X ^ w.count true * (1 + X) ^ (w.length - 2 * w.count true) := by
  rw [omegaSub_abWord]
  exact abEval_neg_X_omegaWord w hhead

/-- Specialization of `iotaLin (omegaSub (varA * abWord w))` at `(y, a, b) = (-X, 1, X)`. -/
theorem abEval_neg_X_iotaLin_omegaSub_varA_mul_abWord (w : List Bool) :
    abEval (-X : ℤ[X]) 1 X (iotaLin (omegaSub (varA * abWord w))) =
      if w.head? ≠ some true ∧ hasAdjTrue w = false then
        (1 - X) ^ (w.length + 1) * X ^ w.count true * (1 + X) ^ (w.length - 2 * w.count true)
      else 0 := by
  rw [iotaLin_omegaSub_varA_mul, abEval_neg_X_smul, show (1 + X : ℤ[X]).comp (-X) = 1 - X by
    simp [sub_eq_add_neg]]
  cases h : w.head? with
  | none =>
    obtain rfl : w = [] := List.head?_eq_none_iff.mp h
    simp
  | some c =>
    cases c with
    | true =>
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h
      rw [abWord_cons_true, abEval_neg_X_omegaSub_varB_mul, mul_zero]
      simp
    | false =>
      have hhead : w.head? ≠ some true := by simp [h]
      rw [abEval_neg_X_omegaSub_abWord hhead]
      by_cases hadj : hasAdjTrue w = true
      · simp [hadj]
      · have hadj' : hasAdjTrue w = false := Bool.eq_false_of_not_eq_true hadj
        simp [hadj', pow_succ]
        ring

end AbAlgebraOps

end Papers.arxiv_2406_18932
