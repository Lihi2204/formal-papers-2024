module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Chen, Chuangchuang Kang, Jiafeng Lü,
   "Universal enveloping algebras of weighted differential Poisson algebras", arXiv:2411.03046
   (v1), https://arxiv.org/abs/2411.03046. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Poisson.Polynomial.Darboux
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Papers.arxiv_2411_03046.Algebras

/-!
# Cohomology Algebras of Weighted Differential Poisson Algebras

This module formalizes the cohomology algebra construction (`pro:coho-alg`, Section 2.1 of
`arXiv:2411.03046v1`) for `λ`-differential Poisson (`λ`-DP) and modified `λ`-differential
Poisson (`λ`-mDP) algebras, together with functoriality, isomorphism invariance, counterexamples
for the omitted complex assumptions, and the shifted `λ`-mDP cohomology construction, proved under
standard Lean axioms:

- Differential kernel subalgebra `kerDiffSubalgebra lam d hd : Subalgebra R A` and image ideal
  `imDiffIdeal lam d hd hd2 : Ideal (kerDiffSubalgebra lam d hd)` under `d ∘ₗ d = 0`.
- Cohomology `λ`-DP algebra `cohomologyAlgebra lam d hd hd2` equipped with `cohomologyBracket` and
  `cohomologyDiff` (`= 0`, agreeing with `d(x) + im d` on `x ∈ ker d`), proved via
  `IsLambdaDP.restrictSubalgebra` and `IsLambdaDP.quotient`.
- Functoriality (`cohomologyAlgHom`) and isomorphism invariance (`cohomologyAlgEquiv`,
  `IsLambdaDPIso.cohomology`).
- Shifted cohomology algebra `modCohomologyAlgebra` for `λ`-mDP algebras under
  `(d + lam • id) ∘ₗ (d + lam • id) = 0`, carrying an `IsModLambdaDP` structure with differential
  `modCohomologyDiff = -(lam • id)` (`= d x + im(d + lam • id)` for `x ∈ ker(d + lam • id)`).
- Counterexamples showing that (i) omitting `d^2 = 0` violates `im d ≤ ker d` (both for
  `Polynomial.derivative` and for the Darboux Hamiltonian derivation `{q, ·}`), and (ii) in the
  modified case (`lam ≠ 0`) over any nontrivial unital algebra over a field, `d^2 = 0` never holds,
  `1 ∉ ker d`, and `0` cannot be a modified `λ`-differential operator; paired with a non-vacuity
  witness on `MvPolynomial (Unit ⊕ Unit) K ⊗[K] TrivSqZeroExt K (K × K)`.

## Main declarations

- `kerDiffSubalgebra`, `isLambdaDPSubalgebra_kerDiff`, `imDiffIdeal`,
  `isLambdaDPIdeal_imDiffIdeal`, `cohomologyAlgebra`, `cohomologyMk`, `cohomologyBracket`,
  `cohomologyDiff`, `IsLambdaDP.cohomology`
- `cohomologyAlgHom`, `IsLambdaDPHom.cohomology`, `cohomologyAlgEquiv`, `IsLambdaDPIso.cohomology`
- `modCohomologyAlgebra`, `modCohomologyMk`, `modCohomologyBracket`, `modCohomologyDiff`,
  `IsModLambdaDP.modCohomology`, `modCohomologyAlgHom`, `IsLambdaDPHom.modCohomology`,
  `IsLambdaDPIso.modCohomology`
- `exists_isLambdaDP_zero_comp_ne_zero_polynomial`,
  `exists_isLambdaDP_zero_comp_ne_zero_darboux`, `not_coho_modLambdaDP_naive`,
  `nonvacuity_modCohomology_darbouxTensorSquareZero`

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- Section 2.1 (`main.tex:1055-1067`): Differential complex condition `d^2 = 0` and cohomology
  `ker d / im d`.
- Proposition 2.11, `\label{pro:coho-alg}` (`main.tex:1069-1154`): Cohomology `λ`-DP and `λ`-mDP
  algebras and isomorphism invariance.

## Formalization Notes

See `README.md#formalization-notes`. Proposition `\label{pro:coho-alg}` omits the chain
complex hypothesis `d ∘ₗ d = 0` and writes formulas over all `x, y ∈ A` rather than `x, y ∈ ker d`;
moreover, for `λ`-mDP algebras with `λ ≠ 0`, `d (d 1) = λ^2 • 1 ≠ 0` on every nontrivial unital
algebra, so cohomology must be formed with respect to the shifted `0`-DP differential
`d + λ • id`, yielding `d_{H(A)} = -(λ • id)`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2411_03046

/-! ### 1. Differential kernel subalgebra, image ideal, and `λ`-DP cohomology -/

section CohomologyAlgebraDef

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The kernel `{x : A | d x = 0}` of a `λ`-differential operator `d`, as an `R`-subalgebra of
`A`. -/
def kerDiffSubalgebra (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d) :
    Subalgebra R A where
  carrier := {x : A | d x = 0}
  mul_mem' {x y} hx hy := by
    have hx' : d x = 0 := hx
    have hy' : d y = 0 := hy
    change d (x * y) = 0
    rw [hd.map_mul, hx', hy']
    simp
  add_mem' {x y} hx hy := by
    have hx' : d x = 0 := hx
    have hy' : d y = 0 := hy
    change d (x + y) = 0
    rw [map_add, hx', hy', add_zero]
  algebraMap_mem' r := hd.map_algebraMap r

/-- Membership in `kerDiffSubalgebra lam d hd`. -/
@[simp, grind =]
theorem mem_kerDiffSubalgebra_iff (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (x : A) : x ∈ kerDiffSubalgebra lam d hd ↔ d x = 0 := Iff.rfl

/-- `kerDiffSubalgebra lam d hd` is a `λ`-DP subalgebra of `(A, B, d)` whenever `d` is compatible
with `B`, proved under standard Lean axioms. -/
theorem isLambdaDPSubalgebra_kerDiff (lam : R) {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hd : IsLambdaDiffOp lam d) (hdB : IsLambdaDiffBracket lam B d) :
    IsLambdaDPSubalgebra B d (kerDiffSubalgebra lam d hd) := by
  rw [isLambdaDPSubalgebra_iff, LinearMap.isPoissonSubalgebra_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_kerDiffSubalgebra_iff] at hx hy ⊢
    rw [(isLambdaDiffBracket_iff lam B d).mp hdB x y, hx, hy]
    simp
  · rw [mem_kerDiffSubalgebra_iff] at hx ⊢
    rw [hx, map_zero]

/-- The restricted differential on `kerDiffSubalgebra lam d hd` vanishes identically. -/
theorem restrictDiff_kerDiff_eq_zero (lam : R) {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hd : IsLambdaDiffOp lam d) (hdB : IsLambdaDiffBracket lam B d) :
    (isLambdaDPSubalgebra_kerDiff lam hd hdB).restrictDiff = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [IsLambdaDPSubalgebra.coe_restrictDiff_apply, LinearMap.zero_apply, Subalgebra.coe_zero]
  exact (mem_kerDiffSubalgebra_iff lam d hd x.1).mp x.2

/-- Under `d ∘ₗ d = 0`, the image `{x ∈ ker d | ∃ u : A, d u = x}` of `d` is an ideal of
`kerDiffSubalgebra lam d hd`. -/
def imDiffIdeal (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d) (_hd2 : d ∘ₗ d = 0) :
    Ideal (kerDiffSubalgebra lam d hd) where
  carrier := {x : kerDiffSubalgebra lam d hd | ∃ u : A, d u = x.1}
  zero_mem' := ⟨0, map_zero d⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    rw [map_add, hu, hv]
    rfl
  smul_mem' c {x} hx := by
    obtain ⟨u, hu⟩ := hx
    refine ⟨c.1 * u, ?_⟩
    change d (c.1 * u) = c.1 * x.1
    rw [hd.map_mul, (mem_kerDiffSubalgebra_iff lam d hd c.1).mp c.2, zero_mul, zero_add,
      zero_mul, smul_zero, add_zero, hu]

/-- Membership in `imDiffIdeal lam d hd hd2`. -/
@[simp, grind =]
theorem mem_imDiffIdeal_iff (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) (x : kerDiffSubalgebra lam d hd) :
    x ∈ imDiffIdeal lam d hd hd2 ↔ ∃ u : A, d u = x.1 := Iff.rfl

/-- Under `d ∘ₗ d = 0`, `imDiffIdeal lam d hd hd2` is a `λ`-DP ideal of
`kerDiffSubalgebra lam d hd`, proved under standard Lean axioms. -/
theorem isLambdaDPIdeal_imDiffIdeal (lam : R) {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hd : IsLambdaDiffOp lam d) (hdB : IsLambdaDiffBracket lam B d)
    (hd2 : d ∘ₗ d = 0) :
    IsLambdaDPIdeal
      (B.restrictSubalgebra _ (isLambdaDPSubalgebra_kerDiff lam hd hdB).isPoissonSubalgebra)
      (isLambdaDPSubalgebra_kerDiff lam hd hdB).restrictDiff
      (imDiffIdeal lam d hd hd2) := by
  rw [isLambdaDPIdeal_iff, LinearMap.isPoissonIdeal_iff]
  refine ⟨fun y x hx ↦ ?_, fun x _ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := (mem_imDiffIdeal_iff lam d hd hd2 x).mp hx
    refine ⟨B y.1 u, ?_⟩
    rw [LinearMap.coe_restrictSubalgebra_apply]
    have hbr := (isLambdaDiffBracket_iff lam B d).mp hdB y.1 u
    have hy : d y.1 = 0 := (mem_kerDiffSubalgebra_iff lam d hd y.1).mp y.2
    simp only [hy, map_zero, LinearMap.zero_apply, zero_add, smul_zero, add_zero] at hbr
    rw [hbr, hu]
  · rw [restrictDiff_kerDiff_eq_zero lam hd hdB, LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- The cohomology `R`-algebra `ker d ⧸ im d` of a `λ`-differential operator `d` satisfying
`d ∘ₗ d = 0`. -/
@[expose] def cohomologyAlgebra (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) : Type _ :=
  kerDiffSubalgebra lam d hd ⧸ imDiffIdeal lam d hd hd2

/-- Commutative ring structure on `cohomologyAlgebra lam d hd hd2`. -/
instance instCommRingCohomologyAlgebra (lam : R) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hd2 : d ∘ₗ d = 0) :
    CommRing (cohomologyAlgebra lam d hd hd2) :=
  inferInstanceAs <| CommRing (kerDiffSubalgebra lam d hd ⧸ imDiffIdeal lam d hd hd2)

/-- `R`-algebra structure on `cohomologyAlgebra lam d hd hd2`. -/
instance instAlgebraCohomologyAlgebra (lam : R) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hd2 : d ∘ₗ d = 0) :
    Algebra R (cohomologyAlgebra lam d hd hd2) :=
  inferInstanceAs <| Algebra R (kerDiffSubalgebra lam d hd ⧸ imDiffIdeal lam d hd hd2)

/-- Canonical cohomology class `x + im d` associated to a cocycle `x : A` with `d x = 0`. -/
def cohomologyMk (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d) (hd2 : d ∘ₗ d = 0)
    (x : A) (hx : d x = 0) : cohomologyAlgebra lam d hd hd2 :=
  Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) ⟨x, (mem_kerDiffSubalgebra_iff lam d hd x).mpr hx⟩

/-- Definitional unfolding of `cohomologyMk`. -/
theorem cohomologyMk_def (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) (x : A) (hx : d x = 0) :
    cohomologyMk lam d hd hd2 x hx =
      Ideal.Quotient.mk (imDiffIdeal lam d hd hd2)
        ⟨x, (mem_kerDiffSubalgebra_iff lam d hd x).mpr hx⟩ := by rfl

/-- Universal `R`-algebra lift out of `cohomologyAlgebra lam d hd hd2` for any `R`-algebra
homomorphism out of `kerDiffSubalgebra lam d hd` vanishing on `imDiffIdeal lam d hd hd2`. -/
def cohomologyLiftₐ {lam : R} {d : A →ₗ[R] A} {hd : IsLambdaDiffOp lam d} {hd2 : d ∘ₗ d = 0}
    {C : Type*} [Ring C] [Algebra R C] (f : kerDiffSubalgebra lam d hd →ₐ[R] C)
    (hf : ∀ x ∈ imDiffIdeal lam d hd hd2, f x = 0) :
    cohomologyAlgebra lam d hd hd2 →ₐ[R] C :=
  Ideal.Quotient.liftₐ (imDiffIdeal lam d hd hd2) f hf

/-- Evaluation of `cohomologyLiftₐ` on cocycle cosets. -/
@[simp, grind =]
theorem cohomologyLiftₐ_mk {lam : R} {d : A →ₗ[R] A} {hd : IsLambdaDiffOp lam d}
    {hd2 : d ∘ₗ d = 0} {C : Type*} [Ring C] [Algebra R C]
    (f : kerDiffSubalgebra lam d hd →ₐ[R] C) (hf : ∀ x ∈ imDiffIdeal lam d hd hd2, f x = 0)
    (x : A) (hx : d x = 0) :
    cohomologyLiftₐ f hf (cohomologyMk lam d hd hd2 x hx) =
      f ⟨x, (mem_kerDiffSubalgebra_iff lam d hd x).mpr hx⟩ := by
  change Ideal.Quotient.liftₐ (imDiffIdeal lam d hd hd2) f hf
      (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2)
        ⟨x, (mem_kerDiffSubalgebra_iff lam d hd x).mpr hx⟩) = _
  rw [Ideal.Quotient.liftₐ_apply]
  exact Ideal.Quotient.lift_mk (imDiffIdeal lam d hd hd2) f.toRingHom hf

/-- Surjectivity of `cohomologyMk` onto `cohomologyAlgebra`. -/
theorem cohomologyMk_surjective (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) (z : cohomologyAlgebra lam d hd hd2) :
    ∃ (x : A) (hx : d x = 0), cohomologyMk lam d hd hd2 x hx = z := by
  obtain ⟨⟨x, hx⟩, rfl⟩ :=
    Ideal.Quotient.mk_surjective (z : kerDiffSubalgebra lam d hd ⧸ imDiffIdeal lam d hd hd2)
  exact ⟨x, (mem_kerDiffSubalgebra_iff lam d hd x).mp hx, rfl⟩

/-- Equality criterion for cohomology classes in `cohomologyAlgebra`. -/
theorem cohomologyMk_eq_iff (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) {x y : A} (hx : d x = 0) (hy : d y = 0) :
    cohomologyMk lam d hd hd2 x hx = cohomologyMk lam d hd hd2 y hy ↔
      ∃ u : A, d u = x - y := by
  change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2)
      ⟨x, (mem_kerDiffSubalgebra_iff lam d hd x).mpr hx⟩ =
    Ideal.Quotient.mk (imDiffIdeal lam d hd hd2)
      ⟨y, (mem_kerDiffSubalgebra_iff lam d hd y).mpr hy⟩ ↔ _
  rw [Ideal.Quotient.eq, mem_imDiffIdeal_iff]
  rfl

@[simp, grind =]
theorem cohomologyMk_zero (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) :
    cohomologyMk lam d hd hd2 0 (map_zero d) = 0 := by
  change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) 0 = _
  rfl

@[simp, grind =]
theorem cohomologyMk_one (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) :
    cohomologyMk lam d hd hd2 1 hd.map_one = 1 := by
  change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) 1 = _
  rfl

@[simp, grind =]
theorem cohomologyMk_add (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) {x y : A} (hx : d x = 0) (hy : d y = 0) :
    cohomologyMk lam d hd hd2 x hx + cohomologyMk lam d hd hd2 y hy =
      cohomologyMk lam d hd hd2 (x + y) (by rw [map_add, hx, hy, add_zero]) := by
  change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ +
      Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ = _
  rw [← map_add]
  apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
  exact Subtype.ext (Subalgebra.coe_add _ _ _)

@[simp, grind =]
theorem cohomologyMk_mul (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) {x y : A} (hx : d x = 0) (hy : d y = 0) :
    cohomologyMk lam d hd hd2 x hx * cohomologyMk lam d hd hd2 y hy =
      cohomologyMk lam d hd hd2 (x * y)
        (by rw [hd.map_mul, hx, hy]; simp) := by
  change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ *
      Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ = _
  rw [← map_mul]
  apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
  exact Subtype.ext (Subalgebra.coe_mul _ _ _)

@[simp, grind =]
theorem cohomologyMk_smul (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) (r : R) {x : A} (hx : d x = 0) :
    r • cohomologyMk lam d hd hd2 x hx =
      cohomologyMk lam d hd hd2 (r • x) (by rw [map_smul, hx, smul_zero]) := by
  change r • Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ = _
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
  apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
  exact Subtype.ext (Subalgebra.coe_smul _ r _)

@[simp, grind =]
theorem cohomologyMk_neg (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) {x : A} (hx : d x = 0) :
    -cohomologyMk lam d hd hd2 x hx =
      cohomologyMk lam d hd hd2 (-x) (by rw [map_neg, hx, neg_zero]) := by
  change -Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ = _
  rw [← map_neg]
  apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
  exact Subtype.ext (Subalgebra.coe_neg _)

@[simp, grind =]
theorem cohomologyMk_sub (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) {x y : A} (hx : d x = 0) (hy : d y = 0) :
    cohomologyMk lam d hd hd2 x hx - cohomologyMk lam d hd hd2 y hy =
      cohomologyMk lam d hd hd2 (x - y) (by rw [map_sub, hx, hy, sub_zero]) := by
  change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ -
      Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ = _
  rw [← map_sub]
  apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
  exact Subtype.ext (Subalgebra.coe_sub _ _)

/-- Induced `R`-bilinear Poisson bracket on `cohomologyAlgebra lam d hd hd2`. -/
def cohomologyBracket (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hB : B.IsPoissonBracket) (hd : IsLambdaDiffOp lam d) (hdB : IsLambdaDiffBracket lam B d)
    (hd2 : d ∘ₗ d = 0) :
    cohomologyAlgebra lam d hd hd2 →ₗ[R]
      cohomologyAlgebra lam d hd hd2 →ₗ[R] cohomologyAlgebra lam d hd hd2 :=
  (hB.isPoissonBracket_restrictSubalgebra _
    (isLambdaDPSubalgebra_kerDiff lam hd hdB).isPoissonSubalgebra).quotient
    (imDiffIdeal lam d hd hd2)
    (isLambdaDPIdeal_imDiffIdeal lam hd hdB hd2).isPoissonIdeal

/-- Evaluation of `cohomologyBracket` on cocycle cosets. -/
@[simp, grind =]
theorem cohomologyBracket_mk (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hB : B.IsPoissonBracket) (hd : IsLambdaDiffOp lam d) (hdB : IsLambdaDiffBracket lam B d)
    (hd2 : d ∘ₗ d = 0) {x y : A} (hx : d x = 0) (hy : d y = 0) :
    cohomologyBracket lam B d hB hd hdB hd2
        (cohomologyMk lam d hd hd2 x hx) (cohomologyMk lam d hd hd2 y hy) =
      cohomologyMk lam d hd hd2 (B x y) (by
        rw [(isLambdaDiffBracket_iff lam B d).mp hdB x y, hx, hy]
        simp) := by
  change (hB.isPoissonBracket_restrictSubalgebra _
      (isLambdaDPSubalgebra_kerDiff lam hd hdB).isPoissonSubalgebra).quotient
      (imDiffIdeal lam d hd hd2) (isLambdaDPIdeal_imDiffIdeal lam hd hdB hd2).isPoissonIdeal
      (Ideal.Quotient.mk _ _) (Ideal.Quotient.mk _ _) = _
  rw [LinearMap.IsPoissonBracket.quotient_mk_mk, cohomologyMk_def]
  apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
  exact Subtype.ext (LinearMap.coe_restrictSubalgebra_apply _ _ _ _ _)

/-- Induced `R`-linear differential operator on `cohomologyAlgebra lam d hd hd2` (identically zero
since cocycles satisfy `d x = 0`). -/
def cohomologyDiff (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) :
    cohomologyAlgebra lam d hd hd2 →ₗ[R] cohomologyAlgebra lam d hd hd2 := 0

/-- Definitional unfolding of `cohomologyDiff`. -/
theorem cohomologyDiff_def (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) :
    cohomologyDiff lam d hd hd2 = 0 := by rfl

/-- On cocycle cosets, `cohomologyDiff` acts by `x + im d ↦ d x + im d (= 0)`. -/
@[simp, grind =]
theorem cohomologyDiff_mk (lam : R) (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d)
    (hd2 : d ∘ₗ d = 0) {x : A} (hx : d x = 0) :
    cohomologyDiff lam d hd hd2 (cohomologyMk lam d hd hd2 x hx) =
      cohomologyMk lam d hd hd2 (d x) (by rw [hx, map_zero]) := by
  rw [cohomologyDiff, LinearMap.zero_apply]
  symm
  change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2)
    ⟨d x, (mem_kerDiffSubalgebra_iff lam d hd (d x)).mpr (by rw [hx, map_zero])⟩ =
      Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) 0
  rw [Ideal.Quotient.eq, sub_zero, mem_imDiffIdeal_iff]
  refine ⟨0, ?_⟩
  change d 0 = d x
  rw [map_zero, hx]

/-- For any `λ`-DP algebra `(A, B, d)` satisfying `d ∘ₗ d = 0`, the cohomology algebra
`(cohomologyAlgebra lam d _ hd2, cohomologyBracket ..., cohomologyDiff ...)` is a `λ`-DP algebra,
proved under standard Lean axioms. -/
theorem IsLambdaDP.cohomology {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hDP : IsLambdaDP lam B d) (hd2 : d ∘ₗ d = 0) :
    IsLambdaDP lam
      (cohomologyBracket lam B d
        hDP.isPoissonBracket
        ((isLambdaDP_iff lam B d).mp hDP).2.1
        ((isLambdaDP_iff lam B d).mp hDP).2.2
        hd2)
      (cohomologyDiff lam d ((isLambdaDP_iff lam B d).mp hDP).2.1 hd2) := by
  have hB := hDP.isPoissonBracket
  have hd := ((isLambdaDP_iff lam B d).mp hDP).2.1
  have hdB := ((isLambdaDP_iff lam B d).mp hDP).2.2
  rw [isLambdaDP_iff]
  refine ⟨?_, ?_, (isLambdaDiffBracket_iff _ _ _).mpr fun z₁ z₂ ↦ ?_⟩
  · rw [LinearMap.isPoissonBracket_iff]
    refine ⟨fun z ↦ ?_, fun z₁ z₂ z₃ ↦ ?_, fun z₁ z₂ z₃ ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := cohomologyMk_surjective lam d hd hd2 z
      rw [cohomologyBracket_mk]
      change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ =
        Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) 0
      apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
      exact Subtype.ext (hB.apply_self x)
    · obtain ⟨x, hx, rfl⟩ := cohomologyMk_surjective lam d hd hd2 z₁
      obtain ⟨y, hy, rfl⟩ := cohomologyMk_surjective lam d hd hd2 z₂
      obtain ⟨w, hw, rfl⟩ := cohomologyMk_surjective lam d hd hd2 z₃
      simp only [cohomologyBracket_mk, cohomologyMk_add]
      change Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) _ =
        Ideal.Quotient.mk (imDiffIdeal lam d hd hd2) 0
      apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
      exact Subtype.ext (hB.jacobi x y w)
    · obtain ⟨x, hx, rfl⟩ := cohomologyMk_surjective lam d hd hd2 z₁
      obtain ⟨y, hy, rfl⟩ := cohomologyMk_surjective lam d hd hd2 z₂
      obtain ⟨w, hw, rfl⟩ := cohomologyMk_surjective lam d hd hd2 z₃
      simp only [cohomologyMk_mul, cohomologyBracket_mk, cohomologyMk_add]
      apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam d hd hd2))
      exact Subtype.ext (hB.leibniz_right x y w)
  · rw [cohomologyDiff]
    exact isLambdaDiffOp_zero lam
  · rw [cohomologyDiff]
    simp only [LinearMap.zero_apply, map_zero, smul_zero, add_zero]

end CohomologyAlgebraDef

/-! ### 2. Functoriality and isomorphism invariance of `cohomologyAlgebra` -/

section CohomologyAlgebraFunctor

variable {R A B' C : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B'] [Algebra R B'] [CommRing C] [Algebra R C]

private def kerDiffSubalgebraMap {lam : R} {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'}
    (hdA : IsLambdaDiffOp lam dA) (hdB : IsLambdaDiffOp lam dB)
    (f : A →ₐ[R] B') (hf : IsLambdaDiffAlgHom dA dB f) :
    kerDiffSubalgebra lam dA hdA →ₐ[R] kerDiffSubalgebra lam dB hdB where
  toFun x := ⟨f x.1, by
    rw [mem_kerDiffSubalgebra_iff, ← (isLambdaDiffAlgHom_iff dA dB f).mp hf x.1,
      (mem_kerDiffSubalgebra_iff lam dA hdA x.1).mp x.2, map_zero]⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.1 y.1)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  commutes' r := Subtype.ext (f.commutes r)

/-- Functorial `R`-algebra homomorphism `cohomologyAlgebra lam dA hdA hdA2 →ₐ[R]
cohomologyAlgebra lam dB hdB hdB2` induced by a differential algebra homomorphism
`f : A →ₐ[R] B'`. -/
def cohomologyAlgHom {lam : R} {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hdB : IsLambdaDiffOp lam dB) (hdB2 : dB ∘ₗ dB = 0)
    (f : A →ₐ[R] B') (hf : IsLambdaDiffAlgHom dA dB f) :
    cohomologyAlgebra lam dA hdA hdA2 →ₐ[R] cohomologyAlgebra lam dB hdB hdB2 :=
  cohomologyLiftₐ
    ((Ideal.Quotient.mkₐ R (imDiffIdeal lam dB hdB hdB2)).comp
      (kerDiffSubalgebraMap hdA hdB f hf))
    fun x hx ↦ by
      obtain ⟨u, hu⟩ := (mem_imDiffIdeal_iff lam dA hdA hdA2 x).mp hx
      change Ideal.Quotient.mk (imDiffIdeal lam dB hdB hdB2) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_imDiffIdeal_iff]
      refine ⟨f u, ?_⟩
      change dB (f u) = f x.1
      rw [← (isLambdaDiffAlgHom_iff dA dB f).mp hf u, hu]

/-- Evaluation of `cohomologyAlgHom` on cocycle cosets. -/
@[simp, grind =]
theorem cohomologyAlgHom_mk {lam : R} {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hdB : IsLambdaDiffOp lam dB) (hdB2 : dB ∘ₗ dB = 0)
    (f : A →ₐ[R] B') (hf : IsLambdaDiffAlgHom dA dB f)
    (x : A) (hx : dA x = 0) :
    cohomologyAlgHom hdA hdA2 hdB hdB2 f hf (cohomologyMk lam dA hdA hdA2 x hx) =
      cohomologyMk lam dB hdB hdB2 (f x) (by
        rw [← (isLambdaDiffAlgHom_iff dA dB f).mp hf x, hx, map_zero]) := by
  rfl

/-- `cohomologyAlgHom` preserves identity homomorphisms. -/
@[simp]
theorem cohomologyAlgHom_id {lam : R} {dA : A →ₗ[R] A}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0) :
    cohomologyAlgHom hdA hdA2 hdA hdA2 (AlgHom.id R A)
      ((isLambdaDiffAlgHom_iff dA dA (AlgHom.id R A)).mpr fun _ ↦ rfl) =
      AlgHom.id R (cohomologyAlgebra lam dA hdA hdA2) := by
  apply AlgHom.ext
  intro z
  obtain ⟨x, hx, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z
  simp

/-- `cohomologyAlgHom` respects composition of differential algebra homomorphisms. -/
theorem cohomologyAlgHom_comp {lam : R} {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'} {dC : C →ₗ[R] C}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hdB : IsLambdaDiffOp lam dB) (hdB2 : dB ∘ₗ dB = 0)
    (hdC : IsLambdaDiffOp lam dC) (hdC2 : dC ∘ₗ dC = 0)
    {g : B' →ₐ[R] C} {f : A →ₐ[R] B'}
    (hg : IsLambdaDiffAlgHom dB dC g) (hf : IsLambdaDiffAlgHom dA dB f) :
    cohomologyAlgHom hdA hdA2 hdC hdC2 (g.comp f) (hg.comp hf) =
      (cohomologyAlgHom hdB hdB2 hdC hdC2 g hg).comp
        (cohomologyAlgHom hdA hdA2 hdB hdB2 f hf) := by
  apply AlgHom.ext
  intro z
  obtain ⟨x, hx, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z
  simp

/-- Every `λ`-DP algebra homomorphism `f : A →ₐ[R] B'` induces a `λ`-DP homomorphism
`cohomologyAlgHom` on cohomology algebras, proved under standard Lean axioms. -/
theorem IsLambdaDPHom.cohomology {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'}
    (hBA : BA.IsPoissonBracket) (hdA : IsLambdaDiffOp lam dA)
    (hdBA : IsLambdaDiffBracket lam BA dA) (hdA2 : dA ∘ₗ dA = 0)
    (hBB : BB.IsPoissonBracket) (hdB : IsLambdaDiffOp lam dB)
    (hdBB : IsLambdaDiffBracket lam BB dB) (hdB2 : dB ∘ₗ dB = 0)
    {f : A →ₐ[R] B'} (hf : IsLambdaDPHom BA dA BB dB f) :
    IsLambdaDPHom
      (cohomologyBracket lam BA dA hBA hdA hdBA hdA2)
      (cohomologyDiff lam dA hdA hdA2)
      (cohomologyBracket lam BB dB hBB hdB hdBB hdB2)
      (cohomologyDiff lam dB hdB hdB2)
      (cohomologyAlgHom hdA hdA2 hdB hdB2 f ((isLambdaDPHom_iff BA dA BB dB f).mp hf).2) := by
  have hf' := (isLambdaDPHom_iff BA dA BB dB f).mp hf
  refine (isLambdaDPHom_iff _ _ _ _ _).mpr
    ⟨(LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun z₁ z₂ ↦ ?_,
      (isLambdaDiffAlgHom_iff _ _ _).mpr fun z ↦ ?_⟩
  · obtain ⟨x, hx, hz₁⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₁
    obtain ⟨y, hy, hz₂⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₂
    rw [← hz₁, ← hz₂]
    simp only [cohomologyBracket_mk, cohomologyAlgHom_mk]
    apply congrArg (Ideal.Quotient.mk (imDiffIdeal lam dB hdB hdB2))
    exact Subtype.ext ((LinearMap.isPoissonAlgHom_iff BA BB f).mp hf'.1 x y)
  · simp [cohomologyDiff]

/-- Canonical `R`-algebra equivalence between cohomology algebras induced by a differential algebra
equivalence `e : A ≃ₐ[R] B'`. -/
def cohomologyAlgEquiv {lam : R} {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hdB : IsLambdaDiffOp lam dB) (hdB2 : dB ∘ₗ dB = 0)
    (e : A ≃ₐ[R] B') (he : IsLambdaDiffAlgHom dA dB e.toAlgHom) :
    cohomologyAlgebra lam dA hdA hdA2 ≃ₐ[R] cohomologyAlgebra lam dB hdB hdB2 :=
  AlgEquiv.ofAlgHom
    (cohomologyAlgHom hdA hdA2 hdB hdB2 e.toAlgHom he)
    (cohomologyAlgHom hdB hdB2 hdA hdA2 e.symm.toAlgHom (IsLambdaDiffAlgHom.symm_of_algEquiv he))
    (AlgHom.ext fun z ↦ by
      obtain ⟨y, hy, rfl⟩ := cohomologyMk_surjective lam dB hdB hdB2 z
      simp)
    (AlgHom.ext fun z ↦ by
      obtain ⟨x, hx, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z
      simp)

/-- Isomorphism invariance for `λ`-DP cohomology algebras: if `f : A →ₐ[R] B'` is an
isomorphism of `λ`-DP algebras and `dA ∘ₗ dA = 0`, `dB ∘ₗ dB = 0`, then `cohomologyAlgHom` is an
`IsLambdaDPIso` of cohomology `λ`-DP algebras, proved under standard Lean axioms. -/
theorem IsLambdaDPIso.cohomology {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'}
    (hBA : BA.IsPoissonBracket) (hdA : IsLambdaDiffOp lam dA)
    (hdBA : IsLambdaDiffBracket lam BA dA) (hdA2 : dA ∘ₗ dA = 0)
    (hBB : BB.IsPoissonBracket) (hdB : IsLambdaDiffOp lam dB)
    (hdBB : IsLambdaDiffBracket lam BB dB) (hdB2 : dB ∘ₗ dB = 0)
    {f : A →ₐ[R] B'} (hf : IsLambdaDPIso BA dA BB dB f) :
    IsLambdaDPIso
      (cohomologyBracket lam BA dA hBA hdA hdBA hdA2)
      (cohomologyDiff lam dA hdA hdA2)
      (cohomologyBracket lam BB dB hBB hdB hdBB hdB2)
      (cohomologyDiff lam dB hdB hdB2)
      (cohomologyAlgHom hdA hdA2 hdB hdB2 f
        ((isLambdaDPHom_iff BA dA BB dB f).mp ((isLambdaDPIso_iff _ _ _ _ _).mp hf).1).2) := by
  have hf' := (isLambdaDPIso_iff BA dA BB dB f).mp hf
  have heDiff : IsLambdaDiffAlgHom dA dB (AlgEquiv.ofBijective f hf'.2).toAlgHom :=
    ((isLambdaDPHom_iff BA dA BB dB f).mp hf'.1).2
  have heq :
      cohomologyAlgHom hdA hdA2 hdB hdB2 f heDiff =
        (cohomologyAlgEquiv hdA hdA2 hdB hdB2 (AlgEquiv.ofBijective f hf'.2) heDiff).toAlgHom :=
    rfl
  rw [isLambdaDPIso_iff]
  refine ⟨hf'.1.cohomology hBA hdA hdBA hdA2 hBB hdB hdBB hdB2, ?_⟩
  rw [heq]
  exact (cohomologyAlgEquiv hdA hdA2 hdB hdB2 (AlgEquiv.ofBijective f hf'.2) heDiff).bijective

end CohomologyAlgebraFunctor

/-! ### 3. Shifted `λ`-mDP cohomology under `(d + lam • id)^2 = 0` -/

section ModCohomology

variable {R A B' : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']

private lemma IsLambdaDiffAlgHom.add_smul_id (lam : R) {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'}
    {f : A →ₐ[R] B'} (hf : IsLambdaDiffAlgHom dA dB f) :
    IsLambdaDiffAlgHom (dA + lam • (LinearMap.id : A →ₗ[R] A))
      (dB + lam • (LinearMap.id : B' →ₗ[R] B')) f := by
  rw [isLambdaDiffAlgHom_iff] at hf ⊢
  intro a
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    AlgHom.map_smul_of_tower, hf a]

/-- Cohomology `R`-algebra `ker(d + lam • id) ⧸ im(d + lam • id)` attached to a modified
`λ`-differential operator `d` whose shifted differential `d + lam • id` squares to zero. -/
abbrev modCohomologyAlgebra (lam : R) (d : A →ₗ[R] A) (hd : IsModLambdaDiffOp lam d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0) : Type _ :=
  cohomologyAlgebra (0 : R) (d + lam • (LinearMap.id : A →ₗ[R] A))
    ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd) hShift2

/-- Canonical cohomology class `x + im(d + lam • id)` for `x` with `(d + lam • id) x = 0`. -/
def modCohomologyMk (lam : R) (d : A →ₗ[R] A) (hd : IsModLambdaDiffOp lam d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (x : A) (hx : (d + lam • (LinearMap.id : A →ₗ[R] A)) x = 0) :
    modCohomologyAlgebra lam d hd hShift2 :=
  cohomologyMk (0 : R) (d + lam • (LinearMap.id : A →ₗ[R] A))
    ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd) hShift2 x hx

/-- Definitional unfolding of `modCohomologyMk`. -/
theorem modCohomologyMk_def (lam : R) (d : A →ₗ[R] A) (hd : IsModLambdaDiffOp lam d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (x : A) (hx : (d + lam • (LinearMap.id : A →ₗ[R] A)) x = 0) :
    modCohomologyMk lam d hd hShift2 x hx =
      cohomologyMk (0 : R) (d + lam • (LinearMap.id : A →ₗ[R] A))
        ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd) hShift2 x hx := by rfl

/-- Induced Poisson bracket on `modCohomologyAlgebra`. -/
def modCohomologyBracket (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hB : B.IsPoissonBracket) (hd : IsModLambdaDiffOp lam d)
    (hdB : IsModLambdaDiffBracket lam B d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0) :
    modCohomologyAlgebra lam d hd hShift2 →ₗ[R]
      modCohomologyAlgebra lam d hd hShift2 →ₗ[R] modCohomologyAlgebra lam d hd hShift2 :=
  cohomologyBracket (0 : R) B (d + lam • (LinearMap.id : A →ₗ[R] A)) hB
    ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd)
    ((isModLambdaDiffBracket_iff_add_smul_id lam B d).mp hdB) hShift2

/-- Definitional unfolding of `modCohomologyBracket`. -/
theorem modCohomologyBracket_def (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hB : B.IsPoissonBracket) (hd : IsModLambdaDiffOp lam d)
    (hdB : IsModLambdaDiffBracket lam B d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0) :
    modCohomologyBracket lam B d hB hd hdB hShift2 =
      cohomologyBracket (0 : R) B (d + lam • (LinearMap.id : A →ₗ[R] A)) hB
        ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd)
        ((isModLambdaDiffBracket_iff_add_smul_id lam B d).mp hdB) hShift2 := by rfl

/-- Evaluation of `modCohomologyBracket` on shifted cocycle cosets. -/
@[simp, grind =]
theorem modCohomologyBracket_mk (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hB : B.IsPoissonBracket) (hd : IsModLambdaDiffOp lam d)
    (hdB : IsModLambdaDiffBracket lam B d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    {x y : A}
    (hx : (d + lam • (LinearMap.id : A →ₗ[R] A)) x = 0)
    (hy : (d + lam • (LinearMap.id : A →ₗ[R] A)) y = 0) :
    modCohomologyBracket lam B d hB hd hdB hShift2
        (modCohomologyMk lam d hd hShift2 x hx) (modCohomologyMk lam d hd hShift2 y hy) =
      modCohomologyMk lam d hd hShift2 (B x y) (by
        have hbr := (isLambdaDiffBracket_iff (0 : R) B
          (d + lam • (LinearMap.id : A →ₗ[R] A))).mp
          ((isModLambdaDiffBracket_iff_add_smul_id lam B d).mp hdB) x y
        simp only [hx, hy, map_zero, LinearMap.zero_apply, zero_smul, add_zero] at hbr
        exact hbr) := by
  exact cohomologyBracket_mk (0 : R) B (d + lam • (LinearMap.id : A →ₗ[R] A)) hB
    ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd)
    ((isModLambdaDiffBracket_iff_add_smul_id lam B d).mp hdB) hShift2 hx hy

/-- Induced modified `λ`-differential operator `-(lam • id)` on `modCohomologyAlgebra`, which
coincides with `x + im(d + lam • id) ↦ d x + im(d + lam • id)` on `ker(d + lam • id)`. -/
def modCohomologyDiff (lam : R) (d : A →ₗ[R] A) (hd : IsModLambdaDiffOp lam d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0) :
    modCohomologyAlgebra lam d hd hShift2 →ₗ[R] modCohomologyAlgebra lam d hd hShift2 :=
  -(lam • LinearMap.id)

/-- Definitional unfolding of `modCohomologyDiff`. -/
theorem modCohomologyDiff_def (lam : R) (d : A →ₗ[R] A) (hd : IsModLambdaDiffOp lam d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0) :
    modCohomologyDiff lam d hd hShift2 = -(lam • LinearMap.id) := by rfl

/-- Evaluation of `modCohomologyDiff` on `1`. -/
@[simp, grind =]
theorem modCohomologyDiff_one (lam : R) (d : A →ₗ[R] A) (hd : IsModLambdaDiffOp lam d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0) :
    modCohomologyDiff lam d hd hShift2 (1 : modCohomologyAlgebra lam d hd hShift2) =
      -(lam • (1 : modCohomologyAlgebra lam d hd hShift2)) := by
  rw [modCohomologyDiff, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply]

/-- On cocycles `x ∈ ker(d + lam • id)`, `modCohomologyDiff` evaluates to `modCohomologyMk (d x)`,
proved under standard Lean axioms. -/
@[simp, grind =]
theorem modCohomologyDiff_mk (lam : R) (d : A →ₗ[R] A) (hd : IsModLambdaDiffOp lam d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    {x : A} (hx : (d + lam • (LinearMap.id : A →ₗ[R] A)) x = 0) :
    modCohomologyDiff lam d hd hShift2 (modCohomologyMk lam d hd hShift2 x hx) =
      modCohomologyMk lam d hd hShift2 (d x) (by
        have hsum : d x + lam • x = 0 := hx
        have hdx : d x = -(lam • x) := eq_neg_of_add_eq_zero_left hsum
        have hstep : (d + lam • (LinearMap.id : A →ₗ[R] A)) (-(lam • x)) = 0 := by
          rw [map_neg, map_smul, hx, smul_zero, neg_zero]
        rwa [← hdx] at hstep) := by
  have hsum : d x + lam • x = 0 := hx
  have hdx : d x = -(lam • x) := eq_neg_of_add_eq_zero_left hsum
  change -(lam • cohomologyMk (0 : R) (d + lam • (LinearMap.id : A →ₗ[R] A)) _ hShift2 x hx) =
    cohomologyMk (0 : R) (d + lam • (LinearMap.id : A →ₗ[R] A)) _ hShift2 (d x) _
  rw [← neg_smul, cohomologyMk_smul]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  change (-lam) • x = d x
  rw [neg_smul, hdx]

/-- Repaired modified cohomology theorem: for any `λ`-mDP algebra `(A, B, d)` satisfying
`(d + lam • id) ∘ₗ (d + lam • id) = 0`, `modCohomologyAlgebra` is a `λ`-mDP algebra with bracket
`modCohomologyBracket` and differential `modCohomologyDiff`, proved under standard Lean axioms. -/
theorem IsModLambdaDP.modCohomology {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hmDP : IsModLambdaDP lam B d)
    (hShift2 :
      (d + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (d + lam • (LinearMap.id : A →ₗ[R] A)) = 0) :
    IsModLambdaDP lam
      (modCohomologyBracket lam B d
        hmDP.isPoissonBracket
        ((isModLambdaDP_iff lam B d).mp hmDP).2.1
        ((isModLambdaDP_iff lam B d).mp hmDP).2.2
        hShift2)
      (modCohomologyDiff lam d ((isModLambdaDP_iff lam B d).mp hmDP).2.1 hShift2) := by
  rw [isModLambdaDP_iff_add_smul_id, modCohomologyDiff, neg_add_cancel]
  exact ((isModLambdaDP_iff_add_smul_id lam B d).mp hmDP).cohomology hShift2

/-- Functorial `R`-algebra homomorphism on `modCohomologyAlgebra` induced by a differential
homomorphism `f : A →ₐ[R] B'`. -/
def modCohomologyAlgHom {lam : R} {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'}
    (hdA : IsModLambdaDiffOp lam dA)
    (hA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hdB : IsModLambdaDiffOp lam dB)
    (hB2 :
      (dB + lam • (LinearMap.id : B' →ₗ[R] B')) ∘ₗ
        (dB + lam • (LinearMap.id : B' →ₗ[R] B')) = 0)
    (f : A →ₐ[R] B') (hf : IsLambdaDiffAlgHom dA dB f) :
    modCohomologyAlgebra lam dA hdA hA2 →ₐ[R] modCohomologyAlgebra lam dB hdB hB2 :=
  cohomologyAlgHom ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA) hA2
    ((isModLambdaDiffOp_iff_add_smul_id lam dB).mp hdB) hB2
    f (hf.add_smul_id lam)

/-- Every `λ`-mDP algebra homomorphism `f : A →ₐ[R] B'` induces a `λ`-mDP homomorphism
`modCohomologyAlgHom`, proved under standard Lean axioms. -/
theorem IsLambdaDPHom.modCohomology {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'}
    (hBA : BA.IsPoissonBracket) (hdA : IsModLambdaDiffOp lam dA)
    (hdBA : IsModLambdaDiffBracket lam BA dA)
    (hA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hBB : BB.IsPoissonBracket) (hdB : IsModLambdaDiffOp lam dB)
    (hdBB : IsModLambdaDiffBracket lam BB dB)
    (hB2 :
      (dB + lam • (LinearMap.id : B' →ₗ[R] B')) ∘ₗ
        (dB + lam • (LinearMap.id : B' →ₗ[R] B')) = 0)
    {f : A →ₐ[R] B'} (hf : IsLambdaDPHom BA dA BB dB f) :
    IsLambdaDPHom
      (modCohomologyBracket lam BA dA hBA hdA hdBA hA2)
      (modCohomologyDiff lam dA hdA hA2)
      (modCohomologyBracket lam BB dB hBB hdB hdBB hB2)
      (modCohomologyDiff lam dB hdB hB2)
      (modCohomologyAlgHom hdA hA2 hdB hB2 f
        ((isLambdaDPHom_iff BA dA BB dB f).mp hf).2) := by
  have hf' := (isLambdaDPHom_iff BA dA BB dB f).mp hf
  have h0 := IsLambdaDPHom.cohomology hBA
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA)
    ((isModLambdaDiffBracket_iff_add_smul_id lam BA dA).mp hdBA) hA2
    hBB ((isModLambdaDiffOp_iff_add_smul_id lam dB).mp hdB)
    ((isModLambdaDiffBracket_iff_add_smul_id lam BB dB).mp hdBB) hB2
    ((isLambdaDPHom_iff BA _ BB _ f).mpr ⟨hf'.1, hf'.2.add_smul_id lam⟩)
  refine (isLambdaDPHom_iff _ _ _ _ _).mpr
    ⟨((isLambdaDPHom_iff _ _ _ _ _).mp h0).1, (isLambdaDiffAlgHom_iff _ _ _).mpr fun z ↦ ?_⟩
  simp [modCohomologyDiff]

/-- Isomorphism invariance for shifted `λ`-mDP cohomology algebras, proved under standard Lean
axioms. -/
theorem IsLambdaDPIso.modCohomology {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'}
    (hBA : BA.IsPoissonBracket) (hdA : IsModLambdaDiffOp lam dA)
    (hdBA : IsModLambdaDiffBracket lam BA dA)
    (hA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hBB : BB.IsPoissonBracket) (hdB : IsModLambdaDiffOp lam dB)
    (hdBB : IsModLambdaDiffBracket lam BB dB)
    (hB2 :
      (dB + lam • (LinearMap.id : B' →ₗ[R] B')) ∘ₗ
        (dB + lam • (LinearMap.id : B' →ₗ[R] B')) = 0)
    {f : A →ₐ[R] B'} (hf : IsLambdaDPIso BA dA BB dB f) :
    IsLambdaDPIso
      (modCohomologyBracket lam BA dA hBA hdA hdBA hA2)
      (modCohomologyDiff lam dA hdA hA2)
      (modCohomologyBracket lam BB dB hBB hdB hdBB hB2)
      (modCohomologyDiff lam dB hdB hB2)
      (modCohomologyAlgHom hdA hA2 hdB hB2 f
        ((isLambdaDPHom_iff BA dA BB dB f).mp ((isLambdaDPIso_iff _ _ _ _ _).mp hf).1).2) := by
  have hf' := (isLambdaDPIso_iff BA dA BB dB f).mp hf
  have hiso0 := IsLambdaDPIso.cohomology hBA
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA)
    ((isModLambdaDiffBracket_iff_add_smul_id lam BA dA).mp hdBA) hA2
    hBB ((isModLambdaDiffOp_iff_add_smul_id lam dB).mp hdB)
    ((isModLambdaDiffBracket_iff_add_smul_id lam BB dB).mp hdBB) hB2
    ((isLambdaDPIso_iff _ _ _ _ f).mpr
      ⟨(isLambdaDPHom_iff _ _ _ _ f).mpr
        ⟨((isLambdaDPHom_iff _ _ _ _ f).mp hf'.1).1,
          ((isLambdaDPHom_iff _ _ _ _ f).mp hf'.1).2.add_smul_id lam⟩,
        hf'.2⟩)
  refine (isLambdaDPIso_iff _ _ _ _ _).mpr
    ⟨hf'.1.modCohomology hBA hdA hdBA hA2 hBB hdB hdBB hB2,
      ((isLambdaDPIso_iff _ _ _ _ _).mp hiso0).2⟩

end ModCohomology

/-! ### 4. Discrepancy #3 counterexamples and non-vacuity witness -/

section CounterexamplesAndWitness

/-- Counterexample showing that a `λ`-DP algebra need not satisfy `d^2 = 0` or `im d ≤ ker d`: on
`Polynomial K` over any characteristic-zero field `K`, `Polynomial.derivative` defines a `0`-DP
algebra yet `(d ∘ₗ d) (X ^ 2) = 2 ≠ 0`, proved under standard Lean axioms. -/
theorem exists_isLambdaDP_zero_comp_ne_zero_polynomial (K : Type*) [Field K] [CharZero K] :
    let d : Polynomial K →ₗ[K] Polynomial K := Polynomial.derivative
    IsLambdaDP (0 : K) (0 : Polynomial K →ₗ[K] Polynomial K →ₗ[K] Polynomial K) d ∧
      d ∘ₗ d ≠ 0 ∧ ∃ u : Polynomial K, d u ∉ LinearMap.ker d := by
  intro d
  have hdd : d (d (Polynomial.X ^ 2)) = (2 : Polynomial K) := by
    change Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ 2)) = 2
    rw [Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Polynomial.derivative_X,
      mul_one, Nat.cast_ofNat, Polynomial.C_ofNat]
  refine ⟨?_, fun hcomp ↦ ?_, Polynomial.X ^ 2, fun hmem ↦ ?_⟩
  · rw [isLambdaDP_iff]
    refine ⟨LinearMap.isPoissonBracket_zero, ?_,
      (isLambdaDiffBracket_iff _ _ _).mpr fun _ _ ↦ by simp⟩
    rw [← isDiffOp_def, isDiffOp_iff]
    intro x y
    exact Polynomial.derivative_mul
  · have h2 := LinearMap.congr_fun hcomp (Polynomial.X ^ 2)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hdd] at h2
    have hev := congrArg (Polynomial.eval (0 : K)) h2
    simp only [Polynomial.eval_ofNat, Polynomial.eval_zero] at hev
    exact two_ne_zero hev
  · rw [LinearMap.mem_ker] at hmem
    rw [hdd] at hmem
    have hev := congrArg (Polynomial.eval (0 : K)) hmem
    simp only [Polynomial.eval_ofNat, Polynomial.eval_zero] at hev
    exact two_ne_zero hev

/-- Darboux-bracket counterexample showing that even with a nontrivial Poisson bracket over any
characteristic-zero field `K`, `IsLambdaDP (0 : K)` does not imply `d ∘ₗ d = 0`: for `d = {q, ·}`
on `MvPolynomial (Unit ⊕ Unit) K`, `d (d (p^2)) = 2 ≠ 0`, proved under standard Lean axioms. -/
theorem exists_isLambdaDP_zero_comp_ne_zero_darboux (K : Type*) [Field K] [CharZero K] :
    let P := MvPolynomial (Unit ⊕ Unit) K
    let B := MvPolynomial.darbouxBracket K Unit
    let d : P →ₗ[K] P :=
      ((MvPolynomial.isPoissonBracket_darbouxBracket K Unit).hamiltonianDerivation
        (MvPolynomial.X (Sum.inl ()))).toLinearMap
    IsLambdaDP (0 : K) B d ∧ B ≠ 0 ∧ d ∘ₗ d ≠ 0 ∧ ∃ u : P, d u ∉ LinearMap.ker d := by
  intro P B d
  have hB := MvPolynomial.isPoissonBracket_darbouxBracket K Unit
  let q : P := MvPolynomial.X (Sum.inl ())
  let p : P := MvPolynomial.X (Sum.inr ())
  have hd_eq : ∀ x : P, d x = B q x := fun x ↦ by
    simp only [d, B, q, LinearMap.IsPoissonBracket.hamiltonianDerivation_def]
  have hdp2 : d (d (p ^ 2)) = (2 : P) := by
    have h1 : d (p ^ 2) = (2 : K) • p := by
      rw [hd_eq, show p ^ 2 = p * p from sq p, hB.leibniz_right,
        MvPolynomial.darbouxBracket_X_inl_X_inr_self, one_mul, mul_one, two_smul]
    rw [h1, map_smul, hd_eq, MvPolynomial.darbouxBracket_X_inl_X_inr_self, two_smul,
      one_add_one_eq_two]
  have hne : (2 : P) ≠ 0 := by
    intro h20
    have hc := congrArg MvPolynomial.constantCoeff h20
    simp only [map_ofNat, map_zero] at hc
    exact two_ne_zero hc
  refine ⟨?_, fun hB0 ↦ ?_, fun hcomp ↦ hne ?_, p ^ 2, fun hmem ↦ hne ?_⟩
  · rw [isLambdaDP_iff]
    refine ⟨hB, ?_, (isLambdaDiffBracket_iff _ _ _).mpr fun x y ↦ ?_⟩
    · rw [← isDiffOp_def, isDiffOp_iff]
      intro x y
      rw [hd_eq, hd_eq, hd_eq]
      exact hB.leibniz_right q x y
    · simp only [zero_smul, add_zero, hd_eq]
      exact hB.leibniz_bracket q x y
  · have h1 := LinearMap.congr_fun (LinearMap.congr_fun hB0 q) p
    simp only [LinearMap.zero_apply] at h1
    change MvPolynomial.darbouxBracket K Unit q p = 0 at h1
    rw [MvPolynomial.darbouxBracket_X_inl_X_inr_self] at h1
    exact one_ne_zero h1
  · have := LinearMap.congr_fun hcomp (p ^ 2)
    rwa [LinearMap.comp_apply, LinearMap.zero_apply, hdp2] at this
  · rw [LinearMap.mem_ker] at hmem
    rwa [hdp2] at hmem

/-- Obstruction showing why naive zero-differential cohomology fails in the modified `λ`-DP case
for `lam ≠ 0` over any field `K` and nontrivial unital commutative `K`-algebra `A`:
(1) `d (d 1) = (lam * lam) • 1 ≠ 0` so `d ∘ₗ d ≠ 0`;
(2) `(1 : A) ∉ LinearMap.ker d` so `ker d` is not a unital subalgebra; and
(3) the zero map on any nontrivial unital `K`-algebra `H` is never a modified `λ`-differential
operator, proved under standard Lean axioms. -/
theorem not_coho_modLambdaDP_naive (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    [Nontrivial A] {lam : K} (hlam : lam ≠ 0) {B : A →ₗ[K] A →ₗ[K] A} {d : A →ₗ[K] A}
    (h : IsModLambdaDP lam B d) :
    (d ∘ₗ d) 1 = (lam * lam) • (1 : A) ∧
      d ∘ₗ d ≠ 0 ∧
      (1 : A) ∉ LinearMap.ker d ∧
      ∀ (H : Type*) [CommRing H] [Algebra K H] [Nontrivial H],
        ¬ IsModLambdaDiffOp lam (0 : H →ₗ[K] H) := by
  have hd : IsModLambdaDiffOp lam d := ((isModLambdaDP_iff lam B d).mp h).2.1
  have hd1 : d 1 = -(lam • (1 : A)) := hd.map_one
  have hdd1 : (d ∘ₗ d) 1 = (lam * lam) • (1 : A) := by
    rw [LinearMap.comp_apply, hd1, map_neg, map_smul, hd1, smul_neg, neg_neg, smul_smul]
  have h1ne : (lam • (1 : A)) ≠ 0 := by
    intro hz
    have hsm := (smul_eq_zero.mp hz).resolve_left hlam
    exact one_ne_zero hsm
  have h2ne : (lam * lam) • (1 : A) ≠ 0 := by
    intro hz
    have hsm := (smul_eq_zero.mp hz).resolve_left (mul_ne_zero hlam hlam)
    exact one_ne_zero hsm
  refine ⟨hdd1, fun hcomp ↦ h2ne ?_, fun hker ↦ h1ne ?_, fun H _ _ _ hz ↦ ?_⟩
  · have := LinearMap.congr_fun hcomp 1
    rwa [LinearMap.zero_apply, hdd1] at this
  · rw [LinearMap.mem_ker, hd1, neg_eq_zero] at hker
    exact hker
  · have hz1 := hz.map_one
    rw [LinearMap.zero_apply, zero_eq_neg] at hz1
    have h1 := (smul_eq_zero.mp hz1).resolve_left hlam
    exact one_ne_zero h1

private def tszeSquareZeroDiff (K : Type*) [Field K] :
    TrivSqZeroExt K (K × K) →ₗ[K] TrivSqZeroExt K (K × K) where
  toFun x := TrivSqZeroExt.inr (0, x.snd.1)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · apply Prod.ext <;> simp
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · simp
    · apply Prod.ext <;> simp

private lemma tszeSquareZeroDiff_apply (K : Type*) [Field K] (x : TrivSqZeroExt K (K × K)) :
    tszeSquareZeroDiff K x = TrivSqZeroExt.inr (0, x.snd.1) := rfl

private lemma tszeSquareZeroDiff_isDiffOp (K : Type*) [Field K] :
    IsDiffOp (tszeSquareZeroDiff K) := by
  rw [isDiffOp_iff]
  intro x y
  apply TrivSqZeroExt.ext
  · simp [tszeSquareZeroDiff_apply]
  · apply Prod.ext
    · simp [tszeSquareZeroDiff_apply, op_smul_eq_smul]
    · simp only [tszeSquareZeroDiff_apply, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, op_smul_eq_smul, zero_smul, add_zero,
        zero_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

private lemma tszeSquareZeroDiff_comp_self (K : Type*) [Field K] :
    tszeSquareZeroDiff K ∘ₗ tszeSquareZeroDiff K = 0 := by
  apply LinearMap.ext
  intro x
  apply TrivSqZeroExt.ext
  · simp [tszeSquareZeroDiff_apply]
  · apply Prod.ext <;> simp [tszeSquareZeroDiff_apply]

/-- Joint intended-domain non-vacuity witness for repaired `λ`-mDP cohomology over any field `K`
and nonzero weight `lam ≠ 0`: on `A = K[q, p] ⊗[K] TrivSqZeroExt K (K × K)`, the tensor Poisson
bracket `darbouxBracket ⊗ 0` admits a non-scalar modified `λ`-differential operator
`d ≠ -(lam • id)` with `(d + lam • id)^2 = 0` whose resulting shifted cohomology algebra
`modCohomologyAlgebra` is a nontrivial `λ`-mDP algebra with nonzero Poisson bracket and nonzero
differential `modCohomologyDiff`, proved under standard Lean axioms. -/
theorem nonvacuity_modCohomology_darbouxTensorSquareZero (K : Type*) [Field K] {lam : K}
    (hlam : lam ≠ 0) :
    let P := MvPolynomial (Unit ⊕ Unit) K
    let T := TrivSqZeroExt K (K × K)
    let B : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T) →ₗ[K] (P ⊗[K] T) :=
      (MvPolynomial.darbouxBracket K Unit).tensorPoisson (0 : T →ₗ[K] T →ₗ[K] T)
    ∃ (d : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))
      (hB : B.IsPoissonBracket)
      (hd : IsModLambdaDiffOp lam d)
      (hdB : IsModLambdaDiffBracket lam B d)
      (hShift2 :
        (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) ∘ₗ
          (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) = 0),
      IsModLambdaDP lam B d ∧
        d ≠ -(lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) ∧
        IsModLambdaDP lam
          (modCohomologyBracket lam B d hB hd hdB hShift2)
          (modCohomologyDiff lam d hd hShift2) ∧
        Nontrivial (modCohomologyAlgebra lam d hd hShift2) ∧
        modCohomologyBracket lam B d hB hd hdB hShift2 ≠ 0 ∧
        modCohomologyDiff lam d hd hShift2 ≠ 0 := by
  intro P T B
  let d₁ : P →ₗ[K] P := -(lam • LinearMap.id)
  let d₂ : T →ₗ[K] T := tszeSquareZeroDiff K - lam • LinearMap.id
  let d : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T) := tensorModLambdaDiffMap lam d₁ d₂
  have hDP1 : IsModLambdaDP lam (MvPolynomial.darbouxBracket K Unit) d₁ := by
    rw [isModLambdaDP_iff_add_smul_id, show d₁ + lam • LinearMap.id = 0 from neg_add_cancel _]
    exact (isLambdaDP_iff _ _ _).mpr ⟨MvPolynomial.isPoissonBracket_darbouxBracket K Unit,
      isLambdaDiffOp_zero 0, (isLambdaDiffBracket_iff _ _ _).mpr fun _ _ ↦ by simp⟩
  have hDP2 : IsModLambdaDP lam (0 : T →ₗ[K] T →ₗ[K] T) d₂ := by
    rw [isModLambdaDP_iff_add_smul_id,
      show d₂ + lam • LinearMap.id = tszeSquareZeroDiff K from sub_add_cancel _ _]
    exact (isLambdaDP_iff _ _ _).mpr ⟨LinearMap.isPoissonBracket_zero,
      (isDiffOp_def (tszeSquareZeroDiff K)).mp (tszeSquareZeroDiff_isDiffOp K),
      (isLambdaDiffBracket_iff _ _ _).mpr fun _ _ ↦ by simp⟩
  have hmDP : IsModLambdaDP lam B d := IsModLambdaDP.tensor hDP1 hDP2
  have hB : B.IsPoissonBracket := hmDP.isPoissonBracket
  have hd : IsModLambdaDiffOp lam d := ((isModLambdaDP_iff lam B d).mp hmDP).2.1
  have hdB : IsModLambdaDiffBracket lam B d := ((isModLambdaDP_iff lam B d).mp hmDP).2.2
  have hShift : d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T)) =
      TensorProduct.map (LinearMap.id : P →ₗ[K] P) (tszeSquareZeroDiff K) := by
    apply TensorProduct.ext'
    intro p u
    simp only [d, d₁, d₂, tensorModLambdaDiffMap_add_smul_id, neg_add_cancel, sub_add_cancel,
      tensorLambdaDiffMap_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_smul,
      add_zero, zero_add, TensorProduct.map_tmul, LinearMap.id_apply]
  have hShift2 :
      (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) ∘ₗ
        (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) = 0 := by
    rw [hShift]
    apply TensorProduct.ext'
    intro p u
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.zero_apply]
    have hu : tszeSquareZeroDiff K (tszeSquareZeroDiff K u) = 0 :=
      LinearMap.congr_fun (tszeSquareZeroDiff_comp_self K) u
    rw [hu, TensorProduct.tmul_zero]
  refine ⟨d, hB, hd, hdB, hShift2, hmDP, ?_⟩
  let H := modCohomologyAlgebra lam d hd hShift2
  let counit : (P ⊗[K] T) →ₐ[K] P :=
    Algebra.TensorProduct.lift (AlgHom.id K P)
      ((Algebra.ofId K P).comp (TrivSqZeroExt.fstHom K K (K × K)))
      (fun _ _ ↦ Commute.all _ _)
  have hcounit_tmul : ∀ (p : P) (u : T),
      counit (p ⊗ₜ[K] u) = p * algebraMap K P u.fst := fun p u ↦ by
    exact Algebra.TensorProduct.lift_tmul _ _ _ p u
  have hcounit_shift :
      ∀ z : P ⊗[K] T, counit ((d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) z) =
        0 := by
    intro z
    rw [hShift]
    induction z using TensorProduct.inductionOn with
    | tmul p u =>
      change counit (p ⊗ₜ[K] tszeSquareZeroDiff K u) = 0
      rw [hcounit_tmul, tszeSquareZeroDiff_apply, TrivSqZeroExt.fst_inr, map_zero, mul_zero]
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
  let π : H →ₐ[K] P :=
    cohomologyLiftₐ (counit.comp (Subalgebra.val _)) fun x hx ↦ by
      obtain ⟨z, hz⟩ := (mem_imDiffIdeal_iff _ _ _ hShift2 x).mp hx
      change counit x.1 = 0
      rw [← hz]
      exact hcounit_shift z
  have h10 : (1 : H) ≠ 0 := fun h0 ↦ by
    have hπ := congrArg π h0
    rw [map_one, map_zero] at hπ
    exact one_ne_zero hπ
  have hntH : Nontrivial H := ⟨⟨1, 0, h10⟩⟩
  refine ⟨fun hd_scal ↦ ?_, hmDP.modCohomology hShift2, hntH, fun hBH0 ↦ ?_, fun hdH0 ↦ ?_⟩
  · let evalSnd2 : (P ⊗[K] T) →ₗ[K] K :=
      (Algebra.TensorProduct.lid K K).toLinearMap ∘ₗ
        TensorProduct.map (MvPolynomial.aeval (fun _ : Unit ⊕ Unit ↦ (0 : K))).toLinearMap
          ((LinearMap.snd K K K) ∘ₗ TrivSqZeroExt.sndHom K (K × K))
    have hw :
        (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T)))
            ((1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((1 : K), (0 : K))) =
          (1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((0 : K), (1 : K)) := by
      rw [hShift, TensorProduct.map_tmul, LinearMap.id_apply, tszeSquareZeroDiff_apply,
        TrivSqZeroExt.snd_inr]
    have h0 :
        (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T)))
            ((1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((1 : K), (0 : K))) = 0 := by
      have := LinearMap.congr_fun
        (congrArg (· + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) hd_scal)
        ((1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((1 : K), (0 : K)))
      rwa [neg_add_cancel, LinearMap.zero_apply] at this
    have hev := congrArg evalSnd2 (hw.symm.trans h0)
    have hlhs :
        evalSnd2 ((1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((0 : K), (1 : K))) = (1 : K) := by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul]
      simp only [AlgHom.toLinearMap_apply, map_one, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearEquiv.coe_toLinearMap]
      exact (Algebra.TensorProduct.lid_tmul (1 : K) 1).trans (mul_one 1)
    rw [hlhs, map_zero] at hev
    exact one_ne_zero hev
  · let qT : P ⊗[K] T := MvPolynomial.X (Sum.inl ()) ⊗ₜ[K] (1 : T)
    let pT : P ⊗[K] T := MvPolynomial.X (Sum.inr ()) ⊗ₜ[K] (1 : T)
    have hqT : (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) qT = 0 := by
      rw [hShift]
      change (MvPolynomial.X (Sum.inl ()) : P) ⊗ₜ[K] tszeSquareZeroDiff K (1 : T) = 0
      rw [tszeSquareZeroDiff_apply, TrivSqZeroExt.snd_one]
      change (MvPolynomial.X (Sum.inl ()) : P) ⊗ₜ[K] TrivSqZeroExt.inr (0 : K × K) = 0
      rw [TrivSqZeroExt.inr_zero, TensorProduct.tmul_zero]
    have hpT : (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) pT = 0 := by
      rw [hShift]
      change (MvPolynomial.X (Sum.inr ()) : P) ⊗ₜ[K] tszeSquareZeroDiff K (1 : T) = 0
      rw [tszeSquareZeroDiff_apply, TrivSqZeroExt.snd_one]
      change (MvPolynomial.X (Sum.inr ()) : P) ⊗ₜ[K] TrivSqZeroExt.inr (0 : K × K) = 0
      rw [TrivSqZeroExt.inr_zero, TensorProduct.tmul_zero]
    have hbr := LinearMap.congr_fun (LinearMap.congr_fun hBH0
      (modCohomologyMk lam d hd hShift2 qT hqT))
      (modCohomologyMk lam d hd hShift2 pT hpT)
    simp only [modCohomologyBracket_mk, LinearMap.zero_apply] at hbr
    have hπ := congrArg π hbr
    rw [map_zero] at hπ
    change counit (B qT pT) = 0 at hπ
    simp only [B, qT, pT, LinearMap.tensorPoisson_tmul, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero, MvPolynomial.darbouxBracket_X_inl_X_inr_self, mul_one,
      hcounit_tmul, TrivSqZeroExt.fst_one, map_one] at hπ
    exact one_ne_zero hπ
  · have h1 := LinearMap.congr_fun hdH0 (1 : H)
    change modCohomologyDiff lam d hd hShift2 (1 : H) = 0 at h1
    rw [modCohomologyDiff_one, neg_eq_zero] at h1
    exact h10 ((smul_eq_zero.mp h1).resolve_left hlam)

end CounterexamplesAndWitness

end Papers.arxiv_2411_03046
