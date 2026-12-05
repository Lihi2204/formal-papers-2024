module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jinwoo Choi and Dohyeong Kim, "On a weak form of Ennola's conjecture about certain cubic number
fields", arXiv:2410.21158 (published in Research in Number Theory, 2025, DOI:
10.1007/s40993-025-00627-9), https://arxiv.org/abs/2410.21158. Original paper copyright (c)
2024-2025 Jinwoo Choi and Dohyeong Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.UnitEquation.ExceptionalUnit
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Ennola's Family of Non-Galois Totally Real Cubic Number Fields

This module formalizes the Section 1 setup of Ennola's cubic family
$f_l(X) = X^3 + (l - 1)X^2 - lX - 1 \in \mathbb{Z}[X]$ for $l \geq 3$: irreducibility over
$\mathbb{Q}$, the canonical number field $\mathbb{Q}(\epsilon_l)$ and its ring-of-integers
generator $\epsilon_l$, exceptionality and norm-one properties of $\epsilon_l$ and
$\epsilon_l - 1$, localization and $O(l^{-3})$ asymptotic brackets for the three real roots,
total reality, explicit real embeddings with trace and norm formulas, unit rank $2$,
non-Galoisness from the non-square discriminant $(l^2 + 3l - 1)^2 - 32$, finiteness and positivity
of the unit index $j_l = (\mathbb{U}_l : \langle -1, \epsilon_l, \epsilon_l - 1 \rangle)$, and
concrete verification of all invariants at $l = 3$.

## Main declarations

* `Ennola.ennolaPoly`, `Ennola.ennolaPoly_monic`, `Ennola.ennolaPoly_natDegree`,
  `Ennola.ennolaPoly_eval_zero`, `Ennola.ennolaPoly_eval_one`,
  `Ennola.ennolaPoly_irreducible_rat`, `Ennola.ennolaPoly_discr`,
  `Ennola.not_isSquare_ennolaPoly_discr`: defining polynomial $X^3 + (l - 1)X^2 - lX - 1$,
  irreducibility over $\mathbb{Q}$ for all $l \in \mathbb{Z}$, and non-square discriminant for
  $l \geq 3$.
* `Ennola.EnnolaField`, `Ennola.finrank_ennolaField`, `Ennola.gen`, `Ennola.minpoly_gen`,
  `Ennola.adjoin_gen_eq_top`: canonical model `AdjoinRoot` and its algebraic-integer generator.
* `Ennola.isExceptionalUnit_of_aeval`, `Ennola.ennolaUnit`, `Ennola.ennolaUnitSubOne`,
  `Ennola.norm_ennolaUnit_eq_one`, `Ennola.norm_ennolaUnitSubOne_eq_one`,
  `Ennola.minpoly_eq_ennolaPoly_of_aeval`, `Ennola.adjoin_eq_top_of_aeval`: exceptionality,
  explicit unit inverses, norm $1$, minimal polynomial, and generation for any root $\varepsilon$
  in a cubic number field.
* `Ennola.exists_real_roots_ennolaPoly`, `Ennola.ennolaPoly_real_roots_approx`: root isolation
  in $(-l, -1)$, $(-1, 0)$, and $(1, 2)$ for $l \geq 3$ and $O(l^{-3})$ error bounds for $l \geq 5$.
* `Ennola.isTotallyReal_of_aeval`, `Ennola.realEmbeddings_of_aeval`,
  `Ennola.rank_eq_two_of_aeval`, `Ennola.not_isGalois_of_aeval`: total reality, trace/norm
  formulas over $\mathbb{R}$, unit rank $2$, and non-Galoisness.
* `Ennola.unitSubgroup`, `Ennola.unitSubgroup_index_ne_zero`, `Ennola.unitIndex`,
  `Ennola.unitIndex_pos`, `Ennola.unitSubgroup_index_eq_unitIndex`,
  `Ennola.ennolaField_three_invariants`: finiteness, positivity, field-presentation invariance of
  the unit index $j_l$, and concrete verification at $l = 3$.

## Source correspondence

* `ennola_conjecture.tex`, `\section{Introduction}`, lines 40--86:
  * `\eqref{eq:1}`: `Ennola.ennolaPoly`, `Ennola.EnnolaField`, `Ennola.gen`,
    `Ennola.isExceptionalUnit_of_aeval`, `Ennola.ennolaUnit`, `Ennola.ennolaUnitSubOne`.
  * Unit rank $2$, total reality, non-Galoisness, and unit index $j_l$:
    `Ennola.isTotallyReal_of_aeval`, `Ennola.rank_eq_two_of_aeval`,
    `Ennola.not_isGalois_of_aeval`, `Ennola.unitSubgroup`, `Ennola.unitSubgroup_index_ne_zero`,
    `Ennola.unitIndex`, `Ennola.unitIndex_pos`, `Ennola.unitSubgroup_index_eq_unitIndex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_21158

open Polynomial NumberField NumberField.InfinitePlace NumberField.Units
open scoped IntermediateField NumberField

namespace Ennola

/-! ### 1. Ennola's Cubic Polynomial and Its Arithmetic Properties -/

/-- Ennola's cubic polynomial `X ^ 3 + C (l - 1) * X ^ 2 - C l * X - 1` over `ℤ`. -/
@[expose] noncomputable def ennolaPoly (l : ℤ) : ℤ[X] :=
  X ^ 3 + C (l - 1) * X ^ 2 - C l * X - 1

/-- Definitional unfolding of `Ennola.ennolaPoly`. -/
theorem ennolaPoly_def (l : ℤ) :
    ennolaPoly l = X ^ 3 + C (l - 1) * X ^ 2 - C l * X - 1 := rfl

/-- `Ennola.ennolaPoly l` factors as `X * (X - 1) * (X + C l) - 1`. -/
theorem ennolaPoly_eq_mul_sub_one (l : ℤ) :
    ennolaPoly l = X * (X - 1) * (X + C l) - 1 := by
  rw [ennolaPoly_def, C_sub, C_1]
  ring

/-- `Ennola.ennolaPoly l` is monic for every integer `l`. -/
@[simp]
theorem ennolaPoly_monic (l : ℤ) : (ennolaPoly l).Monic := by
  rw [ennolaPoly_def]
  monicity!

/-- `Ennola.ennolaPoly l` has natural degree `3` for every integer `l`. -/
@[simp]
theorem ennolaPoly_natDegree (l : ℤ) : (ennolaPoly l).natDegree = 3 := by
  rw [ennolaPoly_def]
  compute_degree!

/-- `Ennola.ennolaPoly l` has degree `3` for every integer `l`. -/
@[simp]
theorem ennolaPoly_degree (l : ℤ) : (ennolaPoly l).degree = 3 := by
  rw [degree_eq_natDegree (ennolaPoly_monic l).ne_zero, ennolaPoly_natDegree]
  norm_num

/-- `Ennola.ennolaPoly l` is nonzero for every integer `l`. -/
theorem ennolaPoly_ne_zero (l : ℤ) : ennolaPoly l ≠ 0 :=
  (ennolaPoly_monic l).ne_zero

/-- Evaluating `Ennola.ennolaPoly l` at `0` yields `-1`. -/
@[simp]
theorem ennolaPoly_eval_zero (l : ℤ) : (ennolaPoly l).eval 0 = -1 := by
  simp [ennolaPoly_def]

/-- Evaluating `Ennola.ennolaPoly l` at `1` yields `-1`. -/
@[simp]
theorem ennolaPoly_eval_one (l : ℤ) : (ennolaPoly l).eval 1 = -1 := by
  simp [ennolaPoly_def]

/-- Evaluation of `Ennola.ennolaPoly l` at `x` in any commutative ring. -/
theorem ennolaPoly_aeval {R : Type*} [CommRing R] (l : ℤ) (x : R) :
    aeval x (ennolaPoly l) = x ^ 3 + ((l : R) - 1) * x ^ 2 - (l : R) * x - 1 := by
  simp [ennolaPoly_def]

/-- Factored evaluation of `Ennola.ennolaPoly l` at `x` in any commutative ring. -/
theorem ennolaPoly_aeval_eq_mul_sub_one {R : Type*} [CommRing R] (l : ℤ) (x : R) :
    aeval x (ennolaPoly l) = x * (x - 1) * (x + (l : R)) - 1 := by
  rw [ennolaPoly_eq_mul_sub_one]
  simp

/-- Reduction of `Ennola.ennolaPoly l` modulo `2` is irreducible over `ZMod 2`. -/
private theorem ennolaPoly_map_zmod_two_irreducible (l : ℤ) :
    Irreducible ((ennolaPoly l).map (Int.castRingHom (ZMod 2))) := by
  have hdeg : ((ennolaPoly l).map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
    rw [(ennolaPoly_monic l).natDegree_map, ennolaPoly_natDegree]
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
  intro x hx
  rw [IsRoot.def, eval_map] at hx
  change aeval x (ennolaPoly l) = 0 at hx
  rw [ennolaPoly_aeval_eq_mul_sub_one] at hx
  have hx2 : x * (x - 1) = 0 := by fin_cases x <;> decide
  rw [hx2, zero_mul, zero_sub] at hx
  exact absurd hx (by decide)

/-- `Ennola.ennolaPoly l` is irreducible over `ℤ` for every integer `l`. -/
theorem ennolaPoly_irreducible (l : ℤ) : Irreducible (ennolaPoly l) :=
  Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) (ennolaPoly l)
    (ennolaPoly_monic l) (ennolaPoly_map_zmod_two_irreducible l)

/-- `(Ennola.ennolaPoly l).map (algebraMap ℤ ℚ)` is irreducible over `ℚ` for every `l : ℤ`. -/
theorem ennolaPoly_irreducible_rat (l : ℤ) :
    Irreducible ((ennolaPoly l).map (algebraMap ℤ ℚ)) := by
  rw [← (ennolaPoly_monic l).irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  exact ennolaPoly_irreducible l

/-- The cubic discriminant of `Ennola.ennolaPoly l` equals `(l ^ 2 + 3 * l - 1) ^ 2 - 32`. -/
theorem ennolaPoly_discr (l : ℤ) :
    (ennolaPoly l).discr = (l ^ 2 + 3 * l - 1) ^ 2 - 32 := by
  have hcub : ennolaPoly l = Cubic.toPoly ⟨1, l - 1, -l, -1⟩ := by
    simp only [Cubic.toPoly, ennolaPoly_def, C_1, one_mul, C_neg]
    ring
  rw [hcub, Cubic.toPoly_discr one_ne_zero, Cubic.discr]
  ring

/-- For `3 ≤ l`, the discriminant of `Ennola.ennolaPoly l` is strictly positive. -/
theorem ennolaPoly_discr_pos {l : ℤ} (hl : 3 ≤ l) : 0 < (ennolaPoly l).discr := by
  rw [ennolaPoly_discr]
  nlinarith

/-- For `3 ≤ l`, the discriminant of `Ennola.ennolaPoly l` is not a square in `ℤ`. -/
theorem not_isSquare_ennolaPoly_discr {l : ℤ} (hl : 3 ≤ l) :
    ¬ IsSquare (ennolaPoly l).discr := by
  rw [ennolaPoly_discr]
  rintro ⟨k, hk⟩
  have hm : 17 ≤ l ^ 2 + 3 * l - 1 := by nlinarith
  have hk0 : (l ^ 2 + 3 * l - 1) ^ 2 - 32 = |k| * |k| := by rw [abs_mul_abs_self]; exact hk
  have hprod : (l ^ 2 + 3 * l - 1 - |k|) * (l ^ 2 + 3 * l - 1 + |k|) = 32 := by linarith
  have hsum : 17 ≤ l ^ 2 + 3 * l - 1 + |k| := by linarith [abs_nonneg k]
  have hdiff_pos : 0 < l ^ 2 + 3 * l - 1 - |k| := by nlinarith
  have hdiff_le : l ^ 2 + 3 * l - 1 - |k| ≤ 1 := by nlinarith
  have hdiff_eq : l ^ 2 + 3 * l - 1 - |k| = 1 := by omega
  rw [hdiff_eq, one_mul] at hprod
  omega

/-! ### 2. Canonical Ennola Cubic Field `EnnolaField l` -/

/-- The canonical cubic number field `ℚ[X] / (ennolaPoly l)` associated to `l : ℤ`. -/
@[expose] def EnnolaField (l : ℤ) : Type :=
  AdjoinRoot ((ennolaPoly l).map (algebraMap ℤ ℚ))

/-- Irreducibility instance for `(Ennola.ennolaPoly l).map (algebraMap ℤ ℚ)`. -/
instance instFactIrreducibleEnnolaPoly (l : ℤ) :
    Fact (Irreducible ((ennolaPoly l).map (algebraMap ℤ ℚ))) :=
  ⟨ennolaPoly_irreducible_rat l⟩

/-- Field structure on `Ennola.EnnolaField l`. -/
noncomputable instance instFieldEnnolaField (l : ℤ) : Field (EnnolaField l) :=
  inferInstanceAs (Field (AdjoinRoot ((ennolaPoly l).map (algebraMap ℤ ℚ))))

/-- Number field structure on `Ennola.EnnolaField l`. -/
instance instNumberFieldEnnolaField (l : ℤ) : NumberField (EnnolaField l) :=
  inferInstanceAs (NumberField (AdjoinRoot ((ennolaPoly l).map (algebraMap ℤ ℚ))))

/-- The canonical Ennola cubic field `Ennola.EnnolaField l` has degree `3` over `ℚ`. -/
theorem finrank_ennolaField (l : ℤ) : Module.finrank ℚ (EnnolaField l) = 3 := by
  have hf : ((ennolaPoly l).map (algebraMap ℤ ℚ)) ≠ 0 :=
    ((ennolaPoly_monic l).map (algebraMap ℤ ℚ)).ne_zero
  change Module.finrank ℚ (AdjoinRoot ((ennolaPoly l).map (algebraMap ℤ ℚ))) = 3
  have h : Module.finrank ℚ (AdjoinRoot ((ennolaPoly l).map (algebraMap ℤ ℚ))) =
      ((ennolaPoly l).map (algebraMap ℤ ℚ)).natDegree := by
    rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim]
  simpa [(ennolaPoly_monic l).natDegree_map, ennolaPoly_natDegree] using h

/-- The canonical algebraic-integer root `ε_l` of `Ennola.ennolaPoly l` in `𝓞 (EnnolaField l)`. -/
@[expose] noncomputable def gen (l : ℤ) : 𝓞 (EnnolaField l) :=
  ⟨AdjoinRoot.root ((ennolaPoly l).map (algebraMap ℤ ℚ)),
    ⟨ennolaPoly l, ennolaPoly_monic l, by
      have h : eval₂ (AdjoinRoot.of ((ennolaPoly l).map (algebraMap ℤ ℚ)))
          (AdjoinRoot.root ((ennolaPoly l).map (algebraMap ℤ ℚ)))
          ((ennolaPoly l).map (algebraMap ℤ ℚ)) = 0 :=
        AdjoinRoot.eval₂_root _
      rw [eval₂_map] at h
      rwa [RingHom.ext_int
        ((AdjoinRoot.of ((ennolaPoly l).map (algebraMap ℤ ℚ))).comp (algebraMap ℤ ℚ))
        (Int.castRingHom _)] at h⟩⟩

/-- Coercion of `Ennola.gen l` to `Ennola.EnnolaField l` is `AdjoinRoot.root`. -/
@[simp]
theorem gen_coe (l : ℤ) :
    (gen l : EnnolaField l) = AdjoinRoot.root ((ennolaPoly l).map (algebraMap ℤ ℚ)) := rfl

/-- The canonical generator `Ennola.gen l` is a root of `Ennola.ennolaPoly l` in
`Ennola.EnnolaField l`. -/
theorem aeval_gen (l : ℤ) : aeval (gen l : EnnolaField l) (ennolaPoly l) = 0 := by
  rw [aeval_def]
  have h : eval₂ (AdjoinRoot.of ((ennolaPoly l).map (algebraMap ℤ ℚ)))
      (AdjoinRoot.root ((ennolaPoly l).map (algebraMap ℤ ℚ)))
      ((ennolaPoly l).map (algebraMap ℤ ℚ)) = 0 :=
    AdjoinRoot.eval₂_root _
  rw [eval₂_map] at h
  rwa [RingHom.ext_int
    ((AdjoinRoot.of ((ennolaPoly l).map (algebraMap ℤ ℚ))).comp (algebraMap ℤ ℚ))
    (Int.castRingHom _)] at h

/-! ### 3. Exceptional Units, Norm One, and Field-Presentation Properties -/

section Field

variable {l : ℤ} {K : Type*} [Field K]

private theorem aeval_ring_eq {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    ε ^ 3 + ((l : 𝓞 K) - 1) * ε ^ 2 - (l : 𝓞 K) * ε - 1 = 0 := by
  have h0 : aeval ε (ennolaPoly l) = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_zero, ← hε, ennolaPoly_aeval, ennolaPoly_aeval]
    simp
  rwa [ennolaPoly_aeval] at h0

/-- Any root `ε : 𝓞 K` of `Ennola.ennolaPoly l` satisfies `Ring.IsExceptionalUnit ε`, with
explicit inverses `ε ^ 2 + (l - 1) * ε - l` for `ε` and `(ε - 1) ^ 2 + (l + 2) * (ε - 1) + (l + 1)`
for `ε - 1`. -/
theorem isExceptionalUnit_of_aeval {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) : Ring.IsExceptionalUnit ε := by
  have h0 := aeval_ring_eq hε
  have h1 : ε * (ε ^ 2 + ((l : 𝓞 K) - 1) * ε - (l : 𝓞 K)) = 1 := by linear_combination h0
  have h2 : (1 - ε) * (-((ε - 1) ^ 2 + ((l : 𝓞 K) + 2) * (ε - 1) +
      ((l : 𝓞 K) + 1))) = 1 := by
    linear_combination h0
  rw [Ring.isExceptionalUnit_iff]
  exact ⟨IsUnit.of_mul_eq_one _ h1, IsUnit.of_mul_eq_one _ h2⟩

/-- A root `ε : 𝓞 K` of `Ennola.ennolaPoly l` as an element of `(𝓞 K)ˣ`. -/
@[expose] noncomputable def ennolaUnit (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    (𝓞 K)ˣ :=
  Units.mk ε (ε ^ 2 + ((l : 𝓞 K) - 1) * ε - (l : 𝓞 K))
    (by linear_combination aeval_ring_eq hε)
    (by linear_combination aeval_ring_eq hε)

/-- The shifted root `ε - 1 : 𝓞 K` of `Ennola.ennolaPoly l` as an element of `(𝓞 K)ˣ`. -/
@[expose] noncomputable def ennolaUnitSubOne (ε : 𝓞 K)
    (hε : aeval (ε : K) (ennolaPoly l) = 0) : (𝓞 K)ˣ :=
  Units.mk (ε - 1) ((ε - 1) ^ 2 + ((l : 𝓞 K) + 2) * (ε - 1) + ((l : 𝓞 K) + 1))
    (by linear_combination aeval_ring_eq hε)
    (by linear_combination aeval_ring_eq hε)

/-- Underlying integer of `Ennola.ennolaUnit ε hε` is `ε`. -/
@[simp]
theorem coe_ennolaUnit (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    (ennolaUnit ε hε : 𝓞 K) = ε := rfl

/-- Underlying integer of `Ennola.ennolaUnitSubOne ε hε` is `ε - 1`. -/
@[simp]
theorem coe_ennolaUnitSubOne (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    (ennolaUnitSubOne ε hε : 𝓞 K) = ε - 1 := rfl

/-- The subgroup of `(𝓞 K)ˣ` generated by `-1`, `ε`, and `ε - 1`. -/
@[expose] noncomputable def unitSubgroup (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    Subgroup (𝓞 K)ˣ :=
  Subgroup.closure {(-1 : (𝓞 K)ˣ), ennolaUnit ε hε, ennolaUnitSubOne ε hε}

/-- Definitional characterization of `Ennola.unitSubgroup`. -/
theorem unitSubgroup_def (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    unitSubgroup ε hε =
      Subgroup.closure {(-1 : (𝓞 K)ˣ), ennolaUnit ε hε, ennolaUnitSubOne ε hε} := rfl

end Field

section NumberField

variable {l : ℤ} {K : Type*} [Field K] [NumberField K]

/-- Minimal polynomial over `ℚ` of any root `(ε : K)` of `Ennola.ennolaPoly l`. -/
theorem minpoly_rat_eq_ennolaPoly_of_aeval {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    minpoly ℚ (ε : K) = (ennolaPoly l).map (algebraMap ℤ ℚ) := by
  refine (minpoly.unique ℚ (ε : K) ((ennolaPoly_monic l).map (algebraMap ℤ ℚ)) ?_ ?_).symm
  · rwa [aeval_map_algebraMap]
  · intro q hqm hq
    have hdvd : (ennolaPoly l).map (algebraMap ℤ ℚ) ∣ q := by
      have hirr := ennolaPoly_irreducible_rat l
      have hmin : minpoly ℚ (ε : K) ∣ (ennolaPoly l).map (algebraMap ℤ ℚ) :=
        minpoly.dvd ℚ (ε : K) (by rwa [aeval_map_algebraMap])
      rcases hirr.dvd_iff.mp hmin with hunit | hassoc
      · exact absurd (natDegree_eq_zero_of_isUnit hunit)
          (minpoly.natDegree_pos (IsIntegral.of_finite ℚ (ε : K))).ne'
      · exact hassoc.dvd.trans (minpoly.dvd ℚ (ε : K) hq)
    exact Polynomial.degree_le_of_dvd hdvd hqm.ne_zero

/-- Any root `ε : 𝓞 K` of `Ennola.ennolaPoly l` has minimal polynomial `Ennola.ennolaPoly l` over
`ℤ`. -/
theorem minpoly_eq_ennolaPoly_of_aeval {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) : minpoly ℤ ε = ennolaPoly l := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← NumberField.RingOfIntegers.minpoly_rat_coe, minpoly_rat_eq_ennolaPoly_of_aeval hε]

/-- The minimal polynomial over `ℤ` of `Ennola.gen l` is `Ennola.ennolaPoly l`. -/
theorem minpoly_gen (l : ℤ) : minpoly ℤ (gen l) = ennolaPoly l :=
  minpoly_eq_ennolaPoly_of_aeval (aeval_gen l)

/-- Any root `ε : 𝓞 K` of `Ennola.ennolaPoly l` in a cubic number field generates `K` over
`ℚ`. -/
theorem adjoin_eq_top_of_aeval (hfin : Module.finrank ℚ K = 3) {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) : Algebra.adjoin ℚ {(ε : K)} = ⊤ := by
  rw [← Algebra.toSubmodule_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsAlgebraic.of_finite ℚ (ε : K))]
  change Module.finrank ℚ ℚ⟮(ε : K)⟯ = Module.finrank ℚ K
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ (ε : K)),
    minpoly_rat_eq_ennolaPoly_of_aeval hε, (ennolaPoly_monic l).natDegree_map,
    ennolaPoly_natDegree, hfin]

/-- The canonical generator `Ennola.gen l` generates `Ennola.EnnolaField l` as a `ℚ`-algebra. -/
theorem adjoin_gen_eq_top (l : ℤ) : Algebra.adjoin ℚ {(gen l : EnnolaField l)} = ⊤ :=
  adjoin_eq_top_of_aeval (finrank_ennolaField l) (aeval_gen l)

/-- The norm `Algebra.norm ℚ (ennolaUnit ε hε : K)` equals `1`. -/
theorem norm_ennolaUnit_eq_one (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    Algebra.norm ℚ (ennolaUnit ε hε : K) = 1 := by
  have hint : IsIntegral ℚ (ε : K) := IsIntegral.of_finite ℚ (ε : K)
  have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (IntermediateField.adjoin.powerBasis hint)
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_dim,
    IntermediateField.minpoly_gen, minpoly_rat_eq_ennolaPoly_of_aeval hε,
    (ennolaPoly_monic l).natDegree_map, ennolaPoly_natDegree, coeff_map, ennolaPoly_def] at hpb
  have hcoeff : (X ^ 3 + C (l - 1) * X ^ 2 - C l * X - 1 : ℤ[X]).coeff 0 = -1 := by simp
  rw [hcoeff, map_neg, map_one] at hpb
  have hadj := Algebra.norm_eq_norm_adjoin ℚ (ε : K)
  change Algebra.norm ℚ (ε : K) = _
  rw [hadj, hpb]
  norm_num

/-- The norm `Algebra.norm ℚ (ennolaUnitSubOne ε hε : K)` equals `1`. -/
theorem norm_ennolaUnitSubOne_eq_one (ε : 𝓞 K) (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    Algebra.norm ℚ (ennolaUnitSubOne ε hε : K) = 1 := by
  have hint : IsIntegral ℚ ((ε - 1 : 𝓞 K) : K) := IsIntegral.of_finite ℚ _
  have hmap : (ennolaPoly l).map (algebraMap ℤ ℚ) =
      X * (X - 1) * (X + C (l : ℚ)) - 1 := by
    rw [ennolaPoly_eq_mul_sub_one]
    simp
  have hmin : minpoly ℚ ((ε - 1 : 𝓞 K) : K) =
      X ^ 3 + C (l + 2 : ℚ) * X ^ 2 + C (l + 1 : ℚ) * X - 1 := by
    have hcoe : ((ε - 1 : 𝓞 K) : K) = (ε : K) - algebraMap ℚ K 1 := by simp
    rw [hcoe, minpoly.sub_algebraMap, minpoly_rat_eq_ennolaPoly_of_aeval hε, hmap]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp, C_add, C_1, C_ofNat]
    ring
  have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (IntermediateField.adjoin.powerBasis hint)
  have hdeg : (X ^ 3 + C (l + 2 : ℚ) * X ^ 2 + C (l + 1 : ℚ) * X - 1 : ℚ[X]).natDegree = 3 := by
    compute_degree!
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_dim,
    IntermediateField.minpoly_gen, hmin, hdeg] at hpb
  have hcoeff :
      (X ^ 3 + C (l + 2 : ℚ) * X ^ 2 + C (l + 1 : ℚ) * X - 1 : ℚ[X]).coeff 0 = -1 := by
    simp
  rw [hcoeff] at hpb
  have hadj := Algebra.norm_eq_norm_adjoin ℚ ((ε - 1 : 𝓞 K) : K)
  change Algebra.norm ℚ ((ε - 1 : 𝓞 K) : K) = _
  rw [hadj, hpb]
  norm_num

private noncomputable def ennolaFieldAlgHom {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) : EnnolaField l →ₐ[ℚ] K :=
  let φ0 : AdjoinRoot ((ennolaPoly l).map (algebraMap ℤ ℚ)) →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom ((ennolaPoly l).map (algebraMap ℤ ℚ)) (Algebra.ofId ℚ K) (ε : K) (by
      rw [Algebra.toRingHom_ofId, ← aeval_def, aeval_map_algebraMap]
      exact hε)
  { toFun := φ0
    map_one' := φ0.map_one
    map_mul' := φ0.map_mul
    map_zero' := φ0.map_zero
    map_add' := φ0.map_add
    commutes' := fun q ↦ by
      rw [RingHom.ext_rat (algebraMap ℚ (EnnolaField l))
        (algebraMap ℚ (AdjoinRoot ((ennolaPoly l).map (algebraMap ℤ ℚ))))]
      exact φ0.commutes q }

private theorem ennolaFieldAlgHom_apply {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) (x : EnnolaField l) :
    ennolaFieldAlgHom hε x =
      AdjoinRoot.liftAlgHom ((ennolaPoly l).map (algebraMap ℤ ℚ)) (Algebra.ofId ℚ K) (ε : K)
        (by rw [Algebra.toRingHom_ofId, ← aeval_def, aeval_map_algebraMap]; exact hε) x :=
  rfl

/-- Any cubic number field containing a root `ε` of `Ennola.ennolaPoly l` is isomorphic over `ℚ`
to `Ennola.EnnolaField l` via an isomorphism sending `Ennola.gen l` to `ε`. -/
noncomputable def ennolaFieldAlgEquiv (hfin : Module.finrank ℚ K = 3) {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) : EnnolaField l ≃ₐ[ℚ] K :=
  AlgEquiv.ofBijective (ennolaFieldAlgHom hε)
    (⟨(ennolaFieldAlgHom hε).injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (ennolaFieldAlgHom hε).toLinearMap)
        ((finrank_ennolaField l).trans hfin.symm)).mp (ennolaFieldAlgHom hε).injective⟩ :
      Function.Bijective (ennolaFieldAlgHom hε))

/-- `Ennola.ennolaFieldAlgEquiv` sends the canonical generator `Ennola.gen l` to `ε`. -/
theorem ennolaFieldAlgEquiv_gen (hfin : Module.finrank ℚ K = 3) {ε : 𝓞 K}
    (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    ennolaFieldAlgEquiv hfin hε (gen l : EnnolaField l) = (ε : K) := by
  have h1 : ennolaFieldAlgEquiv hfin hε (gen l : EnnolaField l) =
      ennolaFieldAlgHom hε (gen l : EnnolaField l) :=
    AlgEquiv.ofBijective_apply (ennolaFieldAlgHom hε) _ (gen l : EnnolaField l)
  rw [h1, ennolaFieldAlgHom_apply, gen_coe, AdjoinRoot.liftAlgHom_root]

end NumberField

/-! ### 4. Real Roots and Asymptotic Estimates for `ennolaPoly l` -/

private theorem ennolaPoly_real_eval (l : ℤ) (x : ℝ) :
    ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x = x * (x - 1) * (x + l) - 1 := by
  rw [eval_map]
  change aeval x (ennolaPoly l) = _
  rw [ennolaPoly_aeval_eq_mul_sub_one]

private theorem exists_root_Ioo_of_neg_pos {l : ℤ} {a b : ℝ} (hab : a < b)
    (ha : ((ennolaPoly l).map (Int.castRingHom ℝ)).eval a < 0)
    (hb : 0 < ((ennolaPoly l).map (Int.castRingHom ℝ)).eval b) :
    ∃ α ∈ Set.Ioo a b, ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α := by
  have h0 : (0 : ℝ) ∈ Set.Ioo
      (((ennolaPoly l).map (Int.castRingHom ℝ)).eval a)
      (((ennolaPoly l).map (Int.castRingHom ℝ)).eval b) := ⟨ha, hb⟩
  have hc : ContinuousOn (fun x ↦ ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x) (Set.Icc a b) :=
    ((ennolaPoly l).map (Int.castRingHom ℝ)).continuous.continuousOn
  obtain ⟨α, hα, hα0⟩ := intermediate_value_Ioo hab.le hc h0
  exact ⟨α, hα, hα0⟩

private theorem exists_root_Ioo_of_pos_neg {l : ℤ} {a b : ℝ} (hab : a < b)
    (ha : 0 < ((ennolaPoly l).map (Int.castRingHom ℝ)).eval a)
    (hb : ((ennolaPoly l).map (Int.castRingHom ℝ)).eval b < 0) :
    ∃ α ∈ Set.Ioo a b, ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α := by
  have h0 : (0 : ℝ) ∈ Set.Ioo
      (((ennolaPoly l).map (Int.castRingHom ℝ)).eval b)
      (((ennolaPoly l).map (Int.castRingHom ℝ)).eval a) := ⟨hb, ha⟩
  have hc : ContinuousOn (fun x ↦ ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x) (Set.Icc a b) :=
    ((ennolaPoly l).map (Int.castRingHom ℝ)).continuous.continuousOn
  obtain ⟨α, hα, hα0⟩ := intermediate_value_Ioo' hab.le hc h0
  exact ⟨α, hα, hα0⟩

private theorem ennolaPoly_real_eq_prod_of_roots {l : ℤ} {α₁ α₂ α₃ : ℝ}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hr₁ : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₁)
    (hr₂ : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₂)
    (hr₃ : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₃) :
    (ennolaPoly l).map (Int.castRingHom ℝ) = (X - C α₁) * (X - C α₂) * (X - C α₃) := by
  set p := (ennolaPoly l).map (Int.castRingHom ℝ) with hp
  have hp_monic : p.Monic := (ennolaPoly_monic l).map (Int.castRingHom ℝ)
  have hp_deg : p.natDegree = 3 := by
    rw [hp, (ennolaPoly_monic l).natDegree_map, ennolaPoly_natDegree]
  obtain ⟨q, hqdeg, hqfac⟩ :=
    Polynomial.exists_natDegree_eq_two_of_natDegree_eq_three_of_isRoot hp_deg hr₁
  have hqmon : q.Monic := (monic_X_sub_C α₁).of_mul_monic_left (hqfac ▸ hp_monic)
  have hqroot : q.IsRoot α₂ := by
    rw [hqfac, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C] at hr₂
    exact (mul_eq_zero.mp hr₂).resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hqroot
  have hrmon : r.Monic := (monic_X_sub_C α₂).of_mul_monic_left (hr ▸ hqmon)
  have hrdeg : r.natDegree = 1 := by
    have := congrArg natDegree hr
    rw [hqdeg, (monic_X_sub_C α₂).natDegree_mul' hrmon.ne_zero, natDegree_X_sub_C] at this
    omega
  have hrroot : r.IsRoot α₃ := by
    simp only [hqfac, hr, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C] at hr₃
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hr₃).resolve_left
      (sub_ne_zero.mpr h13.symm))).resolve_left (sub_ne_zero.mpr h23.symm)
  have hr_eq : r = X - C α₃ := by
    have := hrmon.eq_X_add_C hrdeg
    have hev : α₃ + r.coeff 0 = 0 := by
      have h := hrroot
      rw [IsRoot.def, this, eval_add, eval_X, eval_C] at h
      exact h
    rw [this, show r.coeff 0 = -α₃ by linarith, C_neg, ← sub_eq_add_neg]
  rw [hqfac, hr, hr_eq, mul_assoc]

/-- For every integer `l ≥ 3`, `Ennola.ennolaPoly l` has three distinct real roots
`α₃ ∈ (-l, -1)`, `α₂ ∈ (-1, 0)`, and `α₁ ∈ (1, 2)`, and splits over `ℝ` as
`(X - C α₁) * (X - C α₂) * (X - C α₃)`. -/
theorem exists_real_roots_ennolaPoly {l : ℤ} (hl : 3 ≤ l) :
    ∃ α₁ α₂ α₃ : ℝ, (1 < α₁ ∧ α₁ < 2) ∧ (-1 < α₂ ∧ α₂ < 0) ∧ (-(l : ℝ) < α₃ ∧ α₃ < -1) ∧
      ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₁ ∧
      ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₂ ∧
      ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₃ ∧
      (ennolaPoly l).map (Int.castRingHom ℝ) = (X - C α₁) * (X - C α₂) * (X - C α₃) := by
  have hlR : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 : ((ennolaPoly l).map (Int.castRingHom ℝ)).eval 1 < 0 := by
    rw [ennolaPoly_real_eval]; norm_num
  have h2 : 0 < ((ennolaPoly l).map (Int.castRingHom ℝ)).eval 2 := by
    rw [ennolaPoly_real_eval]; linarith
  have h0 : ((ennolaPoly l).map (Int.castRingHom ℝ)).eval 0 < 0 := by
    rw [ennolaPoly_real_eval]; norm_num
  have hm1 : 0 < ((ennolaPoly l).map (Int.castRingHom ℝ)).eval (-1) := by
    rw [ennolaPoly_real_eval]; linarith
  have hml : ((ennolaPoly l).map (Int.castRingHom ℝ)).eval (-(l : ℝ)) < 0 := by
    rw [ennolaPoly_real_eval]; norm_num
  obtain ⟨α₁, hα₁, hr₁⟩ := exists_root_Ioo_of_neg_pos (by norm_num) h1 h2
  obtain ⟨α₂, hα₂, hr₂⟩ := exists_root_Ioo_of_pos_neg (by norm_num) hm1 h0
  obtain ⟨α₃, hα₃, hr₃⟩ := exists_root_Ioo_of_neg_pos (by linarith) hml hm1
  refine ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hr₁, hr₂, hr₃, ?_⟩
  exact ennolaPoly_real_eq_prod_of_roots (by linarith [hα₁.1, hα₂.2])
    (by linarith [hα₁.1, hα₃.2]) (by linarith [hα₂.1, hα₃.2]) hr₁ hr₂ hr₃

/-- For `5 ≤ l`, the three real roots of `Ennola.ennolaPoly l` satisfy the `O(l⁻³)` asymptotic
brackets around `1 + l⁻¹ - 2l⁻²`, `-l⁻¹ + l⁻²`, and `-l + l⁻²`. -/
theorem ennolaPoly_real_roots_approx {l : ℤ} (hl : 5 ≤ l) {α₁ α₂ α₃ : ℝ}
    (h₁ : 1 < α₁ ∧ α₁ < 2) (h₂ : -1 < α₂ ∧ α₂ < 0) (h₃ : -(l : ℝ) < α₃ ∧ α₃ < -1)
    (hr₁ : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₁)
    (hr₂ : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₂)
    (hr₃ : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α₃) :
    |α₁ - (1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2)| ≤ 10 / (l : ℝ) ^ 3 ∧
      |α₂ - (-1 / (l : ℝ) + 1 / (l : ℝ) ^ 2)| ≤ 10 / (l : ℝ) ^ 3 ∧
      |α₃ - (-(l : ℝ) + 1 / (l : ℝ) ^ 2)| ≤ 10 / (l : ℝ) ^ 3 := by
  have hlR : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hlpos : (0 : ℝ) < l := by linarith
  have hm : 0 ≤ (l : ℝ) - 5 := by linarith
  set m : ℝ := (l : ℝ) - 5
  have hfac : (ennolaPoly l).map (Int.castRingHom ℝ) =
      (X - C α₁) * (X - C α₂) * (X - C α₃) :=
    ennolaPoly_real_eq_prod_of_roots (by linarith [h₁.1, h₂.2])
      (by linarith [h₁.1, h₃.2]) (by linarith [h₂.1, h₃.2]) hr₁ hr₂ hr₃
  have heval_fac (x : ℝ) :
      ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x = (x - α₁) * (x - α₂) * (x - α₃) := by
    rw [hfac]; simp [eval_mul, eval_sub, eval_X, eval_C]
  have h_pos_root_ge {x : ℝ} (hx : 0 ≤ x)
      (hfx : ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x ≤ 0) : x ≤ α₁ := by
    rw [heval_fac] at hfx; by_contra hlt
    have hpos : 0 < (x - α₁) * (x - α₂) * (x - α₃) :=
      mul_pos (mul_pos (sub_pos.mpr (not_le.mp hlt)) (by linarith [h₂.2])) (by linarith [h₃.2])
    linarith
  have h_pos_root_le {x : ℝ} (hx : 0 ≤ x)
      (hfx : 0 ≤ ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x) : α₁ ≤ x := by
    rw [heval_fac] at hfx; by_contra hlt
    have hneg : (x - α₁) * (x - α₂) * (x - α₃) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr (not_le.mp hlt)) (by linarith [h₂.2]))
        (by linarith [h₃.2])
    linarith
  have h_mid_root_ge {x : ℝ} (hxlo : -1 ≤ x) (hxhi : x ≤ 1)
      (hfx : 0 ≤ ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x) : x ≤ α₂ := by
    rw [heval_fac] at hfx; by_contra hlt
    have h13 : (x - α₁) * (x - α₃) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [h₁.1]) (by linarith [h₃.2])
    have hneg : (x - α₁) * (x - α₂) * (x - α₃) < 0 := by
      rw [show (x - α₁) * (x - α₂) * (x - α₃) = (x - α₂) * ((x - α₁) * (x - α₃)) by ring]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr (not_le.mp hlt)) h13
    linarith
  have h_mid_root_le {x : ℝ} (hxlo : -1 ≤ x) (hxhi : x ≤ 1)
      (hfx : ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x ≤ 0) : α₂ ≤ x := by
    rw [heval_fac] at hfx; by_contra hlt
    have h13 : (x - α₁) * (x - α₃) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [h₁.1]) (by linarith [h₃.2])
    have hpos : 0 < (x - α₁) * (x - α₂) * (x - α₃) := by
      rw [show (x - α₁) * (x - α₂) * (x - α₃) = (x - α₂) * ((x - α₁) * (x - α₃)) by ring]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (not_le.mp hlt)) h13
    linarith
  have h_neg_root_ge {x : ℝ} (hx : x ≤ -1)
      (hfx : ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x ≤ 0) : x ≤ α₃ := by
    rw [heval_fac] at hfx; by_contra hlt
    have hpos : 0 < (x - α₁) * (x - α₂) * (x - α₃) :=
      mul_pos (mul_pos_of_neg_of_neg (by linarith [h₁.1]) (by linarith [h₂.1]))
        (sub_pos.mpr (not_le.mp hlt))
    linarith
  have h_neg_root_le {x : ℝ} (hx : x ≤ -1)
      (hfx : 0 ≤ ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x) : α₃ ≤ x := by
    rw [heval_fac] at hfx; by_contra hlt
    have hneg : (x - α₁) * (x - α₂) * (x - α₃) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith [h₁.1]) (by linarith [h₂.1]))
        (sub_neg.mpr (not_le.mp hlt))
    linarith
  have hl9 : (0 : ℝ) < (l : ℝ) ^ 9 := pow_pos hlpos 9
  have eval_nonpos_of_mul_l9 (x : ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hid : (x * (x - 1) * (x + (l : ℝ)) - 1) * (l : ℝ) ^ 9 = -p) :
      ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x ≤ 0 := by
    rw [ennolaPoly_real_eval]
    refine (mul_le_mul_iff_left₀ hl9).mp ?_
    rw [zero_mul, hid]
    linarith
  have eval_nonneg_of_mul_l9 (x : ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hid : (x * (x - 1) * (x + (l : ℝ)) - 1) * (l : ℝ) ^ 9 = p) :
      0 ≤ ((ennolaPoly l).map (Int.castRingHom ℝ)).eval x := by
    rw [ennolaPoly_real_eval]
    refine (mul_le_mul_iff_left₀ hl9).mp ?_
    rw [zero_mul, hid]
    exact hp
  have h1lo_pos : 0 ≤ 1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 - 10 / (l : ℝ) ^ 3 := by
    rw [show 1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 - 10 / (l : ℝ) ^ 3 =
        ((l : ℝ) ^ 3 + (l : ℝ) ^ 2 - 2 * (l : ℝ) - 10) / (l : ℝ) ^ 3 by field_simp]
    refine div_nonneg ?_ (pow_pos hlpos 3).le
    rw [show (l : ℝ) ^ 3 + (l : ℝ) ^ 2 - 2 * (l : ℝ) - 10 =
        m ^ 3 + 16 * m ^ 2 + 83 * m + 130 by simp only [m]; ring]
    positivity
  have h1lo_eval := eval_nonpos_of_mul_l9 (1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 - 10 / (l : ℝ) ^ 3)
    (p := 14 * m ^ 7 + 523 * m ^ 6 + 8338 * m ^ 5 + 73413 * m ^ 4 + 384698 * m ^ 3 +
      1196465 * m ^ 2 + 2038150 * m + 1462375)
    (by positivity) (by simp only [m]; field_simp; ring)
  have h1hi_pos : 0 ≤ 1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 + 10 / (l : ℝ) ^ 3 := by
    have : 0 ≤ 10 / (l : ℝ) ^ 3 := by positivity
    linarith
  have h1hi_eval := eval_nonneg_of_mul_l9 (1 + 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 + 10 / (l : ℝ) ^ 3)
    (p := 6 * m ^ 7 + 237 * m ^ 6 + 3962 * m ^ 5 + 36487 * m ^ 4 + 200562 * m ^ 3 +
      660175 * m ^ 2 + 1208750 * m + 953125)
    (by positivity) (by simp only [m]; field_simp; ring)
  have h2_bound : 1 / (l : ℝ) + 1 / (l : ℝ) ^ 2 + 10 / (l : ℝ) ^ 3 ≤ 1 := by
    have h1 : 1 / (l : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hlR
    have h2 : 1 / (l : ℝ) ^ 2 ≤ 1 / 25 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h3 : 10 / (l : ℝ) ^ 3 ≤ 10 / 125 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hneg_div : (-1 : ℝ) / (l : ℝ) = -(1 / (l : ℝ)) := by ring
  have h2lo_int : -1 ≤ -1 / (l : ℝ) + 1 / (l : ℝ) ^ 2 - 10 / (l : ℝ) ^ 3 ∧
      -1 / (l : ℝ) + 1 / (l : ℝ) ^ 2 - 10 / (l : ℝ) ^ 3 ≤ 1 := by
    have ha : (0 : ℝ) ≤ 1 / (l : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ 1 / (l : ℝ) ^ 2 := by positivity
    have hc : (0 : ℝ) ≤ 10 / (l : ℝ) ^ 3 := by positivity
    rw [hneg_div]
    exact ⟨by linarith, by linarith⟩
  have h2hi_int : -1 ≤ -1 / (l : ℝ) + 1 / (l : ℝ) ^ 2 + 10 / (l : ℝ) ^ 3 ∧
      -1 / (l : ℝ) + 1 / (l : ℝ) ^ 2 + 10 / (l : ℝ) ^ 3 ≤ 1 := by
    have ha : (0 : ℝ) ≤ 1 / (l : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ 1 / (l : ℝ) ^ 2 := by positivity
    have hc : (0 : ℝ) ≤ 10 / (l : ℝ) ^ 3 := by positivity
    rw [hneg_div]
    exact ⟨by linarith, by linarith⟩
  have h2lo_eval := eval_nonneg_of_mul_l9 (-1 / (l : ℝ) + 1 / (l : ℝ) ^ 2 - 10 / (l : ℝ) ^ 3)
    (p := 7 * m ^ 7 + 267 * m ^ 6 + 4297 * m ^ 5 + 38012 * m ^ 4 + 200326 * m ^ 3 +
      630260 * m ^ 2 + 1096950 * m + 813625)
    (by positivity) (by simp only [m]; field_simp; ring)
  have h2hi_eval := eval_nonpos_of_mul_l9 (-1 / (l : ℝ) + 1 / (l : ℝ) ^ 2 + 10 / (l : ℝ) ^ 3)
    (p := 13 * m ^ 7 + 473 * m ^ 6 + 7323 * m ^ 5 + 62468 * m ^ 4 + 316894 * m ^ 3 +
      955980 * m ^ 2 + 1588950 * m + 1122875)
    (by positivity) (by simp only [m]; field_simp; ring)
  have h3hi_le : -(l : ℝ) + 1 / (l : ℝ) ^ 2 + 10 / (l : ℝ) ^ 3 ≤ -1 := by
    have hb : 1 / (l : ℝ) ^ 2 ≤ 1 / 25 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hc : 10 / (l : ℝ) ^ 3 ≤ 10 / 125 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have h3lo_le : -(l : ℝ) + 1 / (l : ℝ) ^ 2 - 10 / (l : ℝ) ^ 3 ≤ -1 := by
    have hc : (0 : ℝ) ≤ 10 / (l : ℝ) ^ 3 := by positivity
    linarith
  have h3lo_eval := eval_nonpos_of_mul_l9 (-(l : ℝ) + 1 / (l : ℝ) ^ 2 - 10 / (l : ℝ) ^ 3)
    (p := 9 * m ^ 8 + 370 * m ^ 7 + 6652 * m ^ 6 + 68271 * m ^ 5 + 437455 * m ^ 4 +
      1792699 * m ^ 3 + 4592265 * m ^ 2 + 6731800 * m + 4331375)
    (by positivity) (by simp only [m]; field_simp; ring)
  have h3hi_eval := eval_nonneg_of_mul_l9 (-(l : ℝ) + 1 / (l : ℝ) ^ 2 + 10 / (l : ℝ) ^ 3)
    (p := 11 * m ^ 8 + 450 * m ^ 7 + 8048 * m ^ 6 + 82149 * m ^ 5 + 523005 * m ^ 4 +
      2124001 * m ^ 3 + 5364295 * m ^ 2 + 7686300 * m + 4772125)
    (by positivity) (by simp only [m]; field_simp; ring)
  have hb1_lo := h_pos_root_ge h1lo_pos h1lo_eval
  have hb1_hi := h_pos_root_le h1hi_pos h1hi_eval
  have hb2_lo := h_mid_root_ge h2lo_int.1 h2lo_int.2 h2lo_eval
  have hb2_hi := h_mid_root_le h2hi_int.1 h2hi_int.2 h2hi_eval
  have hb3_lo := h_neg_root_ge h3lo_le h3lo_eval
  have hb3_hi := h_neg_root_le h3hi_le h3hi_eval
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### 5. Real Embeddings, Signature, Unit Rank, and Non-Galoisness -/

section SignatureAndGalois

variable {l : ℤ} {K : Type*} [Field K] [NumberField K]

/-- For `3 ≤ l` and `Module.finrank ℚ K = 3`, a root `ε : 𝓞 K` of `Ennola.ennolaPoly l` gives
three explicit real embeddings `σ₁, σ₂, σ₃ : K →+* ℝ` sending `ε` into `(1, 2)`, `(-1, 0)`, and
`(-l, -1)` respectively, computing `Algebra.trace ℚ K` as `σ₁ + σ₂ + σ₃` and `Algebra.norm ℚ` as
`σ₁ * σ₂ * σ₃`. -/
theorem realEmbeddings_of_aeval (hl : 3 ≤ l) (hfin : Module.finrank ℚ K = 3)
    {ε : 𝓞 K} (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    ∃ σ₁ σ₂ σ₃ : K →+* ℝ,
      σ₁ (ε : K) ∈ Set.Ioo (1 : ℝ) 2 ∧
      σ₂ (ε : K) ∈ Set.Ioo (-1 : ℝ) 0 ∧
      σ₃ (ε : K) ∈ Set.Ioo (-(l : ℝ)) (-1 : ℝ) ∧
      (∀ z : K, (Algebra.trace ℚ K z : ℝ) = σ₁ z + σ₂ z + σ₃ z) ∧
      (∀ z : K, (Algebra.norm ℚ z : ℝ) = σ₁ z * σ₂ z * σ₃ z) := by
  classical
  obtain ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hr₁, hr₂, hr₃, -⟩ := exists_real_roots_ennolaPoly hl
  let e := (ennolaFieldAlgEquiv hfin hε).symm
  let liftAlg (α : ℝ) (hr : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α) :
      AdjoinRoot ((ennolaPoly l).map (algebraMap ℤ ℚ)) →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom ((ennolaPoly l).map (algebraMap ℤ ℚ)) (Algebra.ofId ℚ ℝ) α (by
      rw [← eval_map, Polynomial.map_map,
        RingHom.ext_int (((Algebra.ofId ℚ ℝ) : ℚ →+* ℝ).comp (algebraMap ℤ ℚ))
          (Int.castRingHom ℝ)]
      exact hr)
  let liftRoot (α : ℝ) (hr : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α) : K →+* ℝ :=
    ((liftAlg α hr).toRingHom.comp (RingEquiv.refl _ : EnnolaField l ≃+* _).toRingHom).comp
      e.toRingHom
  have hl_apply (α : ℝ) (hr : ((ennolaPoly l).map (Int.castRingHom ℝ)).IsRoot α) :
      liftRoot α hr (ε : K) = α := by
    have he : e (ε : K) = (gen l : EnnolaField l) := by
      simp only [e, AlgEquiv.symm_apply_eq, ennolaFieldAlgEquiv_gen]
    change (liftAlg α hr) ((RingEquiv.refl _ : EnnolaField l ≃+* _) (e (ε : K))) = α
    rw [he]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  let σ₁ := liftRoot α₁ hr₁
  let σ₂ := liftRoot α₂ hr₂
  let σ₃ := liftRoot α₃ hr₃
  have h12 : α₁ ≠ α₂ := by linarith [hα₁.1, hα₂.2]
  have h13 : α₁ ≠ α₃ := by linarith [hα₁.1, hα₃.2]
  have h23 : α₂ ≠ α₃ := by linarith [hα₂.1, hα₃.2]
  let mkAlg (σ : K →+* ℝ) : K →ₐ[ℚ] ℂ :=
    (Complex.ofRealHom.comp σ).toRatAlgHom
  have hmk12 : mkAlg σ₁ ≠ mkAlg σ₂ := fun h ↦
    h12 (Complex.ofReal_injective (by
      simpa [mkAlg, σ₁, σ₂, hl_apply] using congrArg (fun f : K →ₐ[ℚ] ℂ ↦ f (ε : K)) h))
  have hmk13 : mkAlg σ₁ ≠ mkAlg σ₃ := fun h ↦
    h13 (Complex.ofReal_injective (by
      simpa [mkAlg, σ₁, σ₃, hl_apply] using congrArg (fun f : K →ₐ[ℚ] ℂ ↦ f (ε : K)) h))
  have hmk23 : mkAlg σ₂ ≠ mkAlg σ₃ := fun h ↦
    h23 (Complex.ofReal_injective (by
      simpa [mkAlg, σ₂, σ₃, hl_apply] using congrArg (fun f : K →ₐ[ℚ] ℂ ↦ f (ε : K)) h))
  let S : Finset (K →ₐ[ℚ] ℂ) := {mkAlg σ₁, mkAlg σ₂, mkAlg σ₃}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hmk12, hmk13]), Finset.card_pair hmk23]
  have hSuniv : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)) = S := by
    refine (Finset.eq_univ_of_card S ?_).symm
    rw [hScard, AlgHom.card, hfin]
  refine ⟨σ₁, σ₂, σ₃, by simpa [σ₁, hl_apply] using hα₁, by simpa [σ₂, hl_apply] using hα₂,
    by simpa [σ₃, hl_apply] using hα₃, fun z ↦ ?_, fun z ↦ ?_⟩
  · have htr := congrArg Complex.re (_root_.trace_eq_sum_embeddings ℂ (K := ℚ) (x := z))
    rw [hSuniv] at htr
    simp only [S, Finset.sum_insert (show mkAlg σ₁ ∉ ({mkAlg σ₂, mkAlg σ₃} : Finset _) by
        simp [hmk12, hmk13]), Finset.sum_pair hmk23, mkAlg, RingHom.toRatAlgHom_apply,
      RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.add_re, Complex.ofReal_re,
      eq_ratCast, Complex.ratCast_re] at htr
    linarith
  · have hnm := Algebra.norm_eq_prod_embeddings ℚ ℂ z
    rw [hSuniv] at hnm
    simp only [S, Finset.prod_insert (show mkAlg σ₁ ∉ ({mkAlg σ₂, mkAlg σ₃} : Finset _) by
        simp [hmk12, hmk13]), Finset.prod_pair hmk23, mkAlg, RingHom.toRatAlgHom_apply,
      RingHom.comp_apply, Complex.ofRealHom_eq_coe, eq_ratCast] at hnm
    have hnm' : ((Algebra.norm ℚ z : ℝ) : ℂ) = ((σ₁ z * σ₂ z * σ₃ z : ℝ) : ℂ) := by
      push_cast
      rw [hnm]
      ring
    exact Complex.ofReal_injective hnm'

/-- For `3 ≤ l` and `Module.finrank ℚ K = 3`, a root `ε : 𝓞 K` of `Ennola.ennolaPoly l` forces
`K` to be totally real. -/
theorem isTotallyReal_of_aeval (hl : 3 ≤ l) (hfin : Module.finrank ℚ K = 3)
    {ε : 𝓞 K} (hε : aeval (ε : K) (ennolaPoly l) = 0) : NumberField.IsTotallyReal K := by
  classical
  obtain ⟨σ₁, σ₂, σ₃, h₁, h₂, h₃, -, -⟩ := realEmbeddings_of_aeval hl hfin hε
  let φ₁ : K →+* ℂ := Complex.ofRealHom.comp σ₁
  let φ₂ : K →+* ℂ := Complex.ofRealHom.comp σ₂
  let φ₃ : K →+* ℂ := Complex.ofRealHom.comp σ₃
  have hne {σ σ' : K →+* ℝ} (hne : σ (ε : K) ≠ σ' (ε : K)) :
      Complex.ofRealHom.comp σ ≠ Complex.ofRealHom.comp σ' := fun h ↦ hne <| by
    simpa using congrArg (fun f : K →+* ℂ ↦ (f (ε : K)).re) h
  have h12 : φ₁ ≠ φ₂ := hne (by linarith [h₁.1, h₂.2])
  have h13 : φ₁ ≠ φ₃ := hne (by linarith [h₁.1, h₃.2])
  have h23 : φ₂ ≠ φ₃ := hne (by linarith [h₂.1, h₃.2])
  let S : Finset (K →+* ℂ) := {φ₁, φ₂, φ₃}
  have hSuniv : (Finset.univ : Finset (K →+* ℂ)) = S := by
    refine (Finset.eq_univ_of_card S ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23,
      NumberField.Embeddings.card K ℂ, hfin]
  refine ⟨fun w ↦ ?_⟩
  rw [InfinitePlace.isReal_iff]
  have hw : w.embedding ∈ S := hSuniv ▸ Finset.mem_univ w.embedding
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with h | h | h <;> rw [h] <;> ext x <;> simp [φ₁, φ₂, φ₃]

/-- The number of real places of `K` is `3` under `3 ≤ l`, `Module.finrank ℚ K = 3`, and
`aeval (ε : K) (ennolaPoly l) = 0`. -/
theorem nrRealPlaces_eq_three_of_aeval (hl : 3 ≤ l) (hfin : Module.finrank ℚ K = 3)
    {ε : 𝓞 K} (hε : aeval (ε : K) (ennolaPoly l) = 0) : nrRealPlaces K = 3 := by
  have htr : NumberField.IsTotallyReal K := isTotallyReal_of_aeval hl hfin hε
  have h := card_add_two_mul_card_eq_rank K
  rw [htr.nrComplexPlaces_eq_zero, hfin, mul_zero, add_zero] at h
  exact h

/-- The unit group `(𝓞 K)ˣ` has Dirichlet rank `2` when `3 ≤ l`, `Module.finrank ℚ K = 3`, and
`ε : 𝓞 K` is a root of `Ennola.ennolaPoly l`. -/
theorem rank_eq_two_of_aeval (hl : 3 ≤ l) (hfin : Module.finrank ℚ K = 3)
    {ε : 𝓞 K} (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    NumberField.Units.rank K = 2 := by
  have htr : NumberField.IsTotallyReal K := isTotallyReal_of_aeval hl hfin hε
  have h := NumberField.Units.rank_add_nrComplexPlaces_add_one K
  rw [htr.nrComplexPlaces_eq_zero, hfin] at h
  omega

/-- For `3 ≤ l` and `Module.finrank ℚ K = 3`, a field `K` containing a root `ε : 𝓞 K` of
`Ennola.ennolaPoly l` is not Galois over `ℚ`. -/
theorem not_isGalois_of_aeval (hl : 3 ≤ l) (hfin : Module.finrank ℚ K = 3)
    {ε : 𝓞 K} (hε : aeval (ε : K) (ennolaPoly l) = 0) : ¬ IsGalois ℚ K := by
  intro hgal
  let f : ℚ[X] := (ennolaPoly l).map (algebraMap ℤ ℚ)
  have hf_def : f = (ennolaPoly l).map (algebraMap ℤ ℚ) := rfl
  have hf_eq : minpoly ℚ (ε : K) = f := minpoly_rat_eq_ennolaPoly_of_aeval hε
  have hsplit : (f.map (algebraMap ℚ K)).Splits := by
    rw [← hf_eq]
    exact Normal.splits (inferInstance : Normal ℚ K) (ε : K)
  have hdeg : (f.map (algebraMap ℚ K)).natDegree = 3 := by
    rw [natDegree_map, hf_def, (ennolaPoly_monic l).natDegree_map, ennolaPoly_natDegree]
  have hroot : (f.map (algebraMap ℚ K)).IsRoot (ε : K) := by
    rw [IsRoot.def, eval_map, ← aeval_def, ← hf_eq, minpoly.aeval]
  have hchar : ringChar K ≠ 2 := by
    rw [ringChar.eq_zero]
    decide
  have hsqK : IsSquare (f.map (algebraMap ℚ K)).discr :=
    (Polynomial.splits_iff_isSquare_discr_of_natDegree_eq_three_of_isRoot
      hdeg hchar hroot).mp hsplit
  have hfdeg : f.natDegree = 3 := by
    rw [hf_def, (ennolaPoly_monic l).natDegree_map, ennolaPoly_natDegree]
  rw [Polynomial.discr_map_of_natDegree_eq _ (by rw [Polynomial.natDegree_map, hfdeg])] at hsqK
  obtain ⟨δ, hδ⟩ := hsqK
  have haeval : aeval δ (X ^ 2 - C f.discr) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_C, sq, ← hδ, sub_self]
  have hint : IsIntegral ℚ δ := ⟨_, monic_X_pow_sub_C f.discr two_ne_zero, haeval⟩
  have hle : Module.finrank ℚ ℚ⟮δ⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    have hdvd := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ δ haeval)
      (monic_X_pow_sub_C f.discr two_ne_zero).ne_zero
    rwa [natDegree_X_pow_sub_C] at hdvd
  have hdvd : Module.finrank ℚ ℚ⟮δ⟯ ∣ 3 := by
    rw [← hfin, ← IntermediateField.finrank_top' (F := ℚ) (E := K)]
    exact IntermediateField.finrank_dvd_of_le_right (le_top : ℚ⟮δ⟯ ≤ ⊤)
  have h1 : Module.finrank ℚ ℚ⟮δ⟯ = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact h
    · omega
  have hbot : ℚ⟮δ⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  have hmem : δ ∈ (⊥ : IntermediateField ℚ K) := by
    rw [← hbot]
    exact IntermediateField.mem_adjoin_simple_self ℚ δ
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  have hsqQ : IsSquare f.discr := by
    refine ⟨q, (algebraMap ℚ K).injective ?_⟩
    rw [map_mul, hq, hδ]
  rw [hf_def, RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ),
    Polynomial.isSquare_discr_map_rat_iff] at hsqQ
  exact not_isSquare_ennolaPoly_discr hl hsqQ

/-! ### 6. Unit Subgroup Index, Field-Presentation Invariance, and Concrete `l = 3` Case -/

/-- For `3 ≤ l` and `Module.finrank ℚ K = 3`, the subgroup
`Ennola.unitSubgroup ε hε = ⟨-1, ε, ε - 1⟩` has finite nonzero index in `(𝓞 K)ˣ`. -/
theorem unitSubgroup_index_ne_zero (hl : 3 ≤ l) (hfin : Module.finrank ℚ K = 3)
    {ε : 𝓞 K} (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    (unitSubgroup ε hε).index ≠ 0 := by
  classical
  have htr : NumberField.IsTotallyReal K := isTotallyReal_of_aeval hl hfin hε
  have hrank : NumberField.Units.rank K = 2 := rank_eq_two_of_aeval hl hfin hε
  obtain ⟨σ₁, σ₂, σ₃, h₁, h₂, h₃, -, -⟩ := realEmbeddings_of_aeval hl hfin hε
  let φ₁ : K →+* ℂ := Complex.ofRealHom.comp σ₁
  let φ₂ : K →+* ℂ := Complex.ofRealHom.comp σ₂
  let φ₃ : K →+* ℂ := Complex.ofRealHom.comp σ₃
  let w₁ : InfinitePlace K := InfinitePlace.mk φ₁
  let w₂ : InfinitePlace K := InfinitePlace.mk φ₂
  let w₃ : InfinitePlace K := InfinitePlace.mk φ₃
  have hw21 : w₂ ≠ w₁ := fun h ↦ by
    have hval := congrArg (fun w : InfinitePlace K ↦ w (ε : K)) h
    simp only [w₁, w₂, InfinitePlace.apply, φ₁, φ₂, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at hval
    have : |σ₂ (ε : K)| < 1 := abs_lt.mpr ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have : 1 < |σ₁ (ε : K)| := by rw [abs_of_pos (by linarith [h₁.1])]; exact h₁.1
    linarith
  have hw31 : w₃ ≠ w₁ := fun h ↦ by
    have hmk := InfinitePlace.mk_eq_iff.mp h
    have hr3 : ComplexEmbedding.IsReal φ₃ := by ext x; simp [φ₃]
    rw [ComplexEmbedding.isReal_iff.mp hr3, or_self] at hmk
    have hval := congrArg (fun f : K →+* ℂ ↦ (f (ε : K)).re) hmk
    simp [φ₁, φ₃] at hval
    linarith [h₁.1, h₃.2]
  have hw23 : w₂ ≠ w₃ := fun h ↦ by
    have hval := congrArg (fun w : InfinitePlace K ↦ w (ε : K)) h
    simp only [w₂, w₃, InfinitePlace.apply, φ₂, φ₃, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at hval
    have : |σ₂ (ε : K)| < 1 := abs_lt.mpr ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have : 1 < |σ₃ (ε : K)| := by rw [abs_of_neg (by linarith [h₃.2])]; linarith [h₃.2]
    linarith
  let g : Fin 2 → {w : InfinitePlace K // w ≠ w₁} :=
    fun i ↦ if i = 0 then ⟨w₂, hw21⟩ else ⟨w₃, hw31⟩
  have hginj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val hij) hw23
    · exact absurd (congrArg Subtype.val hij).symm hw23
    · rfl
  have hcard_sub : Fintype.card {w : InfinitePlace K // w ≠ w₁} = 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq w₁,
      card_eq_nrRealPlaces_add_nrComplexPlaces, htr.nrComplexPlaces_eq_zero,
      nrRealPlaces_eq_three_of_aeval hl hfin hε]
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard_sub]⟩
  let f : {w : InfinitePlace K // w ≠ w₁} ≃ Fin 2 := (Equiv.ofBijective g hgbij).symm
  let e : {w : InfinitePlace K // w ≠ w₁} ≃ Fin (NumberField.Units.rank K) :=
    f.trans (finCongr hrank.symm)
  let u2 : Fin 2 → (𝓞 K)ˣ := fun i ↦ if i = 0 then ennolaUnit ε hε else ennolaUnitSubOne ε hε
  let u : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ := u2 ∘ finCongr hrank
  have hreg_eq : regOfFamily u =
      |(Matrix.of fun i j : Fin 2 ↦ Real.log ((f.symm j).1 (u2 i : K))).det| := by
    rw [regOfFamily_eq_det u w₁ e]
    have hdet :
        (Matrix.of fun i w : {w : InfinitePlace K // w ≠ w₁} ↦
          (mult w.val : ℝ) * Real.log (w.val (u (e i) : K))).det =
        (Matrix.of fun i j : Fin 2 ↦ Real.log ((f.symm j).1 (u2 i : K))).det := by
      rw [← Matrix.det_reindex_self f]
      congr 1
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
        htr.mult_eq, Nat.cast_one, one_mul, u, Function.comp_apply, e, Equiv.trans_apply,
        f.apply_symm_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [hdet]
  have hw_apply (σ : K →+* ℝ) (x : K) :
      InfinitePlace.mk (Complex.ofRealHom.comp σ) x = |σ x| := by simp [InfinitePlace.apply]
  have hw2_u0 : w₂ (u2 0 : K) < 1 := by
    change w₂ (ε : K) < 1
    rw [show w₂ = InfinitePlace.mk (Complex.ofRealHom.comp σ₂) from rfl, hw_apply]
    exact abs_lt.mpr ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
  have hw3_u0 : 1 < w₃ (u2 0 : K) := by
    change 1 < w₃ (ε : K)
    rw [show w₃ = InfinitePlace.mk (Complex.ofRealHom.comp σ₃) from rfl, hw_apply,
      abs_of_neg (by linarith [h₃.2])]; linarith [h₃.2]
  have hw2_u1 : 1 < w₂ (u2 1 : K) := by
    change 1 < w₂ ((ε - 1 : 𝓞 K) : K)
    rw [show w₂ = InfinitePlace.mk (Complex.ofRealHom.comp σ₂) from rfl, hw_apply,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_one, map_sub, map_one,
      abs_of_neg (by linarith [h₂.2])]; linarith [h₂.2]
  have hw3_u1 : 1 < w₃ (u2 1 : K) := by
    change 1 < w₃ ((ε - 1 : 𝓞 K) : K)
    rw [show w₃ = InfinitePlace.mk (Complex.ofRealHom.comp σ₃) from rfl, hw_apply,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_one, map_sub, map_one,
      abs_of_neg (by linarith [h₃.2])]; linarith [h₃.2]
  have hdet_neg :
      (Matrix.of fun i j : Fin 2 ↦ Real.log ((f.symm j).1 (u2 i : K))).det < 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, show (f.symm 0).1 = w₂ from rfl, show (f.symm 1).1 = w₃ from rfl]
    have hl20 : Real.log (w₂ (u2 0 : K)) < 0 :=
      Real.log_neg (Units.pos_at_place (u2 0) w₂) hw2_u0
    linarith [mul_neg_of_neg_of_pos hl20 (Real.log_pos hw3_u1),
      mul_pos (Real.log_pos hw3_u0) (Real.log_pos hw2_u1)]
  have hmax : IsMaxRank u := by
    rw [← regOfFamily_ne_zero_iff, hreg_eq]
    exact abs_ne_zero.mpr hdet_neg.ne
  have hfin_closure : (Subgroup.closure (Set.range u)).FiniteIndex :=
    isMaxRank_iff_closure_finiteIndex.mp hmax
  have hsub_le : Subgroup.closure (Set.range u) ≤ unitSubgroup ε hε := by
    rw [Subgroup.closure_le]
    rintro x ⟨i, rfl⟩
    refine Subgroup.subset_closure ?_
    by_cases hj : Fin.cast hrank i = 0 <;> simp [u, u2, hj]
  exact Subgroup.finiteIndex_iff.mp (Subgroup.finiteIndex_of_le hsub_le)

end SignatureAndGalois

/-- The Ennola unit index `j_l = (U_l : ⟨-1, ε_l, ε_l - 1⟩)` for `l : ℕ`, defined on the
canonical cubic field `Ennola.EnnolaField l`. -/
@[expose] noncomputable def unitIndex (l : ℕ) : ℕ :=
  (unitSubgroup (gen l) (aeval_gen l)).index

/-- Definitional unfolding of `Ennola.unitIndex`. -/
theorem unitIndex_def (l : ℕ) :
    unitIndex l = (unitSubgroup (gen l) (aeval_gen l)).index := rfl

/-- For `3 ≤ l`, the Ennola unit index `Ennola.unitIndex l` is strictly positive. -/
theorem unitIndex_pos {l : ℕ} (hl : 3 ≤ l) : 0 < unitIndex l := by
  rw [unitIndex_def]
  exact Nat.pos_of_ne_zero
    (unitSubgroup_index_ne_zero (by exact_mod_cast hl) (finrank_ennolaField l) (aeval_gen l))

/-- For any cubic number field `K` with `Module.finrank ℚ K = 3` and any root `ε : 𝓞 K` of
`Ennola.ennolaPoly l`, the index of `Ennola.unitSubgroup ε hε` equals `Ennola.unitIndex l`. -/
theorem unitSubgroup_index_eq_unitIndex {l : ℕ} {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 3) (ε : 𝓞 K)
    (hε : aeval (ε : K) (ennolaPoly l) = 0) :
    (unitSubgroup ε hε).index = unitIndex l := by
  let e : EnnolaField l ≃ₐ[ℚ] K := ennolaFieldAlgEquiv hfin hε
  let eO : 𝓞 (EnnolaField l) ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let eU : (𝓞 (EnnolaField l))ˣ ≃* (𝓞 K)ˣ := Units.mapEquiv eO.toMulEquiv
  have heO_gen : eO (gen l) = ε := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.mapRingEquiv_apply]
    exact ennolaFieldAlgEquiv_gen hfin hε
  have heU_unit : eU (ennolaUnit (gen l) (aeval_gen l)) = ennolaUnit ε hε := by
    apply Units.ext
    simp only [eU, Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, coe_ennolaUnit]
    exact heO_gen
  have heU_sub : eU (ennolaUnitSubOne (gen l) (aeval_gen l)) = ennolaUnitSubOne ε hε := by
    apply Units.ext
    simp only [eU, Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, coe_ennolaUnitSubOne]
    change eO (gen l - 1) = ε - 1
    rw [map_sub, map_one, heO_gen]
  have hmap : Subgroup.map eU.toMonoidHom (unitSubgroup (gen l) (aeval_gen l)) =
      unitSubgroup ε hε := by
    rw [unitSubgroup_def, unitSubgroup_def, MonoidHom.map_closure, Set.image_insert_eq,
      Set.image_insert_eq, Set.image_singleton]
    have hneg : eU.toMonoidHom (-1) = -1 := by
      apply Units.ext
      simp [eU]
    simp only [MulEquiv.coe_toMonoidHom, hneg, heU_unit, heU_sub]
  rw [← hmap]
  change (Subgroup.map (eU : (𝓞 (EnnolaField ↑l))ˣ →* (𝓞 K)ˣ) _).index = unitIndex l
  rw [Subgroup.index_map_equiv, unitIndex_def]

/-- Concrete sanity check at `l = 3`: `ennolaPoly 3` has prime discriminant `257`, `gen 3`
generates the full ring of integers `𝓞 (EnnolaField 3)`, `EnnolaField 3` is totally real of unit
rank `2` and non-Galois over `ℚ`, `gen 3` is an exceptional unit, and `0 < unitIndex 3`. -/
theorem ennolaField_three_invariants :
    (ennolaPoly 3).discr = 257 ∧
    NumberField.discr (EnnolaField 3) = 257 ∧
    Algebra.adjoin ℤ {gen 3} = ⊤ ∧
    NumberField.IsTotallyReal (EnnolaField 3) ∧
    ¬ IsGalois ℚ (EnnolaField 3) ∧
    NumberField.Units.rank (EnnolaField 3) = 2 ∧
    Ring.IsExceptionalUnit (gen 3) ∧
    0 < unitIndex 3 := by
  have hdiscr : (ennolaPoly 3).discr = 257 := by
    rw [ennolaPoly_discr]
    norm_num
  let t : TauCeti.NumberField.IntegralPrimitiveElement (EnnolaField 3) :=
    ⟨gen 3, adjoin_gen_eq_top 3⟩
  have hsf : Squarefree (minpoly ℤ t.1).discr := by
    change Squarefree (minpoly ℤ (gen 3)).discr
    rw [minpoly_gen 3, hdiscr]
    exact Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 257).squarefree
  have hind : t.index = 1 :=
    TauCeti.NumberField.IntegralPrimitiveElement.index_eq_one_of_squarefree_discr t hsf
  have hadj : Algebra.adjoin ℤ {gen 3} = ⊤ := by
    rw [← TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def t]
    exact (TauCeti.NumberField.IntegralPrimitiveElement.index_eq_one_iff t).mp hind
  have hfdiscr : NumberField.discr (EnnolaField 3) = 257 := by
    have hd := t.discr_minpoly_eq_index_sq_mul_discr
    change (minpoly ℤ (gen 3)).discr = (t.index : ℤ) ^ 2 * NumberField.discr (EnnolaField 3) at hd
    rw [minpoly_gen 3, hdiscr, hind] at hd
    simpa using hd.symm
  exact ⟨hdiscr, hfdiscr, hadj,
    isTotallyReal_of_aeval (by norm_num) (finrank_ennolaField 3) (aeval_gen 3),
    not_isGalois_of_aeval (by norm_num) (finrank_ennolaField 3) (aeval_gen 3),
    rank_eq_two_of_aeval (by norm_num) (finrank_ennolaField 3) (aeval_gen 3),
    isExceptionalUnit_of_aeval (aeval_gen 3),
    unitIndex_pos (by norm_num)⟩

end Ennola

end Papers.arxiv_2410_21158
