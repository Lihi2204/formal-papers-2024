module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.LeibnizTensor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Leibniz Bialgebras, Errata Counterexamples, and Tensor Witnesses

This module formalizes the concrete low-dimensional classifications, examples, errata
counterexamples, sharp repairs, and non-vacuous tensor witnesses of Subsection 3.4 of Bo Hou and
Zhanpeng Cui, *Quasi-triangular, triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz
Yang-Baxter equation* (`arXiv:2412.20028`), under standard Lean axioms:

1. **Two-dimensional obstruction and erratum counterexamples**: over any field of characteristic
   different from $2$, while the hyperbolic form $\varpi(e_1, e_2) = 1$ on the printed
   $2$-dimensional algebra $e_1 e_1 = e_2$ is symmetric, associative-invariant, and nondegenerate,
   the algebra itself is commutative rather than anti-commutative, its dual comultiplication
   $\Delta(e_1) = e_2 \otimes e_2$ is not anti-cocommutative, and in fact every anti-commutative
   anti-associative algebra of dimension at most $2$ has identically zero multiplication
   (`mul_eq_zero_of_antiCommAntiAssoc_finrank_le_two`).
2. **Two-dimensional left Leibniz algebras and four-dimensional anti-Leibniz algebras**: Cuvier's
   three $2$-dimensional left Leibniz algebras (`CuvierL1`, `CuvierL2`, `CuvierL3`) and the three
   $4$-dimensional anti-Leibniz algebras (`AntiLeibniz4DA1`, `AntiLeibniz4DA2`, `AntiLeibniz4DA3`).
3. **Genuine $6$-dimensional quadratic anti-commutative anti-associative algebra**: the
   cross-product algebra $B_6 = k^3 \times k^3$ with hyperbolic form (`QuadAlg6D`, `quadAlg6DQuad`)
   having both nonzero multiplication and nonzero dual comultiplication
   (`quadAlg6D_nontrivial_witness`).
4. **Two- and three-dimensional Leibniz bialgebras and $18$-dimensional tensor witness**:
   counterexamples and left-Leibniz repairs for the bracket tables with right-Leibniz orientation,
   verification of all five two- and three-dimensional left Leibniz bialgebra families, and the
   induced $18$-dimensional non-commutative, non-cocommutative anti-Leibniz bialgebra
   $L \otimes_k B_6$ with nonzero multiplication and nonzero comultiplication
   (`tensorBialgebra18D_nontrivial_witness`, `tensorBialgebra18D_rat_witness`).

## Main declarations

- `lambda21HyperbolicForm`, `symmetric_invariant_nondegenerate_lambda21HyperbolicForm`,
  `not_isAntiCommAntiAssoc_lambda21`, `not_isAntiCocommAntiCoassocCoalgebra_lambda21Comul`,
  `mul_eq_zero_of_antiCommAntiAssoc_finrank_le_two`.
- `CuvierL1`, `CuvierL2`, `CuvierL3`, `not_isLeftLeibnizMul_cuvierL3PrintedBil`,
  `AntiLeibniz4DA1`, `AntiLeibniz4DA2`, `AntiLeibniz4DA3`.
- `QuadAlg6D`, `quadAlg6DForm`, `quadAlg6DQuad`, `quadAlg6DComul`,
  `quadDualComul_quadAlg6DQuad`, `quadAlg6D_nontrivial_witness`.
- `exTenBialI1Comul`, `isLeibnizBialgebra_exTenBialI1Comul`,
  `not_isLeftLeibnizMul_exTenBialI2PrintedBil`, `exTenBialI2RepairedComul`,
  `isLeibnizBialgebra_exTenBialI2RepairedComul`,
  `not_isLeftLeibnizMul_exTenBialII1PrintedBil`, `ExTenBialII1Repaired`, `exTenBialII1Comul`,
  `isLeibnizBialgebra_exTenBialII1Comul`, `ExTenBialII2`, `exTenBialII2Comul`,
  `isLeibnizBialgebra_exTenBialII2Comul`, `ExTenBialII3`, `exTenBialII3Comul`,
  `isLeibnizBialgebra_exTenBialII3Comul`, `tensorBialgebra18D_nontrivial_witness`,
  `tensorBialgebra18D_rat_witness`.

## Source correspondence

- `antLeib.tex`, lines 2184–2201: `CuvierL1`, `CuvierL2`, `CuvierL3`, `AntiLeibniz4DA1`,
  `AntiLeibniz4DA2`, `AntiLeibniz4DA3`, `mul_eq_zero_of_antiCommAntiAssoc_finrank_le_two`.
- `\label{ex:quad-coa}` (`antLeib.tex`, lines 2298–2306): `lambda21HyperbolicForm`,
  `symmetric_invariant_nondegenerate_lambda21HyperbolicForm`, `not_isAntiCommAntiAssoc_lambda21`,
  `not_isAntiCocommAntiCoassocCoalgebra_lambda21Comul`, `QuadAlg6D`, `quadAlg6DQuad`,
  `quadDualComul_quadAlg6DQuad`, `quadAlg6D_nontrivial_witness`.
- `\label{ex:ten-bial}` (`antLeib.tex`, lines 2384–2427): `isLeibnizBialgebra_exTenBialI1Comul`,
  `isLeibnizBialgebra_exTenBialI2RepairedComul`, `isLeibnizBialgebra_exTenBialII1Comul`,
  `isLeibnizBialgebra_exTenBialII2Comul`, `isLeibnizBialgebra_exTenBialII3Comul`,
  `tensorBialgebra18D_nontrivial_witness`, `tensorBialgebra18D_rat_witness`.

## Formalization Notes

- In `arXiv:2412.20028` (`antLeib.tex`, lines 2184–2186, `\label{ex:quad-coa}` lines 2298–2306,
  and `\label{ex:ten-bial}` lines 2387–2391), although $\varpi(e_1, e_2) = 1$ on the
  $2$-dimensional algebra $B = \Bbbk\{e_1, e_2\}$ with $e_1 e_1 = e_2$ is symmetric,
  associative-invariant, and nondegenerate
  (`symmetric_invariant_nondegenerate_lambda21HyperbolicForm`), $B$ is commutative rather than
  anti-commutative when $\mathrm{char}(\Bbbk) \neq 2$ (`not_isAntiCommAntiAssoc_lambda21`), and
  $\Delta_\varpi(e_1) = e_2 \otimes e_2$ fails anti-cocommutativity
  (`not_isAntiCocommAntiCoassocCoalgebra_lambda21Comul`). Moreover, every anti-commutative
  anti-associative algebra of dimension $\le 2$ over a field of characteristic $\neq 2$ has zero
  multiplication (`mul_eq_zero_of_antiCommAntiAssoc_finrank_le_two`). Replacing $B$ by the
  $6$-dimensional quadratic anti-commutative anti-associative algebra $B_6 = k^3 \times k^3$
  (`QuadAlg6D`, `quadAlg6DQuad`) provides a genuine non-trivial quadratic factor with nonzero
  multiplication and nonzero dual comultiplication (`quadAlg6D_nontrivial_witness`).
- In `arXiv:2412.20028` (`antLeib.tex`, line 2193 and `\label{ex:ten-bial}` `(I)(ii)` lines
  2401–2404 and `(II)(i)` lines 2412–2416), the brackets $[x_1, x_2] = x_1 = [x_2, x_2]$,
  $[x_1, x_2] = x_1 = [x_2, x_1]$, and $[x_1, x_3] = x_1 + x_2, [x_3, x_3] = x_1$ follow
  right-Leibniz bracket conventions (with a subscript slip $[x_2, x_1]$ for $[x_2, x_2]$ in
  `(I)(ii)`) and fail the paper's standing left Leibniz identity over $\mathbb{Q}$
  (`not_isLeftLeibnizMul_cuvierL3PrintedBil`, `not_isLeftLeibnizMul_exTenBialI2PrintedBil`,
  `not_isLeftLeibnizMul_exTenBialII1PrintedBil`). Passing to their left-Leibniz partners
  `⁅x₂, x₁⁆ = x₁ = ⁅x₂, x₂⁆` (`CuvierL3`) and `⁅x₃, x₁⁆ = x₁ + x₂, ⁅x₃, x₃⁆ = x₁`
  (`ExTenBialII1Repaired`) yields genuine left Leibniz bialgebras with the printed coproducts
  (`isLeibnizBialgebra_exTenBialI2RepairedComul`, `isLeibnizBialgebra_exTenBialII1Comul`).
-/

public section

open PaperLib
open scoped TensorProduct

namespace Papers.arxiv_2412_20028

/-! ### Two-dimensional obstruction and counterexamples to the 2D quadratic model -/

/-- Hyperbolic symmetric bilinear form $\varpi((x_1, x_2), (y_1, y_2)) = x_1 y_2 + x_2 y_1$ on
`Lambda21 R`. -/
def lambda21HyperbolicForm (R : Type*) [CommRing R] : Lambda21 R →ₗ[R] Lambda21 R →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun x y ↦
      (BilAlg.toVal (lambda21Bil R) x).1 * (BilAlg.toVal (lambda21Bil R) y).2 +
        (BilAlg.toVal (lambda21Bil R) x).2 * (BilAlg.toVal (lambda21Bil R) y).1)
    (fun _ _ _ ↦ by simp only [map_add, Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Evaluation of `lambda21HyperbolicForm`. -/
@[simp, grind =] theorem lambda21HyperbolicForm_apply {R : Type*} [CommRing R]
    (x y : Lambda21 R) :
    lambda21HyperbolicForm R x y =
      (BilAlg.toVal (lambda21Bil R) x).1 * (BilAlg.toVal (lambda21Bil R) y).2 +
        (BilAlg.toVal (lambda21Bil R) x).2 * (BilAlg.toVal (lambda21Bil R) y).1 := by rfl

private theorem lambda21_decomp {R : Type*} [CommRing R] (x : Lambda21 R) :
    x = (BilAlg.toVal (lambda21Bil R) x).1 • Lambda21.e₀ R +
      (BilAlg.toVal (lambda21Bil R) x).2 • Lambda21.e₁ R := by
  have he0 : BilAlg.toVal (lambda21Bil R) (Lambda21.e₀ R) = (1, 0) := rfl
  have he1 : BilAlg.toVal (lambda21Bil R) (Lambda21.e₁ R) = (0, 1) := rfl
  apply (BilAlg.toVal (lambda21Bil R)).injective
  simp only [map_add, map_smul, he0, he1]
  ext <;> simp

private theorem lambda21_mul_eq_smul_e₁ {R : Type*} [CommRing R] (x y : Lambda21 R) :
    x * y =
      ((BilAlg.toVal (lambda21Bil R) x).1 * (BilAlg.toVal (lambda21Bil R) y).1) •
        Lambda21.e₁ R := by
  conv_lhs => rw [lambda21_decomp x, lambda21_decomp y]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Lambda21.e₀_mul_e₀,
    Lambda21.mul_e₁, Lambda21.e₁_mul, smul_zero, add_zero]
  rw [mul_comm]

/-- `lambda21HyperbolicForm` is symmetric, associative-invariant, and nondegenerate over any
commutative ring. -/
theorem symmetric_invariant_nondegenerate_lambda21HyperbolicForm (R : Type*) [CommRing R] :
    IsSymmetricForm (lambda21HyperbolicForm R) ∧
      IsAssocInvariantForm (lambda21HyperbolicForm R) ∧
      IsNondegenerateForm (lambda21HyperbolicForm R) := by
  rw [isSymmetricForm_iff, isAssocInvariantForm_iff, isNondegenerateForm_iff]
  have he0 : BilAlg.toVal (lambda21Bil R) (Lambda21.e₀ R) = (1, 0) := rfl
  have he1 : BilAlg.toVal (lambda21Bil R) (Lambda21.e₁ R) = (0, 1) := rfl
  refine ⟨fun x y ↦ by simp only [lambda21HyperbolicForm_apply]; ring, fun x y z ↦ ?_,
    fun x hx ↦ (BilAlg.toVal (lambda21Bil R)).injective ?_⟩
  · rw [lambda21_mul_eq_smul_e₁ x y, lambda21_mul_eq_smul_e₁ y z]
    simp only [map_smul, LinearMap.smul_apply, lambda21HyperbolicForm_apply, he1, smul_eq_mul]
    ring
  · have h1 := hx (Lambda21.e₁ R)
    have h2 := hx (Lambda21.e₀ R)
    simp only [lambda21HyperbolicForm_apply, he0, he1, mul_one, mul_zero, add_zero,
      zero_add] at h1 h2
    simpa only [map_zero] using Prod.ext h1 h2

/-- Over any commutative ring where $(2 : R) \neq 0$, the $2$-dimensional algebra $e_0 e_0 = e_1$
(`Lambda21 R`) fails anti-commutativity and hence fails `IsAntiCommAntiAssoc`. -/
theorem not_isAntiCommAntiAssoc_lambda21 {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsAntiCommAntiAssoc (Lambda21 R) := by
  intro h
  have he := h.mul_anticomm (Lambda21.e₀ R) (Lambda21.e₀ R)
  rw [Lambda21.e₀_mul_e₀] at he
  have hsnd := congrArg Prod.snd (congrArg (BilAlg.toVal (lambda21Bil R)) he)
  simp only [map_neg, Prod.snd_neg] at hsnd
  change (1 : R) = -1 at hsnd
  exact h2 (by linear_combination hsnd)

/-- Over any field $k$ with $(2 : k) \neq 0$, the comultiplication $\Delta(e_0) = e_1 \otimes e_1$
on `Lambda21 k` is not anti-cocommutative and hence fails `IsAntiCocommAntiCoassocCoalgebra`. -/
theorem not_isAntiCocommAntiCoassocCoalgebra_lambda21Comul {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) :
    ¬ IsAntiCocommAntiCoassocCoalgebra (lambda21Comul (1 : k)) := by
  rw [isAntiCocommAntiCoassocCoalgebra_iff]
  rintro ⟨hcomm, -⟩
  have h := hcomm (Lambda21.e₀ k)
  let π₂ : Module.Dual k (Lambda21 k) :=
    LinearMap.snd k k k ∘ₗ (BilAlg.toVal (lambda21Bil k)).toLinearMap
  have hp := congrArg (dualPair2 π₂ π₂) h
  have he1 : BilAlg.toVal (lambda21Bil k) (Lambda21.e₁ k) = (0, 1) := rfl
  simp only [lambda21Comul_apply, Lambda21.e₀_fst, mul_one, one_smul, TensorProduct.comm_tmul,
    map_neg, dualPair2_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, π₂,
    LinearMap.snd_apply, he1] at hp
  exact h2 (by linear_combination hp)

/-- Over any field $k$ with $(2 : k) \neq 0$, every square $x * x$ in an anti-commutative
anti-associative algebra vanishes. -/
theorem mul_self_eq_zero_of_antiCommAntiAssoc {k B : Type*} [Field k] [AntiCommAntiAssocRing B]
    [AntiCommAntiAssocAlgebra k B] (h2 : (2 : k) ≠ 0) (x : B) : x * x = 0 := by
  have hanti := mul_anticomm x x
  have hsum : (2 : k) • (x * x) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hanti
  exact (smul_eq_zero.mp hsum).resolve_left h2

/-- Over any field $k$ with $(2 : k) \neq 0$, every anti-commutative anti-associative algebra of
dimension at most $2$ has identically zero multiplication. -/
theorem mul_eq_zero_of_antiCommAntiAssoc_finrank_le_two {k B : Type*} [Field k]
    [AntiCommAntiAssocRing B] [AntiCommAntiAssocAlgebra k B] [FiniteDimensional k B]
    (h2 : (2 : k) ≠ 0) (hdim : Module.finrank k B ≤ 2) (x y : B) : x * y = 0 := by
  let b := Module.finBasis k B
  have hbasis : ∀ i j : Fin (Module.finrank k B), b i * b j = 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact mul_self_eq_zero_of_antiCommAntiAssoc h2 (b i)
    · let u := b i
      let v := b j
      let α : k := b.repr (u * v) i
      let β : k := b.repr (u * v) j
      have huniv : (Finset.univ : Finset (Fin (Module.finrank k B))) = {i, j} := by
        ext t
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have := t.isLt; have := i.isLt; have := j.isLt
        have hijv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        rcases (show t.val = i.val ∨ t.val = j.val by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have huv : u * v = α • u + β • v := by
        conv_lhs => rw [← b.sum_repr (u * v), huniv, Finset.sum_pair hij]
      have huu : u * u = 0 := mul_self_eq_zero_of_antiCommAntiAssoc h2 u
      have hvv : v * v = 0 := mul_self_eq_zero_of_antiCommAntiAssoc h2 v
      have hβ0 : β • (u * v) = 0 := by
        calc β • (u * v) = α • (u * u) + β • (u * v) := by rw [huu, smul_zero, zero_add]
          _ = u * (u * v) := by rw [huv, mul_add, mul_smul_comm, mul_smul_comm, ← huv]
          _ = -((u * u) * v) := mul_antiassoc u u v
          _ = 0 := by rw [huu, zero_mul, neg_zero]
      have hα0 : α • (u * v) = 0 := by
        calc α • (u * v) = α • (u * v) + β • (v * v) := by rw [hvv, smul_zero, add_zero]
          _ = (u * v) * v := by rw [huv, add_mul, smul_mul_assoc, smul_mul_assoc, ← huv]
          _ = -(u * (v * v)) := mul_mul_eq_neg_mul u v v
          _ = 0 := by rw [hvv, mul_zero, neg_zero]
      by_cases h0 : u * v = 0
      · exact h0
      · have hα : α = 0 := (smul_eq_zero.mp hα0).resolve_right h0
        have hβ : β = 0 := (smul_eq_zero.mp hβ0).resolve_right h0
        rw [huv, hα, hβ, zero_smul, zero_smul, add_zero]
  rw [← b.sum_repr x, ← b.sum_repr y, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [smul_mul_assoc, mul_smul_comm, hbasis i j, smul_zero, smul_zero]

/-! ### Cuvier's 2D left Leibniz algebras and the 4D anti-Leibniz algebras $A_1, A_2, A_3$ -/

/-- Bilinear bracket $⁅x_1, x_1⁆ = x_2$ on $R \times R$. -/
def cuvierL1Bil (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (0, x.1 * y.1))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm (by dsimp; ring))

/-- Evaluation of `cuvierL1Bil`. -/
@[simp, grind =] theorem cuvierL1Bil_apply {R : Type*} [CommRing R] (x y : R × R) :
    cuvierL1Bil R x y = (0, x.1 * y.1) := by rfl

/-- `cuvierL1Bil` satisfies the left Leibniz identity. -/
instance instIsLeftLeibnizMulCuvierL1 (R : Type*) [CommRing R] :
    IsLeftLeibnizMul (cuvierL1Bil R) where
  leibniz_mul x y z := Prod.ext (by simp) (by simp)

/-- Cuvier's first $2$-dimensional left Leibniz algebra $L_1$ ($⁅x_1, x_1⁆ = x_2$). -/
abbrev CuvierL1 (R : Type*) [CommRing R] : Type _ := BilLeibnizAlg (cuvierL1Bil R)

/-- Bilinear skew-symmetric bracket $⁅x_1, x_2⁆ = -⁅x_2, x_1⁆ = x_2$ on $R \times R$. -/
def cuvierL2Bil (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (0, x.1 * y.2 - x.2 * y.1))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (by dsimp; ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm (by dsimp; ring))

/-- Evaluation of `cuvierL2Bil`. -/
@[simp, grind =] theorem cuvierL2Bil_apply {R : Type*} [CommRing R] (x y : R × R) :
    cuvierL2Bil R x y = (0, x.1 * y.2 - x.2 * y.1) := by rfl

/-- `cuvierL2Bil` satisfies the left Leibniz identity. -/
instance instIsLeftLeibnizMulCuvierL2 (R : Type*) [CommRing R] :
    IsLeftLeibnizMul (cuvierL2Bil R) where
  leibniz_mul x y z := Prod.ext (by simp) (by simp; ring)

/-- Cuvier's second $2$-dimensional left Leibniz algebra $L_2$
($⁅x_1, x_2⁆ = -⁅x_2, x_1⁆ = x_2$). -/
abbrev CuvierL2 (R : Type*) [CommRing R] : Type _ := BilLeibnizAlg (cuvierL2Bil R)

/-- Right-Leibniz bracket $[x_1, x_2] = x_1 = [x_2, x_2]$ on $R \times R$. -/
def cuvierL3PrintedBil (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ ((x.1 + x.2) * y.2, 0))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (zero_add 0).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (smul_zero _).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (zero_add 0).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (smul_zero _).symm)

/-- Evaluation of `cuvierL3PrintedBil`. -/
@[simp, grind =] theorem cuvierL3PrintedBil_apply {R : Type*} [CommRing R] (x y : R × R) :
    cuvierL3PrintedBil R x y = ((x.1 + x.2) * y.2, 0) := by rfl

/-- Over any nontrivial commutative ring, $[x_1, x_2] = x_1 = [x_2, x_2]$ fails the left Leibniz
identity on $(x_1, x_2, x_2)$. -/
theorem not_isLeftLeibnizMul_cuvierL3PrintedBil (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLeftLeibnizMul (cuvierL3PrintedBil R) := by
  intro h
  have he := congrArg Prod.fst (h.leibniz_mul (1, 0) (0, 1) (0, 1))
  simp only [cuvierL3PrintedBil_apply, Prod.fst_add] at he
  exact one_ne_zero (by ring_nf at he; exact he.symm)

/-- Repaired left-Leibniz bracket $⁅x_2, x_1⁆ = x_1 = ⁅x_2, x_2⁆$ on $R \times R$. -/
def cuvierL3Bil (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.2 * (y.1 + y.2), 0))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (zero_add 0).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (smul_zero _).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (zero_add 0).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (smul_zero _).symm)

/-- Evaluation of `cuvierL3Bil`. -/
@[simp, grind =] theorem cuvierL3Bil_apply {R : Type*} [CommRing R] (x y : R × R) :
    cuvierL3Bil R x y = (x.2 * (y.1 + y.2), 0) := by rfl

/-- `cuvierL3Bil` satisfies the left Leibniz identity over every commutative ring. -/
instance instIsLeftLeibnizMulCuvierL3 (R : Type*) [CommRing R] :
    IsLeftLeibnizMul (cuvierL3Bil R) where
  leibniz_mul x y z := Prod.ext (by simp; ring) (by simp)

/-- Cuvier's third $2$-dimensional left Leibniz algebra $L_3$ ($⁅x_2, x_1⁆ = x_1 = ⁅x_2, x_2⁆$). -/
abbrev CuvierL3 (R : Type*) [CommRing R] : Type _ := BilLeibnizAlg (cuvierL3Bil R)

/-- Four-dimensional bilinear multiplication $a_1 \circ a_1 = a_2$ on `Fin 4 → R`. -/
def antiLeibniz4DA1Bil (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R (fun x y ↦ ![0, x 0 * y 0, 0, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)

/-- Evaluation of `antiLeibniz4DA1Bil`. -/
@[simp, grind =] theorem antiLeibniz4DA1Bil_apply {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    antiLeibniz4DA1Bil R x y = ![0, x 0 * y 0, 0, 0] := by rfl

/-- `antiLeibniz4DA1Bil` satisfies the anti-Leibniz identity. -/
instance instIsAntiLeibnizMul4DA1 (R : Type*) [CommRing R] :
    IsAntiLeibnizMul (antiLeibniz4DA1Bil R) where
  anti_leibniz x y z := by ext i; fin_cases i <;> simp

/-- Four-dimensional anti-Leibniz algebra $A_1$ with $a_1 \circ a_1 = a_2$. -/
abbrev AntiLeibniz4DA1 (R : Type*) [CommRing R] : Type _ := BilAlg (antiLeibniz4DA1Bil R)

/-- Four-dimensional bilinear multiplication $a_1 \circ a_2 = -a_2 \circ a_1 = a_3$ on
`Fin 4 → R`. -/
def antiLeibniz4DA2Bil (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R (fun x y ↦ ![0, 0, x 0 * y 1 - x 1 * y 0, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)

/-- Evaluation of `antiLeibniz4DA2Bil`. -/
@[simp, grind =] theorem antiLeibniz4DA2Bil_apply {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    antiLeibniz4DA2Bil R x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0] := by rfl

/-- `antiLeibniz4DA2Bil` satisfies the anti-Leibniz identity. -/
instance instIsAntiLeibnizMul4DA2 (R : Type*) [CommRing R] :
    IsAntiLeibnizMul (antiLeibniz4DA2Bil R) where
  anti_leibniz x y z := by ext i; fin_cases i <;> simp

/-- Four-dimensional anti-Leibniz algebra $A_2$ with $a_1 \circ a_2 = -a_2 \circ a_1 = a_3$. -/
abbrev AntiLeibniz4DA2 (R : Type*) [CommRing R] : Type _ := BilAlg (antiLeibniz4DA2Bil R)

/-- Four-dimensional bilinear multiplication $a_1 \circ a_2 = a_3 = a_2 \circ a_2$ on
`Fin 4 → R`. -/
def antiLeibniz4DA3Bil (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R (fun x y ↦ ![0, 0, (x 0 + x 1) * y 1, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)

/-- Evaluation of `antiLeibniz4DA3Bil`. -/
@[simp, grind =] theorem antiLeibniz4DA3Bil_apply {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    antiLeibniz4DA3Bil R x y = ![0, 0, (x 0 + x 1) * y 1, 0] := by rfl

/-- `antiLeibniz4DA3Bil` satisfies the anti-Leibniz identity. -/
instance instIsAntiLeibnizMul4DA3 (R : Type*) [CommRing R] :
    IsAntiLeibnizMul (antiLeibniz4DA3Bil R) where
  anti_leibniz x y z := by ext i; fin_cases i <;> simp

/-- Four-dimensional non-commutative anti-Leibniz algebra $A_3$ with
$a_1 \circ a_2 = a_3 = a_2 \circ a_2$. -/
abbrev AntiLeibniz4DA3 (R : Type*) [CommRing R] : Type _ := BilAlg (antiLeibniz4DA3Bil R)

/-- Over any field $k$, $A_1$, $A_2$, and $A_3$ are $4$-dimensional anti-Leibniz algebras with
nonzero multiplication, and $A_3$ is non-commutative. -/
theorem antiLeibniz4D_models_summary (k : Type*) [Field k] :
    Module.finrank k (AntiLeibniz4DA1 k) = 4 ∧
      Module.finrank k (AntiLeibniz4DA2 k) = 4 ∧
      Module.finrank k (AntiLeibniz4DA3 k) = 4 ∧
      (∃ x y : AntiLeibniz4DA1 k, x * y ≠ 0) ∧
      (∃ x y : AntiLeibniz4DA2 k, x * y ≠ 0) ∧
      (∃ x y : AntiLeibniz4DA3 k, x * y ≠ y * x) := by
  have hd1 : Module.finrank k (AntiLeibniz4DA1 k) = 4 := Module.finrank_fin_fun k
  have hd2 : Module.finrank k (AntiLeibniz4DA2 k) = 4 := Module.finrank_fin_fun k
  have hd3 : Module.finrank k (AntiLeibniz4DA3 k) = 4 := Module.finrank_fin_fun k
  refine ⟨hd1, hd2, hd3, ?_, ?_, ?_⟩
  · refine ⟨BilAlg.ofVal (antiLeibniz4DA1Bil k) ![1, 0, 0, 0],
      BilAlg.ofVal (antiLeibniz4DA1Bil k) ![1, 0, 0, 0], fun h ↦ ?_⟩
    have h1 := congrFun (congrArg (BilAlg.toVal (antiLeibniz4DA1Bil k)) h) 1
    simp at h1
  · refine ⟨BilAlg.ofVal (antiLeibniz4DA2Bil k) ![1, 0, 0, 0],
      BilAlg.ofVal (antiLeibniz4DA2Bil k) ![0, 1, 0, 0], fun h ↦ ?_⟩
    have h2 := congrFun (congrArg (BilAlg.toVal (antiLeibniz4DA2Bil k)) h) 2
    simp at h2
  · refine ⟨BilAlg.ofVal (antiLeibniz4DA3Bil k) ![1, 0, 0, 0],
      BilAlg.ofVal (antiLeibniz4DA3Bil k) ![0, 1, 0, 0], fun h ↦ ?_⟩
    have h3 := congrFun (congrArg (BilAlg.toVal (antiLeibniz4DA3Bil k)) h) 2
    simp at h3

/-! ### Genuine 6-dimensional quadratic anti-commutative anti-associative algebra $B_6$ -/

private def cross3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private def dot3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard coordinate basis vector $\mathbf{e}_i \in R^3$ (`i : Fin 3`). -/
def fin3Unit (R : Type*) [CommRing R] : Fin 3 → (Fin 3 → R) :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Cross-product bilinear multiplication $(u, \xi) \cdot (v, \eta) = (0, u \times v)$ on
$R^3 \times R^3$. -/
def quadAlg6DBil (R : Type*) [CommRing R] :
    ((Fin 3 → R) × (Fin 3 → R)) →ₗ[R] ((Fin 3 → R) × (Fin 3 → R)) →ₗ[R]
      ((Fin 3 → R) × (Fin 3 → R)) :=
  LinearMap.mk₂ R (fun x y ↦ (0, cross3 x.1 y.1))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (by ext i; fin_cases i <;> dsimp [cross3] <;> ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm (by ext i; fin_cases i <;> dsimp [cross3] <;> ring))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (by ext i; fin_cases i <;> dsimp [cross3] <;> ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm (by ext i; fin_cases i <;> dsimp [cross3] <;> ring))

/-- Evaluation of `quadAlg6DBil`. -/
@[simp, grind =] theorem quadAlg6DBil_apply {R : Type*} [CommRing R]
    (x y : (Fin 3 → R) × (Fin 3 → R)) :
    quadAlg6DBil R x y =
      (0, ![x.1 1 * y.1 2 - x.1 2 * y.1 1,
            x.1 2 * y.1 0 - x.1 0 * y.1 2,
            x.1 0 * y.1 1 - x.1 1 * y.1 0]) := by rfl

/-- `quadAlg6DBil` is anti-commutative and anti-associative over every commutative ring. -/
theorem isAntiCommAntiAssoc_quadAlg6DBil (R : Type*) [CommRing R] :
    LinearMap.IsAntiCommAntiAssoc (quadAlg6DBil R) := by
  rw [LinearMap.isAntiCommAntiAssoc_iff]
  refine ⟨fun x y ↦ Prod.ext (by simp) ?_, fun x y z ↦ Prod.ext (by simp) ?_⟩
  · ext i
    fin_cases i <;>
      simp only [quadAlg6DBil_apply, Prod.snd_neg, Pi.neg_apply] <;> dsimp <;> ring
  · ext i
    fin_cases i <;> simp

/-- Six-dimensional anti-commutative anti-associative algebra $B_6 = R^3 \times R^3$ with
$(u, \xi) \cdot (v, \eta) = (0, u \times v)$. -/
abbrev QuadAlg6D (R : Type*) [CommRing R] : Type _ := BilAlg (quadAlg6DBil R)

/-- `AntiCommAntiAssocRing` instance on `QuadAlg6D R`. -/
instance instAntiCommAntiAssocRingQuadAlg6D (R : Type*) [CommRing R] :
    AntiCommAntiAssocRing (QuadAlg6D R) :=
  BilAlg.antiCommAntiAssocRing (isAntiCommAntiAssoc_quadAlg6DBil R)

/-- `AntiCommAntiAssocAlgebra` instance on `QuadAlg6D R`. -/
instance instAntiCommAntiAssocAlgebraQuadAlg6D (R : Type*) [CommRing R] :
    AntiCommAntiAssocAlgebra R (QuadAlg6D R) :=
  BilAlg.antiCommAntiAssocAlgebra (isAntiCommAntiAssoc_quadAlg6DBil R)

/-- Dimension of `QuadAlg6D k` over a field $k$ is $6$. -/
@[simp] theorem QuadAlg6D.finrank_eq_six (k : Type*) [Field k] :
    Module.finrank k (QuadAlg6D k) = 6 := by
  change Module.finrank k ((Fin 3 → k) × (Fin 3 → k)) = 6
  rw [Module.finrank_prod, Module.finrank_fin_fun]

/-- Hyperbolic symmetric bilinear form $\varpi((u, \xi), (v, \eta)) = u \cdot \eta + \xi \cdot v$
on `QuadAlg6D R`. -/
def quadAlg6DForm (R : Type*) [CommRing R] : QuadAlg6D R →ₗ[R] QuadAlg6D R →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun x y ↦ dot3 (BilAlg.toVal (quadAlg6DBil R) x).1 (BilAlg.toVal (quadAlg6DBil R) y).2 +
      dot3 (BilAlg.toVal (quadAlg6DBil R) x).2 (BilAlg.toVal (quadAlg6DBil R) y).1)
    (fun _ _ _ ↦ by
      simp only [dot3, map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [dot3, map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      simp only [dot3, map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [dot3, map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)

/-- Evaluation of `quadAlg6DForm`. -/
@[simp, grind =] theorem quadAlg6DForm_apply {R : Type*} [CommRing R] (x y : QuadAlg6D R) :
    quadAlg6DForm R x y =
      ((BilAlg.toVal (quadAlg6DBil R) x).1 0 * (BilAlg.toVal (quadAlg6DBil R) y).2 0 +
        (BilAlg.toVal (quadAlg6DBil R) x).1 1 * (BilAlg.toVal (quadAlg6DBil R) y).2 1 +
        (BilAlg.toVal (quadAlg6DBil R) x).1 2 * (BilAlg.toVal (quadAlg6DBil R) y).2 2) +
      ((BilAlg.toVal (quadAlg6DBil R) x).2 0 * (BilAlg.toVal (quadAlg6DBil R) y).1 0 +
        (BilAlg.toVal (quadAlg6DBil R) x).2 1 * (BilAlg.toVal (quadAlg6DBil R) y).1 1 +
        (BilAlg.toVal (quadAlg6DBil R) x).2 2 * (BilAlg.toVal (quadAlg6DBil R) y).1 2) := by rfl

/-- Bundled $6$-dimensional quadratic anti-commutative anti-associative algebra $(B_6, \varpi)$
over any field $k$. -/
def quadAlg6DQuad (k : Type*) [Field k] : QuadraticAntiCommAntiAssocAlgebra k (QuadAlg6D k) where
  form := quadAlg6DForm k
  symm := (isSymmetricForm_iff _).mpr fun x y ↦ by simp only [quadAlg6DForm_apply]; ring
  assoc_inv := (isAssocInvariantForm_iff _).mpr fun x y z ↦ by
    simp only [quadAlg6DForm_apply, BilAlg.toVal_mul, quadAlg6DBil_apply, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  nondeg := (isNondegenerateForm_iff _).mpr fun x hx ↦
    (BilAlg.toVal (quadAlg6DBil k)).injective <| by
      have hu : ∀ i : Fin 3, (BilAlg.toVal (quadAlg6DBil k) x).1 i = 0 := fun i ↦ by
        fin_cases i
        · simpa [quadAlg6DForm_apply] using hx (BilAlg.ofVal (quadAlg6DBil k) (0, ![1, 0, 0]))
        · simpa [quadAlg6DForm_apply] using hx (BilAlg.ofVal (quadAlg6DBil k) (0, ![0, 1, 0]))
        · simpa [quadAlg6DForm_apply] using hx (BilAlg.ofVal (quadAlg6DBil k) (0, ![0, 0, 1]))
      have hξ : ∀ i : Fin 3, (BilAlg.toVal (quadAlg6DBil k) x).2 i = 0 := fun i ↦ by
        fin_cases i
        · simpa [quadAlg6DForm_apply] using hx (BilAlg.ofVal (quadAlg6DBil k) (![1, 0, 0], 0))
        · simpa [quadAlg6DForm_apply] using hx (BilAlg.ofVal (quadAlg6DBil k) (![0, 1, 0], 0))
        · simpa [quadAlg6DForm_apply] using hx (BilAlg.ofVal (quadAlg6DBil k) (![0, 0, 1], 0))
      simpa only [map_zero] using Prod.ext (funext hu) (funext hξ)

/-- Primal basis vector $e_i = (\mathbf{e}_i, 0)$ in `QuadAlg6D R`. -/
def QuadAlg6D.e (R : Type*) [CommRing R] (i : Fin 3) : QuadAlg6D R :=
  BilAlg.ofVal (quadAlg6DBil R) (fin3Unit R i, 0)

/-- Dual-summand basis vector $f_i = (0, \mathbf{e}_i)$ in `QuadAlg6D R`. -/
def QuadAlg6D.f (R : Type*) [CommRing R] (i : Fin 3) : QuadAlg6D R :=
  BilAlg.ofVal (quadAlg6DBil R) (0, fin3Unit R i)

@[simp] private theorem QuadAlg6D.toVal_e {R : Type*} [CommRing R] (i : Fin 3) :
    BilAlg.toVal (quadAlg6DBil R) (QuadAlg6D.e R i) = (fin3Unit R i, 0) := by
  simp [QuadAlg6D.e]

@[simp] private theorem QuadAlg6D.toVal_f {R : Type*} [CommRing R] (i : Fin 3) :
    BilAlg.toVal (quadAlg6DBil R) (QuadAlg6D.f R i) = (0, fin3Unit R i) := by
  simp [QuadAlg6D.f]

/-- Explicit dual comultiplication on `QuadAlg6D R`:
$\Delta(w, \zeta) = w_0 (f_1 \otimes f_2 - f_2 \otimes f_1) +
w_1 (f_2 \otimes f_0 - f_0 \otimes f_2) + w_2 (f_0 \otimes f_1 - f_1 \otimes f_0)$. -/
def quadAlg6DComul (R : Type*) [CommRing R] :
    QuadAlg6D R →ₗ[R] QuadAlg6D R ⊗[R] QuadAlg6D R where
  toFun x :=
    (BilAlg.toVal (quadAlg6DBil R) x).1 0 • (QuadAlg6D.f R 1 ⊗ₜ[R] QuadAlg6D.f R 2 -
        QuadAlg6D.f R 2 ⊗ₜ[R] QuadAlg6D.f R 1) +
      (BilAlg.toVal (quadAlg6DBil R) x).1 1 • (QuadAlg6D.f R 2 ⊗ₜ[R] QuadAlg6D.f R 0 -
        QuadAlg6D.f R 0 ⊗ₜ[R] QuadAlg6D.f R 2) +
      (BilAlg.toVal (quadAlg6DBil R) x).1 2 • (QuadAlg6D.f R 0 ⊗ₜ[R] QuadAlg6D.f R 1 -
        QuadAlg6D.f R 1 ⊗ₜ[R] QuadAlg6D.f R 0)
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Pi.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [map_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
      smul_add]

/-- Evaluation of `quadAlg6DComul`. -/
@[simp, grind =] theorem quadAlg6DComul_apply {R : Type*} [CommRing R] (x : QuadAlg6D R) :
    quadAlg6DComul R x =
      (BilAlg.toVal (quadAlg6DBil R) x).1 0 • (QuadAlg6D.f R 1 ⊗ₜ[R] QuadAlg6D.f R 2 -
          QuadAlg6D.f R 2 ⊗ₜ[R] QuadAlg6D.f R 1) +
        (BilAlg.toVal (quadAlg6DBil R) x).1 1 • (QuadAlg6D.f R 2 ⊗ₜ[R] QuadAlg6D.f R 0 -
          QuadAlg6D.f R 0 ⊗ₜ[R] QuadAlg6D.f R 2) +
        (BilAlg.toVal (quadAlg6DBil R) x).1 2 • (QuadAlg6D.f R 0 ⊗ₜ[R] QuadAlg6D.f R 1 -
          QuadAlg6D.f R 1 ⊗ₜ[R] QuadAlg6D.f R 0) := by rfl

/-- Over any field $k$, the abstract `quadDualComul` of `quadAlg6DQuad k` agrees with the explicit
formula `quadAlg6DComul k`. -/
theorem quadDualComul_quadAlg6DQuad (k : Type*) [Field k] :
    quadDualComul (quadAlg6DQuad k) = quadAlg6DComul k := by
  symm
  refine eq_quadDualComul_of_quadForm2 (quadAlg6DQuad k) fun b₁ b₂ b₃ ↦ ?_
  change quadForm2 (quadAlg6DForm k) (quadAlg6DComul k b₁) (b₂ ⊗ₜ[k] b₃) =
    quadAlg6DForm k b₁ (b₂ * b₃)
  simp [fin3Unit]

/-- Non-vacuity witness for quadratic anti-commutative anti-associative algebras: `QuadAlg6D k`
has dimension $6$, nonzero multiplication $e_0 \cdot e_1 = f_2 \neq 0$, and nonzero dual
comultiplication $\Delta_\varpi(e_2) = f_0 \otimes f_1 - f_1 \otimes f_0 \neq 0$. -/
theorem quadAlg6D_nontrivial_witness (k : Type*) [Field k] :
    Module.finrank k (QuadAlg6D k) = 6 ∧
      QuadAlg6D.e k 0 * QuadAlg6D.e k 1 = QuadAlg6D.f k 2 ∧
      QuadAlg6D.e k 0 * QuadAlg6D.e k 1 ≠ 0 ∧
      quadDualComul (quadAlg6DQuad k) (QuadAlg6D.e k 2) =
        QuadAlg6D.f k 0 ⊗ₜ[k] QuadAlg6D.f k 1 - QuadAlg6D.f k 1 ⊗ₜ[k] QuadAlg6D.f k 0 ∧
      quadDualComul (quadAlg6DQuad k) (QuadAlg6D.e k 2) ≠ 0 ∧
      IsAntiCocommAntiCoassocCoalgebra (quadDualComul (quadAlg6DQuad k)) := by
  have hmul : QuadAlg6D.e k 0 * QuadAlg6D.e k 1 = QuadAlg6D.f k 2 :=
    (BilAlg.toVal (quadAlg6DBil k)).injective <| Prod.ext (by simp)
      (by ext i; fin_cases i <;> simp [fin3Unit])
  have hf2 : QuadAlg6D.f k 2 ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg Prod.snd (congrArg (BilAlg.toVal (quadAlg6DBil k)) h)) 2
    simp [fin3Unit] at h1
  have hΔe2 : quadDualComul (quadAlg6DQuad k) (QuadAlg6D.e k 2) =
      QuadAlg6D.f k 0 ⊗ₜ[k] QuadAlg6D.f k 1 - QuadAlg6D.f k 1 ⊗ₜ[k] QuadAlg6D.f k 0 := by
    rw [quadDualComul_quadAlg6DQuad]
    simp [fin3Unit]
  have hΔne : quadDualComul (quadAlg6DQuad k) (QuadAlg6D.e k 2) ≠ 0 := fun h0 ↦ by
    have hp := quadForm2_quadDualComul_tmul (quadAlg6DQuad k)
      (QuadAlg6D.e k 2) (QuadAlg6D.e k 0) (QuadAlg6D.e k 1)
    rw [h0, map_zero, LinearMap.zero_apply, hmul] at hp
    change (0 : k) = quadAlg6DForm k (QuadAlg6D.e k 2) (QuadAlg6D.f k 2) at hp
    simp [fin3Unit] at hp
  exact ⟨QuadAlg6D.finrank_eq_six k, hmul, hmul ▸ hf2, hΔe2, hΔne,
    isAntiCocommAntiCoassocCoalgebra_quadDualComul (quadAlg6DQuad k)⟩

/-! ### Coordinate criterion for finite-rank left Leibniz bialgebras -/

private theorem tensor2_repr {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {n : ℕ}
    (e : Fin n → L) (π : Fin n → Module.Dual R L) (hrepr : ∀ x : L, x = ∑ i, π i x • e i)
    (t : L ⊗[R] L) :
    t = ∑ i, ∑ j, dualPair2 (π i) (π j) t • (e i ⊗ₜ[R] e j) := by
  refine TensorProduct.inductionOn t (fun x y ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, add_smul, Finset.sum_add_distrib, ← hu, ← hv]
  conv_lhs => rw [hrepr x, hrepr y]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm, dualPair2_tmul]

private theorem tensor3_repr {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {n : ℕ}
    (e : Fin n → L) (π : Fin n → Module.Dual R L) (hrepr : ∀ x : L, x = ∑ i, π i x • e i)
    (w : (L ⊗[R] L) ⊗[R] L) :
    w = ∑ i, ∑ j, ∑ k, dualPair3 (π i) (π j) (π k) w • ((e i ⊗ₜ[R] e j) ⊗ₜ[R] e k) := by
  refine TensorProduct.inductionOn w (fun t z ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, add_smul, Finset.sum_add_distrib, ← hu, ← hv]
  conv_lhs => rw [tensor2_repr e π hrepr t, hrepr z]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd3 : dualPair3 (π i) (π j) (π k) (t ⊗ₜ[R] z) = dualPair2 (π i) (π j) t * π k z :=
    TensorProduct.inductionOn t (fun a b ↦ by simp [mul_assoc]) fun u v hu hv ↦ by
      simp only [TensorProduct.add_tmul, map_add, add_mul, hu, hv]
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm, hd3]

private theorem dualPair2_comm' {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ξ₁ ξ₂ : Module.Dual R M) (t : M ⊗[R] M) :
    dualPair2 ξ₁ ξ₂ (TensorProduct.comm R M M t) = dualPair2 ξ₂ ξ₁ t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem dualPair2_rTensor' {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (ξ₁ ξ₂ : Module.Dual R M) (t : M ⊗[R] M) :
    dualPair2 ξ₁ ξ₂ (f.rTensor M t) = dualPair2 (ξ₁ ∘ₗ f) ξ₂ t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem dualPair2_lTensor' {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (ξ₁ ξ₂ : Module.Dual R M) (t : M ⊗[R] M) :
    dualPair2 ξ₁ ξ₂ (f.lTensor M t) = dualPair2 ξ₁ (ξ₂ ∘ₗ f) t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem dualPair3_coalg_term {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (δ : M →ₗ[R] M ⊗[R] M) (ξ₁ ξ₂ ξ₃ : Module.Dual R M) (t : M ⊗[R] M) :
    dualPair3 ξ₁ ξ₂ ξ₃ (δ.rTensor M t +
        (TensorProduct.comm R M M).rTensor M
          ((TensorProduct.assoc R M M M).symm (δ.lTensor M t)) -
        (TensorProduct.assoc R M M M).symm (δ.lTensor M t)) =
      dualPair2 (comulDualMul δ ξ₁ ξ₂) ξ₃ t + dualPair2 ξ₂ (comulDualMul δ ξ₁ ξ₃) t -
        dualPair2 ξ₁ (comulDualMul δ ξ₂ ξ₃) t := by
  refine TensorProduct.inductionOn t (fun u v ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, map_sub] at hx hy ⊢; linear_combination hx + hy
  have h1 : ∀ tw : M ⊗[R] M, dualPair3 ξ₁ ξ₂ ξ₃ (tw ⊗ₜ[R] v) = dualPair2 ξ₁ ξ₂ tw * ξ₃ v :=
    fun tw ↦ TensorProduct.inductionOn tw (fun _ _ ↦ by simp [mul_assoc]) fun _ _ hx hy ↦ by
      simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy]
  have h2 : ∀ (ξa ξb : Module.Dual R M) (tw : M ⊗[R] M),
      dualPair3 ξa ξb ξ₃ ((TensorProduct.assoc R M M M).symm (u ⊗ₜ[R] tw)) =
        ξa u * dualPair2 ξb ξ₃ tw :=
    fun ξa ξb tw ↦ TensorProduct.inductionOn tw (fun _ _ ↦ by simp [mul_assoc]) fun _ _ hx hy ↦ by
      simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]
  have h3 : ∀ tw : M ⊗[R] M,
      dualPair3 ξ₁ ξ₂ ξ₃
        ((TensorProduct.comm R M M).rTensor M ((TensorProduct.assoc R M M M).symm (u ⊗ₜ[R] tw))) =
        dualPair3 ξ₂ ξ₁ ξ₃ ((TensorProduct.assoc R M M M).symm (u ⊗ₜ[R] tw)) :=
    fun tw ↦ TensorProduct.inductionOn tw
      (fun _ _ ↦ by simp; ring)
      fun _ _ hx hy ↦ by simp only [TensorProduct.tmul_add, map_add, hx, hy]
  simp only [map_sub, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, dualPair2_tmul,
    comulDualMul_apply, h1, h3, h2]

private theorem isLeibnizBialgebra_of_coords {R L : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] {n : ℕ} (e : Fin n → L) (π : Fin n → Module.Dual R L)
    (hrepr : ∀ x : L, x = ∑ i, π i x • e i) (δ : L →ₗ[R] L ⊗[R] L)
    (hco : ∀ (x : L) (i j k : Fin n),
      dualPair2 (comulDualMul δ (π i) (π j)) (π k) (δ x) +
        dualPair2 (π j) (comulDualMul δ (π i) (π k)) (δ x) -
        dualPair2 (π i) (comulDualMul δ (π j) (π k)) (δ x) = 0)
    (hsym : ∀ (x y : L) (i j : Fin n),
      dualPair2 (π j ∘ₗ leibnizRightMul R L y) (π i) (δ x) =
        dualPair2 (π i ∘ₗ leibnizRightMul R L x) (π j) (δ y))
    (hcoc : ∀ (x y : L) (i j : Fin n),
      dualPair2 (π i) (π j) (δ ⁅x, y⁆) =
        (dualPair2 (π i) (π j ∘ₗ leibnizRightMul R L y) (δ x) +
            dualPair2 (π j ∘ₗ leibnizRightMul R L y) (π i) (δ x)) -
          (dualPair2 (π i ∘ₗ (leibnizLeftMul R L y + leibnizRightMul R L y)) (π j) (δ x) +
            dualPair2 (π j) (π i ∘ₗ (leibnizLeftMul R L y + leibnizRightMul R L y)) (δ x)) +
          (dualPair2 (π i) (π j ∘ₗ leibnizLeftMul R L x) (δ y) +
            dualPair2 (π i ∘ₗ leibnizLeftMul R L x) (π j) (δ y))) :
    IsLeibnizBialgebra δ := by
  rw [isLeibnizBialgebra_iff, isLeibnizCoalgebra_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [tensor3_repr e π hrepr (_ - _)]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    rw [dualPair3_coalg_term, hco x i j k, zero_smul]
  · rw [tensor2_repr e π hrepr (TensorProduct.comm R L L _),
      tensor2_repr e π hrepr ((leibnizRightMul R L x).rTensor L (δ y))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dualPair2_comm', dualPair2_rTensor', dualPair2_rTensor', hsym x y i j]
  · rw [tensor2_repr e π hrepr (δ ⁅x, y⁆), tensor2_repr e π hrepr (_ + _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, map_add, map_sub, dualPair2_lTensor',
      dualPair2_rTensor', dualPair2_comm']
    rw [hcoc x y i j]
    congr 1; ring

private def pi2 {R : Type*} [CommRing R] (m : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) (i : Fin 2) :
    Module.Dual R (BilLeibnizAlg m) :=
  ![LinearMap.fst R R R, LinearMap.snd R R R] i ∘ₗ (BilLeibnizAlg.toVal m).toLinearMap

@[simp] private theorem pi2_apply {R : Type*} [CommRing R]
    (m : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) (i : Fin 2) (x : BilLeibnizAlg m) :
    pi2 m i x = ![(BilLeibnizAlg.toVal m x).1, (BilLeibnizAlg.toVal m x).2] i := by
  fin_cases i <;> rfl

private theorem repr_prod2 {R : Type*} [CommRing R] (m : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
    (x : BilLeibnizAlg m) :
    x = ∑ i : Fin 2, pi2 m i x •
      ![BilLeibnizAlg.ofVal m (1, 0), BilLeibnizAlg.ofVal m (0, 1)] i := by
  apply (BilLeibnizAlg.toVal m).injective
  rw [Fin.sum_univ_two]
  ext <;> simp

private def pi3 {R : Type*} [CommRing R]
    (m : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)) (i : Fin 3) :
    Module.Dual R (BilLeibnizAlg m) :=
  LinearMap.proj i ∘ₗ (BilLeibnizAlg.toVal m).toLinearMap

@[simp] private theorem pi3_apply {R : Type*} [CommRing R]
    (m : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)) (i : Fin 3) (x : BilLeibnizAlg m) :
    pi3 m i x = BilLeibnizAlg.toVal m x i := rfl

private theorem repr_fin3 {R : Type*} [CommRing R]
    (m : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)) (x : BilLeibnizAlg m) :
    x = ∑ i : Fin 3, pi3 m i x • BilLeibnizAlg.ofVal m (fin3Unit R i) := by
  apply (BilLeibnizAlg.toVal m).injective
  rw [Fin.sum_univ_three]
  ext k; fin_cases k <;> simp [fin3Unit]

/-! ### Two- and three-dimensional Leibniz bialgebras and errata repairs -/

/-- Comultiplication $\delta(x_1) = c (x_2 \otimes x_2)$, $\delta(x_2) = 0$ on `CuvierL1 R`. -/
def exTenBialI1Comul {R : Type*} [CommRing R] (c : R) :
    CuvierL1 R →ₗ[R] CuvierL1 R ⊗[R] CuvierL1 R where
  toFun x := (c * (BilLeibnizAlg.toVal (cuvierL1Bil R) x).1) •
    (BilLeibnizAlg.ofVal (cuvierL1Bil R) (0, 1) ⊗ₜ[R]
      BilLeibnizAlg.ofVal (cuvierL1Bil R) (0, 1))
  map_add' x y := by
    simp only [map_add, Prod.fst_add, mul_add, add_smul]
  map_smul' r x := by
    simp only [map_smul, Prod.smul_fst, smul_eq_mul, RingHom.id_apply, smul_smul]
    congr 1; ring

/-- Evaluation of `exTenBialI1Comul`. -/
@[simp, grind =] theorem exTenBialI1Comul_apply {R : Type*} [CommRing R] (c : R)
    (x : CuvierL1 R) :
    exTenBialI1Comul c x = (c * (BilLeibnizAlg.toVal (cuvierL1Bil R) x).1) •
      (BilLeibnizAlg.ofVal (cuvierL1Bil R) (0, 1) ⊗ₜ[R]
        BilLeibnizAlg.ofVal (cuvierL1Bil R) (0, 1)) := by rfl

/-- `(CuvierL1 R, exTenBialI1Comul c)` is a left Leibniz bialgebra for every $c \in R$. -/
theorem isLeibnizBialgebra_exTenBialI1Comul {R : Type*} [CommRing R] (c : R) :
    IsLeibnizBialgebra (exTenBialI1Comul c) :=
  isLeibnizBialgebra_of_coords
    ![BilLeibnizAlg.ofVal (cuvierL1Bil R) (1, 0), BilLeibnizAlg.ofVal (cuvierL1Bil R) (0, 1)]
    (pi2 (cuvierL1Bil R)) (repr_prod2 (cuvierL1Bil R)) (exTenBialI1Comul c)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)

/-- Printed symmetric bracket $[x_1, x_2] = x_1 = [x_2, x_1]$ on $R \times R$. -/
def exTenBialI2PrintedBil (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.2 + x.2 * y.1, 0))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (zero_add 0).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (smul_zero _).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (zero_add 0).symm)
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (smul_zero _).symm)

/-- Evaluation of `exTenBialI2PrintedBil`. -/
@[simp, grind =] theorem exTenBialI2PrintedBil_apply {R : Type*} [CommRing R] (x y : R × R) :
    exTenBialI2PrintedBil R x y = (x.1 * y.2 + x.2 * y.1, 0) := by rfl

/-- Over any commutative ring with $(2 : R) \neq 0$, the printed bracket
$[x_1, x_2] = x_1 = [x_2, x_1]$ fails the left Leibniz identity on $(x_1, x_2, x_2)$:
$0 = [x_1, [x_2, x_2]] \neq 2 x_1 = [[x_1, x_2], x_2] + [x_2, [x_1, x_2]]$. -/
theorem not_isLeftLeibnizMul_exTenBialI2PrintedBil {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsLeftLeibnizMul (exTenBialI2PrintedBil R) := by
  intro h
  have he := congrArg Prod.fst (h.leibniz_mul (1, 0) (0, 1) (0, 1))
  simp only [exTenBialI2PrintedBil_apply, Prod.fst_add] at he
  exact h2 (by linear_combination -he)

/-- Comultiplication $\delta(x_1) = \delta(x_2) = c (x_1 \otimes x_2 - x_2 \otimes x_1)$ on the
repaired $2$-dimensional left Leibniz algebra `CuvierL3 R` ($⁅x_2, x_1⁆ = x_1 = ⁅x_2, x_2⁆$). -/
def exTenBialI2RepairedComul {R : Type*} [CommRing R] (c : R) :
    CuvierL3 R →ₗ[R] CuvierL3 R ⊗[R] CuvierL3 R where
  toFun x := (c * ((BilLeibnizAlg.toVal (cuvierL3Bil R) x).1 +
      (BilLeibnizAlg.toVal (cuvierL3Bil R) x).2)) •
    (BilLeibnizAlg.ofVal (cuvierL3Bil R) (1, 0) ⊗ₜ[R]
        BilLeibnizAlg.ofVal (cuvierL3Bil R) (0, 1) -
      BilLeibnizAlg.ofVal (cuvierL3Bil R) (0, 1) ⊗ₜ[R]
        BilLeibnizAlg.ofVal (cuvierL3Bil R) (1, 0))
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    rw [← add_smul]; congr 1; ring
  map_smul' r x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_smul]
    congr 1; ring

/-- Evaluation of `exTenBialI2RepairedComul`. -/
@[simp, grind =] theorem exTenBialI2RepairedComul_apply {R : Type*} [CommRing R] (c : R)
    (x : CuvierL3 R) :
    exTenBialI2RepairedComul c x =
      (c * ((BilLeibnizAlg.toVal (cuvierL3Bil R) x).1 +
          (BilLeibnizAlg.toVal (cuvierL3Bil R) x).2)) •
        (BilLeibnizAlg.ofVal (cuvierL3Bil R) (1, 0) ⊗ₜ[R]
            BilLeibnizAlg.ofVal (cuvierL3Bil R) (0, 1) -
          BilLeibnizAlg.ofVal (cuvierL3Bil R) (0, 1) ⊗ₜ[R]
            BilLeibnizAlg.ofVal (cuvierL3Bil R) (1, 0)) := by rfl

/-- `(CuvierL3 R, exTenBialI2RepairedComul c)` is a genuine left Leibniz bialgebra for every
$c \in R$. -/
theorem isLeibnizBialgebra_exTenBialI2RepairedComul {R : Type*} [CommRing R] (c : R) :
    IsLeibnizBialgebra (exTenBialI2RepairedComul c) := by
  refine isLeibnizBialgebra_of_coords
    ![BilLeibnizAlg.ofVal (cuvierL3Bil R) (1, 0), BilLeibnizAlg.ofVal (cuvierL3Bil R) (0, 1)]
    (pi2 (cuvierL3Bil R)) (repr_prod2 (cuvierL3Bil R)) (exTenBialI2RepairedComul c)
    (fun x i j k ↦ ?_) (fun x y i j ↦ ?_) (fun x y i j ↦ ?_)
  · simp only [exTenBialI2RepairedComul_apply, map_smul, map_sub, dualPair2_tmul,
      comulDualMul_apply, BilLeibnizAlg.toVal_ofVal, add_zero, mul_one, pi2_apply,
      Nat.succ_eq_add_one, Nat.reduceAdd, smul_eq_mul, zero_add]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp <;> ring
  · simp only [exTenBialI2RepairedComul_apply, map_smul, map_sub, dualPair2_tmul,
      LinearMap.coe_comp, Function.comp_apply, leibnizRightMul_apply, pi2_apply,
      Nat.succ_eq_add_one, Nat.reduceAdd, BilLeibnizAlg.toVal_bracket, BilLeibnizAlg.toVal_ofVal,
      cuvierL3Bil_apply, zero_mul, one_mul, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> dsimp <;> ring
  · simp only [exTenBialI2RepairedComul_apply, BilLeibnizAlg.toVal_bracket, cuvierL3Bil_apply,
      add_zero, map_smul, map_sub, dualPair2_tmul, pi2_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      BilLeibnizAlg.toVal_ofVal, smul_eq_mul, LinearMap.coe_comp, Function.comp_apply,
      leibnizRightMul_apply, one_mul, zero_mul, LinearMap.coe_add, Pi.add_apply,
      leibnizLeftMul_apply, map_add, mul_one, zero_add]
    fin_cases i <;> fin_cases j <;> dsimp <;> ring

/-- Printed $3$-dimensional right-Leibniz bracket $[x_1, x_3] = x_1 + x_2$, $[x_3, x_3] = x_1$ on
`Fin 3 → R`. -/
def exTenBialII1PrintedBil (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y ↦ ![(x 0 + x 2) * y 2, x 0 * y 2, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)

/-- Evaluation of `exTenBialII1PrintedBil`. -/
@[simp, grind =] theorem exTenBialII1PrintedBil_apply {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    exTenBialII1PrintedBil R x y = ![(x 0 + x 2) * y 2, x 0 * y 2, 0] := by rfl

/-- Over any nontrivial commutative ring, $[x_1, x_3] = x_1 + x_2$, $[x_3, x_3] = x_1$ fails the
left Leibniz identity on $(x_3, x_3, x_3)$:
$0 = [x_3, [x_3, x_3]] \neq x_1 + x_2 = [[x_3, x_3], x_3] + [x_3, [x_3, x_3]]$. -/
theorem not_isLeftLeibnizMul_exTenBialII1PrintedBil (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLeftLeibnizMul (exTenBialII1PrintedBil R) := by
  intro h
  have he := congrFun (h.leibniz_mul ![0, 0, 1] ![0, 0, 1] ![0, 0, 1]) 0
  simp only [exTenBialII1PrintedBil_apply, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val] at he
  exact one_ne_zero (by ring_nf at he; exact he.symm)

/-- Repaired $3$-dimensional left-Leibniz bracket $⁅x_3, x_1⁆ = x_1 + x_2$, $⁅x_3, x_3⁆ = x_1$ on
`Fin 3 → R`. -/
def exTenBialII1RepairedBil (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y ↦ ![x 2 * (y 0 + y 2), x 2 * y 0, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)

/-- Evaluation of `exTenBialII1RepairedBil`. -/
@[simp, grind =] theorem exTenBialII1RepairedBil_apply {R : Type*} [CommRing R]
    (x y : Fin 3 → R) :
    exTenBialII1RepairedBil R x y = ![x 2 * (y 0 + y 2), x 2 * y 0, 0] := by rfl

/-- `exTenBialII1RepairedBil` satisfies the left Leibniz identity over every commutative ring. -/
instance instIsLeftLeibnizMulExTenBialII1Repaired (R : Type*) [CommRing R] :
    IsLeftLeibnizMul (exTenBialII1RepairedBil R) where
  leibniz_mul x y z := by
    ext i
    simp only [exTenBialII1RepairedBil_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val]
    fin_cases i <;> dsimp <;> ring

/-- Repaired $3$-dimensional left Leibniz algebra with $⁅x_3, x_1⁆ = x_1 + x_2$ and
$⁅x_3, x_3⁆ = x_1$. -/
abbrev ExTenBialII1Repaired (R : Type*) [CommRing R] : Type _ :=
  BilLeibnizAlg (exTenBialII1RepairedBil R)

/-- Comultiplication $\delta(x_3) = c (x_1 \otimes x_1 + x_2 \otimes x_1) +
l (x_1 \otimes x_2 + x_2 \otimes x_2)$ on `ExTenBialII1Repaired R`. -/
def exTenBialII1Comul {R : Type*} [CommRing R] (c l : R) :
    ExTenBialII1Repaired R →ₗ[R] ExTenBialII1Repaired R ⊗[R] ExTenBialII1Repaired R where
  toFun x :=
    let x₁ : ExTenBialII1Repaired R :=
      BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 0)
    let x₂ : ExTenBialII1Repaired R :=
      BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 1)
    (BilLeibnizAlg.toVal (exTenBialII1RepairedBil R) x) 2 •
      (c • (x₁ ⊗ₜ[R] x₁ + x₂ ⊗ₜ[R] x₁) + l • (x₁ ⊗ₜ[R] x₂ + x₂ ⊗ₜ[R] x₂))
  map_add' x y := by simp only [map_add, Pi.add_apply, add_smul]
  map_smul' r x := by simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]

/-- Evaluation of `exTenBialII1Comul`. -/
@[simp, grind =] theorem exTenBialII1Comul_apply {R : Type*} [CommRing R] (c l : R)
    (x : ExTenBialII1Repaired R) :
    exTenBialII1Comul c l x =
      (BilLeibnizAlg.toVal (exTenBialII1RepairedBil R) x) 2 •
        (c • (BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 0) ⊗ₜ[R]
              BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 0) +
            BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 1) ⊗ₜ[R]
              BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 0)) +
          l • (BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 0) ⊗ₜ[R]
              BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 1) +
            BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 1) ⊗ₜ[R]
              BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R 1))) := by rfl

/-- `(ExTenBialII1Repaired R, exTenBialII1Comul c l)` is a left Leibniz bialgebra for all
$c, l \in R$. -/
theorem isLeibnizBialgebra_exTenBialII1Comul {R : Type*} [CommRing R] (c l : R) :
    IsLeibnizBialgebra (exTenBialII1Comul c l) := by
  refine isLeibnizBialgebra_of_coords
    (fun i ↦ BilLeibnizAlg.ofVal (exTenBialII1RepairedBil R) (fin3Unit R i))
    (pi3 (exTenBialII1RepairedBil R)) (repr_fin3 (exTenBialII1RepairedBil R))
    (exTenBialII1Comul c l) (fun x i j k ↦ ?_) (fun x y i j ↦ ?_) (fun x y i j ↦ ?_)
  · simp only [exTenBialII1Comul_apply, fin3Unit, Fin.isValue, map_smul, map_add, dualPair2_tmul,
      comulDualMul_apply, BilLeibnizAlg.toVal_ofVal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_smul, map_zero, smul_eq_mul, pi3_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp <;> ring
  · simp only [exTenBialII1Comul_apply, fin3Unit, Fin.isValue, map_smul, map_add, dualPair2_tmul,
      LinearMap.coe_comp, Function.comp_apply, leibnizRightMul_apply, pi3_apply,
      BilLeibnizAlg.toVal_bracket, BilLeibnizAlg.toVal_ofVal, exTenBialII1RepairedBil_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> dsimp <;> ring
  · simp only [exTenBialII1Comul_apply, fin3Unit, Fin.isValue, BilLeibnizAlg.toVal_bracket,
      exTenBialII1RepairedBil_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_smul, map_zero, map_smul, map_add, dualPair2_tmul, pi3_apply, BilLeibnizAlg.toVal_ofVal,
      smul_eq_mul, LinearMap.coe_comp, Function.comp_apply, leibnizRightMul_apply, zero_mul,
      LinearMap.coe_add, Pi.add_apply, leibnizLeftMul_apply, add_zero]
    fin_cases i <;> fin_cases j <;> dsimp <;> ring

/-- Three-dimensional left-Leibniz bracket $⁅x_2, x_3⁆ = x_2 = -⁅x_3, x_2⁆$, $⁅x_3, x_3⁆ = x_1$ on
`Fin 3 → R`. -/
def exTenBialII2Bil (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y ↦ ![x 2 * y 2, x 1 * y 2 - x 2 * y 1, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)

/-- Evaluation of `exTenBialII2Bil`. -/
@[simp, grind =] theorem exTenBialII2Bil_apply {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    exTenBialII2Bil R x y = ![x 2 * y 2, x 1 * y 2 - x 2 * y 1, 0] := by rfl

/-- `exTenBialII2Bil` satisfies the left Leibniz identity over every commutative ring. -/
instance instIsLeftLeibnizMulExTenBialII2 (R : Type*) [CommRing R] :
    IsLeftLeibnizMul (exTenBialII2Bil R) where
  leibniz_mul x y z := by
    ext i
    simp only [exTenBialII2Bil_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fin_cases i <;> dsimp <;> ring

/-- Three-dimensional non-Lie left Leibniz algebra with $⁅x_2, x_3⁆ = x_2 = -⁅x_3, x_2⁆$ and
$⁅x_3, x_3⁆ = x_1$. -/
abbrev ExTenBialII2 (R : Type*) [CommRing R] : Type _ := BilLeibnizAlg (exTenBialII2Bil R)

/-- Dimension of `ExTenBialII2 k` over a field $k$ is $3$. -/
@[simp] theorem ExTenBialII2.finrank_eq_three (k : Type*) [Field k] :
    Module.finrank k (ExTenBialII2 k) = 3 :=
  Module.finrank_fin_fun k

/-- Standard basis vector $x_i$ (`i : Fin 3`) in `ExTenBialII2 R`. -/
def ExTenBialII2.x (R : Type*) [CommRing R] (i : Fin 3) : ExTenBialII2 R :=
  BilLeibnizAlg.ofVal (exTenBialII2Bil R) (fin3Unit R i)

@[simp] private theorem ExTenBialII2.toVal_x {R : Type*} [CommRing R] (i : Fin 3) :
    BilLeibnizAlg.toVal (exTenBialII2Bil R) (ExTenBialII2.x R i) = fin3Unit R i := by
  simp [ExTenBialII2.x]

/-- Comultiplication $\delta(x_1) = 0$, $\delta(x_2) = c (x_1 \otimes x_2)$,
$\delta(x_3) = c (x_1 \otimes x_1) - l (x_1 \otimes x_2)$ on `ExTenBialII2 R`. -/
def exTenBialII2Comul {R : Type*} [CommRing R] (c l : R) :
    ExTenBialII2 R →ₗ[R] ExTenBialII2 R ⊗[R] ExTenBialII2 R where
  toFun v :=
    (c * (BilLeibnizAlg.toVal (exTenBialII2Bil R) v) 1) •
        (ExTenBialII2.x R 0 ⊗ₜ[R] ExTenBialII2.x R 1) +
      (BilLeibnizAlg.toVal (exTenBialII2Bil R) v) 2 •
        (c • (ExTenBialII2.x R 0 ⊗ₜ[R] ExTenBialII2.x R 0) -
          l • (ExTenBialII2.x R 0 ⊗ₜ[R] ExTenBialII2.x R 1))
  map_add' u v := by
    simp only [map_add, Pi.add_apply, mul_add, add_smul]
    abel
  map_smul' r v := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 2; ring

/-- Evaluation of `exTenBialII2Comul`. -/
@[simp, grind =] theorem exTenBialII2Comul_apply {R : Type*} [CommRing R] (c l : R)
    (v : ExTenBialII2 R) :
    exTenBialII2Comul c l v =
      (c * (BilLeibnizAlg.toVal (exTenBialII2Bil R) v) 1) •
          (ExTenBialII2.x R 0 ⊗ₜ[R] ExTenBialII2.x R 1) +
        (BilLeibnizAlg.toVal (exTenBialII2Bil R) v) 2 •
          (c • (ExTenBialII2.x R 0 ⊗ₜ[R] ExTenBialII2.x R 0) -
            l • (ExTenBialII2.x R 0 ⊗ₜ[R] ExTenBialII2.x R 1)) := by rfl

/-- `(ExTenBialII2 R, exTenBialII2Comul c l)` is a left Leibniz bialgebra for all $c, l \in R$. -/
theorem isLeibnizBialgebra_exTenBialII2Comul {R : Type*} [CommRing R] (c l : R) :
    IsLeibnizBialgebra (exTenBialII2Comul c l) := by
  refine isLeibnizBialgebra_of_coords (ExTenBialII2.x R) (pi3 (exTenBialII2Bil R))
    (repr_fin3 (exTenBialII2Bil R)) (exTenBialII2Comul c l)
    (fun x i j k ↦ ?_) (fun x y i j ↦ ?_) (fun x y i j ↦ ?_)
  · simp only [exTenBialII2Comul_apply, Fin.isValue, map_add, map_smul, dualPair2_tmul,
      comulDualMul_apply, ExTenBialII2.toVal_x, pi3_apply, smul_eq_mul, map_sub]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp [fin3Unit] <;> ring
  · simp only [exTenBialII2Comul_apply, Fin.isValue, map_add, map_smul, dualPair2_tmul,
      LinearMap.coe_comp, Function.comp_apply, leibnizRightMul_apply, pi3_apply,
      BilLeibnizAlg.toVal_bracket, ExTenBialII2.toVal_x, exTenBialII2Bil_apply,
      Nat.succ_eq_add_one, Nat.reduceAdd, smul_eq_mul, map_sub]
    fin_cases i <;> fin_cases j <;> dsimp [fin3Unit] <;> ring
  · simp only [exTenBialII2Comul_apply, Fin.isValue, BilLeibnizAlg.toVal_bracket,
      exTenBialII2Bil_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val, zero_smul, add_zero, map_smul, dualPair2_tmul,
      pi3_apply, ExTenBialII2.toVal_x, smul_eq_mul, map_add, LinearMap.coe_comp,
      Function.comp_apply, leibnizRightMul_apply, map_sub, LinearMap.coe_add, Pi.add_apply,
      leibnizLeftMul_apply]
    fin_cases i <;> fin_cases j <;> dsimp [fin3Unit] <;> ring

/-- Three-dimensional left-Leibniz bracket $⁅x_2, x_2⁆ = x_1 = ⁅x_3, x_3⁆$ on `Fin 3 → R`. -/
def exTenBialII3Bil (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y ↦ ![x 1 * y 1 + x 2 * y 2, 0, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring)

/-- Evaluation of `exTenBialII3Bil`. -/
@[simp, grind =] theorem exTenBialII3Bil_apply {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    exTenBialII3Bil R x y = ![x 1 * y 1 + x 2 * y 2, 0, 0] := by rfl

/-- `exTenBialII3Bil` satisfies the left Leibniz identity over every commutative ring. -/
instance instIsLeftLeibnizMulExTenBialII3 (R : Type*) [CommRing R] :
    IsLeftLeibnizMul (exTenBialII3Bil R) where
  leibniz_mul x y z := by ext i; fin_cases i <;> simp

/-- Three-dimensional left Leibniz algebra with $⁅x_2, x_2⁆ = x_1 = ⁅x_3, x_3⁆$. -/
abbrev ExTenBialII3 (R : Type*) [CommRing R] : Type _ := BilLeibnizAlg (exTenBialII3Bil R)

/-- Comultiplication $\delta(x_2) = c (x_1 \otimes x_1)$, $\delta(x_1) = \delta(x_3) = 0$ on
`ExTenBialII3 R`. -/
def exTenBialII3Comul {R : Type*} [CommRing R] (c : R) :
    ExTenBialII3 R →ₗ[R] ExTenBialII3 R ⊗[R] ExTenBialII3 R where
  toFun v := (c * (BilLeibnizAlg.toVal (exTenBialII3Bil R) v) 1) •
    (BilLeibnizAlg.ofVal (exTenBialII3Bil R) (fin3Unit R 0) ⊗ₜ[R]
      BilLeibnizAlg.ofVal (exTenBialII3Bil R) (fin3Unit R 0))
  map_add' u v := by simp only [map_add, Pi.add_apply, mul_add, add_smul]
  map_smul' r v := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
    congr 1; ring

/-- Evaluation of `exTenBialII3Comul`. -/
@[simp, grind =] theorem exTenBialII3Comul_apply {R : Type*} [CommRing R] (c : R)
    (v : ExTenBialII3 R) :
    exTenBialII3Comul c v = (c * (BilLeibnizAlg.toVal (exTenBialII3Bil R) v) 1) •
      (BilLeibnizAlg.ofVal (exTenBialII3Bil R) (fin3Unit R 0) ⊗ₜ[R]
        BilLeibnizAlg.ofVal (exTenBialII3Bil R) (fin3Unit R 0)) := by rfl

/-- `(ExTenBialII3 R, exTenBialII3Comul c)` is a left Leibniz bialgebra for every $c \in R$. -/
theorem isLeibnizBialgebra_exTenBialII3Comul {R : Type*} [CommRing R] (c : R) :
    IsLeibnizBialgebra (exTenBialII3Comul c) :=
  isLeibnizBialgebra_of_coords
    (fun i ↦ BilLeibnizAlg.ofVal (exTenBialII3Bil R) (fin3Unit R i))
    (pi3 (exTenBialII3Bil R)) (repr_fin3 (exTenBialII3Bil R)) (exTenBialII3Comul c)
    (fun _ _ _ _ ↦ by simp [fin3Unit])
    (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [fin3Unit])
    (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [fin3Unit])

/-! ### Concrete 18-dimensional non-commutative, non-cocommutative tensor bialgebra witness -/

private def tensorCoord (k : Type*) [Field k] (i j : Fin 3) :
    Module.Dual k (LeibnizTensorAlg k (ExTenBialII2 k) (QuadAlg6D k)) :=
  dualPair2 (pi3 (exTenBialII2Bil k) i)
      (LinearMap.proj j ∘ₗ LinearMap.snd k (Fin 3 → k) (Fin 3 → k) ∘ₗ
        (BilAlg.toVal (quadAlg6DBil k)).toLinearMap) ∘ₗ
    (BilAlg.toVal (leibnizTensorBil k (ExTenBialII2 k) (QuadAlg6D k))).toLinearMap

@[simp] private theorem tensorCoord_tmul {k : Type*} [Field k] (i j : Fin 3)
    (x : ExTenBialII2 k) (b : QuadAlg6D k) :
    tensorCoord k i j (LeibnizTensorAlg.tmul k x b) =
      BilLeibnizAlg.toVal (exTenBialII2Bil k) x i *
        (BilAlg.toVal (quadAlg6DBil k) b).2 j := by
  simp [tensorCoord, LinearEquiv.coe_coe]

/-- Over any field $k$ with $(2 : k) \neq 0$, tensoring the $3$-dimensional non-Lie left Leibniz
bialgebra `(ExTenBialII2 k, exTenBialII2Comul 1 0)` with the $6$-dimensional quadratic
anti-commutative anti-associative algebra `(QuadAlg6D k, quadAlg6DQuad k)` yields an
$18$-dimensional anti-Leibniz bialgebra with nonzero non-commutative multiplication and nonzero
non-cocommutative comultiplication. -/
theorem tensorBialgebra18D_nontrivial_witness {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    let A := LeibnizTensorAlg k (ExTenBialII2 k) (QuadAlg6D k)
    let Δ := leibnizTensorComul (exTenBialII2Comul (1 : k) 0) (quadDualComul (quadAlg6DQuad k))
    Module.finrank k A = 18 ∧
      IsAntiLeibnizBialgebra Δ ∧
      (∃ a b : A, a * b ≠ 0 ∧ a * b ≠ b * a) ∧
      (∃ a : A, Δ a ≠ 0 ∧ TensorProduct.comm k A A (Δ a) ≠ Δ a ∧
        TensorProduct.comm k A A (Δ a) ≠ -Δ a) := by
  intro A Δ
  have hdim : Module.finrank k A = 18 := by
    change Module.finrank k (ExTenBialII2 k ⊗[k] QuadAlg6D k) = 18
    rw [Module.finrank_tensorProduct, ExTenBialII2.finrank_eq_three, QuadAlg6D.finrank_eq_six]
  have hbi : IsAntiLeibnizBialgebra Δ :=
    isAntiLeibnizBialgebra_leibnizTensor (isLeibnizBialgebra_exTenBialII2Comul (1 : k) 0)
      (quadAlg6DQuad k)
  refine ⟨hdim, hbi, ?_, ?_⟩
  · let a : A := LeibnizTensorAlg.tmul k (ExTenBialII2.x k 2) (QuadAlg6D.e k 0)
    let b : A := LeibnizTensorAlg.tmul k (ExTenBialII2.x k 2) (QuadAlg6D.e k 1)
    have hx22 : ⁅ExTenBialII2.x k 2, ExTenBialII2.x k 2⁆ = ExTenBialII2.x k 0 :=
      (BilLeibnizAlg.toVal (exTenBialII2Bil k)).injective
        (by ext i; fin_cases i <;> simp [fin3Unit])
    have he01 : QuadAlg6D.e k 0 * QuadAlg6D.e k 1 = QuadAlg6D.f k 2 :=
      (quadAlg6D_nontrivial_witness k).2.1
    have he10 : QuadAlg6D.e k 1 * QuadAlg6D.e k 0 = -QuadAlg6D.f k 2 := by
      rw [mul_anticomm, he01]
    have hab : a * b = LeibnizTensorAlg.tmul k (ExTenBialII2.x k 0) (QuadAlg6D.f k 2) := by
      rw [LeibnizTensorAlg.tmul_mul_tmul, hx22, he01]
    have hba : b * a = -LeibnizTensorAlg.tmul k (ExTenBialII2.x k 0) (QuadAlg6D.f k 2) := by
      rw [LeibnizTensorAlg.tmul_mul_tmul, hx22, he10, LeibnizTensorAlg.tmul_neg]
    have hψab : tensorCoord k 0 2 (a * b) = 1 := by
      rw [hab, tensorCoord_tmul, ExTenBialII2.toVal_x, QuadAlg6D.toVal_f]
      simp [fin3Unit]
    have hψba : tensorCoord k 0 2 (b * a) = -1 := by
      rw [hba, map_neg, tensorCoord_tmul, ExTenBialII2.toVal_x, QuadAlg6D.toVal_f]
      simp [fin3Unit]
    refine ⟨a, b, fun hab0 ↦ ?_, fun heq ↦ ?_⟩
    · have := congrArg (tensorCoord k 0 2) hab0
      rw [hψab, map_zero] at this; exact one_ne_zero this
    · have := congrArg (tensorCoord k 0 2) heq
      rw [hψab, hψba] at this; exact h2 (by linear_combination this)
  · let a : A := LeibnizTensorAlg.tmul k (ExTenBialII2.x k 1) (QuadAlg6D.e k 2)
    have hδx1 : exTenBialII2Comul (1 : k) 0 (ExTenBialII2.x k 1) =
        ExTenBialII2.x k 0 ⊗ₜ[k] ExTenBialII2.x k 1 := by
      rw [exTenBialII2Comul_apply, ExTenBialII2.toVal_x]
      simp [fin3Unit]
    have hΔe2 : quadDualComul (quadAlg6DQuad k) (QuadAlg6D.e k 2) =
        QuadAlg6D.f k 0 ⊗ₜ[k] QuadAlg6D.f k 1 - QuadAlg6D.f k 1 ⊗ₜ[k] QuadAlg6D.f k 0 :=
      (quadAlg6D_nontrivial_witness k).2.2.2.1
    have hΔa : Δ a =
        LeibnizTensorAlg.tmul k (ExTenBialII2.x k 0) (QuadAlg6D.f k 0) ⊗ₜ[k]
          LeibnizTensorAlg.tmul k (ExTenBialII2.x k 1) (QuadAlg6D.f k 1) -
        LeibnizTensorAlg.tmul k (ExTenBialII2.x k 0) (QuadAlg6D.f k 1) ⊗ₜ[k]
          LeibnizTensorAlg.tmul k (ExTenBialII2.x k 1) (QuadAlg6D.f k 0) := by
      simp [Δ, a, hδx1, hΔe2]
    have hp12 : dualPair2 (tensorCoord k 0 0) (tensorCoord k 1 1) (Δ a) = 1 := by
      rw [hΔa, map_sub, dualPair2_tmul, dualPair2_tmul]
      simp [fin3Unit]
    have hp21 :
        dualPair2 (tensorCoord k 0 0) (tensorCoord k 1 1) (TensorProduct.comm k A A (Δ a)) = 0 := by
      rw [hΔa, map_sub, TensorProduct.comm_tmul, TensorProduct.comm_tmul, map_sub, dualPair2_tmul,
        dualPair2_tmul]
      simp [fin3Unit]
    refine ⟨a, fun h0 ↦ ?_, fun hc ↦ ?_, fun hnc ↦ ?_⟩
    · have := congrArg (dualPair2 (tensorCoord k 0 0) (tensorCoord k 1 1)) h0
      rw [hp12, map_zero] at this; exact one_ne_zero this
    · have := congrArg (dualPair2 (tensorCoord k 0 0) (tensorCoord k 1 1)) hc
      rw [hp21, hp12] at this; exact zero_ne_one this
    · have := congrArg (dualPair2 (tensorCoord k 0 0) (tensorCoord k 1 1)) hnc
      rw [hp21, map_neg, hp12] at this; exact one_ne_zero (neg_eq_zero.mp this.symm)

/-- Concrete specialization of `tensorBialgebra18D_nontrivial_witness` over $\mathbb{Q}$. -/
theorem tensorBialgebra18D_rat_witness :
    let A := LeibnizTensorAlg ℚ (ExTenBialII2 ℚ) (QuadAlg6D ℚ)
    let Δ := leibnizTensorComul (exTenBialII2Comul (1 : ℚ) 0) (quadDualComul (quadAlg6DQuad ℚ))
    Module.finrank ℚ A = 18 ∧
      IsAntiLeibnizBialgebra Δ ∧
      (∃ a b : A, a * b ≠ 0 ∧ a * b ≠ b * a) ∧
      (∃ a : A, Δ a ≠ 0 ∧ TensorProduct.comm ℚ A A (Δ a) ≠ Δ a ∧
        TensorProduct.comm ℚ A A (Δ a) ≠ -Δ a) :=
  tensorBialgebra18D_nontrivial_witness (by norm_num : (2 : ℚ) ≠ 0)

/-- Bundled `AntiCocommAntiCoassocCoalgebra` instance on `QuadAlg6D k` via `quadDualComul`. -/
noncomputable instance instAntiCocommAntiCoassocCoalgebraQuadAlg6D (k : Type*) [Field k] :
    AntiCocommAntiCoassocCoalgebra k (QuadAlg6D k) where
  comul := quadDualComul (quadAlg6DQuad k)
  coalg_antiCommAntiAssoc := isAntiCocommAntiCoassocCoalgebra_quadDualComul (quadAlg6DQuad k)

/-- Bundled `LeibnizBialgebra` instance on `ExTenBialII2 R` for parameters $(c, l) = (1, 0)$ (also
providing `LeibnizCoalgebra R (ExTenBialII2 R)`). -/
instance instLeibnizBialgebraExTenBialII2 (R : Type*) [CommRing R] :
    LeibnizBialgebra R (ExTenBialII2 R) where
  comul := exTenBialII2Comul 1 0
  coalg_leibniz :=
    ((isLeibnizBialgebra_def _).mp (isLeibnizBialgebra_exTenBialII2Comul (R := R) 1 0)).1
  leibniz_compat_symm :=
    ((isLeibnizBialgebra_def _).mp (isLeibnizBialgebra_exTenBialII2Comul (R := R) 1 0)).2.1
  leibniz_compat_cocycle :=
    ((isLeibnizBialgebra_def _).mp (isLeibnizBialgebra_exTenBialII2Comul (R := R) 1 0)).2.2

/-- Bundled `AntiLeibnizBialgebra` instance on the $18$-dimensional tensor product
`LeibnizTensorAlg k (ExTenBialII2 k) (QuadAlg6D k)`. -/
noncomputable instance instAntiLeibnizBialgebraTensor18D (k : Type*) [Field k] :
    AntiLeibnizBialgebra k (LeibnizTensorAlg k (ExTenBialII2 k) (QuadAlg6D k)) where
  comul := leibnizTensorComul (exTenBialII2Comul (1 : k) 0) (quadDualComul (quadAlg6DQuad k))
  coalg_anti_leibniz :=
    (isAntiLeibnizBialgebra_leibnizTensor (isLeibnizBialgebra_exTenBialII2Comul (1 : k) 0)
      (quadAlg6DQuad k)).1
  bialg_compat₁ :=
    (isAntiLeibnizBialgebra_leibnizTensor (isLeibnizBialgebra_exTenBialII2Comul (1 : k) 0)
      (quadAlg6DQuad k)).2.1
  bialg_compat₂ :=
    (isAntiLeibnizBialgebra_leibnizTensor (isLeibnizBialgebra_exTenBialII2Comul (1 : k) 0)
      (quadAlg6DQuad k)).2.2

end Papers.arxiv_2412_20028
