module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Exploring Werner Krandick's Binary Tree Jump Statistics",
arXiv:2407.12218 (v2), https://arxiv.org/abs/2407.12218. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_12218/README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2407_12218.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Discrete

/-!
# Tree Weight-Enumerators, Catalan Equation, and Catalytic Functional Equation

This module formalizes the parametric binary-tree weight-enumerator framework, the univariate
Catalan weight-enumerator $W_0(\mathcal{B}) = f(x)$, and the trivariate weight-enumerator
$W_1(\mathcal{B}) = F(x, t, q)$ together with its catalytic functional equation, uniqueness, and
radical discriminant under standard Lean axioms, corresponding to Shalosh B. Ekhad and Doron
Zeilberger, *Exploring Werner Krandick's Binary Tree Jump Statistics* (`arXiv:2407.12218v2`).

## Main declarations

* Parametric weight-enumerators and infinite formal sums over `BinaryTree Unit`:
  `Papers.arxiv_2407_12218.treeMonomial`,
  `Papers.arxiv_2407_12218.treeGeneratingSeries`,
  `Papers.arxiv_2407_12218.hasSum_treeMonomial`, and
  `Papers.arxiv_2407_12218.tsum_treeMonomial`.
* Catalan weight-enumerator $f(x) = W_0(\mathcal{B})$:
  `Papers.arxiv_2407_12218.treeWeightZero`,
  `Papers.arxiv_2407_12218.treeEnumSeries`, `Papers.arxiv_2407_12218.treeEnumSeriesQ`,
  `Papers.arxiv_2407_12218.hasSum_treeWeightZero`,
  `Papers.arxiv_2407_12218.treeEnumSeries_eq_one_add_X_mul_sq`,
  `Papers.arxiv_2407_12218.two_mul_X_mul_treeEnumSeriesQ`, and
  `Papers.arxiv_2407_12218.coe_treeEnumSeriesQ_eq_div`.
* Trivariate weight-enumerator $F(x, t, q) = W_1(\mathcal{B})$, functional equation, uniqueness,
  and radical discriminant:
  `Papers.arxiv_2407_12218.trivariateCoeffWeight`,
  `Papers.arxiv_2407_12218.trivariateWeight`,
  `Papers.arxiv_2407_12218.trivariateJumpSeries`,
  `Papers.arxiv_2407_12218.trivariateJumpSeriesQ`,
  `Papers.arxiv_2407_12218.hasSum_trivariateWeight`,
  `Papers.arxiv_2407_12218.trivariateJumpSeries_functional_eq`,
  `Papers.arxiv_2407_12218.eq_of_trivariate_functional_eq`,
  `Papers.arxiv_2407_12218.jumpDiscriminant`, and
  `Papers.arxiv_2407_12218.trivariateRadical`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.12218v2`):
* $W_0(\mathcal{B}) = f(x)$, quadratic equation, and radical formula (lines 119–140).
* $W_1(\mathcal{B}) = F(x, t, q)$, catalytic equation, uniqueness, and radical discriminant
  (lines 143–165).
-/

@[expose] public section

namespace Papers.arxiv_2407_12218

open Finset
open scoped BinaryTree PowerSeries PowerSeries.WithPiTopology LaurentSeries

/-! ### Invertibility of `2` over rational polynomial rings and discrete topologies -/

/-- `2` is invertible in `Polynomial ℚ` with explicit inverse `Polynomial.C 2⁻¹`, scoped to
`Papers.arxiv_2407_12218`. -/
noncomputable scoped instance instInvertibleTwoPolynomialRat : Invertible (2 : Polynomial ℚ) :=
  ⟨Polynomial.C (2⁻¹ : ℚ), by rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num,
    by rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num⟩

/-- `2` is invertible in `MvPolynomial σ ℚ` with explicit inverse `MvPolynomial.C 2⁻¹`, scoped to
`Papers.arxiv_2407_12218`. -/
noncomputable scoped instance instInvertibleTwoMvPolynomialRat {σ : Type*} :
    Invertible (2 : MvPolynomial σ ℚ) :=
  ⟨MvPolynomial.C (2⁻¹ : ℚ), by rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num,
    by rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num⟩

/-- Discrete topology on `Polynomial R` scoped to `Papers.arxiv_2407_12218`. -/
scoped instance instTopologicalSpacePolynomial {R : Type*} [Semiring R] :
    TopologicalSpace (Polynomial R) := ⊥

/-- `Polynomial R` carries the discrete topology in `Papers.arxiv_2407_12218` scope. -/
scoped instance instDiscreteTopologyPolynomial {R : Type*} [Semiring R] :
    DiscreteTopology (Polynomial R) := ⟨rfl⟩

/-- Discrete topology on `MvPolynomial σ R` scoped to `Papers.arxiv_2407_12218`. -/
scoped instance instTopologicalSpaceMvPolynomial {σ R : Type*} [CommSemiring R] :
    TopologicalSpace (MvPolynomial σ R) := ⊥

/-- `MvPolynomial σ R` carries the discrete topology in `Papers.arxiv_2407_12218` scope. -/
scoped instance instDiscreteTopologyMvPolynomial {σ R : Type*} [CommSemiring R] :
    DiscreteTopology (MvPolynomial σ R) := ⟨rfl⟩

/-! ### Parametric tree weight-enumerators and infinite formal sums over `BinaryTree Unit` -/

section ParametricWeightEnumerator

section Semiring

variable {R : Type*} [Semiring R]

/-- The formal power-series monomial `w(T) X^{V(T)}` attached to a planar binary tree `T` under a
coefficient weight `w : BinaryTree Unit → R`. -/
noncomputable def treeMonomial (w : BinaryTree Unit → R) (T : BinaryTree Unit) : R⟦X⟧ :=
  PowerSeries.C (w T) * PowerSeries.X ^ T.numNodes

/-- Unfolding equation for `treeMonomial`. -/
theorem treeMonomial_def (w : BinaryTree Unit → R) (T : BinaryTree Unit) :
    treeMonomial w T = PowerSeries.C (w T) * PowerSeries.X ^ T.numNodes := rfl

/-- The `n`-th coefficient of `treeMonomial w T` is `w T` if `n = T.numNodes`, and `0` otherwise. -/
@[simp, grind =]
theorem coeff_treeMonomial (w : BinaryTree Unit → R) (T : BinaryTree Unit) (n : ℕ) :
    PowerSeries.coeff n (treeMonomial w T) = if n = T.numNodes then w T else 0 := by
  rw [treeMonomial_def, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp

/-- The formal weight-enumerator `∑_{n ≥ 0} (∑_{V(T) = n} w(T)) X^n` of all planar binary trees
with respect to a weight `w : BinaryTree Unit → R`. -/
noncomputable def treeGeneratingSeries (w : BinaryTree Unit → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ T ∈ BinaryTree.treesOfNumNodesEq n, w T

/-- Unfolding equation for `treeGeneratingSeries`. -/
theorem treeGeneratingSeries_def (w : BinaryTree Unit → R) : treeGeneratingSeries w =
    PowerSeries.mk fun n ↦ ∑ T ∈ BinaryTree.treesOfNumNodesEq n, w T := rfl

/-- The `n`-th coefficient of `treeGeneratingSeries w` is `∑_{V(T) = n} w(T)`. -/
@[simp, grind =]
theorem coeff_treeGeneratingSeries (w : BinaryTree Unit → R) (n : ℕ) :
    PowerSeries.coeff n (treeGeneratingSeries w) = ∑ T ∈ BinaryTree.treesOfNumNodesEq n, w T :=
  PowerSeries.coeff_mk n _

/-- The constant term of `treeGeneratingSeries w` is `w .nil`. -/
@[simp, grind =]
theorem constantCoeff_treeGeneratingSeries (w : BinaryTree Unit → R) :
    PowerSeries.constantCoeff (treeGeneratingSeries w) = w .nil := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_treeGeneratingSeries,
    BinaryTree.treesOfNumNodesEq_zero, sum_singleton]

/-- Coefficientwise functoriality of `treeGeneratingSeries` under ring homomorphisms. -/
theorem map_treeGeneratingSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (w : BinaryTree Unit → R) :
    PowerSeries.map φ (treeGeneratingSeries w) = treeGeneratingSeries (φ ∘ w) := by
  ext n; simp [Function.comp_def]

end Semiring

/-- Over any topological commutative semiring `R`, `treeMonomial w` is unconditionally summable in
`PowerSeries.WithPiTopology` to `treeGeneratingSeries w`. -/
theorem hasSum_treeMonomial {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (w : BinaryTree Unit → R) :
    HasSum (treeMonomial w) (treeGeneratingSeries w) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hsum : PowerSeries.coeff n (treeGeneratingSeries w) =
      ∑ T ∈ BinaryTree.treesOfNumNodesEq n, PowerSeries.coeff n (treeMonomial w T) := by
    rw [coeff_treeGeneratingSeries]
    exact sum_congr rfl fun T hT ↦ by simp [BinaryTree.mem_treesOfNumNodesEq.mp hT]
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun T hT ↦ ?_
  have hne : n ≠ T.numNodes := fun h ↦ hT (BinaryTree.mem_treesOfNumNodesEq.mpr h.symm)
  simp [hne]

/-- Topological `tsum` identity `∑' T, treeMonomial w T = treeGeneratingSeries w`. -/
theorem tsum_treeMonomial {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [DiscreteTopology R] (w : BinaryTree Unit → R) :
    ∑' T : BinaryTree Unit, treeMonomial w T = treeGeneratingSeries w :=
  (hasSum_treeMonomial w).tsum_eq

end ParametricWeightEnumerator

/-! ### Weight-enumerator $W_0(\mathcal{B}) = f(x)$, Catalan equation, and radical formula -/

/-- The univariate weight $W_0(T) = X^{V(T)}$ in `ℤ⟦X⟧` counting internal vertices of `T`. -/
noncomputable def treeWeightZero (T : BinaryTree Unit) : ℤ⟦X⟧ :=
  treeMonomial (fun _ ↦ (1 : ℤ)) T

/-- Unfolding equation for `treeWeightZero`. -/
theorem treeWeightZero_def (T : BinaryTree Unit) :
    treeWeightZero T = treeMonomial (fun _ ↦ (1 : ℤ)) T := rfl

/-- `treeWeightZero T` equals the monomial `X ^ T.numNodes`. -/
@[simp, grind =]
theorem treeWeightZero_eq_X_pow (T : BinaryTree Unit) :
    treeWeightZero T = PowerSeries.X ^ T.numNodes := by simp [treeWeightZero_def, treeMonomial_def]

/-- The integer formal power-series weight-enumerator $f(x) = W_0(\mathcal{B}) \in \mathbb{Z}⟦X⟧$.
-/
noncomputable def treeEnumSeries : ℤ⟦X⟧ := treeGeneratingSeries (fun _ ↦ (1 : ℤ))

/-- Unfolding equation for `treeEnumSeries`. -/
theorem treeEnumSeries_def : treeEnumSeries = treeGeneratingSeries (fun _ ↦ (1 : ℤ)) := rfl

/-- The rational formal power-series weight-enumerator $f(x) = W_0(\mathcal{B}) \in \mathbb{Q}⟦X⟧$.
-/
noncomputable def treeEnumSeriesQ : ℚ⟦X⟧ := treeGeneratingSeries (fun _ ↦ (1 : ℚ))

/-- Unfolding equation for `treeEnumSeriesQ`. -/
theorem treeEnumSeriesQ_def : treeEnumSeriesQ = treeGeneratingSeries (fun _ ↦ (1 : ℚ)) := rfl

/-- Casting `treeEnumSeries` from `ℤ⟦X⟧` to `ℚ⟦X⟧` yields `treeEnumSeriesQ`. -/
@[simp, grind =]
theorem map_intCast_treeEnumSeries :
    PowerSeries.map (Int.castRingHom ℚ) treeEnumSeries = treeEnumSeriesQ := by
  rw [treeEnumSeries_def, treeEnumSeriesQ_def, map_treeGeneratingSeries]; rfl

/-- Unconditional infinite sum $f(x) = \sum_{T \in \mathcal{B}} x^{V(T)}$ in `ℤ⟦X⟧`. -/
theorem hasSum_treeWeightZero : HasSum treeWeightZero treeEnumSeries :=
  hasSum_treeMonomial (fun _ ↦ (1 : ℤ))

/-- Topological `tsum` identity $\sum'_{T \in \mathcal{B}} W_0(T) = f(x)$ in `ℤ⟦X⟧`. -/
theorem tsum_treeWeightZero : ∑' T : BinaryTree Unit, treeWeightZero T = treeEnumSeries :=
  tsum_treeMonomial (fun _ ↦ (1 : ℤ))

/-- The `n`-th coefficient of `treeEnumSeries` is `(catalan n : ℤ)`. -/
@[simp, grind =]
theorem coeff_treeEnumSeries (n : ℕ) : PowerSeries.coeff n treeEnumSeries = (catalan n : ℤ) := by
  simp [treeEnumSeries_def, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- The `n`-th coefficient of `treeEnumSeriesQ` is `(catalan n : ℚ)`. -/
@[simp, grind =]
theorem coeff_treeEnumSeriesQ (n : ℕ) : PowerSeries.coeff n treeEnumSeriesQ = (catalan n : ℚ) := by
  simp [treeEnumSeriesQ_def, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- The constant term of `treeEnumSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_treeEnumSeries : PowerSeries.constantCoeff treeEnumSeries = 1 := by
  simp [treeEnumSeries_def]

/-- The constant term of `treeEnumSeriesQ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_treeEnumSeriesQ : PowerSeries.constantCoeff treeEnumSeriesQ = 1 := by
  simp [treeEnumSeriesQ_def]

/-- `treeEnumSeries` coincides with `PowerSeries.catalanSeries` cast from `ℕ⟦X⟧` to `ℤ⟦X⟧`. -/
theorem treeEnumSeries_eq_map_catalanSeries :
    treeEnumSeries = PowerSeries.map (Nat.castRingHom ℤ) PowerSeries.catalanSeries := by
  ext n; simp

/-- `treeEnumSeriesQ` coincides with `PowerSeries.catalanSeries` cast from `ℕ⟦X⟧` to `ℚ⟦X⟧`. -/
theorem treeEnumSeriesQ_eq_map_catalanSeries :
    treeEnumSeriesQ = PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries := by
  ext n; simp

/-- Quadratic functional equation $f(x) = 1 + x f(x)^2$ in `ℤ⟦X⟧` for the weight-enumerator
$W_0(\mathcal{B})$ of all planar binary trees. -/
theorem treeEnumSeries_eq_one_add_X_mul_sq :
    treeEnumSeries = 1 + PowerSeries.X * treeEnumSeries ^ 2 := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
    simp only [treeEnumSeries_def, coeff_treeGeneratingSeries]
    rw [sum_treesOfNumNodesEq_succ]
    exact sum_congr rfl fun _ _ ↦ by simp

/-- Quadratic functional equation $f(x) = 1 + x f(x)^2$ in `ℚ⟦X⟧`. -/
theorem treeEnumSeriesQ_eq_one_add_X_mul_sq :
    treeEnumSeriesQ = 1 + PowerSeries.X * treeEnumSeriesQ ^ 2 := by
  simpa using congrArg (PowerSeries.map (Int.castRingHom ℚ)) treeEnumSeries_eq_one_add_X_mul_sq

/-- Division-free radical formula $2 x f(x) = 1 - \sqrt{1 - 4 x}$ in `ℚ⟦X⟧`. -/
theorem two_mul_X_mul_treeEnumSeriesQ :
    2 * PowerSeries.X * treeEnumSeriesQ =
      1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X : ℚ⟦X⟧) := by
  rw [PowerSeries.posSqrt_one_sub_four_mul_X, ← treeEnumSeriesQ_eq_map_catalanSeries]; ring

/-- The denominator `2 x` of the Catalan radical formula is nonzero in `ℚ⸨X⸩`. -/
theorem two_mul_single_one_ne_zero : (2 : ℚ⸨X⸩) * HahnSeries.single 1 1 ≠ 0 := by
  have h2 : (2 : ℚ⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.ofPowerSeries ℤ ℚ) 2]
    intro h
    have hc := congrArg PowerSeries.constantCoeff
      (HahnSeries.ofPowerSeries_injective (h.trans (HahnSeries.ofPowerSeries ℤ ℚ).map_zero.symm))
    simp only [map_ofNat, map_zero] at hc
    norm_num at hc
  exact mul_ne_zero h2 (by simp)

/-- Exact fraction radical formula $f(x) = \frac{1 - \sqrt{1 - 4 x}}{2 x}$ in `ℚ⸨X⸩`. -/
theorem coe_treeEnumSeriesQ_eq_div :
    (treeEnumSeriesQ : ℚ⸨X⸩) =
      (1 - ((PowerSeries.posSqrt (1 - 4 * PowerSeries.X) : ℚ⟦X⟧) : ℚ⸨X⸩)) /
        (2 * HahnSeries.single 1 1) := by
  rw [eq_div_iff two_mul_single_one_ne_zero]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) two_mul_X_mul_treeEnumSeriesQ
  simp only [map_mul, map_sub, map_one, map_ofNat, HahnSeries.ofPowerSeries_X] at h
  linear_combination h

/-! ### Trivariate weight-enumerator $W_1(\mathcal{B}) = F(x, t, q)$, functional equation, and
radical discriminant -/

/-- The trivariate polynomial coefficient $t^{D(T)} q^{J(T)}$ in `MvPolynomial (Fin 2) R`, where
`t = X 0` and `q = X 1`. -/
noncomputable def trivariateCoeffWeight {R : Type*} [CommSemiring R] (T : BinaryTree Unit) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ rightLeafDepth T * MvPolynomial.X 1 ^ numJumps T

/-- Unfolding equation for `trivariateCoeffWeight`. -/
theorem trivariateCoeffWeight_def {R : Type*} [CommSemiring R] (T : BinaryTree Unit) :
    trivariateCoeffWeight (R := R) T =
      MvPolynomial.X 0 ^ rightLeafDepth T * MvPolynomial.X 1 ^ numJumps T := rfl

/-- The trivariate polynomial weight of the empty tree `.nil` is `1`. -/
@[simp, grind =]
theorem trivariateCoeffWeight_nil {R : Type*} [CommSemiring R] :
    trivariateCoeffWeight (R := R) .nil = 1 := by simp [trivariateCoeffWeight_def]

/-- The trivariate weight $W_1(T) = x^{V(T)} t^{D(T)} q^{J(T)}$ in `(MvPolynomial (Fin 2) ℤ)⟦X⟧`.
-/
noncomputable def trivariateWeight (T : BinaryTree Unit) : (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  treeMonomial trivariateCoeffWeight T

/-- Unfolding equation for `trivariateWeight`. -/
theorem trivariateWeight_def (T : BinaryTree Unit) :
    trivariateWeight T = treeMonomial trivariateCoeffWeight T := rfl

/-- The integer trivariate weight-enumerator $F(x, t, q) = W_1(\mathcal{B})$ in
`(MvPolynomial (Fin 2) ℤ)⟦X⟧`. -/
noncomputable def trivariateJumpSeries : (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  treeGeneratingSeries trivariateCoeffWeight

/-- Unfolding equation for `trivariateJumpSeries`. -/
theorem trivariateJumpSeries_def :
    trivariateJumpSeries = treeGeneratingSeries trivariateCoeffWeight := rfl

/-- The rational trivariate weight-enumerator $F(x, t, q) = W_1(\mathcal{B})$ in
`(MvPolynomial (Fin 2) ℚ)⟦X⟧`. -/
noncomputable def trivariateJumpSeriesQ : (MvPolynomial (Fin 2) ℚ)⟦X⟧ :=
  treeGeneratingSeries trivariateCoeffWeight

/-- Unfolding equation for `trivariateJumpSeriesQ`. -/
theorem trivariateJumpSeriesQ_def :
    trivariateJumpSeriesQ = treeGeneratingSeries trivariateCoeffWeight := rfl

/-- Casting `trivariateJumpSeries` to rational coefficients yields `trivariateJumpSeriesQ`. -/
@[simp, grind =]
theorem map_intCast_trivariateJumpSeries :
    PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ)) trivariateJumpSeries =
      trivariateJumpSeriesQ := by
  rw [trivariateJumpSeries_def, trivariateJumpSeriesQ_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp [trivariateCoeffWeight_def]

/-- Unconditional infinite sum $F(x, t, q) = \sum_{T \in \mathcal{B}} W_1(T)$ in
`(MvPolynomial (Fin 2) ℤ)⟦X⟧`. -/
theorem hasSum_trivariateWeight : HasSum trivariateWeight trivariateJumpSeries :=
  hasSum_treeMonomial trivariateCoeffWeight

/-- Topological `tsum` identity $\sum'_{T \in \mathcal{B}} W_1(T) = F(x, t, q)$. -/
theorem tsum_trivariateWeight :
    ∑' T : BinaryTree Unit, trivariateWeight T = trivariateJumpSeries :=
  tsum_treeMonomial trivariateCoeffWeight

/-- Ring endomorphism of `MvPolynomial (Fin 2) R` specializing $t = X_0 \mapsto 0$ while fixing
$q = X_1$. -/
noncomputable def evalTZero {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 1]

/-- Unfolding equation for `evalTZero`. -/
theorem evalTZero_def {R : Type*} [CommSemiring R] :
    evalTZero (R := R) = MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 1] := rfl

/-- `evalTZero` fixes scalar constants `MvPolynomial.C c`. -/
@[simp, grind =]
theorem evalTZero_C {R : Type*} [CommSemiring R] (c : R) :
    evalTZero (MvPolynomial.C c) = MvPolynomial.C c := by simp [evalTZero_def]

/-- `evalTZero` sends `X 0` ($t$) to `0`. -/
@[simp, grind =]
theorem evalTZero_X_zero {R : Type*} [CommSemiring R] :
    evalTZero (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 0 := by simp [evalTZero_def]

/-- `evalTZero` fixes `X 1` ($q$). -/
@[simp, grind =]
theorem evalTZero_X_one {R : Type*} [CommSemiring R] :
    evalTZero (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = MvPolynomial.X 1 := by
  simp [evalTZero_def]

/-- Ring endomorphism of `MvPolynomial (Fin 2) R` specializing $t = X_0 \mapsto 1$ while fixing
$q = X_1$. -/
noncomputable def evalTOne {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 1]

/-- Unfolding equation for `evalTOne`. -/
theorem evalTOne_def {R : Type*} [CommSemiring R] :
    evalTOne (R := R) = MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 1] := rfl

/-- `evalTOne` fixes scalar constants `MvPolynomial.C c`. -/
@[simp, grind =]
theorem evalTOne_C {R : Type*} [CommSemiring R] (c : R) :
    evalTOne (MvPolynomial.C c) = MvPolynomial.C c := by simp [evalTOne_def]

/-- `evalTOne` sends `X 0` ($t$) to `1`. -/
@[simp, grind =]
theorem evalTOne_X_zero {R : Type*} [CommSemiring R] :
    evalTOne (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 1 := by simp [evalTOne_def]

/-- `evalTOne` fixes `X 1` ($q$). -/
@[simp, grind =]
theorem evalTOne_X_one {R : Type*} [CommSemiring R] :
    evalTOne (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = MvPolynomial.X 1 := by
  simp [evalTOne_def]

private lemma evalTZero_trivariateCoeffWeight {R : Type*} [CommSemiring R] (T : BinaryTree Unit) :
    evalTZero (trivariateCoeffWeight (R := R) T) = if T = .nil then 1 else 0 := by
  rw [trivariateCoeffWeight_def, map_mul, map_pow, evalTZero_X_zero]
  by_cases hT : T = .nil
  · subst hT; simp
  · rw [zero_pow (rightLeafDepth_pos_iff_ne_nil.mpr hT).ne', zero_mul, ite_eq_right hT]

private lemma evalTOne_trivariateCoeffWeight {R : Type*} [CommSemiring R] (T : BinaryTree Unit) :
    evalTOne (trivariateCoeffWeight (R := R) T) = MvPolynomial.X 1 ^ numJumps T := by
  simp [trivariateCoeffWeight_def]

/-- Specializing $t = 0$ in `treeGeneratingSeries trivariateCoeffWeight` yields `1`. -/
@[simp, grind =]
theorem map_evalTZero_trivariateSeries {R : Type*} [CommSemiring R] :
    PowerSeries.map evalTZero (treeGeneratingSeries (trivariateCoeffWeight (R := R))) = 1 := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, coeff_treeGeneratingSeries, map_sum, PowerSeries.coeff_one]
  cases n with
  | zero => simp [BinaryTree.treesOfNumNodesEq_zero, evalTZero_trivariateCoeffWeight]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    refine sum_eq_zero (M := MvPolynomial (Fin 2) R) fun T hT ↦ ?_
    have hnodes : T.numNodes = n + 1 := BinaryTree.mem_treesOfNumNodesEq.mp hT
    have hne : T ≠ .nil := BinaryTree.one_le_numNodes_iff_ne_nil.mp (by omega)
    rw [evalTZero_trivariateCoeffWeight, ite_eq_right hne]

/-- Specializing $t = 0$ in `trivariateJumpSeries` yields `1`. -/
@[simp, grind =]
theorem map_evalTZero_trivariateJumpSeries :
    PowerSeries.map (evalTZero (R := ℤ)) trivariateJumpSeries = 1 := by
  rw [trivariateJumpSeries_def, map_evalTZero_trivariateSeries]

/-- Specializing $t = 0$ in `trivariateJumpSeriesQ` yields `1`. -/
@[simp, grind =]
theorem map_evalTZero_trivariateJumpSeriesQ :
    PowerSeries.map (evalTZero (R := ℚ)) trivariateJumpSeriesQ = 1 := by
  rw [trivariateJumpSeriesQ_def, map_evalTZero_trivariateSeries]

private lemma treeGeneratingSeries_trivariateCoeffWeight_functional_eq {R : Type*} [CommRing R] :
    let F : (MvPolynomial (Fin 2) R)⟦X⟧ := treeGeneratingSeries trivariateCoeffWeight
    F = 1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.map evalTZero F * F +
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        (PowerSeries.map evalTOne F - PowerSeries.map evalTZero F) * F := by
  intro F
  have hRhs :
      1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.map evalTZero F * F +
        PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
          (PowerSeries.map evalTOne F - PowerSeries.map evalTZero F) * F =
      1 + PowerSeries.X * ((PowerSeries.C (MvPolynomial.X 0) *
        (PowerSeries.map evalTZero F + PowerSeries.C (MvPolynomial.X 1) *
          (PowerSeries.map evalTOne F - PowerSeries.map evalTZero F))) * F) := by ring
  rw [hRhs]
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [F, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_succ_X_mul]
    simp only [F, coeff_treeGeneratingSeries]
    rw [sum_treesOfNumNodesEq_succ, PowerSeries.coeff_mul]
    refine sum_congr rfl fun ij _ ↦ ?_
    rw [PowerSeries.coeff_C_mul]
    have hfactor :
        (∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
            ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, trivariateCoeffWeight (R := R) (l △ r)) =
          MvPolynomial.X 0 *
            (∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
              if l = .nil then (1 : MvPolynomial (Fin 2) R)
              else MvPolynomial.X 1 ^ (numJumps l + 1)) *
            (∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, trivariateCoeffWeight (R := R) r) := by
      calc
        (∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
            ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, trivariateCoeffWeight (R := R) (l △ r))
          = ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
              ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2,
                (MvPolynomial.X 0 * (if l = .nil then (1 : MvPolynomial (Fin 2) R)
                    else MvPolynomial.X 1 ^ (numJumps l + 1))) *
                  trivariateCoeffWeight (R := R) r := by
              refine sum_congr rfl fun l _ ↦ sum_congr rfl fun r _ ↦ ?_
              by_cases hl : l = .nil
              · subst hl
                simp only [numJumps_nil_node, rightLeafDepth_node, trivariateCoeffWeight_def,
                  pow_add, pow_one, ↓reduceIte]; ring
              · simp only [numJumps_node_of_ne_nil hl, rightLeafDepth_node,
                  trivariateCoeffWeight_def, pow_add, pow_one, hl, ↓reduceIte]; ring
        _ = ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
              (MvPolynomial.X 0 * (if l = .nil then (1 : MvPolynomial (Fin 2) R)
                  else MvPolynomial.X 1 ^ (numJumps l + 1))) *
                (∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, trivariateCoeffWeight (R := R) r) :=
              sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
        _ = (∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
              MvPolynomial.X 0 * (if l = .nil then (1 : MvPolynomial (Fin 2) R)
                  else MvPolynomial.X 1 ^ (numJumps l + 1))) *
              (∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, trivariateCoeffWeight (R := R) r) :=
              (sum_mul _ _ _).symm
        _ = MvPolynomial.X 0 *
              (∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
                if l = .nil then (1 : MvPolynomial (Fin 2) R)
                else MvPolynomial.X 1 ^ (numJumps l + 1)) *
              (∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, trivariateCoeffWeight (R := R) r) := by
              rw [← mul_sum]
    rw [hfactor, coeff_treeGeneratingSeries]
    congr 1; congr 1
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      coeff_treeGeneratingSeries, map_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [evalTZero_trivariateCoeffWeight, evalTOne_trivariateCoeffWeight]
    by_cases hl : l = .nil
    · subst hl; simp
    · simp only [hl, ↓reduceIte, sub_zero, pow_add, pow_one]; ring

/-- Catalytic functional equation for the integer trivariate weight-enumerator $F(x, t, q)$:
$F(x, t, q) = 1 + x t F(x, 0, q) F(x, t, q) + x t q (F(x, 1, q) - F(x, 0, q)) F(x, t, q)$. -/
theorem trivariateJumpSeries_functional_eq :
    trivariateJumpSeries = 1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) *
      PowerSeries.map evalTZero trivariateJumpSeries * trivariateJumpSeries +
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        (PowerSeries.map evalTOne trivariateJumpSeries -
          PowerSeries.map evalTZero trivariateJumpSeries) * trivariateJumpSeries :=
  treeGeneratingSeries_trivariateCoeffWeight_functional_eq (R := ℤ)

/-- Catalytic functional equation for the rational trivariate weight-enumerator $F(x, t, q)$. -/
theorem trivariateJumpSeriesQ_functional_eq :
    trivariateJumpSeriesQ = 1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) *
      PowerSeries.map evalTZero trivariateJumpSeriesQ * trivariateJumpSeriesQ +
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        (PowerSeries.map evalTOne trivariateJumpSeriesQ -
          PowerSeries.map evalTZero trivariateJumpSeriesQ) * trivariateJumpSeriesQ :=
  treeGeneratingSeries_trivariateCoeffWeight_functional_eq (R := ℚ)

/-- **Uniqueness of solution to the trivariate catalytic functional equation**: over any
commutative ring `R`, any formal power series `G G' : (MvPolynomial (Fin 2) R)⟦X⟧` satisfying the
functional equation of $F(x, t, q)$ must be equal. -/
theorem eq_of_trivariate_functional_eq {R : Type*} [CommRing R]
    {G G' : (MvPolynomial (Fin 2) R)⟦X⟧}
    (hG : G = 1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.map evalTZero G * G
      + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        (PowerSeries.map evalTOne G - PowerSeries.map evalTZero G) * G)
    (hG' : G' = 1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) *
      PowerSeries.map evalTZero G' * G' +
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        (PowerSeries.map evalTOne G' - PowerSeries.map evalTZero G') * G') :
    G = G' := by
  have hfact : ∀ H : (MvPolynomial (Fin 2) R)⟦X⟧,
      1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.map evalTZero H * H +
        PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
          (PowerSeries.map evalTOne H - PowerSeries.map evalTZero H) * H =
      1 + PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) *
        (PowerSeries.map evalTZero H + PowerSeries.C (MvPolynomial.X 1) *
          (PowerSeries.map evalTOne H - PowerSeries.map evalTZero H)) * H) := fun _ ↦ by ring
  apply PowerSeries.ext; intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero =>
    have hcG := congrArg (PowerSeries.coeff 0) (hG.trans (hfact G))
    have hcG' := congrArg (PowerSeries.coeff 0) (hG'.trans (hfact G'))
    simp only [map_add, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_zero_X_mul,
      add_zero] at hcG hcG'
    exact hcG.trans hcG'.symm
  | succ m =>
    have hcG := congrArg (PowerSeries.coeff (m + 1)) (hG.trans (hfact G))
    have hcG' := congrArg (PowerSeries.coeff (m + 1)) (hG'.trans (hfact G'))
    rw [hcG, hcG', map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      zero_add, zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hij_eq : ij.1 + ij.2 = m := mem_antidiagonal.mp hij
    simp only [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_map]
    rw [ih ij.1 (by omega), ih ij.2 (by omega)]

/-- Any `G : (MvPolynomial (Fin 2) ℤ)⟦X⟧` satisfying the trivariate catalytic functional equation
equals `trivariateJumpSeries`. -/
theorem eq_trivariateJumpSeries_of_functional_eq {G : (MvPolynomial (Fin 2) ℤ)⟦X⟧}
    (hG : G = 1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.map evalTZero G * G
      + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        (PowerSeries.map evalTOne G - PowerSeries.map evalTZero G) * G) :
    G = trivariateJumpSeries :=
  eq_of_trivariate_functional_eq hG trivariateJumpSeries_functional_eq

/-- Any `G : (MvPolynomial (Fin 2) ℚ)⟦X⟧` satisfying the trivariate catalytic functional equation
equals `trivariateJumpSeriesQ`. -/
theorem eq_trivariateJumpSeriesQ_of_functional_eq {G : (MvPolynomial (Fin 2) ℚ)⟦X⟧}
    (hG : G = 1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.map evalTZero G * G
      + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        (PowerSeries.map evalTOne G - PowerSeries.map evalTZero G) * G) :
    G = trivariateJumpSeriesQ :=
  eq_of_trivariate_functional_eq hG trivariateJumpSeriesQ_functional_eq

/-- The univariate-in-$q$ jump discriminant radicand
$q^2 x^2 - 2 q x^2 - 2 q x + x^2 - 2 x + 1 \in (\mathbb{Q}[q])⟦X⟧$ (with `q = Polynomial.X`). -/
noncomputable def jumpDiscriminant : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2 -
    2 * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 -
    2 * PowerSeries.C Polynomial.X * PowerSeries.X +
    PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1

/-- Unfolding equation for `jumpDiscriminant`. -/
theorem jumpDiscriminant_def :
    jumpDiscriminant =
      PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2 -
        2 * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 -
        2 * PowerSeries.C Polynomial.X * PowerSeries.X +
        PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1 := rfl

/-- The constant term of `jumpDiscriminant` is `1`. -/
@[simp, grind =]
theorem constantCoeff_jumpDiscriminant : PowerSeries.constantCoeff jumpDiscriminant = 1 := by
  simp [jumpDiscriminant_def]

/-- Squaring `PowerSeries.posSqrt jumpDiscriminant` recovers `jumpDiscriminant`. -/
@[simp, grind =]
theorem posSqrt_jumpDiscriminant_sq :
    PowerSeries.posSqrt jumpDiscriminant ^ 2 = jumpDiscriminant :=
  PowerSeries.posSqrt_sq constantCoeff_jumpDiscriminant

/-- The trivariate radical series
$t \sqrt{q^2 x^2 - 2 q x^2 - 2 q x + x^2 - 2 x + 1} \in (\mathbb{Q}[t, q])⟦X⟧$. -/
noncomputable def trivariateRadical : (MvPolynomial (Fin 2) ℚ)⟦X⟧ :=
  PowerSeries.C (MvPolynomial.X 0) *
    PowerSeries.map (Polynomial.aeval (R := ℚ) (MvPolynomial.X (1 : Fin 2))).toRingHom
      (PowerSeries.posSqrt jumpDiscriminant)

/-- Unfolding equation for `trivariateRadical`. -/
theorem trivariateRadical_def : trivariateRadical = PowerSeries.C (MvPolynomial.X 0) *
    PowerSeries.map (Polynomial.aeval (R := ℚ) (MvPolynomial.X (1 : Fin 2))).toRingHom
      (PowerSeries.posSqrt jumpDiscriminant) := rfl

/-- Squaring `trivariateRadical` recovers the exact trivariate radicand
$q^2 t^2 x^2 - 2 q t^2 x^2 - 2 q t^2 x + t^2 x^2 - 2 t^2 x + t^2$ in `(MvPolynomial (Fin 2) ℚ)⟦X⟧`.
-/
theorem trivariateRadical_sq :
    trivariateRadical ^ 2 =
      PowerSeries.C (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2) * PowerSeries.X ^ 2 -
        2 * PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2) * PowerSeries.X ^ 2 -
        2 * PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2) * PowerSeries.X +
        PowerSeries.C (MvPolynomial.X 0 ^ 2) * PowerSeries.X ^ 2 -
        2 * PowerSeries.C (MvPolynomial.X 0 ^ 2) * PowerSeries.X +
        PowerSeries.C (MvPolynomial.X 0 ^ 2) := by
  have haev : (Polynomial.aeval (R := ℚ)
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)).toRingHom Polynomial.X =
      MvPolynomial.X 1 := Polynomial.aeval_X _
  rw [trivariateRadical_def, mul_pow,
    ← (PowerSeries.map (Polynomial.aeval (R := ℚ) (MvPolynomial.X (1 : Fin 2))).toRingHom).map_pow,
    posSqrt_jumpDiscriminant_sq, jumpDiscriminant_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, haev]; ring

end Papers.arxiv_2407_12218
