module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Eisaei, M. J. Mehdipour, Gh. R. Moghimi,
   "Jordan left $\alpha$-centralizer on certain algebras", arXiv:2410.02553,
   https://arxiv.org/abs/2410.02553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/abs/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02553.AlgebraCentralizer
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Counterexamples to Remark 2.2(i) and Proposition 3.3(b)

This module constructs genuine, compiling counterexamples for the two boundary discrepancies in
Eisaei, Mehdipour, and Moghimi, *Jordan left $\alpha$-centralizer on certain algebras*
(`arXiv:2410.02553`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_02553.infinite_lp_circle`: the group algebra `Lp ℂ 1 haar` on the compact
  circle group `Circle` is infinite-dimensional over `ℂ`.
- `Papers.arxiv_2410_02553.not_isCompactOperator_id_lp_circle`: the identity bounded linear
  operator on `Lp ℂ 1 (haar : Measure Circle)` is not compact.
- `Papers.arxiv_2410_02553.prop_3_3_b_counterexample`,
  `Papers.arxiv_2410_02553.not_prop_3_3_b`: on the compact group `Circle` with left Haar measure
  `haar`, the identity map `α = id` is a continuous surjective algebra endomorphism of `L¹(Circle)`
  and `T = id` is a bounded Jordan left `α`-centralizer (and left `α`-centralizer) that is not
  compact.
- `Papers.arxiv_2410_02553.CharZeroTwoTorsionRing`,
  `Papers.arxiv_2410_02553.ringChar_charZeroTwoTorsionRing`: the unital ring
  `ℤ × DualNumber (ZMod 2)` of characteristic `0` (`ringChar ≠ 2`) possessing non-trivial
  `2`-torsion.
- `Papers.arxiv_2410_02553.remark_2_2_i_alpha`,
  `Papers.arxiv_2410_02553.remark_2_2_i_centralizer`,
  `Papers.arxiv_2410_02553.remark_2_2_i_counterexample_isJordan`,
  `Papers.arxiv_2410_02553.remark_2_2_i_counterexample_not_isLeft`,
  `Papers.arxiv_2410_02553.not_remark_2_2_i`: a nonzero ring endomorphism `α` and an additive
  map `T` on `CharZeroTwoTorsionRing` such that `T` is a Jordan left `α`-centralizer but not a
  left `α`-centralizer.

## Source correspondence

- `main.tex` (`arXiv:2410.02553`):
  - Section 3, Proposition 3.3 (`main.tex:385–393`), `(c) → (b)` counterexample:
    `infinite_lp_circle`, `not_isCompactOperator_id_lp_circle`, `prop_3_3_b_counterexample`,
    `not_prop_3_3_b`.
  - Section 2, Remark 2.2(i) (`main.tex:228–229`), `ringChar R ≠ 2` vs `IsTwoTorsionFree R`
    counterexample: `CharZeroTwoTorsionRing`, `ringChar_charZeroTwoTorsionRing`,
    `not_isTwoTorsionFree_charZeroTwoTorsionRing`, `remark_2_2_i_alpha`,
    `remark_2_2_i_centralizer`, `remark_2_2_i_counterexample_isJordan`,
    `remark_2_2_i_counterexample_not_isLeft`, `not_remark_2_2_i`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_02553

open MeasureTheory MeasureTheory.Measure Polynomial

/-! ### 1. Non-compact centralizer on `L¹(Circle)` -/

section Prop33bCounterexample

/-- Distinctness of the test points `Circle.exp (1 / (n + 2))` on `Circle`, proved via strict
antitonicity of `Real.cos` on `[0, π]`. -/
private theorem circle_exp_inv_add_two_injective :
    Function.Injective (fun n : ℕ ↦ (Circle.exp (1 / ((n : ℝ) + 2)) : ℂ)) := by
  intro m n hmn
  have hmem (k : ℕ) : (1 / ((k : ℝ) + 2) : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hdiv : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    linarith [Real.two_le_pi]
  have hcos : Real.cos (1 / ((m : ℝ) + 2)) = Real.cos (1 / ((n : ℝ) + 2)) := by
    have hre : ((Circle.exp (1 / ((m : ℝ) + 2)) : ℂ)).re =
        ((Circle.exp (1 / ((n : ℝ) + 2)) : ℂ)).re := congrArg Complex.re hmn
    rwa [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re] at hre
  have hinj := Real.strictAntiOn_cos.injOn (hmem m) (hmem n) hcos
  have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := by
    rwa [one_div, one_div, inv_inj] at hinj
  exact Nat.cast_injective (add_right_cancel heq)

/-- Monomial continuous map `z ↦ (z : ℂ) ^ n` on `Circle`. -/
private def circleMonomialC (n : ℕ) : C(Circle, ℂ) where
  toFun z := (z : ℂ) ^ n
  continuous_toFun := (continuous_pow n).comp continuous_subtype_val

/-- Monomial elements `z ↦ (z : ℂ) ^ n` inside `Lp ℂ 1 (haar : Measure Circle)`. -/
private def circleMonomialLp (n : ℕ) : Lp ℂ 1 (haar : Measure Circle) :=
  ContinuousMap.toLp 1 (haar : Measure Circle) ℂ (circleMonomialC n)

/-- The monomials `circleMonomialLp` in `Lp ℂ 1 (haar : Measure Circle)` are linearly independent
over `ℂ`. -/
private theorem linearIndependent_circleMonomialLp :
    LinearIndependent ℂ circleMonomialLp := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hsum :
      ContinuousMap.toLp 1 (haar : Measure Circle) ℂ (∑ j ∈ s, c j • circleMonomialC j) =
        (0 : Lp ℂ 1 (haar : Measure Circle)) := by
    rwa [_root_.map_sum, Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _]
  have hfun : ∑ j ∈ s, c j • circleMonomialC j = 0 :=
    ContinuousMap.toLp_injective (p := 1) (𝕜 := ℂ) (haar : Measure Circle)
      (hsum.trans (map_zero (ContinuousMap.toLp 1 (haar : Measure Circle) ℂ)).symm)
  let P : ℂ[X] := ∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ j
  have heval (z : Circle) : P.eval (z : ℂ) = 0 := by
    have hz := DFunLike.congr_fun hfun z
    simpa [P, circleMonomialC, Polynomial.eval_finsetSum] using hz
  have hP0 : P = 0 := by
    by_contra hP
    let pts : Finset ℂ :=
      (Finset.range (P.natDegree + 1)).image (fun n : ℕ ↦ (Circle.exp (1 / ((n : ℝ) + 2)) : ℂ))
    have hsub : pts ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨n, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
      exact heval (Circle.exp (1 / ((n : ℝ) + 2)))
    have hcard₁ : pts.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ circle_exp_inv_add_two_injective, Finset.card_range]
    have hcard₂ : pts.card ≤ P.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
    omega
  have hcoeff : P.coeff i = 0 := by simp [hP0]
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hi] using hcoeff

/-- The group algebra `Lp ℂ 1 haar` on the compact circle group `Circle` is infinite-dimensional
over `ℂ`. -/
theorem infinite_lp_circle :
    ¬ FiniteDimensional ℂ (Lp ℂ 1 (haar : Measure Circle)) := by
  intro hfin
  let n := Module.finrank ℂ (Lp ℂ 1 (haar : Measure Circle)) + 1
  have hli : LinearIndependent ℂ (fun k : Fin n ↦ circleMonomialLp k.val) :=
    linearIndependent_circleMonomialLp.comp Fin.val Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  simp [n] at hle

/-- The identity bounded linear operator on `Lp ℂ 1 (haar : Measure Circle)` is not compact. -/
theorem not_isCompactOperator_id_lp_circle :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℂ (Lp ℂ 1 (haar : Measure Circle))) := by
  intro hcomp
  have hcomp' : IsCompactOperator (id : Lp ℂ 1 (haar : Measure Circle) →
      Lp ℂ 1 (haar : Measure Circle)) := hcomp
  have hloc : LocallyCompactSpace (Lp ℂ 1 (haar : Measure Circle)) :=
    isCompactOperator_id_iff_locallyCompactSpace.mp hcomp'
  exact infinite_lp_circle (FiniteDimensional.of_locallyCompactSpace ℂ)

/-- Explicit witness on the compact Hausdorff topological group `Circle` with regular left Haar
measure `haar`: `α = id` is a surjective continuous algebra endomorphism of `Lp ℂ 1 haar` with
respect to group convolution, and `T = id` is a bounded Jordan left `α`-centralizer (and left
`α`-centralizer) with respect to group convolution that is not a compact operator. -/
theorem prop_3_3_b_counterexample :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : CompactSpace G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (α T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ),
      Function.Surjective α ∧
      (∀ φ ψ : Lp ℂ 1 μ,
        α (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
          Lp.convolutionL μ 1 ENNReal.one_ne_top (α φ) (α ψ)) ∧
      (∀ φ ψ : Lp ℂ 1 μ,
        T (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
          Lp.convolutionL μ 1 ENNReal.one_ne_top (T φ) (α ψ)) ∧
      (let : Mul (Lp ℂ 1 μ) := ⟨fun φ ψ ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ⟩
       IsJordanLeftAlphaCentralizer α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ) ∧
         IsLeftAlphaCentralizer α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ)) ∧
      ¬ IsCompactOperator T := by
  refine ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, haar, inferInstance, inferInstance,
    ContinuousLinearMap.id ℂ (Lp ℂ 1 (haar : Measure Circle)),
    ContinuousLinearMap.id ℂ (Lp ℂ 1 (haar : Measure Circle)),
    Function.surjective_id, fun φ ψ ↦ rfl, fun φ ψ ↦ rfl, ?_, not_isCompactOperator_id_lp_circle⟩
  let : Mul (Lp ℂ 1 (haar : Measure Circle)) :=
    ⟨fun φ ψ ↦ Lp.convolutionL (haar : Measure Circle) 1 ENNReal.one_ne_top φ ψ⟩
  exact ⟨fun φ ↦ rfl, fun φ ψ ↦ rfl⟩

/-- It is not true that on every compact Hausdorff topological group `G` with regular left Haar
measure `μ` and surjective continuous convolution endomorphism `α`, every bounded Jordan left
`α`-centralizer `T` on `Lp ℂ 1 μ` is compact. -/
theorem not_prop_3_3_b :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [LocallyCompactSpace G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
        (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
        (α : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ),
        Function.Surjective α →
        (∀ φ ψ : Lp ℂ 1 μ,
          α (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
            Lp.convolutionL μ 1 ENNReal.one_ne_top (α φ) (α ψ)) →
        ∀ T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ,
          (let : Mul (Lp ℂ 1 μ) := ⟨fun φ ψ ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ⟩
           IsJordanLeftAlphaCentralizer α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ)) →
          IsCompactOperator T := by
  intro hall
  rcases prop_3_3_b_counterexample with
    ⟨G, hG₁, hG₂, hG₃, hG₄, hG₅, hG₆, hG₇, hG₈, μ, hμ₁, hμ₂, α, T, hsurj, hmul, _, ⟨hJ, _⟩, hnc⟩
  exact hnc (@hall G hG₁ hG₂ hG₃ hG₄ hG₅ hG₆ hG₇ hG₈ μ hμ₁ hμ₂ α hsurj hmul T hJ)

end Prop33bCounterexample

/-! ### 2. Characteristic-zero ring with `2`-torsion -/

section Remark22iCounterexample

/-- Unital commutative ring isomorphic to `ℤ × DualNumber (ZMod 2)`, having ring characteristic
`0` while possessing nonzero `2`-torsion in its second coordinate. -/
@[ext]
structure CharZeroTwoTorsionRing where
  /-- Integer coordinate ensuring characteristic `0`. -/
  fst : ℤ
  /-- Dual-number coordinate over `ZMod 2` supplying `2`-torsion. -/
  snd : DualNumber (ZMod 2)

namespace CharZeroTwoTorsionRing

instance instZero : Zero CharZeroTwoTorsionRing := ⟨⟨0, 0⟩⟩

instance instOne : One CharZeroTwoTorsionRing := ⟨⟨1, 1⟩⟩

instance instAdd : Add CharZeroTwoTorsionRing := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

instance instNeg : Neg CharZeroTwoTorsionRing := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

instance instSub : Sub CharZeroTwoTorsionRing := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance instMul : Mul CharZeroTwoTorsionRing := ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.snd⟩⟩

instance instNatCast : NatCast CharZeroTwoTorsionRing := ⟨fun n ↦ ⟨n, n⟩⟩

instance instIntCast : IntCast CharZeroTwoTorsionRing := ⟨fun z ↦ ⟨z, z⟩⟩

@[simp, grind =] theorem zero_fst : (0 : CharZeroTwoTorsionRing).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : CharZeroTwoTorsionRing).snd = 0 := rfl
@[simp, grind =] theorem one_fst : (1 : CharZeroTwoTorsionRing).fst = 1 := rfl
@[simp, grind =] theorem one_snd : (1 : CharZeroTwoTorsionRing).snd = 1 := rfl
@[simp, grind =] theorem add_fst (x y : CharZeroTwoTorsionRing) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem add_snd (x y : CharZeroTwoTorsionRing) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem neg_fst (x : CharZeroTwoTorsionRing) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem neg_snd (x : CharZeroTwoTorsionRing) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem sub_fst (x y : CharZeroTwoTorsionRing) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem sub_snd (x y : CharZeroTwoTorsionRing) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem mul_fst (x y : CharZeroTwoTorsionRing) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] theorem mul_snd (x y : CharZeroTwoTorsionRing) : (x * y).snd = x.snd * y.snd := rfl
@[simp, grind =] theorem natCast_fst (n : ℕ) : (n : CharZeroTwoTorsionRing).fst = n := rfl
@[simp, grind =] theorem natCast_snd (n : ℕ) : (n : CharZeroTwoTorsionRing).snd = n := rfl
@[simp, grind =] theorem intCast_fst (z : ℤ) : (z : CharZeroTwoTorsionRing).fst = z := rfl
@[simp, grind =] theorem intCast_snd (z : ℤ) : (z : CharZeroTwoTorsionRing).snd = z := rfl

instance instCommRing : CommRing CharZeroTwoTorsionRing where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp [mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp [mul_add]
  right_distrib a b c := by ext <;> simp [add_mul]
  mul_comm a b := by ext <;> simp [mul_comm]
  npow := npowRec
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

instance instCharZero : CharZero CharZeroTwoTorsionRing where
  cast_injective _ _ hmn := Int.ofNat.inj (congrArg fst hmn)

end CharZeroTwoTorsionRing

/-- `CharZeroTwoTorsionRing` has ring characteristic `0` (in particular, `ringChar ≠ 2`). -/
theorem ringChar_charZeroTwoTorsionRing : ringChar CharZeroTwoTorsionRing = 0 :=
  ringChar.eq_zero

/-- `CharZeroTwoTorsionRing` is not `2`-torsion-free. -/
theorem not_isTwoTorsionFree_charZeroTwoTorsionRing :
    ¬ IsTwoTorsionFree CharZeroTwoTorsionRing := by
  intro htf
  let x : CharZeroTwoTorsionRing := ⟨0, DualNumber.eps⟩
  have hx2 : (2 : ℕ) • x = 0 := by
    rw [two_nsmul]
    ext
    · simp [x]
    · simp [x]
    · change (1 : ZMod 2) + 1 = 0
      decide
  have hx0 : x = 0 := htf.eq_zero_of_two_nsmul_eq_zero hx2
  have h1 : (1 : ZMod 2) = 0 := congrArg (TrivSqZeroExt.snd ∘ CharZeroTwoTorsionRing.snd) hx0
  exact one_ne_zero h1

/-- Nonzero non-unital ring endomorphism `α(n, d) = (n, 0)` on `CharZeroTwoTorsionRing`. -/
def remark_2_2_i_alpha : CharZeroTwoTorsionRing →ₙ+* CharZeroTwoTorsionRing where
  toFun x := ⟨x.fst, 0⟩
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

@[simp, grind =]
theorem remark_2_2_i_alpha_apply (x : CharZeroTwoTorsionRing) :
    remark_2_2_i_alpha x = ⟨x.fst, 0⟩ := rfl

/-- `remark_2_2_i_alpha` is a nonzero ring endomorphism. -/
theorem remark_2_2_i_alpha_ne_zero : remark_2_2_i_alpha ≠ 0 := by
  intro h
  have h1 := congrArg CharZeroTwoTorsionRing.fst (DFunLike.congr_fun h ⟨1, 0⟩)
  simp at h1

/-- Additive endomorphism `T(n, a + bε) = (0, bε)` on `CharZeroTwoTorsionRing`. -/
def remark_2_2_i_centralizer : CharZeroTwoTorsionRing →+ CharZeroTwoTorsionRing where
  toFun x := ⟨0, TrivSqZeroExt.inr x.snd.snd⟩
  map_zero' := rfl
  map_add' x y := by ext <;> simp

@[simp, grind =]
theorem remark_2_2_i_centralizer_apply (x : CharZeroTwoTorsionRing) :
    remark_2_2_i_centralizer x = ⟨0, TrivSqZeroExt.inr x.snd.snd⟩ := rfl

/-- `remark_2_2_i_centralizer` is a Jordan left `remark_2_2_i_alpha`-centralizer on
`CharZeroTwoTorsionRing` because every square in `DualNumber (ZMod 2)` has `ε`-coefficient
`2 * a * b = 0`. -/
theorem remark_2_2_i_counterexample_isJordan :
    IsJordanLeftAlphaCentralizer remark_2_2_i_alpha remark_2_2_i_centralizer := by
  intro x
  ext
  · simp
  · simp
  · simp only [remark_2_2_i_centralizer_apply, remark_2_2_i_alpha_apply,
      CharZeroTwoTorsionRing.mul_snd, DualNumber.snd_mul, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.snd_zero, mul_zero]
    rw [mul_comm x.snd.snd x.snd.fst, ← two_mul]
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [htwo, zero_mul]

/-- `remark_2_2_i_centralizer` is not a left `remark_2_2_i_alpha`-centralizer on
`CharZeroTwoTorsionRing`: for `x = (0, ε)` and `y = (0, 1)`, `T (x * y) = (0, ε)` while
`T x * α y = 0`. -/
theorem remark_2_2_i_counterexample_not_isLeft :
    ¬ IsLeftAlphaCentralizer remark_2_2_i_alpha remark_2_2_i_centralizer := by
  intro hL
  have h := hL ⟨0, DualNumber.eps⟩ ⟨0, 1⟩
  have hsnd := congrArg (fun z : CharZeroTwoTorsionRing ↦ z.snd.snd) h
  simp at hsnd

/-- Even on a unital ring `R` (which possesses the two-sided identity `1` as a right identity)
with `ringChar R ≠ 2` and a nonzero ring endomorphism `α`, a Jordan left `α`-centralizer need not
be a left `α`-centralizer when `R` has `2`-torsion. -/
theorem not_remark_2_2_i :
    ¬ ∀ (R : Type) [Ring R], ringChar R ≠ 2 → (∃ u : R, ∀ x : R, x * u = x) →
        ∀ (α : R →ₙ+* R) (T : R →+ R),
          IsJordanLeftAlphaCentralizer α T → IsLeftAlphaCentralizer α T := by
  intro hall
  have hchar : ringChar CharZeroTwoTorsionRing ≠ 2 := by simp
  have hL := hall CharZeroTwoTorsionRing hchar ⟨1, mul_one⟩
    remark_2_2_i_alpha remark_2_2_i_centralizer remark_2_2_i_counterexample_isJordan
  exact remark_2_2_i_counterexample_not_isLeft hL

end Remark22iCounterexample

end Papers.arxiv_2410_02553
