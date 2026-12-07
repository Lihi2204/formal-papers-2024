module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for approximate degree composition of recursive functions

This module defines Boolean function composition, recursive trees `h^d`, projections and
restrictions, sign degree, one-sided approximate degree, robust approximating polynomials,
multilinear extensions, and minimal sensitive blocks on top of the canonical `Cslib` and
`CslibFrontier` Boolean-analysis and query-complexity carriers.

## Main definitions

* `Papers.arxiv_2407_08385.hetGenComp`, `Papers.arxiv_2407_08385.genComp`,
  `Papers.arxiv_2407_08385.boolComp`, `Papers.arxiv_2407_08385.recBool`:
  variable-arity generalized, uniform generalized, block, and recursive Boolean composition.
* `Papers.arxiv_2407_08385.and2`, `Papers.arxiv_2407_08385.or2`,
  `Papers.arxiv_2407_08385.maj3`, `Papers.arxiv_2407_08385.andOr2`: base gadgets.
* `Papers.arxiv_2407_08385.IsProjection`, `Papers.arxiv_2407_08385.IsRestriction`:
  variable-substitution projections and constant restrictions.
* `Papers.arxiv_2407_08385.signDegree`, `Papers.arxiv_2407_08385.oneSidedApproxDegree`:
  sign-representing and one-sided approximate degree.
* `Papers.arxiv_2407_08385.IsRobustApprox`, `Papers.arxiv_2407_08385.IsRobustApproxOnUnitCube`,
  `Papers.arxiv_2407_08385.multilinearExt`: robust approximation and multilinear extension.
* `Papers.arxiv_2407_08385.DependsOnAll`: coordinate-wise variable dependence (reusing
  `Cslib.QueryComplexity.IsMinimalSensitiveBlock` for minimal sensitive blocks).

## Main results

* `Papers.arxiv_2407_08385.IsProjection.approxDegree_le`: approximate degree is monotone under
  projections (Fact 3.11 of the paper).
* `Papers.arxiv_2407_08385.approxDegree_comp_equiv`,
  `Papers.arxiv_2407_08385.approxDegree_boolComp_assoc`,
  `Papers.arxiv_2407_08385.approxDegree_recBool_add`: invariance under coordinate bijections and
  associativity of composition.
* `Papers.arxiv_2407_08385.signDegree_le_approxDegree`,
  `Papers.arxiv_2407_08385.oneSidedApproxDegree_le_approxDegree`: basic inequalities between
  polynomial degree measures.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Block splitting, composition, and recursive functions -/

/-- Extract the `i`-th block of length `m` from a bit string of length `n * m`. -/
@[expose] def splitBlock {n m : ℕ} (x : BitString (n * m)) (i : Fin n) : BitString m :=
  fun j => x (finProdFinEquiv (i, j))

theorem splitBlock_apply {n m : ℕ} (x : BitString (n * m)) (i : Fin n) (j : Fin m) :
    splitBlock x i j = x (finProdFinEquiv (i, j)) := rfl

/-- Concatenate `n` blocks of length `m` into a bit string of length `n * m`. -/
@[expose] def joinBlock {n m : ℕ} (xs : Fin n → BitString m) : BitString (n * m) :=
  fun k => xs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem joinBlock_apply {n m : ℕ} (xs : Fin n → BitString m) (k : Fin (n * m)) :
    joinBlock xs k = xs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp] theorem splitBlock_joinBlock {n m : ℕ} (xs : Fin n → BitString m) (i : Fin n) :
    splitBlock (joinBlock xs) i = xs i := by
  funext j
  simp [splitBlock, joinBlock]

@[simp] theorem joinBlock_splitBlock {n m : ℕ} (x : BitString (n * m)) :
    joinBlock (splitBlock x) = x := by
  funext k
  change x (finProdFinEquiv (finProdFinEquiv.symm k)) = x k
  rw [finProdFinEquiv.apply_symm_apply]

/-- Equivalence between `BitString (n * m)` and `Fin n → BitString m`. -/
@[expose] def bitStringMulEquiv (n m : ℕ) : BitString (n * m) ≃ (Fin n → BitString m) where
  toFun := splitBlock
  invFun := joinBlock
  left_inv := joinBlock_splitBlock
  right_inv xs := funext (splitBlock_joinBlock xs)

theorem bitStringMulEquiv_apply (n m : ℕ) (x : BitString (n * m)) :
    bitStringMulEquiv n m x = splitBlock x := rfl

theorem bitStringMulEquiv_symm_apply (n m : ℕ) (xs : Fin n → BitString m) :
    (bitStringMulEquiv n m).symm xs = joinBlock xs := rfl

/-- Canonical equivalence `(Σ i : Fin n, Fin (m i)) ≃ Fin (∑ i : Fin n, m i)`. -/
@[expose] noncomputable def sigmaFinEquiv {n : ℕ} (m : Fin n → ℕ) :
    (Σ i : Fin n, Fin (m i)) ≃ Fin (∑ i : Fin n, m i) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Extract the `i`-th block of length `m i` from a bit string of length `∑ i, m i`. -/
@[expose] noncomputable def splitHetBlock {n : ℕ} {m : Fin n → ℕ}
    (x : BitString (∑ i, m i)) (i : Fin n) : BitString (m i) :=
  fun j => x (sigmaFinEquiv m ⟨i, j⟩)

/-- Variable-arity generalized composition `f ∘ (g_1, ..., g_n)` (Definition 2.1):
for `f : {0,1}^n → {0,1}` and inner functions `g_i : {0,1}^{m_i} → {0,1}` of possibly different
arities `m_i`, evaluates `f(g_1(x_1), ..., g_n(x_n))` on disjoint blocks of total length
`∑ i, m i`. -/
@[expose] noncomputable def hetGenComp {n : ℕ} {m : Fin n → ℕ} (f : BooleanFunction n)
    (g : (i : Fin n) → BooleanFunction (m i)) : BooleanFunction (∑ i, m i) :=
  fun x => f (fun i => g i (splitHetBlock x i))

theorem hetGenComp_apply {n : ℕ} {m : Fin n → ℕ} (f : BooleanFunction n)
    (g : (i : Fin n) → BooleanFunction (m i)) (x : BitString (∑ i, m i)) :
    hetGenComp f g x = f (fun i => g i (splitHetBlock x i)) := rfl

/-- Generalized composition of `f : {0,1}^n → {0,1}` with `n` inner functions
`g_1, ..., g_n : {0,1}^m → {0,1}` on disjoint blocks of `m` variables. -/
@[expose] def genComp {n m : ℕ} (f : BooleanFunction n) (g : Fin n → BooleanFunction m) :
    BooleanFunction (n * m) :=
  fun x => f (fun i => g i (splitBlock x i))

theorem genComp_apply {n m : ℕ} (f : BooleanFunction n) (g : Fin n → BooleanFunction m)
    (x : BitString (n * m)) :
    genComp f g x = f (fun i => g i (splitBlock x i)) := rfl

/-- Block composition `f ∘ g` of `f : {0,1}^n → {0,1}` and `g : {0,1}^m → {0,1}`. -/
@[expose] def boolComp {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    BooleanFunction (n * m) :=
  genComp f (fun _ => g)

theorem boolComp_apply {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (x : BitString (n * m)) :
    boolComp f g x = f (fun i => g (splitBlock x i)) := rfl

@[simp] theorem boolComp_joinBlock {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (xs : Fin n → BitString m) :
    boolComp f g (joinBlock xs) = f (fun i => g (xs i)) := by
  simp [boolComp, genComp]

/-- Recursive `d`-fold composition `h^d` of a `t`-bit base function `h`: a complete `t`-ary tree
of depth `d` with internal nodes labeled by `h` and `t^d` distinct leaf variables. -/
@[expose] def recBool {t : ℕ} (h : BooleanFunction t) : (d : ℕ) → BooleanFunction (t ^ d)
  | 0 => fun x => x ⟨0, Nat.one_pos⟩
  | d + 1 => boolComp (recBool h d) h

@[simp] theorem recBool_zero {t : ℕ} (h : BooleanFunction t) (x : BitString (t ^ 0)) :
    recBool h 0 x = x ⟨0, Nat.one_pos⟩ := rfl

theorem recBool_succ {t : ℕ} (h : BooleanFunction t) (d : ℕ) :
    recBool h (d + 1) = boolComp (recBool h d) h := rfl

/-! ### Standard small Boolean functions -/

/-- Two-bit conjunction `AND_2`. -/
@[expose] def and2 : BooleanFunction 2 := threshold 2 2

/-- Two-bit disjunction `OR_2`. -/
@[expose] def or2 : BooleanFunction 2 := threshold 2 1

/-- Three-bit majority `Maj_3`. -/
@[expose] def maj3 : BooleanFunction 3 := majority 3

/-- Four-bit alternating gate `AND_2 ∘ OR_2`. -/
@[expose] def andOr2 : BooleanFunction 4 := boolComp and2 or2

theorem and2_apply (x : BitString 2) : and2 x = (x 0 && x 1) := by
  simp only [and2, threshold_self, Fin.forall_fin_two]
  cases x 0 <;> cases x 1 <;> decide

theorem or2_apply (x : BitString 2) : or2 x = (x 0 || x 1) := by
  simp only [or2, threshold_one_right, Fin.exists_fin_two]
  cases x 0 <;> cases x 1 <;> decide

theorem maj3_apply (x : BitString 3) :
    maj3 x = ((x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)) := by
  have hw : weight x = (x 0).toNat + (x 1).toNat + (x 2).toNat := by
    simp [weight_eq_sum_toNat, Fin.sum_univ_three]
  simp only [maj3, majority, threshold_apply, hw]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

theorem andOr2_apply (x : BitString 4) :
    andOr2 x = ((x 0 || x 1) && (x 2 || x 3)) := by
  have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := by decide
  have h01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := by decide
  have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := by decide
  have h11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := by decide
  simp only [andOr2, boolComp, genComp, and2_apply, or2_apply, splitBlock, h00, h01, h10, h11]

/-! ### Projections, restrictions, and coordinate relabeling -/

/-- `f` is a projection of `g` (`f ≤_proj g`) if `f(x)` is obtained by substituting each input
coordinate of `g` by either a constant in `{0, 1}` or an input variable `x_i`. -/
@[expose] def IsProjection {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) : Prop :=
  ∃ σ : Fin m → Bool ⊕ Fin n, ∀ x : BitString n, f x = g (fun j => Sum.elim id x (σ j))

/-- `f` is a restriction of `g` if `f(x)` is obtained from `g` by fixing all coordinates outside
an embedded `n`-element subset to constants and feeding `x` to the remaining `n` distinct
coordinates. -/
@[expose] def IsRestriction {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) : Prop :=
  ∃ (e : Fin n ↪ Fin m) (σ : Fin m → Bool ⊕ Fin n),
    (∀ i, σ (e i) = Sum.inr i) ∧
    (∀ j, (∀ i, j ≠ e i) → ∃ b, σ j = Sum.inl b) ∧
    ∀ x : BitString n, f x = g (fun j => Sum.elim id x (σ j))

/-- Every restriction is a projection. -/
theorem IsRestriction.toProjection {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (h : IsRestriction f g) : IsProjection f g :=
  let ⟨_, σ, _, _, hf⟩ := h
  ⟨σ, hf⟩

/-- Projection is reflexive. -/
theorem IsProjection.refl {n : ℕ} (f : BooleanFunction n) : IsProjection f f :=
  ⟨Sum.inr, fun _ => rfl⟩

/-- Projection is transitive. -/
theorem IsProjection.trans {n m k : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    {h : BooleanFunction k} (hfg : IsProjection f g) (hgh : IsProjection g h) :
    IsProjection f h := by
  obtain ⟨σ₁, h₁⟩ := hfg
  obtain ⟨σ₂, h₂⟩ := hgh
  refine ⟨fun l => Sum.elim Sum.inl σ₁ (σ₂ l), fun x => ?_⟩
  rw [h₁ x, h₂]
  congr 1
  funext l
  dsimp only
  cases hσ₂ : σ₂ l with
  | inl b => simp
  | inr j => cases hσ₁ : σ₁ j <;> simp [hσ₁]

/-- Coordinate relabeling by a bijection yields mutual projections. -/
theorem IsProjection.of_equiv {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (e : Fin m ≃ Fin n) (h : ∀ x : BitString n, f x = g (fun j => x (e j))) :
    IsProjection f g :=
  ⟨fun j => Sum.inr (e j), h⟩

/-- Projection is preserved in the outer argument of `boolComp`. -/
theorem IsProjection.boolComp_left {n₁ n₂ m : ℕ} {f₁ : BooleanFunction n₁}
    {f₂ : BooleanFunction n₂} (g : BooleanFunction m) (h : IsProjection f₁ f₂)
    (hx0 : ∃ x₀ : BitString m, g x₀ = false) (hx1 : ∃ x₁ : BitString m, g x₁ = true) :
    IsProjection (boolComp f₁ g) (boolComp f₂ g) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨x₀, hx₀⟩ := hx0
  obtain ⟨x₁, hx₁⟩ := hx1
  refine ⟨fun k =>
    let p := finProdFinEquiv.symm k
    match σ p.1 with
    | Sum.inl false => Sum.inl (x₀ p.2)
    | Sum.inl true => Sum.inl (x₁ p.2)
    | Sum.inr i => Sum.inr (finProdFinEquiv (i, p.2)), fun x => ?_⟩
  simp only [boolComp, genComp]
  rw [hσ]
  congr 1
  funext j
  have hblk : splitBlock (fun k => Sum.elim id x
      (let p := finProdFinEquiv.symm k
       match σ p.1 with
       | Sum.inl false => Sum.inl (x₀ p.2)
       | Sum.inl true => Sum.inl (x₁ p.2)
       | Sum.inr i => Sum.inr (finProdFinEquiv (i, p.2)))) j =
      match σ j with
      | Sum.inl false => x₀
      | Sum.inl true => x₁
      | Sum.inr i => splitBlock x i := by
    funext l
    change Sum.elim id x (match σ (finProdFinEquiv.symm (finProdFinEquiv (j, l))).1 with
      | Sum.inl false => Sum.inl (x₀ (finProdFinEquiv.symm (finProdFinEquiv (j, l))).2)
      | Sum.inl true => Sum.inl (x₁ (finProdFinEquiv.symm (finProdFinEquiv (j, l))).2)
      | Sum.inr i => Sum.inr (finProdFinEquiv (i, (finProdFinEquiv.symm (finProdFinEquiv (j,
        l))).2))) = _
    rw [finProdFinEquiv.symm_apply_apply]
    cases σ j with
    | inl b => cases b <;> rfl
    | inr i => rfl
  rw [hblk]
  cases hσj : σ j with
  | inl b => cases b <;> [exact hx₀.symm; exact hx₁.symm]
  | inr i => rfl

/-- Projection is preserved in the inner argument of `boolComp`. -/
theorem IsProjection.boolComp_right {n m₁ m₂ : ℕ} (f : BooleanFunction n)
    {g₁ : BooleanFunction m₁} {g₂ : BooleanFunction m₂} (h : IsProjection g₁ g₂) :
    IsProjection (boolComp f g₁) (boolComp f g₂) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun k =>
    let p := finProdFinEquiv.symm k
    match σ p.2 with
    | Sum.inl b => Sum.inl b
    | Sum.inr j => Sum.inr (finProdFinEquiv (p.1, j)), fun x => ?_⟩
  simp only [boolComp, genComp]
  congr 1
  funext i
  rw [hσ]
  congr 1
  funext j
  change Sum.elim id (splitBlock x i) (σ j) =
    Sum.elim id x (match σ (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 with
      | Sum.inl b => Sum.inl b
      | Sum.inr l => Sum.inr (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).1,
        l)))
  rw [finProdFinEquiv.symm_apply_apply]
  cases σ j <;> rfl

/-- Projection is preserved in generalized composition when every inner component projects. -/
theorem IsProjection.genComp_right {n m₁ m₂ : ℕ} (f : BooleanFunction n)
    {g₁ : Fin n → BooleanFunction m₁} {g₂ : Fin n → BooleanFunction m₂}
    (h : ∀ i, IsProjection (g₁ i) (g₂ i)) :
    IsProjection (genComp f g₁) (genComp f g₂) := by
  choose σ hσ using h
  refine ⟨fun k =>
    let p := finProdFinEquiv.symm k
    match σ p.1 p.2 with
    | Sum.inl b => Sum.inl b
    | Sum.inr j => Sum.inr (finProdFinEquiv (p.1, j)), fun x => ?_⟩
  simp only [genComp]
  congr 1
  funext i
  rw [hσ i]
  congr 1
  funext j
  change Sum.elim id (splitBlock x i) (σ i j) =
    Sum.elim id x (match σ (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 with
      | Sum.inl b => Sum.inl b
      | Sum.inr l => Sum.inr (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).1,
        l)))
  rw [finProdFinEquiv.symm_apply_apply]
  cases σ i j <;> rfl

/-- Projection is preserved in variable-arity generalized composition when every inner component
projects. -/
theorem IsProjection.hetGenComp_right {n : ℕ} {m₁ m₂ : Fin n → ℕ} (f : BooleanFunction n)
    {g₁ : (i : Fin n) → BooleanFunction (m₁ i)}
    {g₂ : (i : Fin n) → BooleanFunction (m₂ i)}
    (h : ∀ i, IsProjection (g₁ i) (g₂ i)) :
    IsProjection (hetGenComp f g₁) (hetGenComp f g₂) := by
  choose σ hσ using h
  refine ⟨fun k => match (sigmaFinEquiv m₂).symm k with
    | ⟨i, j⟩ => match σ i j with
      | Sum.inl b => Sum.inl b
      | Sum.inr l => Sum.inr (sigmaFinEquiv m₁ ⟨i, l⟩), fun x => ?_⟩
  simp only [hetGenComp]
  congr 1
  funext i
  rw [hσ i]
  congr 1
  funext j
  change Sum.elim id (splitHetBlock x i) (σ i j) =
    Sum.elim id x (match (sigmaFinEquiv m₂).symm (sigmaFinEquiv m₂ ⟨i, j⟩) with
      | ⟨i', j'⟩ => match σ i' j' with
        | Sum.inl b => Sum.inl b
        | Sum.inr l => Sum.inr (sigmaFinEquiv m₁ ⟨i', l⟩))
  rw [Equiv.symm_apply_apply]
  cases hσij : σ i j <;> simp [hσij, splitHetBlock]

/-- Uniform-arity `genComp` is a projection of variable-arity `hetGenComp`. -/
theorem IsProjection.genComp_to_hetGenComp {n m : ℕ} (f : BooleanFunction n)
    (g : Fin n → BooleanFunction m) :
    IsProjection (genComp f g) (hetGenComp f (m := fun _ => m) g) := by
  refine ⟨fun k => match (sigmaFinEquiv (fun _ => m)).symm k with
    | ⟨i, j⟩ => Sum.inr (finProdFinEquiv (i, j)), fun x => ?_⟩
  simp only [genComp, hetGenComp]
  congr 1
  funext i
  congr 1
  funext j
  change x (finProdFinEquiv (i, j)) =
    Sum.elim id x (match (sigmaFinEquiv (fun _ => m)).symm
        (sigmaFinEquiv (fun _ => m) ⟨i, j⟩) with
      | ⟨i', j'⟩ => Sum.inr (finProdFinEquiv (i', j')))
  rw [Equiv.symm_apply_apply]
  rfl

/-- Variable-arity `hetGenComp` with uniform arities is a projection of `genComp`. -/
theorem IsProjection.hetGenComp_to_genComp {n m : ℕ} (f : BooleanFunction n)
    (g : Fin n → BooleanFunction m) :
    IsProjection (hetGenComp f (m := fun _ => m) g) (genComp f g) := by
  refine ⟨fun k => let p := finProdFinEquiv.symm k
    Sum.inr (sigmaFinEquiv (fun _ => m) ⟨p.1, p.2⟩), fun x => ?_⟩
  simp only [genComp, hetGenComp]
  congr 1
  funext i
  congr 1
  funext j
  change x (sigmaFinEquiv (fun _ => m) ⟨i, j⟩) =
    Sum.elim id x (let p := finProdFinEquiv.symm (finProdFinEquiv (i, j))
      Sum.inr (sigmaFinEquiv (fun _ => m) ⟨p.1, p.2⟩))
  rw [finProdFinEquiv.symm_apply_apply]
  rfl

/-- Negating inputs or output preserves projections up to matching negation. -/
theorem IsProjection.not_iff {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m} :
    IsProjection (fun x => !f x) (fun y => !g y) ↔ IsProjection f g := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, fun x => Bool.not_inj (hσ x)⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, fun x => congrArg (!·) (hσ x)⟩

/-- Fact 3.11 (`fact:projections`): If `f ≤_proj g`, then `adeg_ε(f) ≤ adeg_ε(g)`. -/
theorem IsProjection.approxDegree_le {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (h : IsProjection f g) (ε : ℝ≥0) : approxDegree ε f ≤ approxDegree ε g := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
  set φ : BitString n → BitString m := fun x j => Sum.elim id x (σ j)
  have hφ : ∀ j : Fin m, (fun x : BitString n => bitVal ℝ (φ x j)) ∈ lowDegree ℝ (Fin n) 1 := by
    intro j
    cases hσj : σ j with
    | inl b => simpa [φ, hσj] using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 (bitVal ℝ b)
    | inr i => simpa [φ, hσj] using bitVal_mem_lowDegree (R := ℝ) i
  refine approxDegree_le_of_mem_lowDegree (comp_mem_lowDegree hφ hp) fun x => ?_
  simpa [hσ x, φ] using hpg (φ x)

/-- Coordinate relabeling preserves approximate degree. -/
theorem approxDegree_comp_equiv {n m : ℕ} (f : BooleanFunction m) (e : Fin m ≃ Fin n) (ε : ℝ≥0) :
    approxDegree ε (fun x : BitString n => f (fun j => x (e j))) = approxDegree ε f := by
  refine le_antisymm ?_ ?_
  · exact (IsProjection.of_equiv e fun _ => rfl).approxDegree_le ε
  · refine (IsProjection.of_equiv e.symm fun y => ?_).approxDegree_le ε
    congr 1
    funext j
    simp

/-- Negating every input bit preserves approximate degree. -/
theorem approxDegree_comp_not {n : ℕ} (f : BooleanFunction n) (ε : ℝ≥0) :
    approxDegree ε (fun x : BitString n => f (fun i => !x i)) = approxDegree ε f := by
  have key (g : BooleanFunction n) :
      approxDegree ε (fun x : BitString n => g (fun i => !x i)) ≤ approxDegree ε g := by
    obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
    exact approxDegree_le_of_mem_lowDegree (comp_not_mem_lowDegree hp) fun x => hpg (fun i => !x i)
  refine le_antisymm (key f) ?_
  have h := key (fun x : BitString n => f (fun i => !x i))
  simpa only [Bool.not_not] using h

/-- Associativity bijection `Fin (n * (m * k)) ≃ Fin ((n * m) * k)` preserving block structure. -/
def finMulAssocEquiv (n m k : ℕ) : Fin (n * (m * k)) ≃ Fin ((n * m) * k) :=
  finProdFinEquiv.symm.trans <|
    ((Equiv.refl (Fin n)).prodCongr finProdFinEquiv.symm).trans <|
      (Equiv.prodAssoc (Fin n) (Fin m) (Fin k)).symm.trans <|
        (finProdFinEquiv.prodCongr (Equiv.refl (Fin k))).trans finProdFinEquiv

private theorem finMulAssocEquiv_symm_apply {n m k : ℕ} (i : Fin n) (j : Fin m) (l : Fin k) :
    (finMulAssocEquiv n m k).symm (finProdFinEquiv (finProdFinEquiv (i, j), l)) =
      finProdFinEquiv (i, finProdFinEquiv (j, l)) := by
  simp [finMulAssocEquiv]

/-- Block composition is associative up to coordinate relabeling. -/
theorem boolComp_assoc_equiv {n m k : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (h : BooleanFunction k) (x : BitString (n * (m * k))) :
    boolComp f (boolComp g h) x =
      boolComp (boolComp f g) h (fun idx => x ((finMulAssocEquiv n m k).symm idx)) := by
  simp only [boolComp, genComp]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext l
  change x (finProdFinEquiv (i, finProdFinEquiv (j, l))) =
    x ((finMulAssocEquiv n m k).symm (finProdFinEquiv (finProdFinEquiv (i, j), l)))
  rw [finMulAssocEquiv_symm_apply]

/-- Associativity of block composition for `IsProjection`. -/
theorem isProjection_boolComp_assoc_left {n m k : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m) (h : BooleanFunction k) :
    IsProjection (boolComp f (boolComp g h)) (boolComp (boolComp f g) h) :=
  IsProjection.of_equiv (finMulAssocEquiv n m k).symm (boolComp_assoc_equiv f g h)

/-- Reverse associativity of block composition for `IsProjection`. -/
theorem isProjection_boolComp_assoc_right {n m k : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m) (h : BooleanFunction k) :
    IsProjection (boolComp (boolComp f g) h) (boolComp f (boolComp g h)) :=
  IsProjection.of_equiv (finMulAssocEquiv n m k) fun y => by
    have := boolComp_assoc_equiv f g h (fun idx => y (finMulAssocEquiv n m k idx))
    simpa using this.symm

/-- Associativity of block composition for approximate degree. -/
theorem approxDegree_boolComp_assoc {n m k : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m) (h : BooleanFunction k) (ε : ℝ≥0) :
    approxDegree ε (boolComp f (boolComp g h)) = approxDegree ε (boolComp (boolComp f g) h) :=
  le_antisymm ((isProjection_boolComp_assoc_left f g h).approxDegree_le ε)
    ((isProjection_boolComp_assoc_right f g h).approxDegree_le ε)

/-- `recBool h 1` agrees with `h` up to coordinate relabeling. -/
theorem isProjection_recBool_one_left {t : ℕ} (h : BooleanFunction t) :
    IsProjection (recBool h 1) h := by
  refine IsProjection.of_equiv (finCongr (Nat.one_mul t)).symm fun x => ?_
  simp only [recBool, boolComp, genComp]
  congr 1

/-- `h` projects to `recBool h 1`. -/
theorem isProjection_recBool_one_right {t : ℕ} (h : BooleanFunction t) :
    IsProjection h (recBool h 1) := by
  refine IsProjection.of_equiv (finCongr (Nat.one_mul t)) fun x => ?_
  simp only [recBool, boolComp, genComp]
  congr 1

/-- `adeg_ε(h^1) = adeg_ε(h)`. -/
theorem approxDegree_recBool_one {t : ℕ} (h : BooleanFunction t) (ε : ℝ≥0) :
    approxDegree ε (recBool h 1) = approxDegree ε h :=
  le_antisymm ((isProjection_recBool_one_left h).approxDegree_le ε)
    ((isProjection_recBool_one_right h).approxDegree_le ε)

/-- Direct coordinate equivalence for `recBool h (d₁ + d₂)` without non-constancy hypotheses. -/
def recBoolAddEquiv (t d₁ d₂ : ℕ) : Fin (t ^ (d₁ + d₂)) ≃ Fin (t ^ d₁ * t ^ d₂) :=
  finCongr (pow_add t d₁ d₂)

private theorem recBoolAddEquiv_succ_symm {t d₁ d₂ : ℕ}
    (i : Fin (t ^ d₁)) (j : Fin (t ^ d₂)) (l : Fin t) :
    (recBoolAddEquiv t d₁ (d₂ + 1)).symm
        (finProdFinEquiv (i, finProdFinEquiv (j, l))) =
      finProdFinEquiv ((recBoolAddEquiv t d₁ d₂).symm (finProdFinEquiv (i, j)), l) := by
  ext
  simp only [recBoolAddEquiv, finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv,
    Equiv.coe_fn_mk, pow_succ]
  ring

/-- `recBool h (d₁ + d₂)` equals `boolComp (recBool h d₁) (recBool h d₂)` via `recBoolAddEquiv`. -/
theorem recBool_add_eq_boolComp {t : ℕ} (h : BooleanFunction t) (d₁ d₂ : ℕ)
    (x : BitString (t ^ (d₁ + d₂))) :
    recBool h (d₁ + d₂) x =
      boolComp (recBool h d₁) (recBool h d₂)
        (fun idx => x ((recBoolAddEquiv t d₁ d₂).symm idx)) := by
  induction d₂ with
  | zero =>
    simp only [Nat.add_zero, boolComp, genComp, recBool_zero]
    congr 1
    funext i
    change x i = x ((recBoolAddEquiv t d₁ 0).symm (finProdFinEquiv (i, 0)))
    congr 1
    ext
    change i.1 = (finProdFinEquiv (i, (0 : Fin 1))).1
    simp [finProdFinEquiv]
  | succ d₂ ih =>
    change boolComp (recBool h (d₁ + d₂)) h x = _
    simp only [boolComp, genComp]
    rw [ih (fun i => h (splitBlock x i))]
    simp only [boolComp, genComp, recBool_succ]
    congr 1
    funext i
    congr 1
    funext j
    change h (splitBlock x ((recBoolAddEquiv t d₁ d₂).symm (finProdFinEquiv (i, j)))) =
      h (splitBlock (splitBlock (fun idx => x ((recBoolAddEquiv t d₁ (d₂ + 1)).symm idx)) i) j)
    congr 1
    funext l
    change x (finProdFinEquiv ((recBoolAddEquiv t d₁ d₂).symm (finProdFinEquiv (i, j)), l)) =
      x ((recBoolAddEquiv t d₁ (d₂ + 1)).symm (finProdFinEquiv (i, finProdFinEquiv (j, l))))
    rw [recBoolAddEquiv_succ_symm]

/-- `recBool h (d₁ + d₂)` projects to `boolComp (recBool h d₁) (recBool h d₂)` unconditionally. -/
theorem isProjection_recBool_add_to_comp {t : ℕ} (h : BooleanFunction t) (d₁ d₂ : ℕ) :
    IsProjection (recBool h (d₁ + d₂)) (boolComp (recBool h d₁) (recBool h d₂)) :=
  IsProjection.of_equiv (recBoolAddEquiv t d₁ d₂).symm (recBool_add_eq_boolComp h d₁ d₂)

/-- `boolComp (recBool h d₁) (recBool h d₂)` projects to `recBool h (d₁ + d₂)` unconditionally. -/
theorem isProjection_comp_to_recBool_add {t : ℕ} (h : BooleanFunction t) (d₁ d₂ : ℕ) :
    IsProjection (boolComp (recBool h d₁) (recBool h d₂)) (recBool h (d₁ + d₂)) :=
  IsProjection.of_equiv (recBoolAddEquiv t d₁ d₂) fun y => by
    have := recBool_add_eq_boolComp h d₁ d₂ (fun idx => y (recBoolAddEquiv t d₁ d₂ idx))
    simpa using this.symm

/-- `adeg_ε(h^(d₁ + d₂)) = adeg_ε(h^d₁ ∘ h^d₂)`. -/
theorem approxDegree_recBool_add {t : ℕ} (h : BooleanFunction t) (d₁ d₂ : ℕ) (ε : ℝ≥0) :
    approxDegree ε (recBool h (d₁ + d₂)) =
      approxDegree ε (boolComp (recBool h d₁) (recBool h d₂)) :=
  le_antisymm ((isProjection_recBool_add_to_comp h d₁ d₂).approxDegree_le ε)
    ((isProjection_comp_to_recBool_add h d₁ d₂).approxDegree_le ε)

/-- Recursive composition preserves `IsProjection` when the base function projects to another. -/
theorem IsProjection.recBool_of_isProjection {t₁ t₂ : ℕ} {h₁ : BooleanFunction t₁}
    {h₂ : BooleanFunction t₂} (hp : IsProjection h₁ h₂) (k : ℕ)
    (hx0 : ∃ x₀, h₂ x₀ = false) (hx1 : ∃ x₁, h₂ x₁ = true) :
    IsProjection (recBool h₁ k) (recBool h₂ k) := by
  induction k with
  | zero => exact ⟨Sum.inr, fun _ => rfl⟩
  | succ k ih =>
    rw [recBool_succ, recBool_succ]
    exact (IsProjection.boolComp_right (recBool h₁ k) hp).trans
      (IsProjection.boolComp_left h₂ ih hx0 hx1)

/-- If `g` projects to `h^r`, then `g^d` projects to `h^(r * d)`. -/
theorem IsProjection.recBool_pow {t₁ t₂ r : ℕ} {g : BooleanFunction t₁}
    {h : BooleanFunction t₂} (hp : IsProjection g (recBool h r)) (d : ℕ)
    (hx0 : ∃ x₀, recBool h r x₀ = false) (hx1 : ∃ x₁, recBool h r x₁ = true) :
    IsProjection (recBool g d) (recBool h (r * d)) := by
  induction d with
  | zero => exact ⟨Sum.inr, fun _ => rfl⟩
  | succ d ih =>
    rw [recBool_succ, Nat.mul_succ]
    refine (IsProjection.boolComp_right (recBool g d) hp).trans ?_
    refine (IsProjection.boolComp_left (recBool h r) ih hx0 hx1).trans ?_
    exact isProjection_comp_to_recBool_add h (r * d) r

/-- Any non-constant `h` has recursive powers that are also surjective onto `Bool`. -/
theorem exists_recBool_eq {t : ℕ} {h : BooleanFunction t}
    (h0 : ∃ x₀, h x₀ = false) (h1 : ∃ x₁, h x₁ = true) (d : ℕ) :
    (∃ x₀, recBool h d x₀ = false) ∧ (∃ x₁, recBool h d x₁ = true) := by
  induction d with
  | zero => exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => true, rfl⟩⟩
  | succ d ih =>
    obtain ⟨x₀, hx₀⟩ := h0
    obtain ⟨x₁, hx₁⟩ := h1
    obtain ⟨⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩⟩ := ih
    refine ⟨⟨joinBlock fun i => if y₀ i then x₁ else x₀, ?_⟩,
      ⟨joinBlock fun i => if y₁ i then x₁ else x₀, ?_⟩⟩
    · rw [recBool_succ, boolComp_joinBlock]
      convert hy₀ using 2
      funext i
      cases y₀ i <;> simp [hx₀, hx₁]
    · rw [recBool_succ, boolComp_joinBlock]
      convert hy₁ using 2
      funext i
      cases y₁ i <;> simp [hx₀, hx₁]

/-! ### Sign degree and one-sided approximate degree -/

/-- Sign degree `deg_±(f)` (also called threshold degree): the minimum degree of a real polynomial
`p` on `{0,1}^n` such that `(1 - 2 f(x)) p(x) > 0` for every `x`. -/
noncomputable def signDegree {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x, 0 < signVal (f x) * p x}

theorem signDegree_le_of_mem_lowDegree {n D : ℕ} {f : BooleanFunction n} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (h : ∀ x, 0 < signVal (f x) * p x) :
    signDegree f ≤ D :=
  Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_signDegree {n : ℕ} (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (signDegree f), ∀ x, 0 < signVal (f x) * p x := by
  refine Nat.sInf_mem (s := {D | ∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x, 0 < signVal (f x) * p x}) ?_
  refine ⟨degree f, fun x => signVal (f x), ?_, fun x => ?_⟩
  · rw [degree_eq_totalDegree_signVal]
    exact mem_lowDegree_totalDegree _
  · dsimp only; cases f x <;> norm_num

theorem signDegree_le_degree {n : ℕ} (f : BooleanFunction n) : signDegree f ≤ degree f := by
  refine signDegree_le_of_mem_lowDegree (p := fun x => signVal (f x)) ?_ fun x => ?_
  · rw [degree_eq_totalDegree_signVal]
    exact mem_lowDegree_totalDegree _
  · cases f x <;> norm_num

theorem signDegree_le_card {n : ℕ} (f : BooleanFunction n) : signDegree f ≤ n :=
  (signDegree_le_degree f).trans (degree_le_card f)

theorem signDegree_le_approxDegree {n : ℕ} {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2)
    (f : BooleanFunction n) : signDegree f ≤ approxDegree ε f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  have hq : (1 - (2 : ℝ) • p) ∈ lowDegree ℝ (Fin n) (approxDegree ε f) :=
    Submodule.sub_mem _ (one_mem_lowDegree _) (Submodule.smul_mem _ _ hp)
  refine signDegree_le_of_mem_lowDegree hq fun x => ?_
  have hx := abs_le.1 (hpf x)
  simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  cases hfx : f x <;> simp [hfx] at hx ⊢ <;> linarith

/-- One-sided `ε`-approximation (Appendix A, Definition A.1): `|p(x) - 1| ≤ ε` on `f⁻¹(1)` and
`p(x) ≤ ε` on `f⁻¹(0)`. -/
@[expose] def IsOneSidedApprox {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n)
    (p : BitString n → ℝ) : Prop :=
  (∀ x, f x = true → |p x - 1| ≤ ε) ∧ (∀ x, f x = false → p x ≤ ε)

/-- One-sided `ε`-approximate degree `odeg_ε(f)` (Appendix A, Definition A.2). -/
noncomputable def oneSidedApproxDegree {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsOneSidedApprox ε f p}

theorem oneSidedApproxDegree_le_of_mem_lowDegree {n D : ℕ} {ε : ℝ≥0} {f : BooleanFunction n}
    {p : BitString n → ℝ} (hp : p ∈ lowDegree ℝ (Fin n) D) (h : IsOneSidedApprox ε f p) :
    oneSidedApproxDegree ε f ≤ D :=
  Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_oneSidedApproxDegree {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (oneSidedApproxDegree ε f), IsOneSidedApprox ε f p := by
  refine Nat.sInf_mem (s := {D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsOneSidedApprox ε f p}) ?_
  refine ⟨degree f, fun x => bitVal ℝ (f x), degree_le_iff_mem_lowDegree.1 le_rfl, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    simp [hx]

theorem oneSidedApproxDegree_le_approxDegree {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    oneSidedApproxDegree ε f ≤ approxDegree ε f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  refine oneSidedApproxDegree_le_of_mem_lowDegree hp ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simpa [hx] using hpf x
  · have := (abs_le.1 (hpf x)).2
    simpa [hx] using this

theorem oneSidedApproxDegree_antitone {n : ℕ} {ε δ : ℝ≥0} (hεδ : ε ≤ δ)
    (f : BooleanFunction n) : oneSidedApproxDegree δ f ≤ oneSidedApproxDegree ε f := by
  obtain ⟨p, hp, h1, h0⟩ := exists_mem_lowDegree_oneSidedApproxDegree ε f
  exact oneSidedApproxDegree_le_of_mem_lowDegree hp
    ⟨fun x hx => (h1 x hx).trans hεδ, fun x hx => (h0 x hx).trans hεδ⟩

/-! ### Robust polynomials and multilinear extensions -/

/-- A `(δ, ε)`-robust approximating polynomial for `f` (Definition 2.7): `|f(x) - p(x + Δ)| < ε`
for every `x ∈ {0,1}^n` and every perturbation `Δ ∈ [-δ, δ]^n`. -/
@[expose] def IsRobustApprox {n : ℕ} (δ ε : ℝ) (f : BooleanFunction n)
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ (x : BitString n) (Δ : Fin n → ℝ), (∀ i, |Δ i| ≤ δ) →
    |bitVal ℝ (f x) - MvPolynomial.eval (fun i => bitVal ℝ (x i) + Δ i) p| < ε

/-- Unit-cube `(δ, ε)`-robustness: `|f(x) - p(y)| ≤ ε` for every `x ∈ {0,1}^n` and every
`y ∈ [0,1]^n` with `‖y - x‖_∞ ≤ δ`. -/
@[expose] def IsRobustApproxOnUnitCube {n : ℕ} (δ ε : ℝ) (f : BooleanFunction n)
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ (x : BitString n) (y : Fin n → ℝ), (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ i, |y i - bitVal ℝ (x i)| ≤ δ) → |bitVal ℝ (f x) - MvPolynomial.eval y p| ≤ ε

/-- The unique multilinear polynomial extending a real-valued function `f : {0,1}^n → ℝ`. -/
noncomputable def multilinearExt {n : ℕ} (f : BitString n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ x : BitString n, MvPolynomial.C (f x) *
    ∏ i : Fin n, if x i then MvPolynomial.X i else 1 - MvPolynomial.X i

theorem eval_multilinearExt {n : ℕ} (f : BitString n → ℝ) (y : Fin n → ℝ) :
    MvPolynomial.eval y (multilinearExt f) =
      ∑ x : BitString n, f x * ∏ i : Fin n, if x i then y i else 1 - y i := by
  simp only [multilinearExt, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  refine sum_congr rfl fun x _ => congrArg (f x * ·) (prod_congr rfl fun i _ => ?_)
  cases x i <;> simp

theorem eval_multilinearExt_bitVal {n : ℕ} (f : BitString n → ℝ) (z : BitString n) :
    MvPolynomial.eval (fun i => bitVal ℝ (z i)) (multilinearExt f) = f z := by
  rw [eval_multilinearExt, sum_eq_single z]
  · rw [prod_eq_one fun i _ => by cases z i <;> simp, mul_one]
  · intro x _ hxz
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxz
    rw [prod_eq_zero (mem_univ i) (by cases hx : x i <;> cases hz : z i <;> simp_all), mul_zero]
  · simp

/-! ### Variable dependence -/

/-- A Boolean function depends on all `n` of its coordinates when every coordinate is sensitive at
some input. -/
@[expose] def DependsOnAll {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∀ i : Fin n, ∃ x : BitString n, IsSensitiveCoord f x i

end Papers.arxiv_2407_08385
