module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import PaperLib.LinearAlgebra.Matrix.RealJordan
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.ModelTheory.Order

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

/-!
# Core Definitions for Verification of Linear Dynamical Systems via O-Minimality

This module defines the mathematical carriers, first-order languages, linear-algebraic
decompositions, Kuratowski limit shapes, safety margins, and invariant predicates for
Toghrul Karimov, *Verification of Linear Dynamical Systems via O-Minimality of the Real Numbers*
(`arXiv:2410.13053`), Sections 1–5.

## Main definitions

* `langOR`, `realORStructure`, `RealizeOR`, `RealizeORSentence`: the ordered-ring language
  `L_or = ⟨0, 1, +, ·, -, ≤⟩` and its standard interpretation on `ℝ`.
* `IsSemialgebraicZero`, `RepresentsSet`, `RepresentsRealAlg`, `RepresentsMatrix`:
  parameter-free semialgebraic sets and first-order representations of real algebraic numbers
  and matrices (Section 2.4).
* `langExp`, `realExpStructure`, `IsExpDefinable`, `IsOMinimalExpansion`, `IsDefinableSeq`:
  the real exponential structure `ℝ_exp`, o-minimal expansions of `ℝ_0`, and definable set
  sequences (Sections 2.3 and 3.3).
* `matOpNorm`, `matImage`, `matPreimage`, `matSetImage`, `IsScalingMatrix`, `IsRotationMatrix`,
  `IsDecomposition`, `rotClosure`: matrix actions, operator norm, scaling/rotation
  decompositions, and orbit closures (Sections 2.1, 2.2, 3, and 3.2).
* `unitCircle`, `multRelGroup`, `kroneckerSet`: multiplicative relation groups and Kronecker
  tori `X(β)` (Section 3.1).
* `kuratowskiLimsup`, `KuratowskiConverges`, `IsLimitShape`: Kuratowski convergence and limit
  shapes (Definition `def-limit-shape`).
* `mu1`, `mu2`, `mu3`, `stepMargin`, `IsInvariant`, `SeparatesInvariant`: safety margins and
  separating invariants (Sections 1, 4, and 5).

## Main results

* `toEuclideanLin_apply_ofLp`, `toEuclideanLin_mul_apply`, `matOpNorm_mul_le`,
  `norm_toEuclideanLin_le`: Euclidean action and operator-norm bounds for real matrices.
* `nonempty_inter_matImage_pow_iff`, `disjoint_matImage_pow_iff`: step-`n` factorization
  equivalences for commuting decompositions `M = C D = D C`.
-/

public section

open Filter FirstOrder FirstOrder.Language Set
open scoped Topology ENNReal Matrix

namespace Papers.arxiv_2410_13053

/-! ### Ordered-ring language and semantics on `ℝ` -/

/-- The first-order language `L_or` of ordered rings (`0, 1, +, *, -, ≤`). -/
abbrev langOR : FirstOrder.Language :=
  FirstOrder.Language.ring.sum FirstOrder.Language.order

/-- The standard `L_or`-structure on `ℝ` (kept as a `def` to avoid orphan global instances). -/
@[instance_reducible]
noncomputable def realORStructure : langOR.Structure ℝ :=
  @FirstOrder.Language.sumStructure FirstOrder.Language.ring FirstOrder.Language.order ℝ
    (FirstOrder.Ring.compatibleRingOfRing ℝ).toStructure
    (FirstOrder.Language.orderStructure ℝ)

/-- Evaluation of an `L_or`-term in `ℝ`. -/
noncomputable def RealizeTermOR {α : Type*} (t : langOR.Term α) (v : α → ℝ) : ℝ :=
  @FirstOrder.Language.Term.realize langOR ℝ realORStructure α v t

/-- Satisfaction of a bounded `L_or`-formula in `ℝ`. -/
def RealizeBoundedOR {α : Type*} {n : ℕ}
    (φ : langOR.BoundedFormula α n) (v : α → ℝ) (xs : Fin n → ℝ) : Prop :=
  @FirstOrder.Language.BoundedFormula.Realize langOR ℝ realORStructure α n φ v xs

/-- Satisfaction of an `L_or`-formula in `ℝ`. -/
def RealizeOR {α : Type*} (φ : langOR.Formula α) (v : α → ℝ) : Prop :=
  @FirstOrder.Language.Formula.Realize langOR ℝ realORStructure α φ v

/-- Bridge between `RealizeOR` and Mathlib's `Formula.Realize` for `realORStructure`. -/
theorem realizeOR_iff_formula_realize {α : Type*} (φ : langOR.Formula α) (v : α → ℝ) :
    RealizeOR φ v ↔ @FirstOrder.Language.Formula.Realize langOR ℝ realORStructure α φ v := by
  rfl

/-- Truth of an `L_or`-sentence in `ℝ`. -/
def RealizeORSentence (σ : langOR.Sentence) : Prop :=
  @FirstOrder.Language.Sentence.Realize langOR ℝ realORStructure σ

/-- Satisfaction of an `L_or`-formula equals bounded satisfaction with empty bound tuple. -/
theorem realizeOR_iff_realizeBoundedOR {α : Type*} (φ : langOR.Formula α) (v : α → ℝ) :
    RealizeOR φ v ↔ RealizeBoundedOR φ v default := by
  simp only [RealizeOR, RealizeBoundedOR, Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- Truth of an `L_or`-sentence equals formula satisfaction with empty assignment. -/
theorem realizeORSentence_iff_realizeOR (σ : langOR.Sentence) :
    RealizeORSentence σ ↔ RealizeOR σ Empty.elim := by
  simp only [RealizeORSentence, RealizeOR, Sentence.Realize, Formula.Realize]
  refine iff_of_eq ?_
  congr 1
  exact Subsingleton.elim _ _

/-- Evaluation of a variable term in `ℝ`. -/
@[simp]
theorem realizeTermOR_var {α : Type*} (a : α) (v : α → ℝ) :
    RealizeTermOR (Term.var a) v = v a := by
  rfl

/-- Evaluation of `0` in `ℝ`. -/
@[simp]
theorem realizeTermOR_zero {α : Type*} (v : α → ℝ) (ts : Fin 0 → langOR.Term α) :
    RealizeTermOR (Term.func (Sum.inl FirstOrder.Ring.zeroFunc) ts) v = 0 := by
  rfl

/-- Evaluation of `1` in `ℝ`. -/
@[simp]
theorem realizeTermOR_one {α : Type*} (v : α → ℝ) (ts : Fin 0 → langOR.Term α) :
    RealizeTermOR (Term.func (Sum.inl FirstOrder.Ring.oneFunc) ts) v = 1 := by
  rfl

/-- Evaluation of unary `-` in `ℝ`. -/
@[simp]
theorem realizeTermOR_neg {α : Type*} (v : α → ℝ) (ts : Fin 1 → langOR.Term α) :
    RealizeTermOR (Term.func (Sum.inl FirstOrder.Ring.negFunc) ts) v =
      -RealizeTermOR (ts 0) v := by
  rfl

/-- Evaluation of binary `+` in `ℝ`. -/
@[simp]
theorem realizeTermOR_add {α : Type*} (v : α → ℝ) (ts : Fin 2 → langOR.Term α) :
    RealizeTermOR (Term.func (Sum.inl FirstOrder.Ring.addFunc) ts) v =
      RealizeTermOR (ts 0) v + RealizeTermOR (ts 1) v := by
  rfl

/-- Evaluation of binary `*` in `ℝ`. -/
@[simp]
theorem realizeTermOR_mul {α : Type*} (v : α → ℝ) (ts : Fin 2 → langOR.Term α) :
    RealizeTermOR (Term.func (Sum.inl FirstOrder.Ring.mulFunc) ts) v =
      RealizeTermOR (ts 0) v * RealizeTermOR (ts 1) v := by
  rfl

/-- Relabeling variables inside an `L_or`-term composes with the assignment. -/
@[simp]
theorem realizeTermOR_relabel {α β : Type*} (g : α → β) (t : langOR.Term α) (v : β → ℝ) :
    RealizeTermOR (t.relabel g) v = RealizeTermOR t (v ∘ g) := by
  let _ : langOR.Structure ℝ := realORStructure
  exact Term.realize_relabel

/-- Bounded realization of `⊥`. -/
@[simp]
theorem realizeBoundedOR_falsum {α : Type*} {n : ℕ} (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (BoundedFormula.falsum : langOR.BoundedFormula α n) v xs ↔ False := by
  rfl

/-- Bounded realization of term equality. -/
@[simp]
theorem realizeBoundedOR_equal {α : Type*} {n : ℕ}
    (t₁ t₂ : langOR.Term (α ⊕ Fin n)) (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (BoundedFormula.equal t₁ t₂) v xs ↔
      RealizeTermOR t₁ (Sum.elim v xs) = RealizeTermOR t₂ (Sum.elim v xs) := by
  rfl

/-- Bounded realization of `≤`. -/
@[simp]
theorem realizeBoundedOR_rel_le {α : Type*} {n : ℕ}
    (ts : Fin 2 → langOR.Term (α ⊕ Fin n)) (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR
        (BoundedFormula.rel (Sum.inr FirstOrder.Language.orderRel.le) ts) v xs ↔
      RealizeTermOR (ts 0) (Sum.elim v xs) ≤ RealizeTermOR (ts 1) (Sum.elim v xs) := by
  rfl

/-- Bounded realization of implication. -/
@[simp]
theorem realizeBoundedOR_imp {α : Type*} {n : ℕ}
    (φ ψ : langOR.BoundedFormula α n) (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (BoundedFormula.imp φ ψ) v xs ↔
      (RealizeBoundedOR φ v xs → RealizeBoundedOR ψ v xs) := by
  rfl

/-- Bounded realization of universal quantification. -/
@[simp]
theorem realizeBoundedOR_all {α : Type*} {n : ℕ}
    (φ : langOR.BoundedFormula α (n + 1)) (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (BoundedFormula.all φ) v xs ↔
      ∀ a : ℝ, RealizeBoundedOR φ v (Fin.snoc xs a) := by
  rfl

/-- Realization of `relabel` on an `L_or`-formula. -/
@[simp]
theorem realizeOR_relabel {α β : Type*} (g : α → β)
    (φ : langOR.Formula α) (v : β → ℝ) :
    RealizeOR (φ.relabel g) v ↔ RealizeOR φ (v ∘ g) := by
  let _ : langOR.Structure ℝ := realORStructure
  exact Formula.realize_relabel

/-- Realization of `BoundedFormula.relabel` on an `L_or`-bounded formula. -/
theorem realizeBoundedOR_relabel {α β : Type*} {k n : ℕ} (g : α → β ⊕ Fin k)
    (φ : langOR.BoundedFormula α n) (v : β → ℝ) (xs : Fin (k + n) → ℝ) :
    RealizeBoundedOR (φ.relabel g) v xs ↔
      RealizeBoundedOR φ (Sum.elim v (fun i ↦ xs (Fin.castAdd n i)) ∘ g)
        (fun i ↦ xs (Fin.natAdd k i)) := by
  let _ : langOR.Structure ℝ := realORStructure
  exact BoundedFormula.realize_relabel

/-- Every `L_or`-formula defines a `TauCeti.IsSemialgebraic` subset of `α → ℝ`. -/
theorem isSemialgebraic_setOf_realizeOR {α : Type*} (φ : langOR.Formula α) :
    TauCeti.IsSemialgebraic {v : α → ℝ | RealizeOR φ v} := by
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : FirstOrder.Language.order.Structure ℝ := FirstOrder.Language.orderStructure ℝ
  exact FirstOrder.Language.Formula.isSemialgebraic_setOf_realize (R := ℝ) φ

/-- Every set definable in `(ℝ, L_or)` with real parameters is `TauCeti.IsSemialgebraic`. -/
theorem definable_realOR_isSemialgebraic {σ : Type*} {X : Set (σ → ℝ)}
    (hX : @Set.Definable ℝ Set.univ langOR realORStructure σ X) :
    TauCeti.IsSemialgebraic X := by
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : FirstOrder.Language.order.Structure ℝ := FirstOrder.Language.orderStructure ℝ
  exact Set.Definable.isSemialgebraic (R := ℝ) hX

/-- The identity homomorphism exhibits `realORStructure` as an expansion of itself. -/
theorem isExpansionOn_realOR_id :
    @FirstOrder.Language.LHom.IsExpansionOn langOR langOR (LHom.id langOR) ℝ
      realORStructure realORStructure := by
  let _ : langOR.Structure ℝ := realORStructure
  exact LHom.id_isExpansionOn ℝ

/-! ### Parameter-free semialgebraic sets and first-order representations -/

/-- `φ` represents the subset `S ⊆ ℝ^d` in `L_or` (without parameters). -/
@[expose] def RepresentsSet {d : ℕ} (φ : langOR.Formula (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), RealizeOR φ x.ofLp ↔ x ∈ S

/-- A subset of `ℝ^d` is semialgebraic (Section 2.4) if it is definable in `ℝ_0` without
parameters. -/
@[expose] def IsSemialgebraicZero {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ φ : langOR.Formula (Fin d), RepresentsSet φ S

/-- Every parameter-free semialgebraic set is semialgebraic in the sense of `TauCeti`. -/
theorem IsSemialgebraicZero.isSemialgebraic {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSemialgebraicZero S) :
    TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' S) := by
  obtain ⟨φ, hφ⟩ := hS
  have hEq : (WithLp.toLp 2 ⁻¹' S : Set (Fin d → ℝ)) = {v | RealizeOR φ v} := by
    ext v
    simpa [Set.mem_preimage] using (hφ (WithLp.toLp 2 v)).symm
  rw [hEq]
  exact isSemialgebraic_setOf_realizeOR φ

/-- A real number `a` is represented by an `L_or`-formula `φ` defining `{a}` (Section 2.4). -/
@[expose] def RepresentsRealAlg (φ : langOR.Formula (Fin 1)) (a : ℝ) : Prop :=
  ∀ x : Fin 1 → ℝ, RealizeOR φ x ↔ x 0 = a

/-- A complex number `z` is represented by an `L_or`-formula `φ` defining `{(Re z, Im z)}`. -/
@[expose] def RepresentsComplexAlg (φ : langOR.Formula (Fin 2)) (z : ℂ) : Prop :=
  ∀ x : Fin 2 → ℝ, RealizeOR φ x ↔ x 0 = z.re ∧ x 1 = z.im

/-- Coordinatewise representation of a real algebraic matrix `M ∈ (ℝ ∩ ℚ̄)^{d × d}`. -/
@[expose] def RepresentsMatrix {d : ℕ} (φ : Fin d → Fin d → langOR.Formula (Fin 1))
    (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j : Fin d, RepresentsRealAlg (φ i j) (M i j)

/-- Flattening a `d × d` matrix to a vector in `Fin (d * d) → ℝ`. -/
@[expose] def flattenMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Fin (d * d) → ℝ :=
  fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Entry formula for `flattenMatrix`. -/
theorem flattenMatrix_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (k : Fin (d * d)) :
    flattenMatrix M k = M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- Evaluating `flattenMatrix M` at `finProdFinEquiv (i, j)` recovers `M i j`. -/
theorem flattenMatrix_finProdFinEquiv {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    flattenMatrix M (finProdFinEquiv (i, j)) = M i j := by
  simp [flattenMatrix]

/-- Unflattening a vector in `Fin (d * d) → ℝ` to a `d × d` matrix. -/
@[expose] def unflattenMatrix {d : ℕ} (v : Fin (d * d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

/-- Entry formula for `unflattenMatrix`. -/
theorem unflattenMatrix_apply {d : ℕ} (v : Fin (d * d) → ℝ) (i j : Fin d) :
    unflattenMatrix v i j = v (finProdFinEquiv (i, j)) := by
  rfl

@[simp]
theorem unflattenMatrix_flattenMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    unflattenMatrix (flattenMatrix M) = M := by
  ext i j
  simp [unflattenMatrix, flattenMatrix]

@[simp]
theorem flattenMatrix_unflattenMatrix {d : ℕ} (v : Fin (d * d) → ℝ) :
    flattenMatrix (unflattenMatrix v) = v := by
  ext k
  simp only [unflattenMatrix, flattenMatrix, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- `φ` represents a set `ℳ ⊆ ℝ^{d × d}` of matrices via `flattenMatrix` (Section 2.4). -/
@[expose] def RepresentsMatrixSet {d : ℕ} (φ : langOR.Formula (Fin (d * d)))
    (ℳ : Set (Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  ∀ M : Matrix (Fin d) (Fin d) ℝ, RealizeOR φ (flattenMatrix M) ↔ M ∈ ℳ

/-- A set of `d × d` real matrices is semialgebraic (without parameters). -/
@[expose] def IsSemialgebraicMatrixSet {d : ℕ} (ℳ : Set (Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  ∃ φ : langOR.Formula (Fin (d * d)), RepresentsMatrixSet φ ℳ

/-- Identifying `ℂ^l` with `ℝ^{2l}` by real and imaginary parts (Section 2.4). -/
@[expose] def complexTupleToReal {l : ℕ} (z : Fin l → ℂ) : Fin (l + l) → ℝ :=
  Fin.addCases (fun i ↦ (z i).re) (fun i ↦ (z i).im)

/-- Real-part coordinate of `complexTupleToReal`. -/
theorem complexTupleToReal_castAdd {l : ℕ} (z : Fin l → ℂ) (i : Fin l) :
    complexTupleToReal z (Fin.castAdd l i) = (z i).re := by
  simp only [complexTupleToReal, Fin.addCases_left]

/-- Imaginary-part coordinate of `complexTupleToReal`. -/
theorem complexTupleToReal_natAdd {l : ℕ} (z : Fin l → ℂ) (i : Fin l) :
    complexTupleToReal z (Fin.natAdd l i) = (z i).im := by
  simp only [complexTupleToReal, Fin.addCases_right]

/-- Inverse of `complexTupleToReal`. -/
@[expose] def realToComplexTuple {l : ℕ} (x : Fin (l + l) → ℝ) : Fin l → ℂ :=
  fun i ↦ ⟨x (Fin.castAdd l i), x (Fin.natAdd l i)⟩

@[simp]
theorem realToComplexTuple_complexTupleToReal {l : ℕ} (z : Fin l → ℂ) :
    realToComplexTuple (complexTupleToReal z) = z := by
  funext i
  apply Complex.ext
  · simp only [realToComplexTuple, complexTupleToReal, Fin.addCases_left]
  · simp only [realToComplexTuple, complexTupleToReal, Fin.addCases_right]

@[simp]
theorem complexTupleToReal_realToComplexTuple {l : ℕ} (x : Fin (l + l) → ℝ) :
    complexTupleToReal (realToComplexTuple x) = x := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp only [complexTupleToReal, realToComplexTuple, Fin.addCases_left]
  · simp only [complexTupleToReal, realToComplexTuple, Fin.addCases_right]

/-- `φ` represents a subset `Z ⊆ ℂ^l` by identifying `ℂ^l` with `ℝ^{2l}` (Section 2.4). -/
@[expose] def RepresentsComplexSet {l : ℕ} (φ : langOR.Formula (Fin (l + l)))
    (Z : Set (Fin l → ℂ)) : Prop :=
  ∀ z : Fin l → ℂ, RealizeOR φ (complexTupleToReal z) ↔ z ∈ Z

/-- A subset of `ℂ^l` is semialgebraic (Section 2.4). -/
@[expose] def IsSemialgebraicComplex {l : ℕ} (Z : Set (Fin l → ℂ)) : Prop :=
  ∃ φ : langOR.Formula (Fin (l + l)), RepresentsComplexSet φ Z

/-- Every entry of `M` is a real algebraic number (`M ∈ (ℝ ∩ ℚ̄)^{d × d}`). -/
@[expose] def IsRealAlgMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j : Fin d, IsAlgebraic ℚ (M i j)

/-- Every coordinate of `v` is a real algebraic number (`v ∈ (ℝ ∩ ℚ̄)^d`). -/
@[expose] def IsRealAlgVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, IsAlgebraic ℚ (v.ofLp i)

/-! ### Real exponential structure `ℝ_exp` and o-minimal expansions -/

/-- Unary function symbol for real exponentiation. -/
inductive expFunc : ℕ → Type
  | exp : expFunc 1
  deriving DecidableEq

/-- The language with a single unary function symbol `exp`. -/
@[expose] def langExpOnly : FirstOrder.Language :=
  { Functions := expFunc
    Relations := fun _ ↦ Empty }

/-- The first-order language of `ℝ_exp = ⟨ℝ; 0, 1, +, ·, -, ≤, exp⟩`. -/
abbrev langExp : FirstOrder.Language :=
  langOR.sum langExpOnly

/-- The `langExpOnly`-structure on `ℝ` interpreting `exp` as `Real.exp`. -/
@[instance_reducible]
noncomputable def realExpOnlyStructure : langExpOnly.Structure ℝ where
  funMap := fun {n} f x ↦ match n, f with
    | 1, .exp => Real.exp (x 0)
  RelMap := fun {_} r ↦ Empty.elim r

/-- The standard `langExp`-structure on `ℝ` (`ℝ_exp`). -/
@[instance_reducible]
noncomputable def realExpStructure : langExp.Structure ℝ :=
  @FirstOrder.Language.sumStructure langOR langExpOnly ℝ realORStructure realExpOnlyStructure

/-- A set `S ⊆ ℝ^d` is definable in `ℝ_exp` (with arbitrary real parameters, Section 2.3). -/
@[expose] def IsExpDefinable {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  @Set.Definable ℝ Set.univ langExp realExpStructure (Fin d) (WithLp.toLp 2 ⁻¹' S)

/-- Every parameter-free semialgebraic set is definable in `ℝ_exp`. -/
theorem IsSemialgebraicZero.isExpDefinable {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSemialgebraicZero S) :
    IsExpDefinable S := by
  obtain ⟨φ, hφ⟩ := hS
  let _ : langOR.Structure ℝ := realORStructure
  let _ : langExpOnly.Structure ℝ := realExpOnlyStructure
  let _ : langExp.Structure ℝ := realExpStructure
  have hempty : (∅ : Set ℝ).Definable langOR (WithLp.toLp 2 ⁻¹' S) := by
    rw [Set.empty_definable_iff]
    refine ⟨φ, ?_⟩
    ext v
    simpa [Set.mem_preimage, RealizeOR] using (hφ (WithLp.toLp 2 v)).symm
  have huniv : (Set.univ : Set ℝ).Definable langOR (WithLp.toLp 2 ⁻¹' S) :=
    hempty.mono (Set.empty_subset _)
  let _ : (LHom.sumInl : langOR →ᴸ langExp).IsExpansionOn ℝ :=
    { map_onFunction := fun _ _ ↦ rfl
      map_onRelation := fun _ _ ↦ rfl }
  exact huniv.map_expansion LHom.sumInl

/-- `LHom.sumInl : langOR →ᴸ langExp` exhibits `realExpStructure` as an expansion of `ℝ_0`. -/
theorem isExpansionOn_langExp_sumInl :
    @FirstOrder.Language.LHom.IsExpansionOn langOR langExp LHom.sumInl ℝ
      realORStructure realExpStructure := by
  let _ : langOR.Structure ℝ := realORStructure
  let _ : langExpOnly.Structure ℝ := realExpOnlyStructure
  let _ : langExp.Structure ℝ := realExpStructure
  exact
    { map_onFunction := fun _ _ ↦ rfl
      map_onRelation := fun _ _ ↦ rfl }

/-- Evaluation of a variable term in `realExpStructure`. -/
@[simp]
theorem realizeTermExp_var {α : Type*} (a : α) (v : α → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v (Term.var a) = v a := by
  rfl

/-- Evaluation of `0` in `realExpStructure`. -/
@[simp]
theorem realizeTermExp_zero {α : Type*} (v : α → ℝ) (ts : Fin 0 → langExp.Term α) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v
      (Term.func (Sum.inl (Sum.inl FirstOrder.Ring.zeroFunc)) ts) = 0 := by
  rfl

/-- Evaluation of `1` in `realExpStructure`. -/
@[simp]
theorem realizeTermExp_one {α : Type*} (v : α → ℝ) (ts : Fin 0 → langExp.Term α) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v
      (Term.func (Sum.inl (Sum.inl FirstOrder.Ring.oneFunc)) ts) = 1 := by
  rfl

/-- Evaluation of unary `-` in `realExpStructure`. -/
@[simp]
theorem realizeTermExp_neg {α : Type*} (v : α → ℝ) (ts : Fin 1 → langExp.Term α) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v
        (Term.func (Sum.inl (Sum.inl FirstOrder.Ring.negFunc)) ts) =
      -@FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v (ts 0) := by
  rfl

/-- Evaluation of binary `+` in `realExpStructure`. -/
@[simp]
theorem realizeTermExp_add {α : Type*} (v : α → ℝ) (ts : Fin 2 → langExp.Term α) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v
        (Term.func (Sum.inl (Sum.inl FirstOrder.Ring.addFunc)) ts) =
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v (ts 0) +
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v (ts 1) := by
  rfl

/-- Evaluation of binary `*` in `realExpStructure`. -/
@[simp]
theorem realizeTermExp_mul {α : Type*} (v : α → ℝ) (ts : Fin 2 → langExp.Term α) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v
        (Term.func (Sum.inl (Sum.inl FirstOrder.Ring.mulFunc)) ts) =
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v (ts 0) *
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v (ts 1) := by
  rfl

/-- Evaluation of unary `exp` in `realExpStructure`. -/
@[simp]
theorem realizeTermExp_exp {α : Type*} (v : α → ℝ) (ts : Fin 1 → langExp.Term α) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v
        (Term.func (Sum.inr expFunc.exp) ts) =
      Real.exp (@FirstOrder.Language.Term.realize langExp ℝ realExpStructure α v (ts 0)) := by
  rfl

/-- Evaluation of the atomic relation `≤` in `realExpStructure`. -/
@[simp]
theorem realizeBoundedExp_rel_le {α : Type*} {n : ℕ}
    (ts : Fin 2 → langExp.Term (α ⊕ Fin n)) (v : α → ℝ) (xs : Fin n → ℝ) :
    @FirstOrder.Language.BoundedFormula.Realize langExp ℝ realExpStructure α n
        (BoundedFormula.rel (Sum.inl (Sum.inr FirstOrder.Language.orderRel.le)) ts) v xs ↔
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure (α ⊕ Fin n)
          (Sum.elim v xs) (ts 0) ≤
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure (α ⊕ Fin n)
          (Sum.elim v xs) (ts 1) := by
  rfl

/-- A structure `(ℝ, L)` expanding `ℝ_0` via `ι : langOR →ᴸ L` is o-minimal if every definable
subset of `ℝ^d` (with real parameters) has finitely many connected components (Section 2.3). -/
@[expose] def IsOMinimalExpansion (L : FirstOrder.Language) [L.Structure ℝ]
    (ι : langOR →ᴸ L) : Prop :=
  @FirstOrder.Language.LHom.IsExpansionOn langOR L ι ℝ realORStructure _ ∧
    ∀ (d : ℕ) (X : Set (Fin d → ℝ)),
      (Set.univ : Set ℝ).Definable L X → (connectedComponentIn X '' X).Finite

/-- A sequence `(Z_n)_{n ∈ ℕ}` of subsets of `ℝ^d` is definable in `(ℝ, L)` (Section 3.3). -/
@[expose] def IsDefinableSeq (L : FirstOrder.Language) [L.Structure ℝ] {d : ℕ}
    (Z : ℕ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℝ) (φ : L.Formula (Fin d ⊕ Fin 1 ⊕ Fin m)),
    ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Z n ↔ φ.Realize (Sum.elim x.ofLp (Sum.elim (fun _ ↦ (n : ℝ)) a))

/-! ### Linear algebra, operator norm, and scaling/rotation decompositions -/

/-- The Euclidean operator norm `‖A‖ = sup_{x ≠ 0} ‖Ax‖₂ / ‖x‖₂` (Section 2.2). -/
noncomputable def matOpNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖

/-- Nonnegativity of the matrix operator norm. -/
theorem matOpNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matOpNorm A :=
  norm_nonneg _

/-- Operator norm of the zero matrix is zero. -/
@[simp]
theorem matOpNorm_zero {d : ℕ} : matOpNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [matOpNorm]

/-- Operator norm is invariant under negation. -/
@[simp]
theorem matOpNorm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : matOpNorm (-A) = matOpNorm A := by
  simp [matOpNorm]

/-- Bounding `matOpNorm A` via pointwise Euclidean bounds `‖A x‖ ≤ C * ‖x‖`. -/
theorem matOpNorm_le_of_forall {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ (Fin d), ‖Matrix.toEuclideanLin A x‖ ≤ C * ‖x‖) :
    matOpNorm A ≤ C := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hclm : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x = Matrix.toEuclideanLin A x := by
    change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A : _ →ₗ[ℝ] _) x =
      Matrix.toEuclideanLin A x
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rw [hclm]
  exact h x

/-- The matrix operator norm is continuous on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem continuous_matOpNorm (d : ℕ) : Continuous (matOpNorm (d := d)) := by
  unfold matOpNorm
  exact continuous_norm.comp
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)

/-- Coordinate formula for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_apply_ofLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin A x).ofLp = A *ᵥ x.ofLp := by
  rfl

/-- Applying `Matrix.toEuclideanLin (A * B)` is composition of `A` and `B`. -/
theorem toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Submultiplicativity of the matrix operator norm: `‖A B‖ ≤ ‖A‖ · ‖B‖` (Section 2.2). -/
theorem matOpNorm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  have hclm (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x = Matrix.toEuclideanLin M x := by
    change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M : _ →ₗ[ℝ] _) x =
      Matrix.toEuclideanLin M x
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  have hcomp :
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A * B) =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).comp
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, hclm, hclm, hclm, toEuclideanLin_mul_apply]
  simpa [matOpNorm, hcomp] using
    ContinuousLinearMap.opNorm_comp_le
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)

/-- Bound on the Euclidean norm of a matrix-vector product: `‖A x‖ ≤ ‖A‖ · ‖x‖`. -/
theorem norm_toEuclideanLin_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ matOpNorm A * ‖x‖ := by
  have h : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x = Matrix.toEuclideanLin A x := by
    change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A : _ →ₗ[ℝ] _) x =
      Matrix.toEuclideanLin A x
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simpa [matOpNorm, h] using
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm x

/-- Image `M · X = {M x | x ∈ X}` of a set under a matrix (Section 2.1). -/
noncomputable def matImage {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x ↦ Matrix.toEuclideanLin M x) '' X

/-- Preimage `C⁻¹ · X = {y | C y ∈ X}` of a set under a (possibly singular) matrix
(Section 2.1). -/
noncomputable def matPreimage {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x ↦ Matrix.toEuclideanLin C x) ⁻¹' X

/-- Set-of-matrices image `ℳ · X = {M x | M ∈ ℳ, x ∈ X}` (Section 2.1). -/
def matSetImage {d : ℕ} (ℳ : Set (Matrix (Fin d) (Fin d) ℝ))
    (X : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ M ∈ ℳ, ∃ x ∈ X, Matrix.toEuclideanLin M x = y}

@[simp]
theorem mem_matImage {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ matImage M X ↔ ∃ x ∈ X, Matrix.toEuclideanLin M x = y :=
  Iff.rfl

@[simp]
theorem mem_matPreimage {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ matPreimage C X ↔ Matrix.toEuclideanLin C y ∈ X :=
  Iff.rfl

@[simp]
theorem mem_matSetImage {d : ℕ} {ℳ : Set (Matrix (Fin d) (Fin d) ℝ)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ matSetImage ℳ X ↔ ∃ M ∈ ℳ, ∃ x ∈ X, Matrix.toEuclideanLin M x = y :=
  Iff.rfl

/-- `M^n · X` intersects `T` iff `D^n · X` intersects `C^{-n} · T` whenever `M = C D = D C`. -/
theorem nonempty_inter_matImage_pow_iff {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hMD : M = C * D) (hcomm : C * D = D * C)
    (X T : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    (matImage (M ^ n) X ∩ T).Nonempty ↔
      (matImage (D ^ n) X ∩ matPreimage (C ^ n) T).Nonempty := by
  have hpow : M ^ n = C ^ n * D ^ n := by
    rw [hMD]
    exact Commute.mul_pow hcomm n
  have hlin (x : EuclideanSpace ℝ (Fin d)) :
      Matrix.toEuclideanLin (M ^ n) x =
        Matrix.toEuclideanLin (C ^ n) (Matrix.toEuclideanLin (D ^ n) x) := by
    rw [hpow]
    exact toEuclideanLin_mul_apply (C ^ n) (D ^ n) x
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hT⟩
    refine ⟨Matrix.toEuclideanLin (D ^ n) x, ⟨x, hx, rfl⟩, ?_⟩
    rw [mem_matPreimage, ← hlin x]
    exact hT
  · rintro ⟨_, ⟨x, hx, rfl⟩, hT⟩
    refine ⟨Matrix.toEuclideanLin (M ^ n) x, ⟨x, hx, rfl⟩, ?_⟩
    rw [hlin x]
    exact hT

/-- Disjointness equivalence for a commuting factorization `M = C D = D C`. -/
theorem disjoint_matImage_pow_iff {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hMD : M = C * D) (hcomm : C * D = D * C)
    (X T : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Disjoint (matImage (M ^ n) X) T ↔
      Disjoint (matImage (D ^ n) X) (matPreimage (C ^ n) T) := by
  simp only [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  exact not_congr (nonempty_inter_matImage_pow_iff hMD hcomm X T n)

/-- A real matrix `C` is a *scaling matrix* if every complex eigenvalue belongs to `ℝ_{≥ 0}`
(Section 3). -/
@[expose] def IsScalingMatrix {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (C.map Complex.ofReal), μ.im = 0 ∧ 0 ≤ μ.re

/-- A real matrix `D` is a *rotation matrix* if it is diagonalisable over `ℂ` and every complex
eigenvalue has modulus `1` (Section 3). -/
@[expose] def IsRotationMatrix {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Matrix.IsComplexificationDiagonalizable D ∧
    ∀ μ ∈ spectrum ℂ (D.map Complex.ofReal), ‖μ‖ = 1

/-- A *decomposition* of `M ∈ ℝ^{d × d}` is a commuting pair `(C, D)` with `C` a scaling matrix,
`D` a rotation matrix, and `M = C D = D C` (Section 3). -/
@[expose] def IsDecomposition {d : ℕ} (M C D : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsScalingMatrix C ∧ IsRotationMatrix D ∧ M = C * D ∧ C * D = D * C

/-- The topological closure `𝒟 = Cl({D^n | n ∈ ℕ})` in `ℝ^{d × d}` (Section 3.2). -/
@[expose] def rotClosure {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  closure (Set.range fun n : ℕ ↦ D ^ n)

/-- Every power `D^n` lies in `rotClosure D`. -/
theorem pow_mem_rotClosure {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    D ^ n ∈ rotClosure D :=
  subset_closure ⟨n, rfl⟩

/-- Any closed set containing all powers `D^n` contains `rotClosure D`. -/
theorem rotClosure_subset_of_isClosed {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    {S : Set (Matrix (Fin d) (Fin d) ℝ)} (hS : IsClosed S) (hpow : ∀ n : ℕ, D ^ n ∈ S) :
    rotClosure D ⊆ S :=
  closure_minimal (by rintro _ ⟨n, rfl⟩; exact hpow n) hS

/-- Membership in `rotClosure D` as closure of the power orbit `{D^n | n ∈ ℕ}`. -/
theorem mem_rotClosure_iff {d : ℕ} {D A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ rotClosure D ↔ A ∈ closure (Set.range fun n : ℕ ↦ D ^ n) :=
  Iff.rfl

/-! ### Unit circle, multiplicative relations, and Kronecker tori -/

/-- The unit circle `𝕋 = {z ∈ ℂ | ‖z‖ = 1}` (Section 2.1). -/
@[expose] def unitCircle : Set ℂ :=
  {z : ℂ | ‖z‖ = 1}

/-- Membership characterization of `unitCircle`. -/
theorem mem_unitCircle {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 :=
  Iff.rfl

/-- Every point on the unit circle is nonzero. -/
theorem ne_zero_of_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) : z ≠ 0 := by
  intro h
  rw [mem_unitCircle, h, norm_zero] at hz
  norm_num at hz

/-- The set `G(β) = {k ∈ ℤ^l | ∏ i, β_i^{k_i} = 1}` of multiplicative relations of `β`
(Section 3.1). -/
@[expose] def multRelSet {l : ℕ} (β : Fin l → ℂ) : Set (Fin l → ℤ) :=
  {k : Fin l → ℤ | ∏ i : Fin l, β i ^ k i = 1}

/-- When every entry of `β` is nonzero, `G(β)` is an additive subgroup of `ℤ^l`. -/
def multRelGroup {l : ℕ} (β : Fin l → ℂ) (hβ : ∀ i, β i ≠ 0) : AddSubgroup (Fin l → ℤ) where
  carrier := multRelSet β
  zero_mem' := by simp [multRelSet]
  add_mem' := by
    intro a b ha hb
    change ∏ i : Fin l, β i ^ (a i + b i) = 1
    simp_rw [zpow_add₀ (hβ _), Finset.prod_mul_distrib]
    rw [ha, hb, mul_one]
  neg_mem' := by
    intro a ha
    change ∏ i : Fin l, β i ^ (-a i) = 1
    simp only [zpow_neg, Finset.prod_inv_distrib]
    rw [ha, inv_one]

/-- The Kronecker torus `X(β) = {z ∈ 𝕋^l | G(β) ⊆ G(z)}` (Section 3.1). -/
@[expose] def kroneckerSet {l : ℕ} (β : Fin l → ℂ) : Set (Fin l → ℂ) :=
  {z : Fin l → ℂ | (∀ i, z i ∈ unitCircle) ∧ multRelSet β ⊆ multRelSet z}

@[simp]
theorem mem_multRelSet {l : ℕ} {β : Fin l → ℂ} {k : Fin l → ℤ} :
    k ∈ multRelSet β ↔ ∏ i : Fin l, β i ^ k i = 1 :=
  Iff.rfl

@[simp]
theorem mem_kroneckerSet {l : ℕ} {β z : Fin l → ℂ} :
    z ∈ kroneckerSet β ↔ (∀ i, z i ∈ unitCircle) ∧ multRelSet β ⊆ multRelSet z :=
  Iff.rfl

/-! ### Limit shapes, safety margins, and invariants -/

/-- The Kuratowski limsup `{x ∈ ℝ^d | liminf_{n → ∞} d(x, Z_n) = 0}` using `Metric.infEDist`
so that `d(x, ∅) = ∞` (Definition `def-limit-shape`). -/
@[expose] def kuratowskiLimsup {d : ℕ} (Z : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Filter.liminf (fun n ↦ Metric.infEDist x (Z n)) Filter.atTop = 0}

/-- Membership in `kuratowskiLimsup Z` in terms of `Filter.liminf` of `Metric.infEDist`. -/
theorem mem_kuratowskiLimsup_liminf {d : ℕ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ kuratowskiLimsup Z ↔ Filter.liminf (fun n ↦ Metric.infEDist x (Z n)) Filter.atTop = 0 :=
  Iff.rfl

/-- A sequence `(Z_n)` *converges* in the Kuratowski sense if `kuratowskiLimsup Z` equals
`{x | lim_{n → ∞} d(x, Z_n) = 0}` (Definition `def-limit-shape`). -/
@[expose] def KuratowskiConverges {d : ℕ} (Z : ℕ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  kuratowskiLimsup Z =
    {x | Filter.Tendsto (fun n ↦ Metric.infEDist x (Z n)) Filter.atTop (𝓝 0)}

/-- `L` is the *limit shape* of `(Z_n)` (Definition `def-limit-shape`). -/
@[expose] def IsLimitShape {d : ℕ} (Z : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (L : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  KuratowskiConverges Z ∧ L = kuratowskiLimsup Z

/-- The best safety margin `μ₁` of `(M, S, T)` (Theorem `thm:main`). -/
@[expose] noncomputable def mu1 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (S T : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  sSup {ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧
    ∀ n : ℕ, Disjoint (matImage (M ^ n) (Metric.thickening r S)) T}

/-- The best asymptotic safety margin `μ₂` of `(M, S, T)` (Theorem `thm:main`). -/
@[expose] noncomputable def mu2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (S T : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  sSup {ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧
    ∀ᶠ n : ℕ in Filter.atTop, Disjoint (matImage (M ^ n) (Metric.thickening r S)) T}

/-- The geometric margin `μ₃ = sup {ε ≥ 0 | 𝒟 · B(S, ε) does not intersect L}`
(Section 4, corrected from the omitted negation on line 819 of `main.tex`). -/
@[expose] noncomputable def mu3 {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (S L : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  sSup {ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧
    Disjoint (matSetImage (rotClosure D) (Metric.thickening r S)) L}

/-- The literal expression on line 819 of `main.tex` (`sup {ε ≥ 0 | 𝒟 · B(S, ε) intersects L}`),
retained solely to state the source-note counterexample. -/
@[expose] noncomputable def mu3Literal {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (S L : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  sSup {ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧
    (matSetImage (rotClosure D) (Metric.thickening r S) ∩ L).Nonempty}

/-- The step-`n` safety margin `ε_n` (Section 4, line 891). -/
@[expose] noncomputable def stepMargin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (S T : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ≥0∞ :=
  sSup {ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧
    Disjoint (matImage (M ^ n) (Metric.thickening r S)) T}

/-- An invariant of `M` is a set `I` satisfying `M · I ⊆ I` (Section 5). -/
@[expose] def IsInvariant {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (I : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  matImage M I ⊆ I

/-- An invariant `I` of `M` *separates* `S` from `T` if `S ⊆ I` and `I ∩ T = ∅` (Section 5). -/
@[expose] def SeparatesInvariant {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (S T I : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsInvariant M I ∧ S ⊆ I ∧ Disjoint I T

end Papers.arxiv_2410_13053
