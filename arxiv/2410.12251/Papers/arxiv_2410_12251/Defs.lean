module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Order.Lattice.Nat

/-!
# Core definitions for NP-hardness of sparse and constant-support polynomial equivalence testing

This module defines the algebraic and complexity-theoretic carriers used throughout the
formalization of `arXiv:2410.12251` (*NP-hardness of testing equivalence to sparse polynomials and
to constant-support polynomials* by Omkar Baraskar, Agrim Dewan, Chandan Saha, and Pulkit Sinha):

- Sparsity (`polySparsity`), monomial and polynomial support (`monomialSupport`, `polySupport`,
  Definition 1.1, `Results.tex:66-68`), degree sets and degree separation (`degreeSet`,
  `DegreeSeparated`, `VarDegreeSeparated`, `Prem.tex:5-8`), and linear/affine forms.
- Linear, affine, and shift substitutions (`affineSubst`, `LinEquivPoly`, `AffineEquivPoly`,
  `ShiftEquivPoly`) and orbit complexities (`sparseOrbitComplexity`,
  `linearSparseOrbitComplexity`, `shiftSparseComplexity`).
- Sparse polynomial representations (`SparsePoly`), canonicality (`IsCanonicalSparseRep`),
  and unary- and binary-exponent Turing-machine encodings (`encSparsePolyUnary`,
  `encSparsePolyBinary`).
- The six computational problems (`ETsparseSet`, `HomogeneousETsparseSet`, `GapETsparse`,
  `HomogeneousGapETsparse`, `ETsupportSet`, `PromiseETsupport`, `SETsparseSet`, `GapSETsparse`,
  `Results.tex:3-100`) and minimization approximation (`IsMinApprox`, `Results.tex:54-60,119-121`).
- Normalized 3-CNF formulas (`Norm3CNF`, `Norm3Clause`) with distinct 3-variable clauses.
-/

public section

namespace Papers.arxiv_2410_12251

open MvPolynomial Turing.MultiTapeTM Cslib.Complexity

/-! ### Sparsity, support, and degree separation -/

section PolyMetrics

variable {σ R : Type*} [CommSemiring R]

/-- The **sparsity** $\mathcal{S}(f)$ of a multivariate polynomial `f`: the number of monomials
with nonzero coefficients (`Prem.tex:3`). -/
@[expose] noncomputable def polySparsity (f : MvPolynomial σ R) : ℕ :=
  f.support.card

/-- The **support** $\mathrm{Supp}(\mathbf{x}^{\boldsymbol{\alpha}})$ of a monomial exponent vector
`m`: the number of variables with nonzero exponent (Definition 1.1, `Results.tex:66-68`). -/
@[expose] noncomputable def monomialSupport (m : σ →₀ ℕ) : ℕ :=
  m.support.card

/-- The **support** $\mathrm{Supp}(f)$ of a polynomial `f`: the maximum support size over all
monomials of `f`, and `0` for the zero polynomial (Definition 1.1, `Results.tex:66-68`). -/
@[expose] noncomputable def polySupport (f : MvPolynomial σ R) : ℕ :=
  f.support.sup monomialSupport

/-- The **set of degrees** of a polynomial `f`: the distinct total degrees of all monomials
appearing with nonzero coefficient in `f` (`Prem.tex:8`). -/
@[expose] noncomputable def degreeSet (f : MvPolynomial σ R) : Finset ℕ :=
  f.support.image fun m => m.sum fun _ e => e

/-- Two polynomials `f` and `g` are **degree separated** if no monomial of `f` has the same total
degree as a monomial of `g` (`Prem.tex:5-7`). -/
@[expose] def DegreeSeparated (f g : MvPolynomial σ R) : Prop :=
  Disjoint (degreeSet f) (degreeSet g)

/-- The set of `x`-degrees of all monomials appearing with nonzero coefficient in `f`. -/
@[expose] noncomputable def varDegreeSet (x : σ) (f : MvPolynomial σ R) : Finset ℕ :=
  f.support.image fun m => m x

/-- Two polynomials `f` and `g` are **degree separated with respect to variable `x`** if no
monomial of `f` has the same `x`-degree as a monomial of `g` (`Prem.tex:5-7`). -/
@[expose] def VarDegreeSeparated (x : σ) (f g : MvPolynomial σ R) : Prop :=
  Disjoint (varDegreeSet x f) (varDegreeSet x g)

/-- A **linear form** is a homogeneous polynomial of total degree `1` (`Prem.tex:8`). -/
@[expose] def IsLinearForm (ℓ : MvPolynomial σ R) : Prop :=
  ℓ.IsHomogeneous 1

/-- An **affine form** is a polynomial of total degree at most `1` (`Prem.tex:8`). -/
@[expose] def IsAffineForm (h : MvPolynomial σ R) : Prop :=
  ∃ ℓ c₀, IsLinearForm ℓ ∧ h = ℓ + C c₀

/-- A **non-trivial affine form** $\ell + c_0$ has either at least two variables in its linear
part $\ell$ or a nonzero constant term $c_0 \ne 0$ (`Appendix.tex:189`, footnote). -/
@[expose] def IsNonTrivialAffineForm (h : MvPolynomial σ R) : Prop :=
  ∃ ℓ c₀, IsLinearForm ℓ ∧ h = ℓ + C c₀ ∧ (2 ≤ ℓ.vars.card ∨ c₀ ≠ 0)

theorem polySparsity_eq_card_support (f : MvPolynomial σ R) :
    polySparsity f = f.support.card := rfl

theorem monomialSupport_eq_card_support (m : σ →₀ ℕ) :
    monomialSupport m = m.support.card := rfl

theorem polySupport_eq_sup (f : MvPolynomial σ R) :
    polySupport f = f.support.sup monomialSupport := rfl

theorem degreeSet_eq_image (f : MvPolynomial σ R) :
    degreeSet f = f.support.image fun m => m.sum fun _ e => e := rfl

theorem degreeSeparated_iff_disjoint (f g : MvPolynomial σ R) :
    DegreeSeparated f g ↔ Disjoint (degreeSet f) (degreeSet g) := Iff.rfl

theorem isLinearForm_iff_isHomogeneous (ℓ : MvPolynomial σ R) :
    IsLinearForm ℓ ↔ ℓ.IsHomogeneous 1 := Iff.rfl

theorem polySparsity_add_of_disjoint_support {f g : MvPolynomial σ R}
    (hfg : Disjoint f.support g.support) :
    polySparsity (f + g) = polySparsity f + polySparsity g := by
  classical
  have hsupp : (f + g).support = f.support ∪ g.support := Finsupp.support_add_eq hfg
  rw [polySparsity_eq_card_support, hsupp, Finset.card_union_of_disjoint hfg]
  rfl

@[simp]
theorem polySparsity_zero : polySparsity (0 : MvPolynomial σ R) = 0 := by
  simp [polySparsity]

@[simp]
theorem polySparsity_C_of_ne_zero {a : R} (ha : a ≠ 0) :
    polySparsity (C a : MvPolynomial σ R) = 1 := by
  classical
  simp [polySparsity, MvPolynomial.support_C, ha]

@[simp]
theorem polySparsity_one [Nontrivial R] : polySparsity (1 : MvPolynomial σ R) = 1 := by
  classical
  simpa using polySparsity_C_of_ne_zero (σ := σ) (one_ne_zero (α := R))

@[simp]
theorem polySparsity_monomial_of_ne_zero (m : σ →₀ ℕ) {a : R} (ha : a ≠ 0) :
    polySparsity (monomial m a : MvPolynomial σ R) = 1 := by
  classical
  simp [polySparsity, MvPolynomial.support_monomial, ha]

theorem polySparsity_eq_zero_iff {f : MvPolynomial σ R} :
    polySparsity f = 0 ↔ f = 0 := by
  simp [polySparsity]

theorem polySparsity_pos_iff {f : MvPolynomial σ R} :
    0 < polySparsity f ↔ f ≠ 0 := by
  simp [polySparsity, Finset.card_pos]

@[simp]
theorem polySupport_zero : polySupport (0 : MvPolynomial σ R) = 0 := by
  simp [polySupport]

theorem monomialSupport_le_polySupport {f : MvPolynomial σ R} {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    monomialSupport m ≤ polySupport f :=
  Finset.le_sup (f := monomialSupport) hm

theorem polySupport_le_iff {f : MvPolynomial σ R} {k : ℕ} :
    polySupport f ≤ k ↔ ∀ m ∈ f.support, monomialSupport m ≤ k :=
  Finset.sup_le_iff

theorem polySupport_add_le (f g : MvPolynomial σ R) :
    polySupport (f + g) ≤ max (polySupport f) (polySupport g) := by
  classical
  rw [polySupport_le_iff]
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with hf | hg
  · exact (monomialSupport_le_polySupport hf).trans (le_max_left _ _)
  · exact (monomialSupport_le_polySupport hg).trans (le_max_right _ _)

theorem polySupport_add_eq_max_of_disjoint {f g : MvPolynomial σ R}
    (hfg : Disjoint f.support g.support) :
    polySupport (f + g) = max (polySupport f) (polySupport g) := by
  classical
  have hsupp : (f + g).support = f.support ∪ g.support := Finsupp.support_add_eq hfg
  simp only [polySupport, hsupp, Finset.sup_union]

theorem degreeSeparated_iff {f g : MvPolynomial σ R} :
    DegreeSeparated f g ↔
      ∀ m₁ ∈ f.support, ∀ m₂ ∈ g.support,
        (m₁.sum fun _ e => e) ≠ (m₂.sum fun _ e => e) := by
  simp only [DegreeSeparated, Finset.disjoint_left, degreeSet, Finset.mem_image]
  constructor
  · intro h m₁ hm₁ m₂ hm₂ heq
    exact h ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq.symm⟩
  · rintro h d ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
    exact h m₁ hm₁ m₂ hm₂ heq.symm

theorem varDegreeSeparated_iff {x : σ} {f g : MvPolynomial σ R} :
    VarDegreeSeparated x f g ↔ ∀ m₁ ∈ f.support, ∀ m₂ ∈ g.support, m₁ x ≠ m₂ x := by
  simp only [VarDegreeSeparated, Finset.disjoint_left, varDegreeSet, Finset.mem_image]
  constructor
  · intro h m₁ hm₁ m₂ hm₂ heq
    exact h ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq.symm⟩
  · rintro h d ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
    exact h m₁ hm₁ m₂ hm₂ heq.symm

theorem DegreeSeparated.symm {f g : MvPolynomial σ R} (h : DegreeSeparated f g) :
    DegreeSeparated g f :=
  Disjoint.symm h

theorem VarDegreeSeparated.symm {x : σ} {f g : MvPolynomial σ R} (h : VarDegreeSeparated x f g) :
    VarDegreeSeparated x g f :=
  Disjoint.symm h

theorem DegreeSeparated.disjoint_support {f g : MvPolynomial σ R} (h : DegreeSeparated f g) :
    Disjoint f.support g.support := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  exact degreeSeparated_iff.1 h m hm₁ m hm₂ rfl

theorem VarDegreeSeparated.disjoint_support {x : σ} {f g : MvPolynomial σ R}
    (h : VarDegreeSeparated x f g) : Disjoint f.support g.support := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  exact varDegreeSeparated_iff.1 h m hm₁ m hm₂ rfl

end PolyMetrics

/-! ### Linear, affine, and shift equivalence and orbit complexities -/

section Substitutions

variable {σ τ R : Type*} [CommSemiring R]

/-- The affine substitution $f(\mathbf{x}) \mapsto f(A\mathbf{x} + \mathbf{b})$, replacing each
variable $X_i$ by $\sum_j A_{i,j} X_j + b_i$. -/
@[expose] noncomputable def affineSubst [Fintype τ] (A : Matrix σ τ R) (b : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i => (∑ j, C (A i j) * X j) + C (b i)

@[simp]
theorem affineSubst_X [Fintype τ] (A : Matrix σ τ R) (b : σ → R) (i : σ) :
    affineSubst A b (X i) = (∑ j, C (A i j) * X j) + C (b i) :=
  aeval_X _ i

theorem affineSubst_eq_linearSubst_shift [Fintype τ] (A : Matrix σ τ R) (b : σ → R)
    (f : MvPolynomial σ R) :
    affineSubst A b f = linearSubst A (shift b f) := by
  rw [affineSubst, shift, comp_aeval_apply]
  refine congrArg (fun L => aeval L f) (funext fun i => ?_)
  simp [linearSubst]

theorem affineSubst_zero_eq_linearSubst [Fintype τ] (A : Matrix σ τ R) (f : MvPolynomial σ R) :
    affineSubst A 0 f = linearSubst A f := by
  rw [affineSubst, linearSubst]
  refine congrArg (fun L => aeval L f) (funext fun i => ?_)
  simp

theorem affineSubst_one_eq_shift [Fintype τ] [DecidableEq τ] (b : τ → R) (f : MvPolynomial τ R) :
    affineSubst (1 : Matrix τ τ R) b f = shift b f := by
  rw [affineSubst_eq_linearSubst_shift, linearSubst_one]

/-- Shift equivalence: `f = g(x + b)` for some translation vector `b` (`Results.tex:18`). -/
@[expose] def ShiftEquivPoly {n : ℕ} (f g : MvPolynomial (Fin n) R) : Prop :=
  ∃ b : Fin n → R, f = shift b g

/-- The **shift sparse-orbit complexity** of `f`: the minimum sparsity of `f(x + b)` over all
translation vectors `b` (`Results.tex:120`). -/
noncomputable def shiftSparseComplexity {n : ℕ} (f : MvPolynomial (Fin n) R) : ℕ :=
  sInf {k | ∃ b : Fin n → R, polySparsity (shift b f) ≤ k}

theorem shiftSparseComplexity_nonempty {n : ℕ} (f : MvPolynomial (Fin n) R) :
    {k | ∃ b : Fin n → R, polySparsity (shift b f) ≤ k}.Nonempty :=
  ⟨polySparsity f, 0, by
    have h0 : shift (0 : Fin n → R) f = f := by
      simpa [affineSubst_one_eq_shift] using
        (affineSubst_zero_eq_linearSubst (1 : Matrix (Fin n) (Fin n) R) f).trans (linearSubst_one f)
    rw [h0]⟩

theorem shiftSparseComplexity_le_iff {n : ℕ} {f : MvPolynomial (Fin n) R} {s : ℕ} :
    shiftSparseComplexity f ≤ s ↔
      ∃ b : Fin n → R, polySparsity (shift b f) ≤ s := by
  constructor
  · intro h
    obtain ⟨b, hle⟩ := Nat.sInf_mem (shiftSparseComplexity_nonempty f)
    exact ⟨b, hle.trans h⟩
  · intro h
    exact Nat.sInf_le h

theorem le_shiftSparseComplexity_iff {n : ℕ} {f : MvPolynomial (Fin n) R} {k : ℕ} :
    k ≤ shiftSparseComplexity f ↔ ∀ b : Fin n → R, k ≤ polySparsity (shift b f) := by
  constructor
  · intro h b
    exact h.trans (shiftSparseComplexity_le_iff.2 ⟨b, le_rfl⟩)
  · intro h
    exact le_csInf (shiftSparseComplexity_nonempty f) fun m ⟨b, hm⟩ => (h b).trans hm

end Substitutions

section RingSubstitutions

variable {R : Type*} [CommRing R]

/-- Linear equivalence $f \sim g$: `f = g(Ax)` for some invertible matrix `A` (`Prem.tex:3`). -/
@[expose] def LinEquivPoly {n : ℕ} (f g : MvPolynomial (Fin n) R) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) R, IsUnit A.det ∧ f = linearSubst A g

/-- Affine equivalence $f \sim g$: `f = g(Ax + b)` for some invertible matrix `A` and translation
vector `b` (`Intro.tex:2`). -/
@[expose] def AffineEquivPoly {n : ℕ} (f g : MvPolynomial (Fin n) R) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R), IsUnit A.det ∧ f = affineSubst A b g

/-- The **sparse-orbit complexity** of `f`: the minimum sparsity of `f(Ax + b)` over all
invertible matrices `A` and translation vectors `b` (`Intro.tex:39`). -/
noncomputable def sparseOrbitComplexity {n : ℕ} (f : MvPolynomial (Fin n) R) : ℕ :=
  sInf {k | ∃ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R),
    IsUnit A.det ∧ polySparsity (affineSubst A b f) ≤ k}

/-- The linear **sparse-orbit complexity** of `f`: the minimum sparsity of `f(Ax)` over all
invertible matrices `A`. -/
noncomputable def linearSparseOrbitComplexity {n : ℕ} (f : MvPolynomial (Fin n) R) : ℕ :=
  sInf {k | ∃ A : Matrix (Fin n) (Fin n) R, IsUnit A.det ∧ polySparsity (linearSubst A f) ≤ k}

theorem sparseOrbitComplexity_nonempty {n : ℕ} (f : MvPolynomial (Fin n) R) :
    {k | ∃ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R),
      IsUnit A.det ∧ polySparsity (affineSubst A b f) ≤ k}.Nonempty :=
  ⟨polySparsity f, 1, 0, by simp, by
    rw [affineSubst_zero_eq_linearSubst, linearSubst_one]⟩

theorem sparseOrbitComplexity_le_iff {n : ℕ} {f : MvPolynomial (Fin n) R} {s : ℕ} :
    sparseOrbitComplexity f ≤ s ↔
      ∃ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R),
        IsUnit A.det ∧ polySparsity (affineSubst A b f) ≤ s := by
  constructor
  · intro h
    obtain ⟨A, b, hA, hle⟩ := Nat.sInf_mem (sparseOrbitComplexity_nonempty f)
    exact ⟨A, b, hA, hle.trans h⟩
  · intro h
    exact Nat.sInf_le h

theorem le_sparseOrbitComplexity_iff {n : ℕ} {f : MvPolynomial (Fin n) R} {k : ℕ} :
    k ≤ sparseOrbitComplexity f ↔
      ∀ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R),
        IsUnit A.det → k ≤ polySparsity (affineSubst A b f) := by
  constructor
  · intro h A b hA
    exact h.trans (sparseOrbitComplexity_le_iff.2 ⟨A, b, hA, le_rfl⟩)
  · intro h
    exact le_csInf (sparseOrbitComplexity_nonempty f) fun m ⟨A, b, hA, hm⟩ => (h A b hA).trans hm

end RingSubstitutions

/-! ### Sparse polynomial representation and Turing-machine encodings -/

/-- A **sparse polynomial representation** over coefficient type `C`: a variable count `numVars`
together with a list of `(coeff, exps)` terms where each `exps` is a list of `(varIdx, exponent)`
pairs (`Intro.tex:26`). -/
@[ext]
structure SparsePoly (C : Type*) where
  /-- Number of variables of the polynomial. -/
  numVars : ℕ
  /-- List of `(coefficient, sparse exponent vector)` terms. -/
  terms : List (C × List (ℕ × ℕ))
  deriving DecidableEq, Repr

namespace SparsePoly

/-- Map the coefficients of a sparse polynomial representation along `g`. -/
@[expose] def map {C D : Type*} (g : C → D) (p : SparsePoly C) : SparsePoly D :=
  ⟨p.numVars, p.terms.map fun t => (g t.1, t.2)⟩

/-- Interpret a sparse exponent list `exps : List (ℕ × ℕ)` as a monomial in `Fin n →₀ ℕ`,
summing exponents of any repeated variable indices and ignoring indices `≥ n`. -/
noncomputable def expsToFinsupp (n : ℕ) (exps : List (ℕ × ℕ)) : Fin n →₀ ℕ :=
  (exps.map fun p => if h : p.1 < n then Finsupp.single ⟨p.1, h⟩ p.2 else 0).sum

/-- Interpret a single term `(c, exps)` as an `MvPolynomial (Fin n) R`. -/
noncomputable def termToMvPolynomial {C R : Type*} [CommSemiring R] (ι : C → R) (n : ℕ)
    (t : C × List (ℕ × ℕ)) : MvPolynomial (Fin n) R :=
  monomial (expsToFinsupp n t.2) (ι t.1)

/-- Interpret a sparse polynomial representation `p : SparsePoly C` as an element of
`MvPolynomial (Fin p.numVars) R` via the coefficient map `ι : C → R`. -/
noncomputable def toMvPolynomial {C R : Type*} [CommSemiring R] (ι : C → R)
    (p : SparsePoly C) : MvPolynomial (Fin p.numVars) R :=
  (p.terms.map (termToMvPolynomial ι p.numVars)).sum

theorem map_toMvPolynomial {Coeff D R : Type*} [CommSemiring R] (g : Coeff → D) (ι : D → R)
    (p : SparsePoly Coeff) :
    (p.map g).toMvPolynomial ι = p.toMvPolynomial (ι ∘ g) := by
  simp only [SparsePoly.map, toMvPolynomial, List.map_map]
  rfl

theorem expsToFinsupp_nil (n : ℕ) : expsToFinsupp n [] = 0 := by
  simp [expsToFinsupp]

theorem expsToFinsupp_cons (n : ℕ) (i e : ℕ) (rest : List (ℕ × ℕ)) :
    expsToFinsupp n ((i, e) :: rest) =
      (if h : i < n then Finsupp.single ⟨i, h⟩ e else 0) + expsToFinsupp n rest := by
  simp [expsToFinsupp]

theorem expsToFinsupp_append (n : ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    expsToFinsupp n (l₁ ++ l₂) = expsToFinsupp n l₁ + expsToFinsupp n l₂ := by
  simp [expsToFinsupp, List.map_append, List.sum_append]

theorem termToMvPolynomial_eq_C_mul_prod {Coeff R : Type*} [CommSemiring R] (ι : Coeff → R)
    (n : ℕ) (c : Coeff) (exps : List (ℕ × ℕ)) :
    termToMvPolynomial ι n (c, exps) =
      MvPolynomial.C (ι c) *
        (exps.map fun p => if h : p.1 < n then X ⟨p.1, h⟩ ^ p.2 else 1).prod := by
  rw [termToMvPolynomial, ← mul_one (ι c), ← C_mul_monomial, mul_one]
  congr 1
  induction exps with
  | nil => simp [expsToFinsupp]
  | cons p rest ih =>
    rw [expsToFinsupp_cons, List.map_cons, List.prod_cons, ← ih]
    split_ifs with h
    · rw [add_comm, MvPolynomial.monomial_add_single, mul_comm]
    · simp

theorem toMvPolynomial_nil {Coeff R : Type*} [CommSemiring R] (ι : Coeff → R) (n : ℕ) :
    (⟨n, []⟩ : SparsePoly Coeff).toMvPolynomial ι = 0 := by
  simp [toMvPolynomial]

theorem toMvPolynomial_cons {Coeff R : Type*} [CommSemiring R] (ι : Coeff → R) (n : ℕ)
    (t : Coeff × List (ℕ × ℕ)) (rest : List (Coeff × List (ℕ × ℕ))) :
    (⟨n, t :: rest⟩ : SparsePoly Coeff).toMvPolynomial ι =
      termToMvPolynomial ι n t + (⟨n, rest⟩ : SparsePoly Coeff).toMvPolynomial ι := by
  simp [toMvPolynomial]

theorem termToMvPolynomial_eq_monomial {Coeff R : Type*} [CommSemiring R] (ι : Coeff → R) (n : ℕ)
    (t : Coeff × List (ℕ × ℕ)) :
    termToMvPolynomial ι n t = monomial (expsToFinsupp n t.2) (ι t.1) := by rfl

theorem toMvPolynomial_append {Coeff R : Type*} [CommSemiring R] (ι : Coeff → R) (n : ℕ)
    (t₁ t₂ : List (Coeff × List (ℕ × ℕ))) :
    (⟨n, t₁ ++ t₂⟩ : SparsePoly Coeff).toMvPolynomial ι =
      (⟨n, t₁⟩ : SparsePoly Coeff).toMvPolynomial ι +
        (⟨n, t₂⟩ : SparsePoly Coeff).toMvPolynomial ι := by
  simp [toMvPolynomial, List.map_append, List.sum_append]

/-- Predicate asserting that `p : SparsePoly Coeff` is a **canonical sparse representation** over
`R`: every term has a nonzero coefficient in `R`, every exponent entry has a valid variable index
and positive exponent in strictly increasing order, and all terms have pairwise distinct
monomials. -/
def IsCanonicalSparseRep {Coeff : Type*} (R : Type*) [CommSemiring R] (ι : Coeff → R)
    (p : SparsePoly Coeff) : Prop :=
  (∀ t ∈ p.terms, ι t.1 ≠ 0 ∧
    (∀ e ∈ t.2, e.1 < p.numVars ∧ 0 < e.2) ∧
    (t.2.map Prod.fst).Pairwise (· < ·)) ∧
  (p.terms.map fun t => expsToFinsupp p.numVars t.2).Nodup

theorem isCanonicalSparseRep_iff {Coeff : Type*} (R : Type*) [CommSemiring R] (ι : Coeff → R)
    (p : SparsePoly Coeff) :
    p.IsCanonicalSparseRep R ι ↔
      (∀ t ∈ p.terms, ι t.1 ≠ 0 ∧
        (∀ e ∈ t.2, e.1 < p.numVars ∧ 0 < e.2) ∧
        (t.2.map Prod.fst).Pairwise (· < ·)) ∧
      (p.terms.map fun t => expsToFinsupp p.numVars t.2).Nodup := by rfl

theorem IsCanonicalSparseRep.card_support_eq_length {Coeff R : Type*} [CommSemiring R]
    {ι : Coeff → R} {p : SparsePoly Coeff} (hp : p.IsCanonicalSparseRep R ι) :
    polySparsity (p.toMvPolynomial ι) = p.terms.length := by
  classical
  rcases p with ⟨n, terms⟩
  obtain ⟨hterms, hnodup⟩ := hp
  induction terms with
  | nil => simp [toMvPolynomial, polySparsity]
  | cons t rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have ht : ι t.1 ≠ 0 := (hterms t (by simp)).1
    have hdisj : Disjoint (termToMvPolynomial ι n t).support
        ((⟨n, rest⟩ : SparsePoly Coeff).toMvPolynomial ι).support := by
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      have hm_eq : m = expsToFinsupp n t.2 := by
        simpa [termToMvPolynomial, MvPolynomial.support_monomial, ht] using hm₁
      have hmem_rest : m ∈ (rest.map fun u => expsToFinsupp n u.2) := by
        clear ih hnodup ht hm_eq hm₁ hterms
        induction rest with
        | nil => simp [toMvPolynomial] at hm₂
        | cons u us ihu =>
          simp only [toMvPolynomial, List.map_cons, List.sum_cons] at hm₂
          rw [List.map_cons, List.mem_cons]
          rcases Finset.mem_union.1 (MvPolynomial.support_add hm₂) with h1 | h2
          · exact Or.inl (Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset h1))
          · exact Or.inr (ihu h2)
      exact hnodup.1 (hm_eq ▸ hmem_rest)
    have hsum : (⟨n, t :: rest⟩ : SparsePoly Coeff).toMvPolynomial ι =
        termToMvPolynomial ι n t + (⟨n, rest⟩ : SparsePoly Coeff).toMvPolynomial ι := by
      simp [toMvPolynomial]
    have hsupp : (termToMvPolynomial ι n t +
        (⟨n, rest⟩ : SparsePoly Coeff).toMvPolynomial ι).support =
        (termToMvPolynomial ι n t).support ∪
          ((⟨n, rest⟩ : SparsePoly Coeff).toMvPolynomial ι).support :=
      Finsupp.support_add_eq hdisj
    rw [hsum, polySparsity, hsupp, Finset.card_union_of_disjoint hdisj]
    have h1 : (termToMvPolynomial ι n t).support.card = 1 := by
      simp [termToMvPolynomial, MvPolynomial.support_monomial, ht]
    have h2 : polySparsity ((⟨n, rest⟩ : SparsePoly Coeff).toMvPolynomial ι) = rest.length :=
      ih (fun u hu => hterms u (List.mem_cons_of_mem _ hu)) hnodup.2
    simp only [polySparsity] at h2
    rw [h1, h2, List.length_cons]
    omega

end SparsePoly

/-- Unary-exponent encoding of a sparse polynomial with coefficients encoded by `eC`:
`numVars` in unary, each term as `(coeff, [(varIdx, exp)])` with indices and exponents in unary
(`Intro.tex:26`). -/
enc_structure encSparsePolyUnary (C : Type) (eC : C ↪ List Bool) : SparsePoly C where
  numVars : encUnary,
  terms : (encList (encPair eC (encList (encPair encUnary encUnary))))

/-- Binary-exponent encoding of a sparse polynomial with coefficients encoded by `eC`:
`numVars` and variable indices in unary, exponents in binary `encNat` (Remark after Theorem 3,
`Results.tex:86`). -/
enc_structure encSparsePolyBinary (C : Type) (eC : C ↪ List Bool) : SparsePoly C where
  numVars : encUnary,
  terms : (encList (encPair eC (encList (encPair encUnary encNat))))

/-- Standard unary-exponent encoding for integer-coefficient sparse polynomials. -/
abbrev encIntSparsePolyUnary : SparsePoly ℤ ↪ List Bool :=
  encSparsePolyUnary ℤ encIntBin

/-- Standard binary-exponent encoding for integer-coefficient sparse polynomials. -/
abbrev encIntSparsePolyBinary : SparsePoly ℤ ↪ List Bool :=
  encSparsePolyBinary ℤ encIntBin

/-- Standard encoding of a sparse-polynomial decision instance `(f, s)` with unary exponents and
binary target sparsity `s`. -/
abbrev encPolyNatUnary (C : Type) (eC : C ↪ List Bool) : SparsePoly C × ℕ ↪ List Bool :=
  encPair (encSparsePolyUnary C eC) encNat

/-- Standard encoding of a sparse-polynomial decision instance `(f, σ)` with binary exponents and
binary target parameter `σ`. -/
abbrev encPolyNatBinary (C : Type) (eC : C ↪ List Bool) : SparsePoly C × ℕ ↪ List Bool :=
  encPair (encSparsePolyBinary C eC) encNat

/-! ### The six computational problems (`Results.tex`) -/

section Problems

variable {C : Type*} (R : Type*) [CommRing R] (ι : C → R)

/-- **Problem 1.1 ($\mathrm{ETsparse}$, `Results.tex:3-5`)**: given a polynomial `f` in sparse
representation and an integer `s`, decide whether there exist $A \in \mathrm{GL}(n, R)$ and
$\mathbf{b} \in R^n$ such that $f(A\mathbf{x} + \mathbf{b})$ is $s$-sparse. -/
def ETsparseSet : Set (SparsePoly C × ℕ) :=
  {x | ∃ (A : Matrix (Fin x.1.numVars) (Fin x.1.numVars) R) (b : Fin x.1.numVars → R),
    IsUnit A.det ∧ polySparsity (affineSubst A b (x.1.toMvPolynomial ι)) ≤ x.2}

/-- **Homogeneous $\mathrm{ETsparse}$ (Theorem 1(2), `Results.tex:10`)**: $\mathrm{ETsparse}$
restricted to homogeneous input polynomials `f`. -/
def HomogeneousETsparseSet : Set (SparsePoly C × ℕ) :=
  {x | (∃ d, (x.1.toMvPolynomial ι).IsHomogeneous d) ∧ x ∈ ETsparseSet R ι}

/-- **Problem 1.2 ($s^{1/3 - \varepsilon}\text{-gap-}\mathrm{ETsparse}$, `Results.tex:25-31`)**:
promise problem separating polynomials of sparse-orbit complexity $\le s_0$ from those of
sparse-orbit complexity $\ge \mathcal{S}(f)^{1/3 - \varepsilon} \cdot s_0$. -/
noncomputable def GapETsparse (ε : ℝ) : PromiseProblem (SparsePoly C × ℕ) :=
  PromiseProblem.gapMin
    (fun x => (sparseOrbitComplexity (x.1.toMvPolynomial ι) : ℝ))
    (fun x => (x.2 : ℝ))
    (fun x => ((polySparsity (x.1.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ))

/-- **Homogeneous $s^{1/3 - \varepsilon}\text{-gap-}\mathrm{ETsparse}$ (Theorem 2(2),
`Results.tex:41`)**: `GapETsparse` restricted to homogeneous input polynomials. -/
noncomputable def HomogeneousGapETsparse (ε : ℝ) : PromiseProblem (SparsePoly C × ℕ) :=
  (GapETsparse R ι ε).restrict {x | ∃ d, (x.1.toMvPolynomial ι).IsHomogeneous d}

/-- **Problem 1.3 ($\mathrm{ETsupport}$, `Results.tex:70-72`)**: given a polynomial `f` in sparse
representation and an integer $\sigma$, decide whether there exists $A \in \mathrm{GL}(n, R)$ such
that $\mathrm{Supp}(f(A\mathbf{x})) \le \sigma$. -/
def ETsupportSet : Set (SparsePoly C × ℕ) :=
  {x | ∃ A : Matrix (Fin x.1.numVars) (Fin x.1.numVars) R,
    IsUnit A.det ∧ polySupport (linearSubst A (x.1.toMvPolynomial ι)) ≤ x.2}

/-- **Problem 1.4 ($(\sigma+1)\text{-to-}\sigma\ \mathrm{ETsupport}$, `Results.tex:73-75`)**:
promise problem on input polynomials with support $\sigma + 1$, deciding whether there exists
$A \in \mathrm{GL}(n, R)$ with $\mathrm{Supp}(f(A\mathbf{x})) \le \sigma$. -/
def PromiseETsupport (σ : ℕ) : PromiseProblem (SparsePoly C) :=
  (PromiseProblem.ofSet {p | (p, σ) ∈ ETsupportSet R ι}).restrict
    {p | polySupport (p.toMvPolynomial ι) = σ + 1}

/-- **Problem 1.5 ($\mathrm{SETsparse}$, `Results.tex:90-92`)**: given a polynomial `f` in sparse
representation and an integer `s`, decide whether there exists a translation vector
$\mathbf{b} \in R^n$ such that $f(\mathbf{x} + \mathbf{b})$ is $s$-sparse. -/
def SETsparseSet : Set (SparsePoly C × ℕ) :=
  {x | ∃ b : Fin x.1.numVars → R,
    polySparsity (shift b (x.1.toMvPolynomial ι)) ≤ x.2}

/-- **Problem 1.6 ($s^{1/3 - \varepsilon}\text{-gap-}\mathrm{SETsparse}$, `Results.tex:94-100`)**:
promise problem separating polynomials of shift sparse-orbit complexity $\le s_0$ from those of
shift sparse-orbit complexity $\ge \mathcal{S}(f)^{1/3 - \varepsilon} \cdot s_0$. -/
noncomputable def GapSETsparse (ε : ℝ) : PromiseProblem (SparsePoly C × ℕ) :=
  PromiseProblem.gapMin
    (fun x => (shiftSparseComplexity (x.1.toMvPolynomial ι) : ℝ))
    (fun x => (x.2 : ℝ))
    (fun x => ((polySparsity (x.1.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ))

theorem mem_ETsparseSet_iff {x : SparsePoly C × ℕ} :
    x ∈ ETsparseSet R ι ↔ sparseOrbitComplexity (x.1.toMvPolynomial ι) ≤ x.2 :=
  sparseOrbitComplexity_le_iff.symm

theorem mem_HomogeneousETsparseSet_iff {x : SparsePoly C × ℕ} :
    x ∈ HomogeneousETsparseSet R ι ↔
      (∃ d, (x.1.toMvPolynomial ι).IsHomogeneous d) ∧ x ∈ ETsparseSet R ι := by rfl

theorem mem_ETsupportSet_iff {x : SparsePoly C × ℕ} :
    x ∈ ETsupportSet R ι ↔
      ∃ A : Matrix (Fin x.1.numVars) (Fin x.1.numVars) R,
        IsUnit A.det ∧ polySupport (linearSubst A (x.1.toMvPolynomial ι)) ≤ x.2 := by rfl

theorem mem_SETsparseSet_iff {x : SparsePoly C × ℕ} :
    x ∈ SETsparseSet R ι ↔ shiftSparseComplexity (x.1.toMvPolynomial ι) ≤ x.2 :=
  shiftSparseComplexity_le_iff.symm

theorem mem_GapETsparse_yes_iff {ε : ℝ} {x : SparsePoly C × ℕ} :
    x ∈ (GapETsparse R ι ε).yes ↔
      (sparseOrbitComplexity (x.1.toMvPolynomial ι) : ℝ) ≤ (x.2 : ℝ) := by rfl

theorem mem_GapETsparse_no_iff {ε : ℝ} {x : SparsePoly C × ℕ} :
    x ∈ (GapETsparse R ι ε).no ↔
      ((polySparsity (x.1.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ) ≤
          (sparseOrbitComplexity (x.1.toMvPolynomial ι) : ℝ) ∧
        (x.2 : ℝ) <
          ((polySparsity (x.1.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ) := by rfl

theorem mem_HomogeneousGapETsparse_yes_iff {ε : ℝ} {x : SparsePoly C × ℕ} :
    x ∈ (HomogeneousGapETsparse R ι ε).yes ↔
      x ∈ (GapETsparse R ι ε).yes ∧ ∃ d, (x.1.toMvPolynomial ι).IsHomogeneous d := by rfl

theorem mem_HomogeneousGapETsparse_no_iff {ε : ℝ} {x : SparsePoly C × ℕ} :
    x ∈ (HomogeneousGapETsparse R ι ε).no ↔
      x ∈ (GapETsparse R ι ε).no ∧ ∃ d, (x.1.toMvPolynomial ι).IsHomogeneous d := by rfl

theorem mem_PromiseETsupport_yes_iff {σ : ℕ} {p : SparsePoly C} :
    p ∈ (PromiseETsupport R ι σ).yes ↔
      (p, σ) ∈ ETsupportSet R ι ∧ polySupport (p.toMvPolynomial ι) = σ + 1 := by rfl

theorem mem_PromiseETsupport_no_iff {σ : ℕ} {p : SparsePoly C} :
    p ∈ (PromiseETsupport R ι σ).no ↔
      (p, σ) ∉ ETsupportSet R ι ∧ polySupport (p.toMvPolynomial ι) = σ + 1 := by rfl

theorem mem_GapSETsparse_yes_iff {ε : ℝ} {x : SparsePoly C × ℕ} :
    x ∈ (GapSETsparse R ι ε).yes ↔
      (shiftSparseComplexity (x.1.toMvPolynomial ι) : ℝ) ≤ (x.2 : ℝ) := by rfl

theorem mem_GapSETsparse_no_iff {ε : ℝ} {x : SparsePoly C × ℕ} :
    x ∈ (GapSETsparse R ι ε).no ↔
      ((polySparsity (x.1.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ) ≤
          (shiftSparseComplexity (x.1.toMvPolynomial ι) : ℝ) ∧
        (x.2 : ℝ) <
          ((polySparsity (x.1.toMvPolynomial ι) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ) := by rfl

/-- `alg` is a `factor`-factor approximation algorithm for a minimization objective `opt`: on every
instance `x`, `opt x ≤ alg x ≤ factor x * opt x`. -/
def IsMinApprox {α : Type*} (opt : α → ℕ) (factor : α → ℝ) (alg : α → ℕ) : Prop :=
  ∀ x, (opt x : ℝ) ≤ (alg x : ℝ) ∧ (alg x : ℝ) ≤ factor x * (opt x : ℝ)

theorem isMinApprox_iff {α : Type*} {opt : α → ℕ} {factor : α → ℝ} {alg : α → ℕ} :
    IsMinApprox opt factor alg ↔
      ∀ x, (opt x : ℝ) ≤ (alg x : ℝ) ∧ (alg x : ℝ) ≤ factor x * (opt x : ℝ) := by rfl

end Problems

/-! ### Normalized 3-CNF formulas -/

/-- A normalized 3-CNF clause: three literals `(v₁, a₁), (v₂, a₂), (v₃, a₃)` where `a = false`
means $x_v$ (uncomplemented, $a_{k,j} = 0$) and `a = true` means $\neg x_v$ (complemented,
$a_{k,j} = 1$), so an assignment `u : ℕ → Bool` satisfies the literal iff `u v ≠ a`
(`ETSparse_NPhard.tex:8`). -/
@[ext]
structure Norm3Clause where
  /-- First literal `(variable index, complement bit)`. -/
  l1 : ℕ × Bool
  /-- Second literal `(variable index, complement bit)`. -/
  l2 : ℕ × Bool
  /-- Third literal `(variable index, complement bit)`. -/
  l3 : ℕ × Bool
  deriving DecidableEq, Repr

/-- Encoding of a `Norm3Clause` with unary variable indices. -/
enc_structure encNorm3Clause : Norm3Clause where
  l1 : (encPair encUnary encBool),
  l2 : (encPair encUnary encBool),
  l3 : (encPair encUnary encBool)

/-- A normalized 3-CNF formula with `numVars` variables indexed `0, ..., numVars - 1` and clause
list `clauses`. -/
@[ext]
structure Norm3CNF where
  /-- Number of variables $n$. -/
  numVars : ℕ
  /-- List of 3-clauses of length $m$. -/
  clauses : List Norm3Clause
  deriving DecidableEq, Repr

/-- Encoding of a `Norm3CNF` with unary variable count and unary variable indices. -/
enc_structure encNorm3CNF : Norm3CNF where
  numVars : encUnary,
  clauses : (encList encNorm3Clause)

namespace Norm3Clause

/-- The three literals of a normalized 3-clause as a list of length 3. -/
@[expose] def toList (c : Norm3Clause) : List (ℕ × Bool) :=
  [c.l1, c.l2, c.l3]

/-- Satisfaction of a normalized 3-clause under an assignment `u : Fin n → Bool`: at least one
literal `(j, a)` has `u j ≠ a` (`ETSparse_NPhard.tex:8`, $x_j \oplus a_{k,j} = 1$). -/
@[expose] def eval {n : ℕ} (u : Fin n → Bool) (c : Norm3Clause) : Prop :=
  (∃ h : c.l1.1 < n, u ⟨c.l1.1, h⟩ ≠ c.l1.2) ∨
  (∃ h : c.l2.1 < n, u ⟨c.l2.1, h⟩ ≠ c.l2.2) ∨
  (∃ h : c.l3.1 < n, u ⟨c.l3.1, h⟩ ≠ c.l3.2)

/-- Well-formedness of a normalized 3-clause over `n` variables: strictly increasing variable
indices below `n`. -/
@[expose] def WellFormed (n : ℕ) (c : Norm3Clause) : Prop :=
  c.l1.1 < c.l2.1 ∧ c.l2.1 < c.l3.1 ∧ c.l3.1 < n

/-- All three literals in the clause are complemented (`a = true`). -/
@[expose] def AllComplemented (c : Norm3Clause) : Prop :=
  c.l1.2 = true ∧ c.l2.2 = true ∧ c.l3.2 = true

theorem eval_iff {n : ℕ} (u : Fin n → Bool) (c : Norm3Clause) :
    c.eval u ↔
      (∃ h : c.l1.1 < n, u ⟨c.l1.1, h⟩ ≠ c.l1.2) ∨
      (∃ h : c.l2.1 < n, u ⟨c.l2.1, h⟩ ≠ c.l2.2) ∨
      (∃ h : c.l3.1 < n, u ⟨c.l3.1, h⟩ ≠ c.l3.2) := Iff.rfl

theorem wellFormed_iff (n : ℕ) (c : Norm3Clause) :
    c.WellFormed n ↔ c.l1.1 < c.l2.1 ∧ c.l2.1 < c.l3.1 ∧ c.l3.1 < n := Iff.rfl

theorem allComplemented_iff (c : Norm3Clause) :
    c.AllComplemented ↔ c.l1.2 = true ∧ c.l2.2 = true ∧ c.l3.2 = true := Iff.rfl

end Norm3Clause

namespace Norm3CNF

/-- Evaluation of a normalized 3-CNF formula under an assignment `u : Fin ψ.numVars → Bool`. -/
@[expose] def eval (ψ : Norm3CNF) (u : Fin ψ.numVars → Bool) : Prop :=
  ∀ c ∈ ψ.clauses, c.eval u

/-- Satisfiability of a normalized 3-CNF formula. -/
@[expose] def Satisfiable (ψ : Norm3CNF) : Prop :=
  ∃ u : Fin ψ.numVars → Bool, ψ.eval u

/-- Structural well-formedness of a normalized 3-CNF formula with at least `minVars` variables,
at least one clause, pairwise distinct strictly-sorted 3-variable clauses, and all three literals
of the first clause complemented. -/
@[expose] def WellFormed (minVars : ℕ) (ψ : Norm3CNF) : Prop :=
  minVars ≤ ψ.numVars ∧
  0 < ψ.clauses.length ∧
  (∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) ∧
  ψ.clauses.Nodup ∧
  ∃ c₀ rest, ψ.clauses = c₀ :: rest ∧ c₀.AllComplemented

theorem eval_iff (ψ : Norm3CNF) (u : Fin ψ.numVars → Bool) :
    ψ.eval u ↔ ∀ c ∈ ψ.clauses, c.eval u := Iff.rfl

theorem satisfiable_iff (ψ : Norm3CNF) :
    ψ.Satisfiable ↔ ∃ u : Fin ψ.numVars → Bool, ψ.eval u := Iff.rfl

theorem wellFormed_iff (minVars : ℕ) (ψ : Norm3CNF) :
    ψ.WellFormed minVars ↔
      minVars ≤ ψ.numVars ∧
      0 < ψ.clauses.length ∧
      (∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) ∧
      ψ.clauses.Nodup ∧
      ∃ c₀ rest, ψ.clauses = c₀ :: rest ∧ c₀.AllComplemented := Iff.rfl

theorem WellFormed.mono {k₁ k₂ : ℕ} {ψ : Norm3CNF} (h : k₁ ≤ k₂) (hψ : ψ.WellFormed k₂) :
    ψ.WellFormed k₁ :=
  ⟨h.trans hψ.1, hψ.2⟩

end Norm3CNF

end Papers.arxiv_2410_12251
