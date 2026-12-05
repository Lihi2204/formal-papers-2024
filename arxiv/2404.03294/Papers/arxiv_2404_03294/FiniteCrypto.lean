module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Otero Sánchez, Daniel Camazón, Juan
   Antonio López Ramos, "On the solutions of linear systems over additively idempotent
   semirings", arXiv:2404.03294 (v1), https://arxiv.org/abs/2404.03294. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Papers.arxiv_2404_03294.Semirings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite Additively Idempotent Semirings and the Maze–Monico–Rosenthal Attack

This module formalizes Section 4 and the general cryptographic attack theory of Subsection 4.1 of
*On the solutions of linear systems over additively idempotent semirings* (`arXiv:2404.03294v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Finite additively idempotent semirings**: `wFinset`, `zero_mem_wFinset`, `wFinset_nonempty`,
  `add_mem_wSet`, `finiteMaxCandidate`, `addLE_finiteMaxCandidate`,
  `finiteMaxCandidate_mem_wSet`, `finiteMaxCandidate_isMax`,
  `finite_semiring_maximal_solution_repaired`, `finite_semiring_compatible_iff`.
- **Maze–Monico–Rosenthal key exchange and linear attack**: `scalar_center_commute`,
  `centerPolyEval`, `centerSubalgebra`, `rosenthal_shared_key_eq`, `IsRosenthalSolution`,
  `bilinearTerm`, `exists_rosenthalSolution_iff_exists_bilinearSum`, `bilinearBasisMatrix`,
  `flattenMatrix`, `vecMul_bilinearBasisMatrix_iff`, `attackPolyEval`,
  `attackPolyEval_rect_factor`, `rosenthal_key_recovery`.

## Source correspondence

- Source file: `Fuzzy.tex` (Section 4, lines 655–687, and
  Subsection 4.1, lines 689–735).
- Section 4 main theorem (with compatibility hypothesis): `wFinset`, `finiteMaxCandidate`,
  `addLE_finiteMaxCandidate`, `finiteMaxCandidate_mem_wSet`, `finiteMaxCandidate_isMax`,
  `finite_semiring_maximal_solution_repaired`, `finite_semiring_compatible_iff`.
- Protocol and shared key identity (`Fuzzy.tex:693–695`): `centerPolyEval`,
  `centerSubalgebra`, `rosenthal_shared_key_eq`.
- Cryptographic attack problem (`Problem \ref{problem}`, `Fuzzy.tex:699–701`):
  `IsRosenthalSolution`.
- Bilinear expansion (`Fuzzy.tex:706–711`): `bilinearTerm`,
  `exists_rosenthalSolution_iff_exists_bilinearSum`.
- Linear system over the center/semiring (`Equation \ref{sistema}`, `Fuzzy.tex:721–723`):
  `bilinearBasisMatrix`, `flattenMatrix`, `vecMul_bilinearBasisMatrix_iff`.
- Attack polynomial and shared-key recovery (`Equation \ref{sharedkey}`, `Fuzzy.tex:725–735`):
  `attackPolyEval`, `attackPolyEval_rect_factor`, `rosenthal_key_recovery`.
-/

public section

namespace Papers.arxiv_2404_03294

open scoped Matrix Polynomial

/-! ### Finite Additively Idempotent Semirings -/

section FiniteAddIdempotent

section FinsetDefs

variable {ι κ R : Type*} [Semiring R] [Fintype R]

/-- The finite upper set `W_i = { x ∈ R | x * A_i + Y = Y }` of candidate `i`-th coordinates
for solutions of the linear system `X ᵥ* A = Y` over a finite additively idempotent semiring. -/
noncomputable def wFinset (A : Matrix ι κ R) (Y : κ → R) (i : ι) : Finset R :=
  @Finset.filter R (fun x ↦ (fun j ↦ x * A i j) + Y = Y) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `wFinset`. -/
theorem wFinset_def (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    wFinset A Y i =
      @Finset.filter R (fun x ↦ (fun j ↦ x * A i j) + Y = Y) (Classical.decPred _)
        Finset.univ := by
  rfl

/-- Membership in `wFinset A Y i` coincides with membership in `wSet A Y i`. -/
@[simp, grind =]
theorem mem_wFinset_iff {A : Matrix ι κ R} {Y : κ → R} {i : ι} {x : R} :
    x ∈ wFinset A Y i ↔ x ∈ wSet A Y i := by
  rw [wFinset_def, @Finset.mem_filter R _ (Classical.decPred _) Finset.univ, mem_wSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩

/-- Candidate maximal coordinate `C_i = ∑ x ∈ wFinset A Y i, x`. -/
noncomputable def finiteMaxCandidate (A : Matrix ι κ R) (Y : κ → R) (i : ι) : R :=
  ∑ x ∈ wFinset A Y i, x

/-- Definitional unfolding of `finiteMaxCandidate`. -/
theorem finiteMaxCandidate_def (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    finiteMaxCandidate A Y i = ∑ x ∈ wFinset A Y i, x := by
  rfl

/-- Coordinate characterization of `finiteMaxCandidate`. -/
@[simp, grind =]
theorem finiteMaxCandidate_apply (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    finiteMaxCandidate A Y i = ∑ x ∈ wFinset A Y i, x := by
  rfl

end FinsetDefs

section WSetProps

variable {ι κ R : Type*} [Semiring R]

/-- `0` always belongs to `wSet A Y i` since `0 * A_i + Y = Y`. -/
theorem zero_mem_wSet (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    (0 : R) ∈ wSet A Y i := by
  rw [mem_wSet_iff]
  ext j
  simp only [Pi.add_apply, zero_mul, zero_add]

/-- Each row upper set `wSet A Y i` is closed under addition. -/
theorem add_mem_wSet {A : Matrix ι κ R} {Y : κ → R} {i : ι} {a b : R}
    (ha : a ∈ wSet A Y i) (hb : b ∈ wSet A Y i) :
    a + b ∈ wSet A Y i := by
  rw [mem_wSet_iff] at ha hb ⊢
  ext j
  have haj : a * A i j + Y j = Y j := congrFun ha j
  have hbj : b * A i j + Y j = Y j := congrFun hb j
  calc
    (a + b) * A i j + Y j = a * A i j + (b * A i j + Y j) := by
      rw [right_distrib, add_assoc]
    _ = Y j := by rw [hbj, haj]

end WSetProps

section FiniteMaxProps

variable {ι κ R : Type*} [Semiring R] [Fintype R]

/-- `0` always belongs to `wFinset A Y i`. -/
theorem zero_mem_wFinset (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    (0 : R) ∈ wFinset A Y i :=
  mem_wFinset_iff.mpr (zero_mem_wSet A Y i)

/-- Every `wFinset A Y i` is nonempty because it contains `0`. -/
theorem wFinset_nonempty (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    (wFinset A Y i).Nonempty :=
  ⟨0, zero_mem_wFinset A Y i⟩

/-- By additive closure of `wSet A Y i`, the sum `finiteMaxCandidate A Y i` belongs to
`wSet A Y i`. -/
theorem finiteMaxCandidate_mem_wSet (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    finiteMaxCandidate A Y i ∈ wSet A Y i := by
  rw [finiteMaxCandidate_apply]
  exact Finset.sum_induction id (fun x ↦ x ∈ wSet A Y i)
    (fun _ _ ha hb ↦ add_mem_wSet ha hb) (zero_mem_wSet A Y i)
    (fun x hx ↦ mem_wFinset_iff.mp hx)

end FiniteMaxProps

section FiniteMaxIdemp

variable {ι κ R : Type*} [Semiring R] [IsAddIdempotent R] [Fintype R]

/-- Every element `h ∈ wFinset A Y i` satisfies `addLE h (finiteMaxCandidate A Y i)` by
splitting out `h` via `Finset.add_sum_erase` and absorbing `h + h = h`. -/
theorem addLE_finiteMaxCandidate {A : Matrix ι κ R} {Y : κ → R} {i : ι}
    {h : R} (hh : h ∈ wFinset A Y i) :
    addLE h (finiteMaxCandidate A Y i) := by
  classical
  rw [addLE_iff, finiteMaxCandidate_apply, add_comm]
  have hsplit : h + ∑ x ∈ (wFinset A Y i).erase h, x = ∑ x ∈ wFinset A Y i, x :=
    Finset.add_sum_erase (wFinset A Y i) id hh
  rw [← hsplit, add_comm h (∑ x ∈ (wFinset A Y i).erase h, x), add_self_right, add_comm]

/-- `finiteMaxCandidate A Y i` is the maximum of `wSet A Y i` with respect to `addLE`. -/
theorem finiteMaxCandidate_isMax (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    finiteMaxCandidate A Y i ∈ wSet A Y i ∧
      ∀ x ∈ wSet A Y i, addLE x (finiteMaxCandidate A Y i) :=
  ⟨finiteMaxCandidate_mem_wSet A Y i,
    fun _ hx ↦ addLE_finiteMaxCandidate (mem_wFinset_iff.mpr hx)⟩

/-- **Repaired finite-semiring maximal-solution theorem** (Section 4 of `Fuzzy.tex`):
over any finite additively idempotent semiring, if `X ᵥ* A = Y` is compatible (admits at least
one solution), then `finiteMaxCandidate A Y` is its maximal solution. -/
theorem finite_semiring_maximal_solution_repaired [Fintype ι]
    (A : Matrix ι κ R) (Y : κ → R) (hsol : ∃ X : ι → R, X ᵥ* A = Y) :
    IsUnitalMaximalSolution A Y (finiteMaxCandidate A Y) :=
  unital_solucion_sistema_general (fun i ↦ finiteMaxCandidate_isMax A Y i) hsol

/-- Compatibility criterion over finite additively idempotent semirings: `X ᵥ* A = Y` has a
solution if and only if `finiteMaxCandidate A Y` solves it. -/
theorem finite_semiring_compatible_iff [Fintype ι] (A : Matrix ι κ R) (Y : κ → R) :
    (∃ X : ι → R, X ᵥ* A = Y) ↔ finiteMaxCandidate A Y ᵥ* A = Y :=
  ⟨fun hsol ↦ (finite_semiring_maximal_solution_repaired A Y hsol).sol,
   fun h ↦ ⟨finiteMaxCandidate A Y, h⟩⟩

end FiniteMaxIdemp

end FiniteAddIdempotent

/-! ### Maze–Monico–Rosenthal Key Exchange and Linear Attack -/

section RosenthalProtocol

section FlattenMatrixSection

variable {n R : Type*}

/-- Flattening of an `n × n` matrix into a vector indexed by `n × n`. -/
def flattenMatrix (A : Matrix n n R) : (n × n) → R :=
  fun rc ↦ A rc.1 rc.2

/-- Definitional unfolding of `flattenMatrix`. -/
theorem flattenMatrix_def (A : Matrix n n R) :
    flattenMatrix A = fun rc ↦ A rc.1 rc.2 := by
  rfl

/-- Coordinatewise evaluation of `flattenMatrix`. -/
@[simp, grind =]
theorem flattenMatrix_apply (A : Matrix n n R) (rc : n × n) :
    flattenMatrix A rc = A rc.1 rc.2 := by
  rfl

end FlattenMatrixSection

section MatrixDefs

variable {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]

/-- Any scalar matrix with entry in `Subsemiring.center R` commutes with every matrix over `R`. -/
theorem scalar_center_commute (c : Subsemiring.center R) (M : Matrix n n R) :
    Commute (Matrix.scalar n (c : R)) M :=
  Matrix.scalar_commute (c : R) (fun r ↦ (Subsemiring.mem_center_iff.mp c.2 r).symm) M

/-- Evaluation of a polynomial with coefficients in the center `Subsemiring.center R` at a matrix
`M : Matrix n n R` as a ring homomorphism `(Subsemiring.center R)[X] →+* Matrix n n R`. -/
noncomputable def centerPolyEval (M : Matrix n n R) :
    (Subsemiring.center R)[X] →+* Matrix n n R :=
  Polynomial.eval₂RingHom' ((Matrix.scalar n).comp (Subsemiring.center R).subtype) M
    (fun c ↦ scalar_center_commute c M)

/-- Definitional unfolding of `centerPolyEval`. -/
theorem centerPolyEval_def (M : Matrix n n R) :
    centerPolyEval M =
      Polynomial.eval₂RingHom' ((Matrix.scalar n).comp (Subsemiring.center R).subtype) M
        (fun c ↦ scalar_center_commute c M) := by
  rfl

/-- Entrywise characterization of `centerPolyEval M p` as `Polynomial.eval₂`. -/
@[grind =]
theorem centerPolyEval_apply (M : Matrix n n R) (p : (Subsemiring.center R)[X]) :
    centerPolyEval M p =
      p.eval₂ ((Matrix.scalar n).comp (Subsemiring.center R).subtype) M := by
  rfl

/-- Evaluation of a constant polynomial under `centerPolyEval M` yields the corresponding scalar
matrix. -/
@[simp]
theorem centerPolyEval_C (M : Matrix n n R) (c : Subsemiring.center R) :
    centerPolyEval M (Polynomial.C c) = Matrix.scalar n (c : R) := by
  simp only [centerPolyEval_apply, Polynomial.eval₂_C, RingHom.comp_apply,
    Subsemiring.coe_subtype]

/-- Evaluation of `X` under `centerPolyEval M` yields `M`. -/
@[simp]
theorem centerPolyEval_X (M : Matrix n n R) :
    centerPolyEval M Polynomial.X = M := by
  simp only [centerPolyEval_apply, Polynomial.eval₂_X]

/-- Evaluation of `X ^ k` under `centerPolyEval M` yields `M ^ k`. -/
@[simp]
theorem centerPolyEval_X_pow (M : Matrix n n R) (k : ℕ) :
    centerPolyEval M (Polynomial.X ^ k) = M ^ k := by
  simp only [centerPolyEval_apply, Polynomial.eval₂_X_pow]

/-- Evaluations of two polynomials over the center `Subsemiring.center R` at the same matrix `M`
commute. -/
theorem centerPolyEval_commute (M : Matrix n n R) (p q : (Subsemiring.center R)[X]) :
    Commute (centerPolyEval M p) (centerPolyEval M q) := by
  change centerPolyEval M p * centerPolyEval M q = centerPolyEval M q * centerPolyEval M p
  rw [← map_mul, ← map_mul, mul_comm]

/-- Range `C[M] = { p(M) | p ∈ Z(R)[X] }` of polynomials in `M` with center coefficients. -/
noncomputable def centerSubalgebra (M : Matrix n n R) : Set (Matrix n n R) :=
  Set.range (centerPolyEval M)

/-- Definitional unfolding of `centerSubalgebra`. -/
theorem centerSubalgebra_def (M : Matrix n n R) :
    centerSubalgebra M = Set.range (centerPolyEval M) := by
  rfl

/-- Membership characterization for `centerSubalgebra M`. -/
@[simp, grind =]
theorem mem_centerSubalgebra_iff {M H : Matrix n n R} :
    H ∈ centerSubalgebra M ↔ ∃ p : (Subsemiring.center R)[X], centerPolyEval M p = H := by
  rw [centerSubalgebra_def]
  exact Iff.rfl

/-- Every element of `centerSubalgebra M` commutes with every other element of
`centerSubalgebra M`. -/
theorem centerSubalgebra_commute {M U V : Matrix n n R} (hU : U ∈ centerSubalgebra M)
    (hV : V ∈ centerSubalgebra M) : Commute U V := by
  rcases mem_centerSubalgebra_iff.mp hU with ⟨p, rfl⟩
  rcases mem_centerSubalgebra_iff.mp hV with ⟨q, rfl⟩
  exact centerPolyEval_commute M p q

/-- **Shared-key equality for the Maze–Monico–Rosenthal protocol** (`Fuzzy.tex:693–695`):
Alice's key `p_a(M₁) B q_a(M₂)` equals Bob's key `p_b(M₁) A q_b(M₂)`. -/
theorem rosenthal_shared_key_eq (M₁ S M₂ : Matrix n n R)
    (p_a q_a p_b q_b : (Subsemiring.center R)[X]) :
    centerPolyEval M₁ p_a * (centerPolyEval M₁ p_b * S * centerPolyEval M₂ q_b) *
        centerPolyEval M₂ q_a =
      centerPolyEval M₁ p_b * (centerPolyEval M₁ p_a * S * centerPolyEval M₂ q_a) *
        centerPolyEval M₂ q_b := by
  have h1 : centerPolyEval M₁ p_a * centerPolyEval M₁ p_b =
      centerPolyEval M₁ p_b * centerPolyEval M₁ p_a :=
    (centerPolyEval_commute M₁ p_a p_b).eq
  have h2 : centerPolyEval M₂ q_b * centerPolyEval M₂ q_a =
      centerPolyEval M₂ q_a * centerPolyEval M₂ q_b :=
    (centerPolyEval_commute M₂ q_b q_a).eq
  calc
    centerPolyEval M₁ p_a * (centerPolyEval M₁ p_b * S * centerPolyEval M₂ q_b) *
        centerPolyEval M₂ q_a
      = (centerPolyEval M₁ p_a * centerPolyEval M₁ p_b) * S *
          (centerPolyEval M₂ q_b * centerPolyEval M₂ q_a) := by
        simp only [Matrix.mul_assoc]
    _ = (centerPolyEval M₁ p_b * centerPolyEval M₁ p_a) * S *
          (centerPolyEval M₂ q_a * centerPolyEval M₂ q_b) := by
        rw [h1, h2]
    _ = centerPolyEval M₁ p_b * (centerPolyEval M₁ p_a * S * centerPolyEval M₂ q_a) *
          centerPolyEval M₂ q_b := by
        simp only [Matrix.mul_assoc]

/-- Solution predicate for `Problem \ref{problem}` (`Fuzzy.tex:699–701`):
find `U ∈ C[M₁]` and `V ∈ C[M₂]` satisfying `U * S * V = A`. -/
def IsRosenthalSolution (M₁ M₂ S A U V : Matrix n n R) : Prop :=
  U ∈ centerSubalgebra M₁ ∧ V ∈ centerSubalgebra M₂ ∧ U * S * V = A

/-- Definitional unfolding of `IsRosenthalSolution`. -/
theorem isRosenthalSolution_def (M₁ M₂ S A U V : Matrix n n R) :
    IsRosenthalSolution M₁ M₂ S A U V =
      (U ∈ centerSubalgebra M₁ ∧ V ∈ centerSubalgebra M₂ ∧ U * S * V = A) := by
  rfl

/-- Equational characterization of `IsRosenthalSolution`. -/
@[simp, grind =]
theorem isRosenthalSolution_iff {M₁ M₂ S A U V : Matrix n n R} :
    IsRosenthalSolution M₁ M₂ S A U V ↔
      U ∈ centerSubalgebra M₁ ∧ V ∈ centerSubalgebra M₂ ∧ U * S * V = A := by
  rw [isRosenthalSolution_def]

/-- Single bilinear basis term `c • (M₁ ^ i * S * M₂ ^ j)` represented as
`Matrix.scalar n c * (M₁ ^ i * S * M₂ ^ j)`. -/
def bilinearTerm (M₁ S M₂ : Matrix n n R) (c : R) (i j : ℕ) : Matrix n n R :=
  Matrix.scalar n c * (M₁ ^ i * S * M₂ ^ j)

/-- Definitional unfolding of `bilinearTerm`. -/
theorem bilinearTerm_def (M₁ S M₂ : Matrix n n R) (c : R) (i j : ℕ) :
    bilinearTerm M₁ S M₂ c i j = Matrix.scalar n c * (M₁ ^ i * S * M₂ ^ j) := by
  rfl

/-- Equational rewrite for `bilinearTerm`. -/
@[simp, grind =]
theorem bilinearTerm_apply (M₁ S M₂ : Matrix n n R) (c : R) (i j : ℕ) :
    bilinearTerm M₁ S M₂ c i j = Matrix.scalar n c * (M₁ ^ i * S * M₂ ^ j) := by
  rfl

private theorem mul_scalar_center_eq (c : Subsemiring.center R) (X : Matrix n n R) :
    X * Matrix.scalar n (c : R) = Matrix.scalar n (c : R) * X :=
  (scalar_center_commute c X).eq.symm

private theorem centerPolyEval_eq_finsetSum (M : Matrix n n R) (p : (Subsemiring.center R)[X]) :
    centerPolyEval M p =
      ∑ i : Fin (p.natDegree + 1), Matrix.scalar n (p.coeff i : R) * M ^ (i : ℕ) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, Fin.sum_univ_eq_sum_range
    (fun i ↦ Matrix.scalar n (p.coeff i : R) * M ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, centerPolyEval_C, centerPolyEval_X_pow]

/-- **Bilinear expansion equivalence** (Equation `(706–711)` of `Fuzzy.tex`):
there exist `U ∈ C[M₁]` and `V ∈ C[M₂]` with `U * S * V = A` if and only if `A` admits a
rank-one bilinear expansion `∑ i : Fin k, ∑ j : Fin l, c_{i,j} M₁^i S M₂^j` with
`c_{i,j} = p_i q_j` for center coefficients `p_i, q_j ∈ Z(R)`. -/
theorem exists_rosenthalSolution_iff_exists_bilinearSum (M₁ M₂ S A : Matrix n n R) :
    (∃ U V, IsRosenthalSolution M₁ M₂ S A U V) ↔
      ∃ k l : ℕ, ∃ (p : Fin k → Subsemiring.center R) (q : Fin l → Subsemiring.center R),
        A = ∑ i : Fin k, ∑ j : Fin l, bilinearTerm M₁ S M₂ ((p i : R) * (q j : R)) i j := by
  constructor
  · rintro ⟨U, V, hU, hV, hUV⟩
    rw [mem_centerSubalgebra_iff] at hU hV
    rcases hU with ⟨p, rfl⟩
    rcases hV with ⟨q, rfl⟩
    refine ⟨p.natDegree + 1, q.natDegree + 1,
      fun i ↦ p.coeff i, fun j ↦ q.coeff j, ?_⟩
    rw [← hUV, centerPolyEval_eq_finsetSum M₁ p, centerPolyEval_eq_finsetSum M₂ q,
      Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun (i : Fin (p.natDegree + 1)) _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (j : Fin (q.natDegree + 1)) _ ↦ ?_
    have hcomm : S * Matrix.scalar n ((q.coeff j : Subsemiring.center R) : R) =
        Matrix.scalar n ((q.coeff j : Subsemiring.center R) : R) * S :=
      mul_scalar_center_eq (q.coeff j) S
    have hcomm1 : M₁ ^ (i : ℕ) *
          Matrix.scalar n ((q.coeff j : Subsemiring.center R) : R) =
        Matrix.scalar n ((q.coeff j : Subsemiring.center R) : R) * M₁ ^ (i : ℕ) :=
      mul_scalar_center_eq (q.coeff j) (M₁ ^ (i : ℕ))
    calc
      (Matrix.scalar n ((p.coeff i : Subsemiring.center R) : R) * M₁ ^ (i : ℕ)) * S *
          (Matrix.scalar n ((q.coeff j : Subsemiring.center R) : R) * M₂ ^ (j : ℕ))
        = Matrix.scalar n ((p.coeff i : Subsemiring.center R) : R) *
            ((M₁ ^ (i : ℕ) * S) * Matrix.scalar n ((q.coeff j : Subsemiring.center R) : R)) *
            M₂ ^ (j : ℕ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.scalar n ((p.coeff i : Subsemiring.center R) : R) *
            (Matrix.scalar n ((q.coeff j : Subsemiring.center R) : R) * (M₁ ^ (i : ℕ) * S)) *
            M₂ ^ (j : ℕ) := by
          rw [Matrix.mul_assoc (M₁ ^ (i : ℕ)) S, hcomm, ← Matrix.mul_assoc (M₁ ^ (i : ℕ)),
            hcomm1]
          simp only [Matrix.mul_assoc]
      _ = bilinearTerm M₁ S M₂
            (((p.coeff i : Subsemiring.center R) : R) *
              ((q.coeff j : Subsemiring.center R) : R)) i j := by
          simp only [bilinearTerm_apply, map_mul, Matrix.mul_assoc]
  · rintro ⟨k, l, p, q, rfl⟩
    let P : (Subsemiring.center R)[X] :=
      ∑ i : Fin k, Polynomial.C (p i) * Polynomial.X ^ (i : ℕ)
    let Q : (Subsemiring.center R)[X] :=
      ∑ j : Fin l, Polynomial.C (q j) * Polynomial.X ^ (j : ℕ)
    refine ⟨centerPolyEval M₁ P, centerPolyEval M₂ Q,
      mem_centerSubalgebra_iff.mpr ⟨P, rfl⟩,
      mem_centerSubalgebra_iff.mpr ⟨Q, rfl⟩, ?_⟩
    have hP : centerPolyEval M₁ P =
        ∑ i : Fin k, Matrix.scalar n (p i : R) * M₁ ^ (i : ℕ) := by
      simp only [P, map_sum, map_mul, centerPolyEval_C, centerPolyEval_X_pow]
    have hQ : centerPolyEval M₂ Q =
        ∑ j : Fin l, Matrix.scalar n (q j : R) * M₂ ^ (j : ℕ) := by
      simp only [Q, map_sum, map_mul, centerPolyEval_C, centerPolyEval_X_pow]
    rw [hP, hQ, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun (i : Fin k) _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (j : Fin l) _ ↦ ?_
    have hcomm : S * Matrix.scalar n (q j : R) = Matrix.scalar n (q j : R) * S :=
      mul_scalar_center_eq (q j) S
    have hcomm1 : M₁ ^ (i : ℕ) * Matrix.scalar n (q j : R) =
        Matrix.scalar n (q j : R) * M₁ ^ (i : ℕ) :=
      mul_scalar_center_eq (q j) (M₁ ^ (i : ℕ))
    calc
      (Matrix.scalar n (p i : R) * M₁ ^ (i : ℕ)) * S *
          (Matrix.scalar n (q j : R) * M₂ ^ (j : ℕ))
        = Matrix.scalar n (p i : R) *
            ((M₁ ^ (i : ℕ) * S) * Matrix.scalar n (q j : R)) * M₂ ^ (j : ℕ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.scalar n (p i : R) *
            (Matrix.scalar n (q j : R) * (M₁ ^ (i : ℕ) * S)) * M₂ ^ (j : ℕ) := by
          rw [Matrix.mul_assoc (M₁ ^ (i : ℕ)) S, hcomm, ← Matrix.mul_assoc (M₁ ^ (i : ℕ)),
            hcomm1]
          simp only [Matrix.mul_assoc]
      _ = bilinearTerm M₁ S M₂ ((p i : R) * (q j : R)) i j := by
          simp only [bilinearTerm_apply, map_mul, Matrix.mul_assoc]

/-- Matrix whose `(i, j)`-th row is the flattened matrix `M₁ ^ i * S * M₂ ^ j`, representing the
linear system `(722)` of `Fuzzy.tex` in vector-matrix form
`d ᵥ* bilinearBasisMatrix = flattenMatrix A`. -/
def bilinearBasisMatrix (M₁ S M₂ : Matrix n n R) (k l : ℕ) :
    Matrix (Fin k × Fin l) (n × n) R :=
  Matrix.of fun p rc ↦ (M₁ ^ (p.1 : ℕ) * S * M₂ ^ (p.2 : ℕ)) rc.1 rc.2

/-- Definitional unfolding of `bilinearBasisMatrix`. -/
theorem bilinearBasisMatrix_def (M₁ S M₂ : Matrix n n R) (k l : ℕ) :
    bilinearBasisMatrix M₁ S M₂ k l =
      Matrix.of fun p rc ↦ (M₁ ^ (p.1 : ℕ) * S * M₂ ^ (p.2 : ℕ)) rc.1 rc.2 := by
  rfl

/-- Entrywise evaluation of `bilinearBasisMatrix`. -/
@[simp, grind =]
theorem bilinearBasisMatrix_apply (M₁ S M₂ : Matrix n n R) (k l : ℕ)
    (p : Fin k × Fin l) (rc : n × n) :
    bilinearBasisMatrix M₁ S M₂ k l p rc =
      (M₁ ^ (p.1 : ℕ) * S * M₂ ^ (p.2 : ℕ)) rc.1 rc.2 := by
  rfl

/-- Equivalence between the linear system `d ᵥ* bilinearBasisMatrix M₁ S M₂ k l = flattenMatrix A`
and the matrix expansion `(722)` `∑ p, bilinearTerm M₁ S M₂ (d p) p.1 p.2 = A`. -/
theorem vecMul_bilinearBasisMatrix_iff (M₁ S M₂ A : Matrix n n R) {k l : ℕ}
    (d : (Fin k × Fin l) → R) :
    d ᵥ* bilinearBasisMatrix M₁ S M₂ k l = flattenMatrix A ↔
      ∑ p : Fin k × Fin l, bilinearTerm M₁ S M₂ (d p) p.1 p.2 = A := by
  have hcoord : ∀ rc : n × n,
      (d ᵥ* bilinearBasisMatrix M₁ S M₂ k l) rc =
        (∑ p : Fin k × Fin l, bilinearTerm M₁ S M₂ (d p) p.1 p.2) rc.1 rc.2 := by
    intro rc
    rw [Matrix.vecMul_apply_eq_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [bilinearBasisMatrix_apply, bilinearTerm_apply, Matrix.scalar_apply,
      Matrix.diagonal_mul]
  constructor
  · intro h
    ext r c
    have hrc := congrFun h (r, c)
    rw [hcoord (r, c), flattenMatrix_apply] at hrc
    exact hrc
  · intro h
    ext rc
    rw [hcoord rc, flattenMatrix_apply, h]

/-- Evaluation of the bilinear attack polynomial
`F[X, Y, Z] = ∑ i : Fin k, ∑ j : Fin l, d_{i,j} X^i Y Z^j` (`Fuzzy.tex:725`). -/
def attackPolyEval {k l : ℕ} (d : Fin k → Fin l → Subsemiring.center R)
    (X Y Z : Matrix n n R) : Matrix n n R :=
  ∑ i : Fin k, ∑ j : Fin l, bilinearTerm X Y Z (d i j : R) i j

/-- Definitional unfolding of `attackPolyEval`. -/
theorem attackPolyEval_def {k l : ℕ} (d : Fin k → Fin l → Subsemiring.center R)
    (X Y Z : Matrix n n R) :
    attackPolyEval d X Y Z =
      ∑ i : Fin k, ∑ j : Fin l, bilinearTerm X Y Z (d i j : R) i j := by
  rfl

/-- Equational rewrite for `attackPolyEval`. -/
@[simp, grind =]
theorem attackPolyEval_apply {k l : ℕ} (d : Fin k → Fin l → Subsemiring.center R)
    (X Y Z : Matrix n n R) :
    attackPolyEval d X Y Z =
      ∑ i : Fin k, ∑ j : Fin l, bilinearTerm X Y Z (d i j : R) i j := by
  rfl

/-- When `d` is a rectangular indicator `if i ∈ I ∧ j ∈ J then 1 else 0`, `attackPolyEval d X Y Z`
factors as `(∑ i ∈ I, X ^ (i : ℕ)) * Y * (∑ j ∈ J, Z ^ (j : ℕ))`, yielding an explicit
`IsRosenthalSolution`. -/
theorem attackPolyEval_rect_factor {k l : ℕ} (I : Finset (Fin k)) (J : Finset (Fin l))
    (X Y Z : Matrix n n R) :
    let d : Fin k → Fin l → Subsemiring.center R :=
      fun i j ↦ if i ∈ I ∧ j ∈ J then 1 else 0
    attackPolyEval d X Y Z = (∑ i ∈ I, X ^ (i : ℕ)) * Y * (∑ j ∈ J, Z ^ (j : ℕ)) ∧
      IsRosenthalSolution X Z Y ((∑ i ∈ I, X ^ (i : ℕ)) * Y * (∑ j ∈ J, Z ^ (j : ℕ)))
        (∑ i ∈ I, X ^ (i : ℕ)) (∑ j ∈ J, Z ^ (j : ℕ)) := by
  intro d
  have hfactor : attackPolyEval d X Y Z =
      (∑ i ∈ I, X ^ (i : ℕ)) * Y * (∑ j ∈ J, Z ^ (j : ℕ)) := by
    rw [attackPolyEval_apply]
    have hinner : ∀ i : Fin k,
        (∑ j : Fin l, bilinearTerm X Y Z (d i j : R) i j) =
          if i ∈ I then ∑ j ∈ J, X ^ (i : ℕ) * Y * Z ^ (j : ℕ) else 0 := by
      intro i
      by_cases hi : i ∈ I
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
        have hcongr : ∀ j : Fin l,
            bilinearTerm X Y Z (d i j : R) i j =
              if j ∈ J then X ^ (i : ℕ) * Y * Z ^ (j : ℕ) else 0 := by
          intro j
          by_cases hj : j ∈ J
          · simp [d, hi, hj, bilinearTerm_apply]
          · simp [d, hi, hj, bilinearTerm_apply]
        simp_rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [d, hi, bilinearTerm_apply]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  refine ⟨hfactor, ?_⟩
  rw [isRosenthalSolution_iff]
  refine ⟨?_, ?_, rfl⟩
  · refine mem_centerSubalgebra_iff.mpr ⟨∑ i ∈ I, Polynomial.X ^ (i : ℕ), ?_⟩
    simp only [map_sum, centerPolyEval_X_pow]
  · refine mem_centerSubalgebra_iff.mpr ⟨∑ j ∈ J, Polynomial.X ^ (j : ℕ), ?_⟩
    simp only [map_sum, centerPolyEval_X_pow]

/-- **Shared-key recovery theorem** (Equations `(730–735)` of `Fuzzy.tex`):
if an attacker finds center coefficients `d_{i,j}` such that `attackPolyEval d M₁ S M₂ = A`,
where `A = p_a(M₁) S q_a(M₂)` and `B = p_b(M₁) S q_b(M₂)` are the exchanged public messages,
then `attackPolyEval d M₁ B M₂` equals both `p_b(M₁) A q_b(M₂)` and the shared key
`p_a(M₁) B q_a(M₂)`. -/
theorem rosenthal_key_recovery (M₁ S M₂ A B : Matrix n n R)
    {k l : ℕ} (d : Fin k → Fin l → Subsemiring.center R)
    (p_a q_a p_b q_b : (Subsemiring.center R)[X])
    (hd : attackPolyEval d M₁ S M₂ = A)
    (hA : A = centerPolyEval M₁ p_a * S * centerPolyEval M₂ q_a)
    (hB : B = centerPolyEval M₁ p_b * S * centerPolyEval M₂ q_b) :
    attackPolyEval d M₁ B M₂ = centerPolyEval M₁ p_b * A * centerPolyEval M₂ q_b ∧
      attackPolyEval d M₁ B M₂ = centerPolyEval M₁ p_a * B * centerPolyEval M₂ q_a := by
  have h1 : attackPolyEval d M₁ B M₂ =
      centerPolyEval M₁ p_b * A * centerPolyEval M₂ q_b := by
    rw [← hd, attackPolyEval_apply, attackPolyEval_apply, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hp_comm1 : M₁ ^ (i : ℕ) * centerPolyEval M₁ p_b =
        centerPolyEval M₁ p_b * M₁ ^ (i : ℕ) := by
      have hc := centerPolyEval_commute M₁ (Polynomial.X ^ (i : ℕ)) p_b
      simpa only [centerPolyEval_X_pow] using hc.eq
    have hq_comm2 : centerPolyEval M₂ q_b * M₂ ^ (j : ℕ) =
        M₂ ^ (j : ℕ) * centerPolyEval M₂ q_b := by
      have hc := centerPolyEval_commute M₂ q_b (Polynomial.X ^ (j : ℕ))
      simpa only [centerPolyEval_X_pow] using hc.eq
    have hcd : Matrix.scalar n (d i j : R) * centerPolyEval M₁ p_b =
        centerPolyEval M₁ p_b * Matrix.scalar n (d i j : R) :=
      (scalar_center_commute (d i j) (centerPolyEval M₁ p_b)).eq
    calc
      bilinearTerm M₁ B M₂ (d i j : R) i j
        = Matrix.scalar n (d i j : R) *
            (M₁ ^ (i : ℕ) * (centerPolyEval M₁ p_b * S * centerPolyEval M₂ q_b) *
              M₂ ^ (j : ℕ)) := by
          rw [bilinearTerm_apply, hB]
      _ = Matrix.scalar n (d i j : R) *
            ((M₁ ^ (i : ℕ) * centerPolyEval M₁ p_b) * S *
              (centerPolyEval M₂ q_b * M₂ ^ (j : ℕ))) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.scalar n (d i j : R) *
            ((centerPolyEval M₁ p_b * M₁ ^ (i : ℕ)) * S *
              (M₂ ^ (j : ℕ) * centerPolyEval M₂ q_b)) := by
          rw [hp_comm1, hq_comm2]
      _ = (Matrix.scalar n (d i j : R) * centerPolyEval M₁ p_b) *
            (M₁ ^ (i : ℕ) * S * M₂ ^ (j : ℕ)) * centerPolyEval M₂ q_b := by
          simp only [Matrix.mul_assoc]
      _ = (centerPolyEval M₁ p_b * Matrix.scalar n (d i j : R)) *
            (M₁ ^ (i : ℕ) * S * M₂ ^ (j : ℕ)) * centerPolyEval M₂ q_b := by
          rw [hcd]
      _ = centerPolyEval M₁ p_b * bilinearTerm M₁ S M₂ (d i j : R) i j *
            centerPolyEval M₂ q_b := by
          simp only [bilinearTerm_apply, Matrix.mul_assoc]
  refine ⟨h1, ?_⟩
  rw [h1, hA, hB]
  exact (rosenthal_shared_key_eq M₁ S M₂ p_a q_a p_b q_b).symm

end MatrixDefs

end RosenthalProtocol

end Papers.arxiv_2404_03294
