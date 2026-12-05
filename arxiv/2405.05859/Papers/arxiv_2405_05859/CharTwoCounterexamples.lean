module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals
of Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2405_05859.ModelsQProd

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases

/-!
# Characteristic-Two Outer-Derivation Family `𝔮₄(I₂ + γ E₂₁, E₂₁)` and Counterexamples

Characteristic-two outer-derivation family `𝔮₄(I₂ + γ E₂₁, E₂₁)` and genuine-carrier
counterexamples proved under standard Lean axioms:
- Commuting traceless matrix pair `charTwoOuterLam` (`I₂ + γ E₂₁`) and `charTwoOuterMu` (`E₂₁`),
  linear independence, `span {1, E₂₁}` membership, reducible characteristic polynomial `X²`, and
  non-solvability of `Q4Prod F (charTwoOuterLam F γ) (charTwoOuterMu F) k`.
- Exact dimension invariants `alpha = 2` and `beta = 0` on
  `Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)` over any field `F` with `(2 : F) = 0`,
  with the 2-dimensional abelian subalgebra `span {a, x}` inside the 3-dimensional non-ideal
  subalgebra `span {h, a, x}`.
- Reducibility of the characteristic polynomial of every traceless `2 × 2` matrix over `ZMod 2`
  (and any finite field of characteristic `2`), and 4-dimensional Poisson and Lie counterexamples
  over arbitrary characteristic-two fields, `ZMod 2`, and `AlgebraicClosure (ZMod 2)`.

## Main declarations

- `LieAlgebra.Q4Lie.charTwoOuterLam`, `LieAlgebra.Q4Lie.charTwoOuterMu`,
  `LieAlgebra.Q4Lie.det_charTwoOuterLam`, `LieAlgebra.Q4Lie.trace_charTwoOuterMu`,
  `LieAlgebra.Q4Lie.trace_charTwoOuterLam_of_two_eq_zero`, `LieAlgebra.Q4Lie.comm_charTwoOuter`,
  `LieAlgebra.Q4Lie.linearIndependent_charTwoOuter`,
  `LieAlgebra.Q4Lie.charTwoOuterMu_notMem_span_one`, `LieAlgebra.Q4Lie.charTwoOuterLam_mem_span`,
  `LieAlgebra.Q4Lie.not_isSolvable_charTwoOuterProd`, `LieAlgebra.Q4Lie.beta_charTwoOuter`,
  `LieAlgebra.Q4Lie.alpha_charTwoOuter`, `LieAlgebra.Q4Lie.exists_charTwoOuter_subalgebras`
- `LieAlgebra.not_irreducible_charpoly_of_trace_eq_zero_zmod2`,
  `LieAlgebra.counterexample_codimTwo_cor_zmod2`
- `PoissonAlgebra.counterexample_lPACODIM2a_charTwo`,
  `PoissonAlgebra.counterexample_lPACODIM2a_and_general_zmod2`,
  `PoissonAlgebra.counterexample_PACODIM2_algClosed_charTwo`

## Source correspondence

- Section 4.2, Case (2) of `\label{lPACODIM2a}`, Case (3) of the general codimension-two
  classification and Lie corollary, and `\label{PACODIM2}`:
  `LieAlgebra.Q4Lie.charTwoOuterLam`, `LieAlgebra.Q4Lie.charTwoOuterMu`,
  `PoissonAlgebra.counterexample_lPACODIM2a_and_general_zmod2`,
  `PoissonAlgebra.counterexample_PACODIM2_algClosed_charTwo`.

## Formalization notes

- In Section 4.2, Case (2) of Theorem `\label{lPACODIM2a}` (`main.tex` L472–473) deduces
  `[y, e_j] = 0` (`j > 2`) from `[e_1, [y, e_j]] = -λ [y, e_j]` because the eigenvalues of
  `Q_{e_1}|_A` are `0` and `+λ ≠ 0`. In characteristic `2`, `-λ = +λ`, allowing
  `[y, e_3] = [e_1, e_2]` and yielding `𝔮₄(I₂ + γ E₂₁, E₂₁)` (`alpha = 2`, `beta = 0`).
- Over `ZMod 2`, no traceless `2 × 2` matrix has irreducible characteristic polynomial, so
  `ZeroMul (𝔮₄(I₂, E₂₁))` refutes Case (2) of `\label{lPACODIM2a}`, the general codimension-two
  theorem (`main.tex` L599–609), and its Lie corollary (`main.tex` L615–622).
- Over `AlgebraicClosure (ZMod 2)`, `ZeroMul (𝔮₄(I₂, E₂₁))` has `alpha = 2 = 4 - 2` and
  `beta = 0`, refuting Theorem `\label{PACODIM2}` (`main.tex` L624–628) in characteristic `2`.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace LieAlgebra

private lemma derivedSeries_ne_bot_of_triple {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {h₀ x₀ y₀ : L} (γ : F) (hh_ne : h₀ ≠ 0) (hhx : ⁅h₀, x₀⁆ = x₀)
    (hhy : ⁅h₀, y₀⁆ = γ • x₀ + y₀) (hxy : ⁅x₀, y₀⁆ = h₀) (m : ℕ) :
    _root_.LieAlgebra.derivedSeries F L m ≠ ⊥ := by
  have hmem : ∀ n : ℕ, h₀ ∈ _root_.LieAlgebra.derivedSeries F L n ∧
      x₀ ∈ _root_.LieAlgebra.derivedSeries F L n ∧
      y₀ ∈ _root_.LieAlgebra.derivedSeries F L n := fun n ↦ by
    induction n with
    | zero => exact ⟨trivial, trivial, trivial⟩
    | succ n ih =>
      rcases ih with ⟨hh, hx, hy⟩
      have hsucc : _root_.LieAlgebra.derivedSeries F L (n + 1) =
          ⁅_root_.LieAlgebra.derivedSeries F L n,
            _root_.LieAlgebra.derivedSeries F L n⁆ := by
        rw [_root_.LieAlgebra.derivedSeries_def, _root_.LieAlgebra.derivedSeriesOfIdeal_succ,
          ← _root_.LieAlgebra.derivedSeries_def]
      have hh' : h₀ ∈ _root_.LieAlgebra.derivedSeries F L (n + 1) := by
        rw [hsucc, ← hxy]; exact LieSubmodule.lie_mem_lie hx hy
      have hx' : x₀ ∈ _root_.LieAlgebra.derivedSeries F L (n + 1) := by
        rw [hsucc, ← hhx]; exact LieSubmodule.lie_mem_lie hh hx
      have hhy_mem : γ • x₀ + y₀ ∈ _root_.LieAlgebra.derivedSeries F L (n + 1) := by
        rw [hsucc, ← hhy]; exact LieSubmodule.lie_mem_lie hh hy
      have hy' : y₀ ∈ _root_.LieAlgebra.derivedSeries F L (n + 1) := by
        have hsub := (_root_.LieAlgebra.derivedSeries F L (n + 1)).sub_mem hhy_mem
          ((_root_.LieAlgebra.derivedSeries F L (n + 1)).smul_mem γ hx')
        rwa [add_sub_cancel_left] at hsub
      exact ⟨hh', hx', hy'⟩
  exact fun hbot ↦ hh_ne ((LieSubmodule.mem_bot _).mp (hbot ▸ (hmem m).1))

namespace Q4Lie

/-- The `2 × 2` matrix `I₂ + γ E₂₁ = [[1, 0], [γ, 1]]` over `R` parametrizing `ad h` in
`𝔮₄(I₂ + γ E₂₁, E₂₁)`. -/
def charTwoOuterLam (R : Type*) [CommRing R] (γ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![γ, 1]]

/-- The nilpotent `2 × 2` matrix `E₂₁ = [[0, 0], [1, 0]]` over `R` parametrizing the outer
derivation `ad a` in `𝔮₄(I₂ + γ E₂₁, E₂₁)`. -/
def charTwoOuterMu (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 0], ![1, 0]]

section BasicMatrixAPI

variable (R : Type*) [CommRing R]

lemma charTwoOuterLam_def (γ : R) : charTwoOuterLam R γ = Matrix.of ![![1, 0], ![γ, 1]] := rfl
lemma charTwoOuterMu_def : charTwoOuterMu R = Matrix.of ![![0, 0], ![1, 0]] := rfl
@[simp] lemma charTwoOuterLam_00 (γ : R) : charTwoOuterLam R γ 0 0 = 1 := rfl
@[simp] lemma charTwoOuterLam_01 (γ : R) : charTwoOuterLam R γ 0 1 = 0 := rfl
@[simp] lemma charTwoOuterLam_10 (γ : R) : charTwoOuterLam R γ 1 0 = γ := rfl
@[simp] lemma charTwoOuterLam_11 (γ : R) : charTwoOuterLam R γ 1 1 = 1 := rfl
@[simp] lemma charTwoOuterMu_00 : charTwoOuterMu R 0 0 = 0 := rfl
@[simp] lemma charTwoOuterMu_01 : charTwoOuterMu R 0 1 = 0 := rfl
@[simp] lemma charTwoOuterMu_10 : charTwoOuterMu R 1 0 = 1 := rfl
@[simp] lemma charTwoOuterMu_11 : charTwoOuterMu R 1 1 = 0 := rfl

/-- The determinant of `charTwoOuterLam R γ` is `1`. -/
@[simp] theorem det_charTwoOuterLam (γ : R) : Matrix.det (charTwoOuterLam R γ) = 1 := by
  simp [Matrix.det_fin_two]

/-- The determinant of `charTwoOuterMu R` is `0`. -/
@[simp] theorem det_charTwoOuterMu : Matrix.det (charTwoOuterMu R) = 0 := by
  simp [Matrix.det_fin_two]

/-- The trace of `charTwoOuterMu R` is `0`. -/
@[simp] theorem trace_charTwoOuterMu : Matrix.trace (charTwoOuterMu R) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- `charTwoOuterLam R γ` and `charTwoOuterMu R` commute over any commutative ring `R`. -/
theorem comm_charTwoOuter (γ : R) :
    charTwoOuterLam R γ * charTwoOuterMu R = charTwoOuterMu R * charTwoOuterLam R γ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The characteristic polynomial of `charTwoOuterMu R` over a nontrivial commutative ring is
`X²`. -/
@[simp] theorem charpoly_charTwoOuterMu [Nontrivial R] :
    (charTwoOuterMu R).charpoly = Polynomial.X ^ 2 := by
  rw [Matrix.charpoly_fin_two, trace_charTwoOuterMu, det_charTwoOuterMu, map_zero, zero_mul,
    sub_zero, add_zero]

end BasicMatrixAPI

/-- When `(2 : R) = 0`, `charTwoOuterLam R γ` has trace `0`. -/
theorem trace_charTwoOuterLam_of_two_eq_zero {R : Type*} [CommRing R] (hchar : (2 : R) = 0)
    (γ : R) : Matrix.trace (charTwoOuterLam R γ) = 0 := by
  simpa [Matrix.trace, Fin.sum_univ_two, one_add_one_eq_two] using hchar

/-- `LieRing` structure on `Q4Lie R (charTwoOuterLam R γ) (charTwoOuterMu R)` when `(2 : R) = 0`.
-/
@[instance_reducible]
def charTwoOuterLieRing {R : Type*} [CommRing R] (hchar : (2 : R) = 0) (γ : R) :
    LieRing (Q4Lie R (charTwoOuterLam R γ) (charTwoOuterMu R)) :=
  instLieRing (trace_charTwoOuterLam_of_two_eq_zero hchar γ)
    (trace_charTwoOuterMu R) (comm_charTwoOuter R γ)

/-- `LieAlgebra` structure on `Q4Lie R (charTwoOuterLam R γ) (charTwoOuterMu R)` when
`(2 : R) = 0`. -/
@[instance_reducible]
def charTwoOuterLieAlgebra {R : Type*} [CommRing R] (hchar : (2 : R) = 0) (γ : R) :
    let _ := charTwoOuterLieRing hchar γ
    LieAlgebra R (Q4Lie R (charTwoOuterLam R γ) (charTwoOuterMu R)) :=
  instLieAlgebra (trace_charTwoOuterLam_of_two_eq_zero hchar γ)
    (trace_charTwoOuterMu R) (comm_charTwoOuter R γ)

/-- Typeclass `LieRing` instance on `Q4Lie R (charTwoOuterLam R γ) (charTwoOuterMu R)` in
characteristic `2`. -/
instance instLieRingCharTwoOuter {R : Type*} [CommRing R] [CharP R 2] (γ : R) :
    LieRing (Q4Lie R (charTwoOuterLam R γ) (charTwoOuterMu R)) :=
  charTwoOuterLieRing CharTwo.two_eq_zero γ

/-- Typeclass `LieAlgebra` instance on `Q4Lie R (charTwoOuterLam R γ) (charTwoOuterMu R)` in
characteristic `2`. -/
instance instLieAlgebraCharTwoOuter {R : Type*} [CommRing R] [CharP R 2] (γ : R) :
    LieAlgebra R (Q4Lie R (charTwoOuterLam R γ) (charTwoOuterMu R)) :=
  charTwoOuterLieAlgebra CharTwo.two_eq_zero γ

section FieldMatrixAPI

variable {F : Type*} [Field F]

/-- Over any field `F`, `charTwoOuterLam F γ` and `charTwoOuterMu F` are linearly independent. -/
theorem linearIndependent_charTwoOuter (γ : F) :
    LinearIndependent F ![charTwoOuterLam F γ, charTwoOuterMu F] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have h00 := congrFun (congrFun hg 0) 0; have h10 := congrFun (congrFun hg 1) 0
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    charTwoOuterLam_00, charTwoOuterLam_10, charTwoOuterMu_00, charTwoOuterMu_10, smul_eq_mul,
    mul_one, mul_zero, add_zero] at h00 h10
  rw [h00, zero_mul, zero_add] at h10
  fin_cases i
  · exact h00
  · exact h10

/-- Over any field `F`, `charTwoOuterMu F` is not a scalar multiple of the identity matrix. -/
theorem charTwoOuterMu_notMem_span_one :
    charTwoOuterMu F ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} := by
  rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
  have h10 := congrFun (congrFun hc 1) 0; simp at h10

/-- Over any field `F`, `charTwoOuterLam F γ` lies in `span {1, charTwoOuterMu F}`. -/
theorem charTwoOuterLam_mem_span (γ : F) :
    charTwoOuterLam F γ ∈
      Submodule.span F ({1, charTwoOuterMu F} : Set (Matrix (Fin 2) (Fin 2) F)) := by
  rw [Submodule.mem_span_pair]; refine ⟨1, γ, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Over any field `F`, `(charTwoOuterMu F).charpoly` is not irreducible. -/
theorem not_irreducible_charpoly_charTwoOuterMu :
    ¬ Irreducible (charTwoOuterMu F).charpoly := by
  rw [charpoly_charTwoOuterMu, sq]; intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu <;>
    exact one_ne_zero ((Polynomial.natDegree_X (R := F)).symm.trans
      (Polynomial.natDegree_eq_zero_of_isUnit hu))

end FieldMatrixAPI

section CharTwoOuterStructure

variable {F : Type*} [Field F]

/-- Every term of the derived series of `Q4Prod F (charTwoOuterLam F γ) (charTwoOuterMu F) k` is
non-trivial when `(2 : F) = 0`. -/
theorem derivedSeries_charTwoOuterProd_ne_bot (hchar : (2 : F) = 0) (γ : F) (k m : ℕ) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    _root_.LieAlgebra.derivedSeries F
      (Q4Prod F (charTwoOuterLam F γ) (charTwoOuterMu F) k) m ≠ ⊥ := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  dsimp only
  let lam := charTwoOuterLam F γ; let mu := charTwoOuterMu F
  refine derivedSeries_ne_bot_of_triple (h₀ := (h F lam mu, (0 : AbelianLie F k)))
    (x₀ := (x F lam mu, (0 : AbelianLie F k))) (y₀ := (y F lam mu, (0 : AbelianLie F k))) γ
    (fun hz ↦ by
      have h0 := congrFun (congrArg (fun p : Q4Prod F lam mu k ↦ p.1.toQ4.coords) hz) 0
      simp [lam, mu] at h0)
    (Prod.ext (by simp [lam, mu]) rfl) (Prod.ext (by simp [lam, mu]) (by simp))
    (Prod.ext (by simp [lam, mu]) rfl) m

/-- When `(2 : F) = 0`, `Q4Prod F (charTwoOuterLam F γ) (charTwoOuterMu F) k` is not solvable,
and its third derived ideal is non-zero. -/
theorem not_isSolvable_charTwoOuterProd (hchar : (2 : F) = 0) (γ : F) (k : ℕ) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    _root_.LieAlgebra.derivedSeries F
      (Q4Prod F (charTwoOuterLam F γ) (charTwoOuterMu F) k) 3 ≠ ⊥ ∧
      ¬ _root_.LieAlgebra.IsSolvable (Q4Prod F (charTwoOuterLam F γ) (charTwoOuterMu F) k) := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  dsimp only
  refine ⟨derivedSeries_charTwoOuterProd_ne_bot hchar γ k 3, fun hsol ↦ ?_⟩
  obtain ⟨m, hm⟩ := (_root_.LieAlgebra.isSolvable_iff F _).mp hsol
  exact derivedSeries_charTwoOuterProd_ne_bot hchar γ k m hm

/-- Every term of the derived series of `Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)` is
non-trivial when `(2 : F) = 0`. -/
theorem derivedSeries_charTwoOuter_ne_bot (hchar : (2 : F) = 0) (γ : F) (m : ℕ) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    _root_.LieAlgebra.derivedSeries F
      (Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)) m ≠ ⊥ := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  dsimp only
  let lam := charTwoOuterLam F γ; let mu := charTwoOuterMu F
  refine derivedSeries_ne_bot_of_triple (h₀ := h F lam mu) (x₀ := x F lam mu) (y₀ := y F lam mu) γ
    (fun hz ↦ by
      have h0 := congrFun (congrArg (fun u : Q4Lie F lam mu ↦ u.toQ4.coords) hz) 0
      simp [lam, mu] at h0)
    (by simp [lam, mu]) (by simp [lam, mu]) (by simp [lam, mu]) m

/-- When `(2 : F) = 0`, `Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)` is not solvable. -/
theorem not_isSolvable_charTwoOuter (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    ¬ _root_.LieAlgebra.IsSolvable (Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)) := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  dsimp only; intro hsol
  obtain ⟨m, hm⟩ := (_root_.LieAlgebra.isSolvable_iff F _).mp hsol
  exact derivedSeries_charTwoOuter_ne_bot hchar γ m hm

/-- When `(2 : F) = 0`, `Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)` has `beta = 0`. -/
theorem beta_charTwoOuter (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    LieAlgebra.beta F (Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)) = 0 := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  dsimp only
  have hdet : Matrix.det (charTwoOuterLam F γ) ≠ 0 := by
    rw [det_charTwoOuterLam]; exact one_ne_zero
  obtain ⟨I, hI, hfin⟩ := exists_lieIdeal_finrank_eq_beta F
    (L := Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F))
  rw [← hfin, Q4Prod.no_nonzero_abelian_ideal_Q4Lie
    (trace_charTwoOuterLam_of_two_eq_zero hchar γ) (trace_charTwoOuterMu F)
    (comm_charTwoOuter F γ) hdet (linearIndependent_charTwoOuter γ) I hI]
  exact finrank_bot F _

private def charTwoOuterAbelian (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    LieSubalgebra F (Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)) :=
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  { carrier := {u | u.toQ4.coords 0 = 0 ∧ u.toQ4.coords 3 = 0}
    zero_mem' := ⟨rfl, rfl⟩
    add_mem' := fun {u v} hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
    smul_mem' := fun r {u} hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩
    lie_mem' := fun {u v} hu hv ↦ ⟨by
      change (Q4Bracket F _ _ u.toQ4 v.toQ4).coords 0 = 0; simp [hu.2, hv.2], by
      change (Q4Bracket F _ _ u.toQ4 v.toQ4).coords 3 = 0; simp [hu.1, hu.2, hv.1, hv.2]⟩ }

private lemma isLieAbelian_charTwoOuterAbelian (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    _root_.IsLieAbelian (charTwoOuterAbelian hchar γ) := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  refine ⟨fun u v ↦ Subtype.ext <| Q4Lie.ext <| ?_⟩
  ext i; fin_cases i <;> simp [u.2.1, u.2.2, v.2.1, v.2.2]

private lemma finrank_charTwoOuterAbelian (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    Module.finrank F (charTwoOuterAbelian hchar γ) = 2 := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  let e : charTwoOuterAbelian hchar γ ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun u ↦ ![u.1.toQ4.coords 1, u.1.toQ4.coords 2]
      invFun := fun f ↦ ⟨⟨⟨![0, f 0, f 1, 0]⟩⟩, rfl, rfl⟩
      left_inv := fun u ↦ Subtype.ext <| Q4Lie.ext <| by
        ext i; fin_cases i <;> simp [u.2.1, u.2.2]
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  exact e.finrank_eq.trans (Module.finrank_fin_fun F)

private def charTwoOuterSubalgebra (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    LieSubalgebra F (Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)) :=
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  { carrier := {u | u.toQ4.coords 3 = 0}
    zero_mem' := rfl
    add_mem' := fun {u v} hu hv ↦ by
      have hu3 : u.toQ4.coords 3 = 0 := hu; have hv3 : v.toQ4.coords 3 = 0 := hv
      simp [hu3, hv3]
    smul_mem' := fun r {u} hu ↦ by have hu3 : u.toQ4.coords 3 = 0 := hu; simp [hu3]
    lie_mem' := fun {u v} hu hv ↦ by
      have hu3 : u.toQ4.coords 3 = 0 := hu; have hv3 : v.toQ4.coords 3 = 0 := hv
      change (Q4Bracket F _ _ u.toQ4 v.toQ4).coords 3 = 0; simp [hu3, hv3] }

private lemma finrank_charTwoOuterSubalgebra (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    Module.finrank F (charTwoOuterSubalgebra hchar γ) = 3 := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  let e : charTwoOuterSubalgebra hchar γ ≃ₗ[F] (Fin 3 → F) :=
    { toFun := fun u ↦ ![u.1.toQ4.coords 0, u.1.toQ4.coords 1, u.1.toQ4.coords 2]
      invFun := fun f ↦ ⟨⟨⟨![f 0, f 1, f 2, 0]⟩⟩, rfl⟩
      left_inv := fun u ↦ Subtype.ext <| Q4Lie.ext <| by
        have hu3 : u.1.toQ4.coords 3 = 0 := u.2; ext i; fin_cases i <;> simp [hu3]
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  exact e.finrank_eq.trans (Module.finrank_fin_fun F)

/-- `Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)` contains a 2-dimensional abelian Lie
subalgebra `span {a, x}` inside a 3-dimensional Lie subalgebra `span {h, a, x}` that is not a Lie
ideal. -/
theorem exists_charTwoOuter_subalgebras (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    ∃ A₀ B₀ : LieSubalgebra F (Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)),
      _root_.IsLieAbelian A₀ ∧ Module.finrank F A₀ = 2 ∧
      Module.finrank F B₀ = 3 ∧ A₀ ≤ B₀ ∧
      ∃ z ∈ B₀, ∃ w : Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F), ⁅w, z⁆ ∉ B₀ := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  refine ⟨charTwoOuterAbelian hchar γ, charTwoOuterSubalgebra hchar γ,
    isLieAbelian_charTwoOuterAbelian hchar γ, finrank_charTwoOuterAbelian hchar γ,
    finrank_charTwoOuterSubalgebra hchar γ, fun _ hu ↦ hu.2,
    h F (charTwoOuterLam F γ) (charTwoOuterMu F), rfl,
    y F (charTwoOuterLam F γ) (charTwoOuterMu F), fun hmem ↦ ?_⟩
  have h3 : (⁅y F (charTwoOuterLam F γ) (charTwoOuterMu F),
      h F (charTwoOuterLam F γ) (charTwoOuterMu F)⁆).toQ4.coords 3 = 0 := hmem
  simp at h3

/-- When `(2 : F) = 0`, the maximal dimension of an abelian Lie subalgebra of
`Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)` is `2`. -/
theorem alpha_charTwoOuter (hchar : (2 : F) = 0) (γ : F) :
    let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
    LieAlgebra.alpha F (Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)) = 2 := by
  let _ := charTwoOuterLieRing hchar γ; let _ := charTwoOuterLieAlgebra hchar γ
  dsimp only
  let B₀ := charTwoOuterSubalgebra hchar γ
  apply le_antisymm
  · obtain ⟨U, hU, hfin⟩ := exists_lieSubalgebra_finrank_eq_alpha F
      (L := Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F))
    rw [← hfin]
    by_cases hle : U ≤ B₀
    · by_contra! hgt
      have hB₀_dim : Module.finrank F B₀.toSubmodule = 3 := finrank_charTwoOuterSubalgebra hchar γ
      have hU_dim : 3 ≤ Module.finrank F U.toSubmodule := hgt
      have heq : U.toSubmodule = B₀.toSubmodule :=
        Submodule.eq_of_le_of_finrank_le hle (by omega)
      have hhU : h F (charTwoOuterLam F γ) (charTwoOuterMu F) ∈ U.toSubmodule :=
        heq.symm ▸ (rfl : h F (charTwoOuterLam F γ) (charTwoOuterMu F) ∈ B₀.toSubmodule)
      have hxU : x F (charTwoOuterLam F γ) (charTwoOuterMu F) ∈ U.toSubmodule :=
        heq.symm ▸ (rfl : x F (charTwoOuterLam F γ) (charTwoOuterMu F) ∈ B₀.toSubmodule)
      have hbr : ⁅h F (charTwoOuterLam F γ) (charTwoOuterMu F),
          x F (charTwoOuterLam F γ) (charTwoOuterMu F)⁆ = 0 := by
        simpa using congrArg Subtype.val (hU.trivial ⟨_, hhU⟩ ⟨_, hxU⟩)
      have hc2 := congrArg (fun u ↦ u.toQ4.coords 2) hbr
      simp at hc2
    · obtain ⟨v, hvU, hvB⟩ : ∃ v ∈ U, v ∉ B₀ := by by_contra! hall; exact hle hall
      have hv3 : v.toQ4.coords 3 ≠ 0 := hvB
      let v' := (v.toQ4.coords 3)⁻¹ • v
      have hv'U : v' ∈ U := U.smul_mem _ hvU
      have hv'3 : v'.toQ4.coords 3 = 1 := by simp [v', inv_mul_cancel₀ hv3]
      have hinf : U.toSubmodule ⊓ B₀.toSubmodule = ⊥ := by
        rw [eq_bot_iff]; rintro w ⟨hwU, hwB⟩; rw [Submodule.mem_bot]
        have hw3 : w.toQ4.coords 3 = 0 := hwB
        have hbr : ⁅v', w⁆ = 0 := by
          simpa using congrArg Subtype.val (hU.trivial ⟨v', hv'U⟩ ⟨w, hwU⟩)
        have hc0 : w.toQ4.coords 2 = 0 := by
          simpa [hv'3, hw3] using congrArg (fun u ↦ u.toQ4.coords 0) hbr
        have hc3 : w.toQ4.coords 0 = 0 := by
          simpa [hv'3, hw3] using congrArg (fun u ↦ u.toQ4.coords 3) hbr
        have hc2 : w.toQ4.coords 1 = 0 := by
          simpa [hv'3, hw3, hc0, hc3] using congrArg (fun u ↦ u.toQ4.coords 2) hbr
        ext i; fin_cases i
        · exact hc3
        · exact hc2
        · exact hc0
        · exact hw3
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule B₀.toSubmodule
      have hsup := Submodule.finrank_le (U.toSubmodule ⊔ B₀.toSubmodule)
      have hB₀_dim : Module.finrank F B₀.toSubmodule = 3 := finrank_charTwoOuterSubalgebra hchar γ
      have hinf_dim : Module.finrank F ↥(U.toSubmodule ⊓ B₀.toSubmodule) = 0 := by
        rw [hinf, finrank_bot]
      have hL_dim := finrank_Q4Lie F (charTwoOuterLam F γ) (charTwoOuterMu F)
      change Module.finrank F U.toSubmodule ≤ 2
      omega
  · exact (finrank_charTwoOuterAbelian hchar γ).symm.trans_le
      (finrank_le_alpha F (charTwoOuterAbelian hchar γ)
        (isLieAbelian_charTwoOuterAbelian hchar γ))

end CharTwoOuterStructure

end Q4Lie

section CharTwoMatrixReducibility

/-- If the characteristic polynomial of a `2 × 2` matrix over a field admits a root in `F`, then
it is not irreducible. -/
theorem not_irreducible_charpoly_of_isRoot {F : Type*} [Field F] (m : Matrix (Fin 2) (Fin 2) F)
    {r : F} (hr : m.charpoly.IsRoot r) : ¬ Irreducible m.charpoly := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hdeg : m.charpoly.natDegree = 2 := by simp
  have hm_ne : m.charpoly ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hxr_ne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have hq_ne : q ≠ 0 := fun h0 ↦ hm_ne (by rw [hq, h0, mul_zero])
  have hdeg_q : q.natDegree = 1 := by
    have hmul := Polynomial.natDegree_mul hxr_ne hq_ne
    rw [← hq, hdeg, Polynomial.natDegree_X_sub_C] at hmul; omega
  intro hirr
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact one_ne_zero ((Polynomial.natDegree_X_sub_C r).symm.trans
      (Polynomial.natDegree_eq_zero_of_isUnit hu))
  · exact one_ne_zero (hdeg_q.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))

/-- Over any finite field `F` of characteristic `2`, no traceless `2 × 2` matrix has irreducible
characteristic polynomial. -/
theorem not_irreducible_charpoly_of_trace_eq_zero_finite {F : Type*} [Field F] [Finite F]
    [CharP F 2] (m : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace m = 0) :
    ¬ Irreducible m.charpoly := by
  let _ := Fintype.ofFinite F
  have hcp : m.charpoly = Polynomial.X ^ 2 + Polynomial.C (Matrix.det m) := by
    rw [Matrix.charpoly_fin_two, htr, map_zero, zero_mul, sub_zero]
  refine not_irreducible_charpoly_of_isRoot m (r := Matrix.det m ^ (Fintype.card F / 2)) ?_
  rw [hcp]; exact Q4Lie.isRoot_X_sq_add_C_of_fintype F (Matrix.det m)

/-- Over `ZMod 2`, no traceless `2 × 2` matrix has irreducible characteristic polynomial. -/
theorem not_irreducible_charpoly_of_trace_eq_zero_zmod2
    (m : Matrix (Fin 2) (Fin 2) (ZMod 2)) (htr : Matrix.trace m = 0) :
    ¬ Irreducible m.charpoly :=
  not_irreducible_charpoly_of_trace_eq_zero_finite m htr

end CharTwoMatrixReducibility

/-- Over `ZMod 2`, `L := Q4Lie (ZMod 2) (charTwoOuterLam (ZMod 2) 0) (charTwoOuterMu (ZMod 2))`
is a 4-dimensional Lie algebra with `alpha = 2 = 4 - 2`, `beta = 0`, non-vanishing third derived
ideal, non-isomorphism to every `Q3Prod (ZMod 2) lam 1` with `det lam ≠ 0`, and no traceless
`2 × 2` matrix over `ZMod 2` having irreducible characteristic polynomial. -/
theorem counterexample_codimTwo_cor_zmod2 :
    let L := Q4Lie (ZMod 2) (Q4Lie.charTwoOuterLam (ZMod 2) 0) (Q4Lie.charTwoOuterMu (ZMod 2))
    Module.finrank (ZMod 2) L = 4 ∧
      alpha (ZMod 2) L = 2 ∧
      beta (ZMod 2) L = 0 ∧
      _root_.LieAlgebra.derivedSeries (ZMod 2) L 3 ≠ ⊥ ∧
      ¬ _root_.LieAlgebra.IsSolvable L ∧
      (∀ (lam : Matrix (Fin 2) (Fin 2) (ZMod 2)) (htr : Matrix.trace lam = 0),
        Matrix.det lam ≠ 0 →
          let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
          ¬ Nonempty (L ≃ₗ⁅ZMod 2⁆ Q3Prod (ZMod 2) lam 1)) ∧
      ¬ ∃ m : Matrix (Fin 2) (Fin 2) (ZMod 2), Matrix.trace m = 0 ∧ Irreducible m.charpoly := by
  dsimp only
  have hchar : (2 : ZMod 2) = 0 := rfl
  refine ⟨finrank_Q4Lie (ZMod 2) _ _, Q4Lie.alpha_charTwoOuter hchar 0,
    Q4Lie.beta_charTwoOuter hchar 0, Q4Lie.derivedSeries_charTwoOuter_ne_bot hchar 0 3,
    Q4Lie.not_isSolvable_charTwoOuter hchar 0, fun lam htr hdet ↦ ?_,
    fun ⟨m, htr, hirr⟩ ↦ not_irreducible_charpoly_of_trace_eq_zero_zmod2 m htr hirr⟩
  let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
  rintro ⟨e⟩
  have hb := beta_congr (ZMod 2) e
  rw [Q4Lie.beta_charTwoOuter hchar 0, Q3Prod.beta_eq htr hdet 1] at hb
  exact one_ne_zero hb.symm

end LieAlgebra

namespace PoissonAlgebra

/-- Over any field `F` with `(2 : F) = 0`, the 4-dimensional zero-multiplication Poisson algebra
`ZeroMul (Q4Lie F (charTwoOuterLam F 0) (charTwoOuterMu F))` satisfies `alpha = 2 = 4 - 2`, admits
a 2-dimensional abelian subalgebra inside a 3-dimensional subalgebra that is not a Lie ideal, and
has `beta = 0`, non-solvable Lie algebra, and Lie algebra non-isomorphic to every `L1Prod F δ 1`
and every `Q3Prod F lam 1` (`det lam ≠ 0`). -/
theorem counterexample_lPACODIM2a_charTwo {F : Type*} [Field F] (hchar : (2 : F) = 0) :
    let _ := LieAlgebra.Q4Lie.charTwoOuterLieRing hchar 0
    let _ := LieAlgebra.Q4Lie.charTwoOuterLieAlgebra hchar 0
    let P := ZeroMul (LieAlgebra.Q4Lie F
      (LieAlgebra.Q4Lie.charTwoOuterLam F 0) (LieAlgebra.Q4Lie.charTwoOuterMu F))
    let B : P →ₗ[F] P →ₗ[F] P := LieAlgebra.bracketOnZeroMul F
    let hB : IsPoissonBracket B := LieAlgebra.isPoissonBracket_bracketOnZeroMul F
    IsPoissonBracket B ∧
      Module.finrank F P = 4 ∧
      alpha F B = 2 ∧
      (∃ A B_sub : Submodule F P,
        IsAbelian B A ∧ Module.finrank F A = 2 ∧
        IsSubalgebra B B_sub ∧ Module.finrank F B_sub = 3 ∧
        A ≤ B_sub ∧ ¬ IsLieIdeal B B_sub) ∧
      beta F B = 0 ∧
      _root_.LieAlgebra.derivedSeries F hB.LieAlg 3 ≠ ⊥ ∧
      ¬ _root_.LieAlgebra.IsSolvable hB.LieAlg ∧
      (∀ δ : F, ¬ Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F δ 1)) ∧
      (∀ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
        Matrix.det lam ≠ 0 →
          let _ := LieAlgebra.Q3Lie.instLieRing htr; let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
          ¬ Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam 1)) := by
  let _ := LieAlgebra.Q4Lie.charTwoOuterLieRing hchar (0 : F)
  let _ := LieAlgebra.Q4Lie.charTwoOuterLieAlgebra hchar (0 : F)
  dsimp only
  let lam₀ := LieAlgebra.Q4Lie.charTwoOuterLam F 0
  let mu₀ := LieAlgebra.Q4Lie.charTwoOuterMu F
  let P := ZeroMul (LieAlgebra.Q4Lie F lam₀ mu₀)
  let B : P →ₗ[F] P →ₗ[F] P := LieAlgebra.bracketOnZeroMul F
  let hB : IsPoissonBracket B := LieAlgebra.isPoissonBracket_bracketOnZeroMul F
  let e : P ≃ₗ[F] LieAlgebra.Q4Lie F lam₀ mu₀ := ZeroMul.toLinearEquiv
  obtain ⟨A₀, B₀, hA₀_ab, hA₀_dim, hB₀_dim, hle₀, z₀, hz₀, w₀, hnot₀⟩ :=
    LieAlgebra.Q4Lie.exists_charTwoOuter_subalgebras hchar (0 : F)
  let A : Submodule F P := A₀.toSubmodule.map e.symm.toLinearMap
  let B_sub : Submodule F P := B₀.toSubmodule.map e.symm.toLinearMap
  have hAb : IsAbelian B A := isAbelian_iff.mpr fun x hx y hy ↦ by
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
    refine ⟨ZeroMul.mul_eq_zero _ _, ZeroMul.ext ?_⟩
    change ⁅u, v⁆ = 0
    simpa using congrArg Subtype.val (hA₀_ab.trivial ⟨u, hu⟩ ⟨v, hv⟩)
  have hSub : IsSubalgebra B B_sub := isSubalgebra_iff.mpr fun x hx y hy ↦ by
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact ⟨(ZeroMul.mul_eq_zero (e.symm u) (e.symm v)) ▸ B_sub.zero_mem,
      ⟨⁅u, v⁆, B₀.lie_mem hu hv, rfl⟩⟩
  have hdimA : Module.finrank F A = 2 :=
    (LinearEquiv.submoduleMap e.symm A₀.toSubmodule).finrank_eq.symm.trans hA₀_dim
  have hdimB : Module.finrank F B_sub = 3 :=
    (LinearEquiv.submoduleMap e.symm B₀.toSubmodule).finrank_eq.symm.trans hB₀_dim
  have hnotLieI : ¬ IsLieIdeal B B_sub := fun hI ↦ by
    have hz_mem : e.symm z₀ ∈ B_sub := Submodule.mem_map_of_mem hz₀
    have hbr_mem := (hI _ hz_mem (e.symm w₀)).2
    rcases Submodule.mem_map.mp hbr_mem with ⟨w, hw, hw_eq⟩
    have hw_eq' : w = ⁅w₀, z₀⁆ := ZeroMul.ext_iff.mp hw_eq
    exact hnot₀ (hw_eq' ▸ hw)
  let eqvLie := (LieAlgebra.zeroMulEquiv F (L := LieAlgebra.Q4Lie F lam₀ mu₀)).symm
  have hds : ∀ m : ℕ, _root_.LieAlgebra.derivedSeries F hB.LieAlg m ≠ ⊥ := fun m ↦ by
    let hh := eqvLie (LieAlgebra.Q4Lie.h F lam₀ mu₀)
    let xx := eqvLie (LieAlgebra.Q4Lie.x F lam₀ mu₀)
    let yy := eqvLie (LieAlgebra.Q4Lie.y F lam₀ mu₀)
    refine LieAlgebra.derivedSeries_ne_bot_of_triple (h₀ := hh) (x₀ := xx) (y₀ := yy) 0
      (fun hz ↦ by
        have h0 := congrFun (congrArg (fun u ↦ u.toQ4.coords)
          (eqvLie.injective (hz.trans (map_zero eqvLie).symm))) 0
        simp [lam₀, mu₀] at h0)
      ((eqvLie.map_lie _ _).symm.trans (congrArg eqvLie (by simp [lam₀, mu₀])))
      (by
        rw [zero_smul, zero_add]
        exact (eqvLie.map_lie _ _).symm.trans (congrArg eqvLie (by simp [lam₀, mu₀])))
      ((eqvLie.map_lie _ _).symm.trans (congrArg eqvLie (by simp [lam₀, mu₀]))) m
  have hnotSol : ¬ _root_.LieAlgebra.IsSolvable hB.LieAlg := fun hsol ↦ by
    obtain ⟨m, hm⟩ := (_root_.LieAlgebra.isSolvable_iff F hB.LieAlg).mp hsol
    exact hds m hm
  have hbeta_Lie : LieAlgebra.beta F hB.LieAlg = 0 :=
    (LieAlgebra.beta_congr F (LieAlgebra.zeroMulEquiv F)).trans
      (LieAlgebra.Q4Lie.beta_charTwoOuter hchar 0)
  have hnoL1 : ∀ δ : F, ¬ Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F δ 1) := by
    rintro δ ⟨eL1⟩
    have hb := LieAlgebra.beta_congr F eL1
    have hb_rhs : LieAlgebra.beta F (LieAlgebra.L1Prod F δ 1) = 1 :=
      LieAlgebra.beta_prod_abelianLie
        ((_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F
          (LieAlgebra.L1 F δ)).mp inferInstance) 1
    rw [hbeta_Lie, hb_rhs] at hb
    exact one_ne_zero hb.symm
  have hnoQ3 : ∀ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
      Matrix.det lam ≠ 0 →
        let _ := LieAlgebra.Q3Lie.instLieRing htr; let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
        ¬ Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam 1) := by
    intro lam htr hdet
    let _ := LieAlgebra.Q3Lie.instLieRing htr; let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
    dsimp only; rintro ⟨eQ3⟩
    have hb := LieAlgebra.beta_congr F eQ3
    rw [hbeta_Lie, LieAlgebra.Q3Prod.beta_eq htr hdet 1] at hb
    exact one_ne_zero hb.symm
  exact ⟨hB, ZeroMul.finrank_eq.trans (LieAlgebra.finrank_Q4Lie F _ _),
    (LieAlgebra.alpha_zeroMul_eq F).trans (LieAlgebra.Q4Lie.alpha_charTwoOuter hchar 0),
    ⟨A, B_sub, hAb, hdimA, hSub, hdimB, Submodule.map_mono hle₀, hnotLieI⟩,
    (LieAlgebra.beta_zeroMul_eq F).trans (LieAlgebra.Q4Lie.beta_charTwoOuter hchar 0),
    hds 3, hnotSol, hnoL1, hnoQ3⟩

/-- Over `ZMod 2`, the 4-dimensional zero-multiplication Poisson algebra on
`Q4Lie (ZMod 2) (charTwoOuterLam (ZMod 2) 0) (charTwoOuterMu (ZMod 2))` simultaneously refutes
Case (2) of the codimension-one intermediate subalgebra classification and all branches of the
general codimension-two classification over arbitrary fields. -/
theorem counterexample_lPACODIM2a_and_general_zmod2 :
    let P := ZeroMul (LieAlgebra.Q4Lie (ZMod 2)
      (LieAlgebra.Q4Lie.charTwoOuterLam (ZMod 2) 0) (LieAlgebra.Q4Lie.charTwoOuterMu (ZMod 2)))
    let B : P →ₗ[ZMod 2] P →ₗ[ZMod 2] P := LieAlgebra.bracketOnZeroMul (ZMod 2)
    let hB : IsPoissonBracket B := LieAlgebra.isPoissonBracket_bracketOnZeroMul (ZMod 2)
    IsPoissonBracket B ∧
      Module.finrank (ZMod 2) P = 4 ∧
      alpha (ZMod 2) B = 2 ∧
      (∃ A B_sub : Submodule (ZMod 2) P,
        IsAbelian B A ∧ Module.finrank (ZMod 2) A = 2 ∧
        IsSubalgebra B B_sub ∧ Module.finrank (ZMod 2) B_sub = 3 ∧
        A ≤ B_sub ∧ ¬ IsLieIdeal B B_sub) ∧
      beta (ZMod 2) B = 0 ∧
      _root_.LieAlgebra.derivedSeries (ZMod 2) hB.LieAlg 3 ≠ ⊥ ∧
      ¬ _root_.LieAlgebra.IsSolvable hB.LieAlg ∧
      (∀ (lam : Matrix (Fin 2) (Fin 2) (ZMod 2)) (htr : Matrix.trace lam = 0),
        Matrix.det lam ≠ 0 →
          let _ := LieAlgebra.Q3Lie.instLieRing htr; let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
          ¬ Nonempty (hB.LieAlg ≃ₗ⁅ZMod 2⁆ LieAlgebra.Q3Prod (ZMod 2) lam 1)) ∧
      ¬ ∃ m : Matrix (Fin 2) (Fin 2) (ZMod 2), Matrix.trace m = 0 ∧ Irreducible m.charpoly := by
  obtain ⟨hB, hdim, hα, hex, hβ, hds3, hnsol, _, hnoQ3⟩ :=
    counterexample_lPACODIM2a_charTwo (F := ZMod 2) rfl
  exact ⟨hB, hdim, hα, hex, hβ, hds3, hnsol, hnoQ3,
    fun ⟨m, htr, hirr⟩ ↦ LieAlgebra.not_irreducible_charpoly_of_trace_eq_zero_zmod2 m htr hirr⟩

/-- In `AlgebraicClosure (ZMod 2)`, `(2 : AlgebraicClosure (ZMod 2)) = 0`. -/
theorem two_eq_zero_algebraicClosure_zmod2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
  have h : algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 = 0 := by
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rwa [map_ofNat] at h

/-- Over `AlgebraicClosure (ZMod 2)`, the 4-dimensional zero-multiplication Poisson algebra
`ZeroMul (Q4Lie (AlgebraicClosure (ZMod 2)) (charTwoOuterLam _ 0) (charTwoOuterMu _))` is defined
over an algebraically closed field of characteristic `2`, has `finrank = 4`, `alpha = 2 = 4 - 2`,
and `beta = 0` (`beta ≠ 2` and `beta ≠ 1`), with Lie algebra non-solvable and non-isomorphic to
`L1Prod _ γ 1` for every `γ`. -/
theorem counterexample_PACODIM2_algClosed_charTwo :
    let F := AlgebraicClosure (ZMod 2)
    let _ := LieAlgebra.Q4Lie.charTwoOuterLieRing two_eq_zero_algebraicClosure_zmod2 0
    let _ := LieAlgebra.Q4Lie.charTwoOuterLieAlgebra two_eq_zero_algebraicClosure_zmod2 0
    let P := ZeroMul (LieAlgebra.Q4Lie F
      (LieAlgebra.Q4Lie.charTwoOuterLam F 0) (LieAlgebra.Q4Lie.charTwoOuterMu F))
    let B : P →ₗ[F] P →ₗ[F] P := LieAlgebra.bracketOnZeroMul F
    let hB : IsPoissonBracket B := LieAlgebra.isPoissonBracket_bracketOnZeroMul F
    IsAlgClosed F ∧
      (2 : F) = 0 ∧
      IsPoissonBracket B ∧
      Module.finrank F P = 4 ∧
      alpha F B = 2 ∧
      beta F B = 0 ∧
      (beta F B ≠ 2 ∧ beta F B ≠ 1) ∧
      ¬ _root_.LieAlgebra.IsSolvable hB.LieAlg ∧
      (∀ γ : F, ¬ Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ 1)) ∧
      (∀ γ : F, ¬ Nonempty (PoissonEquiv F B (PnBracket F γ 0))) := by
  let F := AlgebraicClosure (ZMod 2)
  have hchar : (2 : F) = 0 := two_eq_zero_algebraicClosure_zmod2
  obtain ⟨hB, hdim, hα, -, hβ, -, hnsol, hnoL1, -⟩ := counterexample_lPACODIM2a_charTwo hchar
  let _ := LieAlgebra.Q4Lie.charTwoOuterLieRing hchar (0 : F)
  let _ := LieAlgebra.Q4Lie.charTwoOuterLieAlgebra hchar (0 : F)
  have hnoPn : ∀ γ : F, ¬ Nonempty (PoissonEquiv F
      (LieAlgebra.bracketOnZeroMul F (L := LieAlgebra.Q4Lie F
        (LieAlgebra.Q4Lie.charTwoOuterLam F 0) (LieAlgebra.Q4Lie.charTwoOuterMu F)))
      (PnBracket F γ 0)) := by
    rintro γ ⟨ePn⟩
    have hb := beta_congr F ePn
    rw [hβ, Pn.beta_eq F γ 0] at hb
    exact one_ne_zero hb.symm
  exact ⟨inferInstance, hchar, hB, hdim, hα, hβ, ⟨hβ ▸ by decide, hβ ▸ by decide⟩,
    hnsol, hnoL1, hnoPn⟩

end PoissonAlgebra

end Papers.arxiv_2405_05859
