module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kaptsov, "Symmetries of linear and
   nonlinear partial differential equations", arXiv:2405.17973 (v1),
   https://arxiv.org/abs/2405.17973v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_17973/README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2405_17973.MatrixDiffOp
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Admitted Canonical Operators, $L$-Symmetries, and Operator Symmetries

This module formalizes Section 2 of Oleg Kaptsov, *Symmetries of linear and nonlinear partial
differential equations* (`arXiv:2405.17973v1`):

* Canonical prolonged evolutionary operators $X_\eta$ acting on smooth differential expressions
  $F(x, u, u_\alpha)$ of finite jet order $r$ via total derivatives (`prolongedAction`), together
  with confirmation that on a linear system $F(u) = L u$ one has $X_\eta(L u) = L(\eta(u))$
  (`prolongedAction_linearJetOp`), and the nonlinear defining relation $X_\eta(F(u)) = M(F(u))$
  from the Remark after Definition 1 (`AdmitsNonlinearCanonicalOperator`).
* Definition 1 (`AdmitsUniformCanonicalOperator`, `IsLSymmetry`, `LSymmetry`): admitted canonical
  operators satisfying the defining equation $L(\eta(u)) = M(L u)$ and the
  resulting solution-preserving $L$-symmetries $u \mapsto \eta(u)$.
* Proposition 1 (`AdmitsUniformCanonicalOperator.linearCombination`,
  `IsLSymmetry.linearCombination`): real linear combinations
  $\sum_{k=1}^p c_k \eta^k$ of solutions of the defining equations are $L$-symmetries.
* Proposition 2 (`LSymmetry.instMonoid`): $L$-symmetries of $L u = 0$ form a `Monoid` under
  composition of transformations (`1` is the identity transformation $u \mapsto u$, `*` is
  composition $(\eta_1 \cdot \eta_2)(u) = \eta_1(\eta_2(u))$).
* Definition 2 (`IsOperatorSymmetry`, `IsNonPolyOperatorSymmetry`): operator
  symmetries $L S = \mathcal{D} L$, both with and without the side remark excluding polynomials in
  $L$ (`IsPolynomialIn`).
* Proposition 3 (`IsOperatorSymmetry.linearCombination`, `IsOperatorSymmetry.mul`,
  `IsOperatorSymmetry.commutator`) and Remark (`operatorSymmetry_lie_intertwine`): closure of
  operator symmetries under linear combinations, operator product, and commutator
  $[S_1, S_2] = S_1 S_2 - S_2 S_1$.
* Corollary (`operatorSymmetrySubalgebra`, `operatorSymmetryLieSubalgebra`): the associative
  `ℝ`-algebra (`Subalgebra ℝ (MatrixDiffOp Ω m)`) and Lie algebra
  (`LieSubalgebra ℝ (MatrixDiffOp Ω m)`) of operator symmetries.
* Proposition 4 (`IsOperatorSymmetry.admitsUniformCanonicalOperator`,
  `IsOperatorSymmetry.isLSymmetry`): every operator symmetry $S$ generates an $L$-symmetry
  $\eta(u) = S u$ satisfying the defining equation with $M = \mathcal{D}$.

## Main declarations

* `Papers.arxiv_2405_17973.JetIndex`, `Papers.arxiv_2405_17973.JetFiber`: finite-order jet
  index and coordinate fiber up to order $r$.
* `Papers.arxiv_2405_17973.jetExtension`: $r$-jet extension
  $j^r u(x) = (\partial^\alpha u^j(x))_{|\alpha| \le r}$.
* `Papers.arxiv_2405_17973.prolongedAction`: action of the canonical prolonged evolutionary
  operator $X_\eta = \sum_{j, \alpha} D^\alpha(\eta_j(u)) \partial/\partial u^j_\alpha$ on a
  finite-order differential operator.
* `Papers.arxiv_2405_17973.AdmitsUniformCanonicalOperator`,
  `Papers.arxiv_2405_17973.IsLSymmetry`, `Papers.arxiv_2405_17973.LSymmetry`: Definition 1.
* `Papers.arxiv_2405_17973.AdmitsNonlinearCanonicalOperator`: Remark on nonlinear systems
  $X(F(u)) = M(F(u))$.
* `Papers.arxiv_2405_17973.AdmitsUniformCanonicalOperator.linearCombination`,
  `Papers.arxiv_2405_17973.IsLSymmetry.linearCombination`: Proposition 1.
* `Papers.arxiv_2405_17973.LSymmetry.instMonoid`: Proposition 2.
* `Papers.arxiv_2405_17973.IsOperatorSymmetry`,
  `Papers.arxiv_2405_17973.IsNonPolyOperatorSymmetry`: Definition 2.
* `Papers.arxiv_2405_17973.IsOperatorSymmetry.linearCombination`,
  `Papers.arxiv_2405_17973.IsOperatorSymmetry.mul`,
  `Papers.arxiv_2405_17973.IsOperatorSymmetry.commutator`,
  `Papers.arxiv_2405_17973.operatorSymmetry_lie_intertwine`: Proposition 3 and Remark.
* `Papers.arxiv_2405_17973.operatorSymmetrySubalgebra`,
  `Papers.arxiv_2405_17973.operatorSymmetryLieSubalgebra`: Corollary.
* `Papers.arxiv_2405_17973.IsOperatorSymmetry.isLSymmetry`: Proposition 4.

## Source correspondence

* `main.tex` (`arXiv:2405.17973v1`), Section 2, lines 69–170:
  Definition 1, Remark (lines 90–93), Proposition 1, Proposition 2 (lines 115–119), Definition
  2, Proposition 3
  (lines 136–152), Remark (lines 153–157), Corollary (lines 158–160), Proposition 4
  (lines 161–169).

## Formalization notes

* Definition 2 (line 131) adds the side remark "It is assumed that $S$ is not a polynomial in
  $L$." Under that strict exclusion (`IsNonPolyOperatorSymmetry`), neither Proposition 3 (closure
  under $b_1 S_1 + b_2 S_2$, $S_1 S_2$, and $[S_1, S_2]$) nor the Corollary (associative
  `ℝ`-algebra and Lie algebra, which require `0` and `1` and closure under sums, products, and
  brackets) holds literally. We formalize `IsOperatorSymmetry L S` as the algebraic defining
  equation $L S = \mathcal{D} L$ for Proposition 3, the Corollary, and
  Proposition 4, while also defining `IsNonPolyOperatorSymmetry L S` and proving explicit
  counterexamples in `ErrataExamples.lean` (documented in
  `Papers/arxiv_2405_17973/README.md#formalization-notes`).
-/

public noncomputable section

open Finset TopologicalSpace
open scoped ContDiff

namespace Papers.arxiv_2405_17973

section ProlongedCanonicalOperator

variable {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Multi-indices `α : Fin n → ℕ` of order `∑ i, α i ≤ r` indexing partial derivatives up to order
`r`. -/
@[ext]
structure JetIndex (n r : ℕ) : Type where
  /-- Multi-index entries `α₁, ..., αₙ`. -/
  val : Fin n → ℕ
  /-- Total derivative order bound `|α| ≤ r`. -/
  sum_le : ∑ i, val i ≤ r

namespace JetIndex

/-- Decidable equality on multi-index jet coordinates `JetIndex n r`. -/
instance instDecidableEq (n r : ℕ) : DecidableEq (JetIndex n r) :=
  fun a b ↦ decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ JetIndex.ext h, fun h ↦ congrArg JetIndex.val h⟩

/-- `Fintype` instance on `JetIndex n r` via bounded coordinate tuples `Fin n → Fin (r + 1)`. -/
instance instFintype (n r : ℕ) : Fintype (JetIndex n r) :=
  let e : JetIndex n r ≃ { f : Fin n → Fin (r + 1) // ∑ i, (f i).1 ≤ r } :=
    { toFun := fun α ↦ ⟨fun i ↦
        ⟨α.val i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans α.sum_le)⟩,
        α.sum_le⟩
      invFun := fun f ↦ ⟨fun i ↦ (f.1 i).1, f.2⟩
      left_inv := fun α ↦ by ext i; rfl
      right_inv := fun f ↦ by ext i; rfl }
  Fintype.ofEquiv _ e.symm

end JetIndex

/-- Fiber of the `r`-th order jet space of `m` dependent variables: maps assigning a real value
`u^j_α` to each component `j : Fin m` and multi-index `α` with `|α| ≤ r`. -/
abbrev JetFiber (n m r : ℕ) : Type :=
  Fin m → JetIndex n r → ℝ

/-- The `r`-jet extension of a tuple of smooth functions `u : Fin m → SmoothMap Ω ℝ` at `x : Ω`,
recording `(∂^α u^j)(x)` for all `j : Fin m` and `|α| ≤ r`. -/
def jetExtension (r : ℕ) (u : Fin m → SmoothMap Ω ℝ) (x : Ω) :
    JetFiber n m r :=
  fun j α ↦ multiIndexPartialDeriv Ω α.1 (u j) x

@[simp]
theorem jetExtension_apply (r : ℕ) (u : Fin m → SmoothMap Ω ℝ) (x : Ω)
    (j : Fin m) (α : JetIndex n r) :
    jetExtension r u x j α = multiIndexPartialDeriv Ω α.1 (u j) x := by
  rfl

/-- Total derivative vector `(D^α η_j(u))(x)` of a characteristic tuple
`η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)` evaluated on `u` at `x : Ω`, matching the
coefficients `D^α η_j` in Equation (3). On a smooth section `u`, the total derivative
`D_{x_i}(η_j(u))` coincides with the partial derivative `∂_{x_i}(x ↦ η_j(u)(x))` on `Ω`. -/
def totalDerivJet (r : ℕ)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ))
    (u : Fin m → SmoothMap Ω ℝ) (x : Ω) : JetFiber n m r :=
  jetExtension r (η u) x

@[simp]
theorem totalDerivJet_apply (r : ℕ)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ))
    (u : Fin m → SmoothMap Ω ℝ) (x : Ω) (j : Fin m) (α : JetIndex n r) :
    totalDerivJet r η u x j α = multiIndexPartialDeriv Ω α.1 (η u j) x := by
  rfl

/-- Action of the canonical prolonged evolutionary operator
`X_η = ∑_{j, |α| ≤ r} (D^α η_j) ∂/∂u^j_α` (Equation (3)) on an `r`-th order smooth
differential operator `F : Ω → JetFiber n m r → (Fin m → ℝ)`, evaluated along a smooth tuple
`u : Fin m → SmoothMap Ω ℝ` at `x : Ω` via directional differentiation in the jet fiber:
`(X_η F)(u)(x) = d/dε|_{ε=0} F(x, j^r u(x) + ε j^r(η(u))(x))`. -/
def prolongedAction (r : ℕ)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ))
    (F : Ω → JetFiber n m r → (Fin m → ℝ))
    (u : Fin m → SmoothMap Ω ℝ) (x : Ω) : Fin m → ℝ :=
  fderiv ℝ (F x) (jetExtension r u x) (totalDerivJet r η u x)

theorem prolongedAction_def (r : ℕ)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ))
    (F : Ω → JetFiber n m r → (Fin m → ℝ))
    (u : Fin m → SmoothMap Ω ℝ) (x : Ω) :
    prolongedAction r η F u x =
      fderiv ℝ (F x) (jetExtension r u x) (totalDerivJet r η u x) := by
  rfl

/-- Jet representation of the explicit `k`-th order linear matrix differential operator
`matrixCoordDiffOp Ω k A` on `JetFiber n m k`. -/
def linearJetOp (k : ℕ)
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ))
    (x : Ω) (z : JetFiber n m k) : Fin m → ℝ :=
  fun i ↦ ∑ α : JetIndex n k, ∑ j : Fin m, A α.1 i j x * z j α

private theorem sum_range_piAntidiag_eq_univ (k : ℕ) {β : Type*} [AddCommMonoid β]
    (f : (Fin n → ℕ) → β) :
    (∑ s ∈ range (k + 1), ∑ α ∈ piAntidiag univ s, f α) =
      ∑ α : JetIndex n k, f α.1 := by
  classical
  let g : JetIndex n k → Σ s : Fin (k + 1), { α : Fin n → ℕ // α ∈ piAntidiag univ s.1 } :=
    fun α ↦ ⟨⟨∑ i, α.1 i, Nat.lt_succ_of_le α.2⟩,
      ⟨α.1, Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩⟩⟩
  let g_inv : (Σ s : Fin (k + 1), { α : Fin n → ℕ // α ∈ piAntidiag univ s.1 }) → JetIndex n k :=
    fun p ↦ ⟨p.2.1, by
      have h1 : ∑ i, p.2.1 i = p.1.1 := (Finset.mem_piAntidiag.mp p.2.2).1
      omega⟩
  let e : JetIndex n k ≃ Σ s : Fin (k + 1), { α : Fin n → ℕ // α ∈ piAntidiag univ s.1 } :=
    { toFun := g
      invFun := g_inv
      left_inv := fun α ↦ by ext i; rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨s, hs⟩, ⟨α, hα⟩⟩
        have h1 : ∑ i, α i = s := (Finset.mem_piAntidiag.mp hα).1
        ext
        · exact h1
        · rfl }
  rw [← Equiv.sum_comp e.symm (fun α : JetIndex n k ↦ f α.1)]
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun s ↦ ∑ α ∈ piAntidiag univ s, f α) (k + 1)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact (Finset.sum_coe_sort (piAntidiag univ s.1) f).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- Evaluating `linearJetOp k A` on the `k`-jet extension `jetExtension k u x` recovers the linear
matrix differential operator `matrixCoordDiffOp Ω k A`. -/
theorem linearJetOp_jetExtension (k : ℕ)
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ))
    (u : Fin m → SmoothMap Ω ℝ) (x : Ω) (i : Fin m) :
    linearJetOp k A x (jetExtension k u x) i = (matrixCoordDiffOp Ω k A).apply u i x := by
  rw [matrixCoordDiffOp_apply]
  have hval : ((∑ s ∈ range (k + 1), ∑ α ∈ piAntidiag univ s,
      ∑ j : Fin m, A α i j * multiIndexPartialDeriv Ω α (u j)) x) =
      ∑ s ∈ range (k + 1), ∑ α ∈ piAntidiag univ s,
        ∑ j : Fin m, A α i j x * multiIndexPartialDeriv Ω α (u j) x := by
    simp
  rw [hval, sum_range_piAntidiag_eq_univ]
  rfl

/-- Coordinate expansion of `prolongedAction` in terms of `∑_{j, |α| ≤ r} D^α η_j ∂F/∂u^j_α`,
matching Equation (3). -/
theorem prolongedAction_eq_sum (r : ℕ)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ))
    (F : Ω → JetFiber n m r → (Fin m → ℝ))
    (u : Fin m → SmoothMap Ω ℝ) (x : Ω)
    (hF : DifferentiableAt ℝ (F x) (jetExtension r u x)) (i : Fin m) :
    prolongedAction r η F u x i =
      ∑ j : Fin m, ∑ α : JetIndex n r,
        totalDerivJet r η u x j α *
          fderiv ℝ (fun z : JetFiber n m r ↦ F x z i) (jetExtension r u x)
            (Pi.single j (Pi.single α 1)) := by
  classical
  have hdecomp : totalDerivJet r η u x =
      ∑ j : Fin m, ∑ α : JetIndex n r,
        (totalDerivJet r η u x j α) •
          (Pi.single j (Pi.single α (1 : ℝ)) : JetFiber n m r) := by
    ext j₀ α₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single j₀]
    · simp [Pi.single_apply]
    · intro j _ hj; simp [hj.symm]
    · intro hj; exact (hj (Finset.mem_univ j₀)).elim
  have hi : HasFDerivAt (fun z : JetFiber n m r ↦ F x z i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        (fderiv ℝ (F x) (jetExtension r u x))) (jetExtension r u x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp
      (jetExtension r u x) hF.hasFDerivAt
  have hproj : prolongedAction r η F u x i =
      fderiv ℝ (fun z : JetFiber n m r ↦ F x z i) (jetExtension r u x)
        (totalDerivJet r η u x) := by
    rw [hi.fderiv]
    rfl
  rw [hproj]
  conv_lhs => rw [hdecomp]
  simp [map_sum, map_smul, smul_eq_mul]

private def linearJetOpCLM (k : ℕ)
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ))
    (x : Ω) : JetFiber n m k →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i₀ ↦
    ∑ α : JetIndex n k, ∑ j : Fin m,
      (A α.1 i₀ j x) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIndex n k ↦ ℝ) α).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ JetIndex n k → ℝ) j))

private theorem linearJetOp_eq_clm (k : ℕ)
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ))
    (x : Ω) : linearJetOp k A x = ⇑(linearJetOpCLM k A x) := by
  ext z i₀
  simp [linearJetOpCLM, linearJetOp]

/-- For a linear differential operator `F(x, j^k u(x)) = (L u)(x)` given by `linearJetOp k A`,
applying the prolonged canonical operator `X_η` yields `X_η(L u) = L(η(u))`, confirming why
Definition 1 (`L η = M L u`) specializes the nonlinear condition `X(L(u)) = M(L(u))`. -/
theorem prolongedAction_linearJetOp (k : ℕ)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ))
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ))
    (u : Fin m → SmoothMap Ω ℝ) (x : Ω) (i : Fin m) :
    prolongedAction k η (linearJetOp k A) u x i =
      (matrixCoordDiffOp Ω k A).apply (η u) i x := by
  let Lx := linearJetOpCLM k A x
  have hLx : linearJetOp k A x = ⇑Lx := linearJetOp_eq_clm k A x
  unfold prolongedAction
  rw [hLx, Lx.fderiv]
  change Lx (totalDerivJet k η u x) i = _
  rw [← congrFun (congrFun hLx (totalDerivJet k η u x)) i]
  exact linearJetOp_jetExtension k A (η u) x i

/-- Remark after Definition 1 (lines 90–93): a nonlinear PDE system `F(x, j^r u(x)) = 0` of order
`r` admits the canonical operator `X_η` if for every smooth `u`, `F x` is Fréchet differentiable
at `jetExtension r u x` (`DifferentiableAt ℝ (F x) (jetExtension r u x)`) for all `x : Ω`, and
there exist a smooth residual tuple `Fu` representing `x ↦ F(x, j^r u(x))` and a matrix
differential operator `M` such that `X_η(F(u)) = M(Fu)` on `Ω`. -/
def AdmitsNonlinearCanonicalOperator (r : ℕ)
    (F : Ω → JetFiber n m r → (Fin m → ℝ))
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)) : Prop :=
  ∀ u : Fin m → SmoothMap Ω ℝ,
    (∀ x : Ω, DifferentiableAt ℝ (F x) (jetExtension r u x)) ∧
    ∃ Fu : Fin m → SmoothMap Ω ℝ,
      (∀ x : Ω, ∀ i : Fin m, Fu i x = F x (jetExtension r u x) i) ∧
      ∃ M : MatrixDiffOp Ω m,
        ∀ x : Ω, ∀ i : Fin m, prolongedAction r η F u x i = M.apply Fu i x

theorem admitsNonlinearCanonicalOperator_iff (r : ℕ)
    (F : Ω → JetFiber n m r → (Fin m → ℝ))
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)) :
    AdmitsNonlinearCanonicalOperator r F η ↔
      ∀ u : Fin m → SmoothMap Ω ℝ,
        (∀ x : Ω, DifferentiableAt ℝ (F x) (jetExtension r u x)) ∧
        ∃ Fu : Fin m → SmoothMap Ω ℝ,
          (∀ x : Ω, ∀ i : Fin m, Fu i x = F x (jetExtension r u x) i) ∧
          ∃ M : MatrixDiffOp Ω m,
            ∀ x : Ω, ∀ i : Fin m, prolongedAction r η F u x i = M.apply Fu i x :=
  Iff.rfl

/-- Extracting Fréchet differentiability of `F x` at `jetExtension r u x` from
`AdmitsNonlinearCanonicalOperator r F η`. -/
theorem AdmitsNonlinearCanonicalOperator.differentiableAt {r : ℕ}
    {F : Ω → JetFiber n m r → (Fin m → ℝ)}
    {η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)}
    (h : AdmitsNonlinearCanonicalOperator r F η)
    (u : Fin m → SmoothMap Ω ℝ) (x : Ω) :
    DifferentiableAt ℝ (F x) (jetExtension r u x) :=
  (h u).1 x

end ProlongedCanonicalOperator

-- Non-differentiable operators such as `|z 0 0|` are excluded by `DifferentiableAt` at `u = 0`.
example :
    let Ω : Opens (EuclideanSpace ℝ (Fin 0)) := ⊤
    let F : Ω → JetFiber 0 1 0 → (Fin 1 → ℝ) := fun _ z _ ↦ |z 0 ⟨0, by simp⟩|
    let η : (Fin 1 → SmoothMap Ω ℝ) → (Fin 1 → SmoothMap Ω ℝ) := fun _ _ ↦ SmoothMap.const 1
    ¬ AdmitsNonlinearCanonicalOperator 0 F η := by
  intro Ω F η h
  have hjet : jetExtension 0 (0 : Fin 1 → SmoothMap Ω ℝ) ⟨0, trivial⟩ = 0 := by
    ext j α
    simp
  have hd : DifferentiableAt ℝ (F ⟨0, trivial⟩) 0 := by
    rw [← hjet]
    exact h.differentiableAt 0 ⟨0, trivial⟩
  let L : ℝ →L[ℝ] JetFiber 0 1 0 :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hdL : DifferentiableAt ℝ (F ⟨0, trivial⟩) (L 0) := by
    rw [L.map_zero]
    exact hd
  have hcomp : P ∘ (F ⟨0, trivial⟩ ∘ L) = (abs : ℝ → ℝ) := by
    ext t
    simp [F, L, P]
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    rw [← hcomp]
    exact P.comp_differentiableAt (hdL.comp_continuousLinearMap L 0)
  exact not_differentiableAt_abs_zero habs

section LSolverAndSymmetries

variable {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Definition 1 (uniform operator form)**: The linear PDE system
`L u = 0` admits the canonical operator with characteristic map
`η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)` with uniform operator `M` if there exists a
single matrix differential operator `M : MatrixDiffOp Ω m` satisfying the defining equation
`L (η u) = M (L u)` for every smooth tuple `u`. -/
def AdmitsUniformCanonicalOperator (L : MatrixDiffOp Ω m)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)) : Prop :=
  ∃ M : MatrixDiffOp Ω m, ∀ u : Fin m → SmoothMap Ω ℝ, L.apply (η u) = M.apply (L.apply u)

@[simp]
theorem admitsUniformCanonicalOperator_iff (L : MatrixDiffOp Ω m)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)) :
    AdmitsUniformCanonicalOperator L η ↔
      ∃ M : MatrixDiffOp Ω m, ∀ u : Fin m → SmoothMap Ω ℝ,
        L.apply (η u) = M.apply (L.apply u) :=
  Iff.rfl

/-- **Definition 1 ($L$-symmetry)** (`\label{Sym}`, lines 81–96): A transformation `u ↦ η u` on
tuples of smooth functions is an `$L$-symmetry` of `L u = 0` if for every smooth tuple `u` there
exists a matrix differential operator `M` satisfying the defining equation `L (η u) = M (L u)`. -/
def IsLSymmetry (L : MatrixDiffOp Ω m)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)) : Prop :=
  ∀ u : Fin m → SmoothMap Ω ℝ, ∃ M : MatrixDiffOp Ω m, L.apply (η u) = M.apply (L.apply u)

@[simp]
theorem isLSymmetry_iff (L : MatrixDiffOp Ω m)
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)) :
    IsLSymmetry L η ↔
      ∀ u : Fin m → SmoothMap Ω ℝ, ∃ M : MatrixDiffOp Ω m,
        L.apply (η u) = M.apply (L.apply u) :=
  Iff.rfl

/-- Every uniform canonical operator `∃ M, ∀ u, L(η u) = M(L u)` defines an `$L$-symmetry`. -/
theorem AdmitsUniformCanonicalOperator.isLSymmetry {L : MatrixDiffOp Ω m}
    {η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)}
    (h : AdmitsUniformCanonicalOperator L η) : IsLSymmetry L η := by
  rcases h with ⟨M, hM⟩
  exact fun u ↦ ⟨M, hM u⟩

/-- Consequence of Definition 1 (lines 94–96): every `$L$-symmetry` maps solutions of `L u = 0` to
solutions of `L u = 0`. -/
theorem IsLSymmetry.mapsTo_solutions {L : MatrixDiffOp Ω m}
    {η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)}
    (hη : IsLSymmetry L η) {u : Fin m → SmoothMap Ω ℝ}
    (hu : IsLinearPdeSolution L u) :
    IsLinearPdeSolution L (η u) := by
  rcases hη u with ⟨M, hM⟩
  rw [isLinearPdeSolution_iff] at hu ⊢
  rw [hM, hu, MatrixDiffOp.apply_map_zero]

/-- Specialization of `AdmitsNonlinearCanonicalOperator` to the linear system `matrixCoordDiffOp`
coincides with `IsLSymmetry`. -/
theorem admitsNonlinearCanonicalOperator_linearJetOp_iff (k : ℕ)
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ))
    (η : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)) :
    AdmitsNonlinearCanonicalOperator k (linearJetOp k A) η ↔
      IsLSymmetry (matrixCoordDiffOp Ω k A) η := by
  constructor
  · intro h u
    rcases (h u).2 with ⟨Fu, hFu, M, hM⟩
    refine ⟨M, ?_⟩
    have hFu_eq : Fu = (matrixCoordDiffOp Ω k A).apply u := by
      ext j y
      rw [hFu y j, linearJetOp_jetExtension]
    subst hFu_eq
    ext i x
    have h1 := hM x i
    rw [prolongedAction_linearJetOp] at h1
    exact h1
  · intro h u
    rcases h u with ⟨M, hM⟩
    refine ⟨fun x ↦ ?_, (matrixCoordDiffOp Ω k A).apply u,
      fun x i ↦ (linearJetOp_jetExtension k A u x i).symm, M, fun x i ↦ ?_⟩
    · rw [linearJetOp_eq_clm]
      exact (linearJetOpCLM k A x).differentiableAt
    · rw [prolongedAction_linearJetOp, hM]

/-- **Proposition 1 (uniform operator form)** (`\label{Mk}`, lines 99–113): If
`η¹, ..., ηᵖ` satisfy the defining equations `L(ηᵏ u) = Mₖ(L u)` for all `u`, then for any real
constants `c₁, ..., cₚ ∈ ℝ`, the linear combination `u ↦ ∑_{k=1}^p c_k η^k(u)` satisfies
`L(∑ c_k η^k(u)) = (∑ c_k M_k)(L u)` and hence is a uniform `$L$-symmetry` of `L u = 0`. -/
theorem AdmitsUniformCanonicalOperator.linearCombination {L : MatrixDiffOp Ω m} {p : ℕ}
    (η : Fin p → (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ))
    (c : Fin p → ℝ)
    (hη : ∀ k : Fin p, AdmitsUniformCanonicalOperator L (η k)) :
    AdmitsUniformCanonicalOperator L (fun u ↦ ∑ k : Fin p, c k • η k u) := by
  choose M hM using hη
  refine ⟨∑ k : Fin p, c k • M k, fun u ↦ ?_⟩
  rw [MatrixDiffOp.apply_map_sum, MatrixDiffOp.apply_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MatrixDiffOp.apply_map_smul, MatrixDiffOp.apply_smul, hM k u]

/-- **Proposition 1** (`\label{Mk}`, lines 99–113): If `η¹, ..., ηᵖ` are solutions of
the defining equations `L(η^k(u)) = M_k(L u)`, then `u ↦ ∑_{k=1}^p c_k η^k(u)` is an `$L$-symmetry`
of `L u = 0` for any `c : Fin p → ℝ`. -/
theorem IsLSymmetry.linearCombination {L : MatrixDiffOp Ω m} {p : ℕ}
    (η : Fin p → (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ))
    (c : Fin p → ℝ)
    (hη : ∀ k : Fin p, IsLSymmetry L (η k)) :
    IsLSymmetry L (fun u ↦ ∑ k : Fin p, c k • η k u) := by
  intro u
  choose M hM using fun k ↦ hη k u
  refine ⟨∑ k : Fin p, c k • M k, ?_⟩
  rw [MatrixDiffOp.apply_map_sum, MatrixDiffOp.apply_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MatrixDiffOp.apply_map_smul, MatrixDiffOp.apply_smul, hM k]

/-- The identity transformation `u ↦ u` is a uniform `$L$-symmetry` with `M = 1`. -/
theorem admitsUniformCanonicalOperator_id (L : MatrixDiffOp Ω m) :
    AdmitsUniformCanonicalOperator L id :=
  ⟨1, fun u ↦ by simp⟩

/-- The identity transformation `u ↦ u` is an `$L$-symmetry`. -/
theorem isLSymmetry_id (L : MatrixDiffOp Ω m) :
    IsLSymmetry L id :=
  (admitsUniformCanonicalOperator_id L).isLSymmetry

/-- Composition of two uniform `$L$-symmetries` `L(η₁ v) = M₁(L v)` and `L(η₂ u) = M₂(L u)` is a
uniform `$L$-symmetry` with `L(η₁(η₂ u)) = (M₁ * M₂)(L u)`. -/
theorem AdmitsUniformCanonicalOperator.comp {L : MatrixDiffOp Ω m}
    {η₁ η₂ : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)}
    (h₁ : AdmitsUniformCanonicalOperator L η₁)
    (h₂ : AdmitsUniformCanonicalOperator L η₂) :
    AdmitsUniformCanonicalOperator L (η₁ ∘ η₂) := by
  rcases h₁ with ⟨M₁, hM₁⟩
  rcases h₂ with ⟨M₂, hM₂⟩
  refine ⟨M₁ * M₂, fun u ↦ ?_⟩
  simp [Function.comp, hM₁ (η₂ u), hM₂ u]

/-- Composition of two `$L$-symmetries` is an `$L$-symmetry`: if `L(η₂ u) = M₂(L u)` and
`L(η₁(η₂ u)) = M₁(L(η₂ u))`, then `L((η₁ ∘ η₂) u) = (M₁ * M₂)(L u)`. -/
theorem IsLSymmetry.comp {L : MatrixDiffOp Ω m}
    {η₁ η₂ : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)}
    (h₁ : IsLSymmetry L η₁) (h₂ : IsLSymmetry L η₂) :
    IsLSymmetry L (η₁ ∘ η₂) := by
  intro u
  rcases h₂ u with ⟨M₂, hM₂⟩
  rcases h₁ (η₂ u) with ⟨M₁, hM₁⟩
  refine ⟨M₁ * M₂, ?_⟩
  simp [Function.comp, hM₁, hM₂]

/-- Bundled `$L$-symmetry` of the linear PDE system `L u = 0`. -/
structure LSymmetry (L : MatrixDiffOp Ω m) where
  /-- Underlying transformation `u ↦ η(u)` on smooth tuples. -/
  toFun : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)
  /-- Proof that `toFun` satisfies the defining equation `L(η u) = M_u(L u)`. -/
  isLSymmetry' : IsLSymmetry L toFun

namespace LSymmetry

instance instFunLike (L : MatrixDiffOp Ω m) :
    FunLike (LSymmetry L) (Fin m → SmoothMap Ω ℝ) (Fin m → SmoothMap Ω ℝ) where
  coe := LSymmetry.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {L : MatrixDiffOp Ω m} {η₁ η₂ : LSymmetry L}
    (h : ∀ u : Fin m → SmoothMap Ω ℝ, η₁ u = η₂ u) : η₁ = η₂ :=
  DFunLike.ext η₁ η₂ h

/-- Every `η : LSymmetry L` satisfies `IsLSymmetry L η`. -/
theorem isLSymmetry {L : MatrixDiffOp Ω m} (η : LSymmetry L) : IsLSymmetry L η :=
  η.isLSymmetry'

/-- **Proposition 2** (lines 115–119): The set of `$L$-symmetries` of the system `L u = 0` forms a
monoid under the composition operation. -/
instance instMonoid (L : MatrixDiffOp Ω m) : Monoid (LSymmetry L) where
  mul η₁ η₂ := ⟨η₁ ∘ η₂, η₁.isLSymmetry.comp η₂.isLSymmetry⟩
  one := ⟨id, isLSymmetry_id L⟩
  mul_assoc _ _ _ := by ext u; rfl
  one_mul _ := by ext u; rfl
  mul_one _ := by ext u; rfl

@[simp]
theorem one_apply {L : MatrixDiffOp Ω m} (u : Fin m → SmoothMap Ω ℝ) :
    (1 : LSymmetry L) u = u := by
  rfl

@[simp]
theorem mul_apply {L : MatrixDiffOp Ω m} (η₁ η₂ : LSymmetry L)
    (u : Fin m → SmoothMap Ω ℝ) :
    (η₁ * η₂) u = η₁ (η₂ u) := by
  rfl

/-- Iterated powers `η ^ r` in the `$L$-symmetry` monoid act on solutions of `L u = 0`. -/
theorem pow_mapsTo_solutions {L : MatrixDiffOp Ω m} (η : LSymmetry L) (r : ℕ)
    {u : Fin m → SmoothMap Ω ℝ} (hu : IsLinearPdeSolution L u) :
    IsLinearPdeSolution L ((η ^ r) u) :=
  (η ^ r).isLSymmetry.mapsTo_solutions hu

end LSymmetry

/-- Bundled uniform `$L$-symmetry` of `L u = 0` (`AdmitsUniformCanonicalOperator`), where a single
operator `M` works for all smooth tuples `u`. -/
structure UniformLSymmetry (L : MatrixDiffOp Ω m) where
  /-- Underlying transformation `u ↦ η(u)` on smooth tuples. -/
  toFun : (Fin m → SmoothMap Ω ℝ) → (Fin m → SmoothMap Ω ℝ)
  /-- Proof that `toFun` admits a uniform canonical operator `L (η u) = M (L u)`. -/
  admitsUniform' : AdmitsUniformCanonicalOperator L toFun

namespace UniformLSymmetry

instance instFunLike (L : MatrixDiffOp Ω m) :
    FunLike (UniformLSymmetry L) (Fin m → SmoothMap Ω ℝ) (Fin m → SmoothMap Ω ℝ) where
  coe := UniformLSymmetry.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {L : MatrixDiffOp Ω m} {η₁ η₂ : UniformLSymmetry L}
    (h : ∀ u : Fin m → SmoothMap Ω ℝ, η₁ u = η₂ u) : η₁ = η₂ :=
  DFunLike.ext η₁ η₂ h

/-- Forget the uniform operator `M` to obtain an `LSymmetry L`. -/
def toLSymmetry {L : MatrixDiffOp Ω m} (η : UniformLSymmetry L) : LSymmetry L :=
  ⟨η.toFun, η.admitsUniform'.isLSymmetry⟩

/-- **Proposition 2 (uniform operator form)** (lines 115–119): Uniform `$L$-symmetries` of
`L u = 0` also form a monoid under composition. -/
instance instMonoid (L : MatrixDiffOp Ω m) : Monoid (UniformLSymmetry L) where
  mul η₁ η₂ := ⟨η₁ ∘ η₂, η₁.admitsUniform'.comp η₂.admitsUniform'⟩
  one := ⟨id, admitsUniformCanonicalOperator_id L⟩
  mul_assoc _ _ _ := by ext u; rfl
  one_mul _ := by ext u; rfl
  mul_one _ := by ext u; rfl

@[simp]
theorem one_apply {L : MatrixDiffOp Ω m} (u : Fin m → SmoothMap Ω ℝ) :
    (1 : UniformLSymmetry L) u = u := by
  rfl

@[simp]
theorem mul_apply {L : MatrixDiffOp Ω m} (η₁ η₂ : UniformLSymmetry L)
    (u : Fin m → SmoothMap Ω ℝ) :
    (η₁ * η₂) u = η₁ (η₂ u) := by
  rfl

end UniformLSymmetry

end LSolverAndSymmetries

section OperatorSymmetries

variable {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Definition 2** (`\label{Sym2}`, lines 124–129): A matrix differential operator
`S : MatrixDiffOp Ω m` is an *operator symmetry* of `L u = 0` if there exists a matrix differential
operator `𝒟 : MatrixDiffOp Ω m` such that `L * S = 𝒟 * L`. -/
def IsOperatorSymmetry (L S : MatrixDiffOp Ω m) : Prop :=
  ∃ D : MatrixDiffOp Ω m, L * S = D * L

@[simp]
theorem isOperatorSymmetry_iff (L S : MatrixDiffOp Ω m) :
    IsOperatorSymmetry L S ↔ ∃ D : MatrixDiffOp Ω m, L * S = D * L :=
  Iff.rfl

/-- Predicate stating that `S : MatrixDiffOp Ω m` is a real polynomial in `L`, i.e.,
`S = Polynomial.aeval L p` for some `p : Polynomial ℝ`. -/
def IsPolynomialIn (L S : MatrixDiffOp Ω m) : Prop :=
  ∃ p : Polynomial ℝ, Polynomial.aeval L p = S

@[simp]
theorem isPolynomialIn_iff (L S : MatrixDiffOp Ω m) :
    IsPolynomialIn L S ↔ ∃ p : Polynomial ℝ, Polynomial.aeval L p = S :=
  Iff.rfl

/-- Strict non-polynomial variant of Definition 2 (line 131: "It is assumed that `S` is not a
polynomial in `L`"). As documented in `Papers/arxiv_2405_17973/README.md#formalization-notes` and
proved in `ErrataExamples.lean`, excluding polynomials in `L` breaks closure under `0`, linear
combinations, products, and commutators in Proposition 3 and the Corollary. -/
def IsNonPolyOperatorSymmetry (L S : MatrixDiffOp Ω m) : Prop :=
  IsOperatorSymmetry L S ∧ ¬ IsPolynomialIn L S

@[simp]
theorem isNonPolyOperatorSymmetry_iff (L S : MatrixDiffOp Ω m) :
    IsNonPolyOperatorSymmetry L S ↔ IsOperatorSymmetry L S ∧ ¬ IsPolynomialIn L S :=
  Iff.rfl

/-- Every polynomial in `L` satisfies the operator symmetry equation `L * p(L) = p(L) * L`. -/
theorem IsPolynomialIn.isOperatorSymmetry {L S : MatrixDiffOp Ω m}
    (h : IsPolynomialIn L S) : IsOperatorSymmetry L S := by
  rcases h with ⟨p, rfl⟩
  refine ⟨Polynomial.aeval L p, ?_⟩
  have hL : Polynomial.aeval L (Polynomial.X : Polynomial ℝ) = L := Polynomial.aeval_X L
  calc
    L * Polynomial.aeval L p
        = Polynomial.aeval L (Polynomial.X : Polynomial ℝ) * Polynomial.aeval L p := by rw [hL]
    _ = Polynomial.aeval L ((Polynomial.X : Polynomial ℝ) * p) := (map_mul _ _ _).symm
    _ = Polynomial.aeval L (p * (Polynomial.X : Polynomial ℝ)) := by rw [mul_comm]
    _ = Polynomial.aeval L p * Polynomial.aeval L (Polynomial.X : Polynomial ℝ) := map_mul _ _ _
    _ = Polynomial.aeval L p * L := by rw [hL]

/-- Line 134: An operator symmetry `S` transforms solutions of `L u = 0` into solutions of
`L u = 0`. -/
theorem IsOperatorSymmetry.mapsTo_solutions {L S : MatrixDiffOp Ω m}
    (hS : IsOperatorSymmetry L S) {u : Fin m → SmoothMap Ω ℝ}
    (hu : IsLinearPdeSolution L u) :
    IsLinearPdeSolution L (S.apply u) := by
  rcases hS with ⟨D, hD⟩
  rw [isLinearPdeSolution_iff] at hu ⊢
  have happ := congrArg (fun P : MatrixDiffOp Ω m ↦ P.apply u) hD
  simp only [MatrixDiffOp.apply_mul] at happ
  rw [happ, hu, MatrixDiffOp.apply_map_zero]

/-- **Proposition 3 (linear combination)** (lines 137–147): If `S₁` and `S₂` are operator symmetries
of `L u = 0`, then `b₁ • S₁ + b₂ • S₂` is an operator symmetry for any `b₁, b₂ ∈ ℝ`. -/
theorem IsOperatorSymmetry.linearCombination {L S₁ S₂ : MatrixDiffOp Ω m}
    (h₁ : IsOperatorSymmetry L S₁) (h₂ : IsOperatorSymmetry L S₂) (b₁ b₂ : ℝ) :
    IsOperatorSymmetry L (b₁ • S₁ + b₂ • S₂) := by
  rcases h₁ with ⟨D₁, hD₁⟩
  rcases h₂ with ⟨D₂, hD₂⟩
  refine ⟨b₁ • D₁ + b₂ • D₂, ?_⟩
  calc
    L * (b₁ • S₁ + b₂ • S₂) = b₁ • (L * S₁) + b₂ • (L * S₂) := by
      rw [mul_add, mul_smul_comm, mul_smul_comm]
    _ = b₁ • (D₁ * L) + b₂ • (D₂ * L) := by rw [hD₁, hD₂]
    _ = (b₁ • D₁ + b₂ • D₂) * L := by rw [add_mul, smul_mul_assoc, smul_mul_assoc]

/-- **Proposition 3 (product)** (lines 137–148): If `S₁` and `S₂` are operator symmetries of
`L u = 0`, then `S₁ * S₂` is an operator symmetry. -/
theorem IsOperatorSymmetry.mul {L S₁ S₂ : MatrixDiffOp Ω m}
    (h₁ : IsOperatorSymmetry L S₁) (h₂ : IsOperatorSymmetry L S₂) :
    IsOperatorSymmetry L (S₁ * S₂) := by
  rcases h₁ with ⟨D₁, hD₁⟩
  rcases h₂ with ⟨D₂, hD₂⟩
  refine ⟨D₁ * D₂, ?_⟩
  calc
    L * (S₁ * S₂) = (L * S₁) * S₂ := (mul_assoc L S₁ S₂).symm
    _ = (D₁ * L) * S₂ := by rw [hD₁]
    _ = D₁ * (L * S₂) := mul_assoc D₁ L S₂
    _ = D₁ * (D₂ * L) := by rw [hD₂]
    _ = (D₁ * D₂) * L := (mul_assoc D₁ D₂ L).symm

/-- **Proposition 3 (commutator)** (lines 137–151): If `S₁` and `S₂` are operator symmetries of
`L u = 0`, then `S₁ * S₂ - S₂ * S₁` is an operator symmetry. -/
theorem IsOperatorSymmetry.commutator {L S₁ S₂ : MatrixDiffOp Ω m}
    (h₁ : IsOperatorSymmetry L S₁) (h₂ : IsOperatorSymmetry L S₂) :
    IsOperatorSymmetry L (S₁ * S₂ - S₂ * S₁) := by
  simpa [sub_eq_add_neg] using
    (h₁.mul h₂).linearCombination (h₂.mul h₁) (1 : ℝ) (-1 : ℝ)

/-- **Remark after Proposition 3** (lines 154–156): With the commutator Lie bracket
`⁅S₁, S₂⁆ = S₁ * S₂ - S₂ * S₁`, if `L * S₁ = D₁ * L` and `L * S₂ = D₂ * L`, then
`L * ⁅S₁, S₂⁆ = ⁅D₁, D₂⁆ * L`. -/
theorem operatorSymmetry_lie_intertwine {L S₁ S₂ D₁ D₂ : MatrixDiffOp Ω m}
    (h₁ : L * S₁ = D₁ * L) (h₂ : L * S₂ = D₂ * L) :
    L * ⁅S₁, S₂⁆ = ⁅D₁, D₂⁆ * L := by
  rw [MatrixDiffOp.lie_eq, MatrixDiffOp.lie_eq]
  calc
    L * (S₁ * S₂ - S₂ * S₁) = (L * S₁) * S₂ - (L * S₂) * S₁ := by
      rw [mul_sub, mul_assoc, mul_assoc]
    _ = (D₁ * L) * S₂ - (D₂ * L) * S₁ := by rw [h₁, h₂]
    _ = D₁ * (L * S₂) - D₂ * (L * S₁) := by rw [mul_assoc, mul_assoc]
    _ = D₁ * (D₂ * L) - D₂ * (D₁ * L) := by rw [h₂, h₁]
    _ = (D₁ * D₂ - D₂ * D₁) * L := by rw [sub_mul, mul_assoc, mul_assoc]

/-- **Corollary (associative algebra)** (lines 158–160): The set of operator symmetries of `L u = 0`
forms an associative `ℝ`-subalgebra of `MatrixDiffOp Ω m` under usual operator multiplication. -/
def operatorSymmetrySubalgebra (L : MatrixDiffOp Ω m) :
    Subalgebra ℝ (MatrixDiffOp Ω m) where
  carrier := { S | IsOperatorSymmetry L S }
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := ⟨1, by simp⟩
  add_mem' h₁ h₂ := by simpa using h₁.linearCombination h₂ 1 1
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' r := ⟨algebraMap ℝ (MatrixDiffOp Ω m) r, (Algebra.commutes r L).symm⟩

@[simp]
theorem mem_operatorSymmetrySubalgebra_iff (L S : MatrixDiffOp Ω m) :
    S ∈ operatorSymmetrySubalgebra L ↔ IsOperatorSymmetry L S :=
  Iff.rfl

/-- **Corollary (Lie algebra)** (lines 158–160): The set of operator symmetries of `L u = 0` forms a
Lie subalgebra over `ℝ` of `MatrixDiffOp Ω m` under the commutator bracket
`⁅S₁, S₂⁆ = S₁ * S₂ - S₂ * S₁`. -/
def operatorSymmetryLieSubalgebra (L : MatrixDiffOp Ω m) :
    LieSubalgebra ℝ (MatrixDiffOp Ω m) :=
  lieSubalgebraOfSubalgebra ℝ (MatrixDiffOp Ω m) (operatorSymmetrySubalgebra L)

@[simp]
theorem mem_operatorSymmetryLieSubalgebra_iff (L S : MatrixDiffOp Ω m) :
    S ∈ operatorSymmetryLieSubalgebra L ↔ IsOperatorSymmetry L S :=
  Iff.rfl

/-- **Proposition 4** (lines 161–169): If `S` is an operator symmetry of `L u = 0`, then
`u ↦ S.apply u` satisfies the uniform defining equation `L(S u) = 𝒟(L u)`
(`AdmitsUniformCanonicalOperator`) and hence generates an `$L$-symmetry`. -/
theorem IsOperatorSymmetry.admitsUniformCanonicalOperator {L S : MatrixDiffOp Ω m}
    (hS : IsOperatorSymmetry L S) :
    AdmitsUniformCanonicalOperator L S.apply := by
  rcases hS with ⟨D, hD⟩
  refine ⟨D, fun u ↦ ?_⟩
  have happ := congrArg (fun P : MatrixDiffOp Ω m ↦ P.apply u) hD
  simpa only [MatrixDiffOp.apply_mul] using happ

/-- **Proposition 4 ($L$-symmetry form)** (lines 161–169): Every operator symmetry `S` of `L u = 0`
generates an `$L$-symmetry` `u ↦ S.apply u`. -/
theorem IsOperatorSymmetry.isLSymmetry {L S : MatrixDiffOp Ω m}
    (hS : IsOperatorSymmetry L S) :
    IsLSymmetry L S.apply :=
  hS.admitsUniformCanonicalOperator.isLSymmetry

/-- Bundled `$L$-symmetry` induced by an operator symmetry `S` (Proposition 4). -/
def IsOperatorSymmetry.toLSymmetry {L S : MatrixDiffOp Ω m}
    (hS : IsOperatorSymmetry L S) : LSymmetry L :=
  ⟨S.apply, hS.isLSymmetry⟩

@[simp]
theorem IsOperatorSymmetry.toLSymmetry_apply {L S : MatrixDiffOp Ω m}
    (hS : IsOperatorSymmetry L S) (u : Fin m → SmoothMap Ω ℝ) :
    hS.toLSymmetry u = S.apply u := by
  rfl

end OperatorSymmetries

end Papers.arxiv_2405_17973
