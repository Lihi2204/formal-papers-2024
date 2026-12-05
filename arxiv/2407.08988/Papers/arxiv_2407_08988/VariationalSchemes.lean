module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongbin Chen, Changtao Sheng, and Li-Lian Wang,
"FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension",
arXiv:2407.08988 (v1), https://arxiv.org/abs/2407.08988. Original paper copyright (c) 2024 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2407_08988/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Papers.arxiv_2407_08988.Benchmarks
public import Papers.arxiv_2407_08988.MeshRatios
public import Papers.arxiv_2407_08988.NonlocalOperator

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Boundary-Value Problems, Galerkin Variational Systems, and Allen–Cahn Scheme

Continuous strong-form nonlocal boundary-value problems, conforming `P¹₀` finite element basis
expansions, interior and weighted mass matrices, nodal load assembly, Galerkin variational-to-matrix
equivalence and unique solvability, and the semi-implicit backward-Euler `P¹₀` finite element scheme
for the nonlocal Allen–Cahn equation under standard Lean axioms.

## Main declarations
- `nonlocalCollar`, `disjoint_Ioo_nonlocalCollar`, `IsStrongNonlocalBVPSol`,
  `IsStrongNonlocalReactionSol`, `IsStrongNonlocalHelmholtzSol`, `IsStrongNonlocalAllenCahnSol`.
- `feExpansion`, `feExpansion_knot`, `feExpansion_injective`, `interiorMassMatrix`,
  `interiorMassMatrix_eq_tridiag`, `interiorMassMatrix_uniformKnots`, `posDef_interiorMassMatrix`,
  `mulVec_interiorMassMatrix_apply`, `dotProduct_interiorMassMatrix_mulVec`.
- `p1NodalInterpolant`, `l2ProjLoadVec`, `nonlocalInterpLoadVec`,
  `nonlocalInterpLoadVec_apply_eq_sum`, `nonlocalBilinΩ_feExpansion`, `nonlocalBilinℝ_feExpansion`,
  `nonlocalFEM_Ω_variational_iff_matrix`, `nonlocalFEM_ℝ_variational_iff_matrix`,
  `existsUnique_nonlocalFEM_Ω`, `existsUnique_nonlocalFEM_ℝ`, `weightedMassMatrix`,
  `posSemidef_weightedMassMatrix`, `existsUnique_weightedNonlocalSystem`.
- `backwardEulerDiff`, `allenCahnNonlinearVec`, `allenCahnStepMatrix`, `allenCahnInitProj_iff`,
  `existsUnique_allenCahnInitProj`, `allenCahnStep_variational_iff_matrix`,
  `posDef_allenCahnStepMatrix`, `IsAllenCahnDiscreteTrajectory`, `existsUnique_allenCahnTrajectory`,
  `existsUnique_allenCahnBenchmarkTrajectory`.

## Source correspondence
`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`):
- Section 1, `\label{1DNonL}` (lines 134–140): `nonlocalCollar`, `IsStrongNonlocalBVPSol`.
- Section 2, `\label{VariationalF}`–`\label{Sjkform}` (lines 223–240): `feExpansion`,
  `p1NodalInterpolant`, `nonlocalInterpLoadVec`, and Galerkin linear system equivalence.
- Section 3.2, `\label{problem32}` and `\label{Helm}` (lines 1664–1674, 2077–2102):
  `IsStrongNonlocalReactionSol`, `IsStrongNonlocalHelmholtzSol`, `weightedMassMatrix`.
- Section 3.3, `\label{MatrixEquofSemiImpli}`
  (lines 2501–2542): `IsStrongNonlocalAllenCahnSol`, `backwardEulerDiff`, `allenCahnNonlinearVec`,
  `allenCahnStepMatrix`, step equivalence, and multi-step discrete trajectory solvability.

## Formalization Notes
- In `\label{Helm}` (line 2082), `\Omega_\delta` is printed as `[-L - \delta, L + \delta]`,
  overlapping `\Omega = (-L, L)`; `IsStrongNonlocalHelmholtzSol` imposes `nonlocalCollar (-L) L δ`,
  matching `\label{1DNonL}` (line 138), `\label{problem32}` (line 1671), and `\label{NAC}` (2507).
- In `\label{MatrixEquofSemiImpli}` (lines 2528–2530), `\bs{S}_\delta` is identified with
  `\eqref{stiffenty}` (`nonlocalStiffnessℝ`), matching the full-line form `nonlocalBilinℝ`.
-/

public section
noncomputable section
open MeasureTheory Set Matrix PaperLib
open scoped BigOperators NNReal

namespace Papers.arxiv_2407_08988

/-! ### 1. Nonlocal Collar and Strong-Form Problem Predicates -/
/-- Two-sided nonlocal interaction collar `[a - δ, a] ∪ [b, b + δ]`. -/
def nonlocalCollar (a b δ : ℝ) : Set ℝ := Set.Icc (a - δ) a ∪ Set.Icc b (b + δ)
/-- Definitional expansion of `nonlocalCollar`. -/
theorem nonlocalCollar_def (a b δ : ℝ) :
    nonlocalCollar a b δ = Set.Icc (a - δ) a ∪ Set.Icc b (b + δ) := by rfl
/-- Membership in `nonlocalCollar a b δ` holds iff `x ∈ [a - δ, a]` or `x ∈ [b, b + δ]`. -/
@[simp, grind =] theorem mem_nonlocalCollar_iff {a b δ x : ℝ} :
    x ∈ nonlocalCollar a b δ ↔ (a - δ ≤ x ∧ x ≤ a) ∨ (b ≤ x ∧ x ≤ b + δ) := by
  rw [nonlocalCollar_def, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
/-- The open domain `(a, b)` is disjoint from `nonlocalCollar a b δ`. -/
theorem disjoint_Ioo_nonlocalCollar (a b δ : ℝ) : Disjoint (Set.Ioo a b) (nonlocalCollar a b δ) :=
  Set.disjoint_left.mpr fun _ hx hcol ↦ by
    rcases mem_nonlocalCollar_iff.mp hcol with ⟨_, hxa⟩ | ⟨hbx, _⟩ <;> linarith [hx.1, hx.2]
/-- Strong-form solution predicate for `L_δ u = f` on `(a, b)`. -/
def IsStrongNonlocalBVPSol (a b δ : ℝ) (ρ f u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a b, nonlocalLaplacian δ ρ u x = f x) ∧ ∀ x ∈ nonlocalCollar a b δ, u x = 0
/-- Characterization of `IsStrongNonlocalBVPSol`. -/
@[simp, grind =] theorem isStrongNonlocalBVPSol_iff {a b δ : ℝ} {ρ f u : ℝ → ℝ} :
    IsStrongNonlocalBVPSol a b δ ρ f u ↔ (∀ x ∈ Set.Ioo a b, nonlocalLaplacian δ ρ u x = f x) ∧
      ∀ x ∈ nonlocalCollar a b δ, u x = 0 := by rfl
/-- Strong-form solution predicate for `L_δ u = λ u + f` on `(a, b)`. -/
def IsStrongNonlocalReactionSol (a b δ : ℝ) (ρ : ℝ → ℝ) (lam : ℝ) (f u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a b, nonlocalLaplacian δ ρ u x = lam * u x + f x) ∧
    ∀ x ∈ nonlocalCollar a b δ, u x = 0
/-- Characterization of `IsStrongNonlocalReactionSol`. -/
@[simp, grind =] theorem isStrongNonlocalReactionSol_iff {a b δ : ℝ} {ρ : ℝ → ℝ} {lam : ℝ}
    {f u : ℝ → ℝ} : IsStrongNonlocalReactionSol a b δ ρ lam f u ↔
      (∀ x ∈ Set.Ioo a b, nonlocalLaplacian δ ρ u x = lam * u x + f x) ∧
        ∀ x ∈ nonlocalCollar a b δ, u x = 0 := by rfl
/-- At `lam = 0`, `IsStrongNonlocalReactionSol` reduces to `IsStrongNonlocalBVPSol`. -/
theorem isStrongNonlocalReactionSol_zero_iff (a b δ : ℝ) (ρ f u : ℝ → ℝ) :
    IsStrongNonlocalReactionSol a b δ ρ 0 f u ↔ IsStrongNonlocalBVPSol a b δ ρ f u := by simp
/-- Strong-form solution predicate for `L_δ u - k² n u = f` on `(-L, L)`. -/
def IsStrongNonlocalHelmholtzSol (L δ k : ℝ) (ρ n f u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo (-L) L, nonlocalLaplacian δ ρ u x - k ^ 2 * n x * u x = f x) ∧
    ∀ x ∈ nonlocalCollar (-L) L δ, u x = 0
/-- Characterization of `IsStrongNonlocalHelmholtzSol`. -/
@[simp, grind =] theorem isStrongNonlocalHelmholtzSol_iff {L δ k : ℝ} {ρ n f u : ℝ → ℝ} :
    IsStrongNonlocalHelmholtzSol L δ k ρ n f u ↔
      (∀ x ∈ Set.Ioo (-L) L, nonlocalLaplacian δ ρ u x - k ^ 2 * n x * u x = f x) ∧
        ∀ x ∈ nonlocalCollar (-L) L δ, u x = 0 := by rfl
/-- Constant-potential equivalence with `IsStrongNonlocalReactionSol` (`lam = k ^ 2 * c`). -/
theorem isStrongNonlocalHelmholtzSol_const_iff (L δ k c : ℝ) (ρ f u : ℝ → ℝ) :
    IsStrongNonlocalHelmholtzSol L δ k ρ (fun _ ↦ c) f u ↔
      IsStrongNonlocalReactionSol (-L) L δ ρ (k ^ 2 * c) f u := by
  simp only [isStrongNonlocalHelmholtzSol_iff, isStrongNonlocalReactionSol_iff, sub_eq_iff_eq_add']
/-- Strong-form solution predicate for `∂_t u + ε² L_δ u + (u³ - u) = 0`. -/
def IsStrongNonlocalAllenCahnSol (a b δ T ε : ℝ) (ρ u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T, deriv (fun s ↦ u x s) t +
      ε ^ 2 * nonlocalLaplacian δ ρ (fun y ↦ u y t) x + allenCahnReaction (u x t) = 0) ∧
    (∀ x ∈ nonlocalCollar a b δ, ∀ t ∈ Set.Ioc 0 T, u x t = 0) ∧ ∀ x ∈ Set.Ioo a b, u x 0 = u₀ x
/-- Characterization of `IsStrongNonlocalAllenCahnSol`. -/
@[simp, grind =] theorem isStrongNonlocalAllenCahnSol_iff {a b δ T ε : ℝ} {ρ u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} : IsStrongNonlocalAllenCahnSol a b δ T ε ρ u₀ u ↔
      (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T, deriv (fun s ↦ u x s) t +
          ε ^ 2 * nonlocalLaplacian δ ρ (fun y ↦ u y t) x + allenCahnReaction (u x t) = 0) ∧
        (∀ x ∈ nonlocalCollar a b δ, ∀ t ∈ Set.Ioc 0 T, u x t = 0) ∧
        ∀ x ∈ Set.Ioo a b, u x 0 = u₀ x := by rfl

/-! ### 2. Interior `P¹₀` Finite Element Basis Expansion and Mass Matrix -/
section MassAndExpansion
variable {N : ℕ}

/-- Interior `P¹₀` expansion `u_h(x) = ∑_{j=1}^N u_j φ_j(x)`. -/
def feExpansion (y : Fin (N + 2) → ℝ) (u : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, u j * nonlocalInteriorHat y j x
/-- Definitional expansion of `feExpansion`. -/
theorem feExpansion_def (y : Fin (N + 2) → ℝ) (u : Fin N → ℝ) :
    feExpansion y u = fun x ↦ ∑ j : Fin N, u j * nonlocalInteriorHat y j x := by rfl
/-- Pointwise evaluation formula for `feExpansion`. -/
@[simp, grind =] theorem feExpansion_apply (y : Fin (N + 2) → ℝ) (u : Fin N → ℝ) (x : ℝ) :
    feExpansion y u x = ∑ j : Fin N, u j * nonlocalInteriorHat y j x := by rfl
/-- `feExpansion` maps the zero coefficient vector to the zero function. -/
@[simp] theorem feExpansion_zero (y : Fin (N + 2) → ℝ) : feExpansion y 0 = 0 := by ext x; simp
/-- Additivity of `feExpansion` in the coefficient vector. -/
theorem feExpansion_add (y : Fin (N + 2) → ℝ) (u v : Fin N → ℝ) :
    feExpansion y (u + v) = feExpansion y u + feExpansion y v := by
  ext x; simp [add_mul, Finset.sum_add_distrib]
/-- Scalar-multiplication homogeneity of `feExpansion` in the coefficient vector. -/
theorem feExpansion_smul (y : Fin (N + 2) → ℝ) (c : ℝ) (u : Fin N → ℝ) :
    feExpansion y (c • u) = c • feExpansion y u := by ext x; simp [Finset.mul_sum, mul_assoc]
/-- Every `feExpansion y u` belongs to `nonlocalFESpace y`. -/
theorem feExpansion_mem_nonlocalFESpace (y : Fin (N + 2) → ℝ) (u : Fin N → ℝ) :
    feExpansion y u ∈ nonlocalFESpace y :=
  mem_nonlocalFESpace_iff_exists_expansion.mpr ⟨u, by rw [feExpansion_def]⟩
/-- `v ∈ nonlocalFESpace y` iff `v = feExpansion y u` for some `u : Fin N → ℝ`. -/
theorem exists_feExpansion_of_mem_nonlocalFESpace {y : Fin (N + 2) → ℝ} {v : ℝ → ℝ} :
    v ∈ nonlocalFESpace y ↔ ∃ u : Fin N → ℝ, feExpansion y u = v := by
  rw [mem_nonlocalFESpace_iff_exists_expansion]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [feExpansion_def, ← hu]⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by rw [← hu, feExpansion_def]⟩⟩
/-- Nodal interpolation property at interior mesh nodes: `feExpansion y u (y_{j+1}) = u_j`. -/
theorem feExpansion_knot {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (u : Fin N → ℝ) (j : Fin N) :
    feExpansion y u (y j.succ.castSucc) = u j := by
  rw [feExpansion_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [nonlocalInteriorHat_knot hy i j, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero])
    (fun hj ↦ absurd (Finset.mem_univ j) hj),
    nonlocalInteriorHat_knot hy j j, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
/-- Injectivity of `feExpansion y` for any strictly increasing mesh `y`. -/
theorem feExpansion_injective {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    Function.Injective (feExpansion y) := fun u v huv ↦ funext fun j ↦ by
  rw [← feExpansion_knot hy u j, ← feExpansion_knot hy v j, huv]
/-- Global continuity on `ℝ` of `feExpansion y u` for a strictly increasing mesh `y`. -/
theorem continuous_feExpansion {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (u : Fin N → ℝ) :
    Continuous (feExpansion y u) :=
  continuous_of_mem_nonlocalFESpace hy (feExpansion_mem_nonlocalFESpace y u)

/-- Interior `P¹₀` mass matrix `M_{jk} = ∫ φ_j φ_k dx`. -/
def interiorMassMatrix (y : Fin (N + 2) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ FiniteElement.p1MassMatrix y j.succ.castSucc k.succ.castSucc
/-- Definitional expansion of `interiorMassMatrix`. -/
theorem interiorMassMatrix_def (y : Fin (N + 2) → ℝ) : interiorMassMatrix y =
    Matrix.of fun j k ↦ FiniteElement.p1MassMatrix y j.succ.castSucc k.succ.castSucc := by rfl
/-- Entrywise evaluation of `interiorMassMatrix`. -/
@[simp, grind =] theorem interiorMassMatrix_apply (y : Fin (N + 2) → ℝ) (j k : Fin N) :
    interiorMassMatrix y j k =
      FiniteElement.p1MassMatrix y j.succ.castSucc k.succ.castSucc := by rfl
/-- Symmetry of `interiorMassMatrix y`. -/
theorem isSymm_interiorMassMatrix (y : Fin (N + 2) → ℝ) : (interiorMassMatrix y).IsSymm := by
  ext j k; simp [FiniteElement.p1MassMatrix_apply, mul_comm]
/-- Integral representation of `interiorMassMatrix y j k` over `[a, b]` on a subdivision `y`. -/
theorem interiorMassMatrix_apply_eq_integral {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (j k : Fin N) :
    interiorMassMatrix y j k = ∫ x in a..b, nonlocalInteriorHat y j x * nonlocalInteriorHat y k x :=
  by simp_rw [interiorMassMatrix_apply, nonlocalInteriorHat_apply,
    FiniteElement.p1MassMatrix_apply_eq_integral hy]
/-- Explicit tridiagonal representation of `interiorMassMatrix y` in terms of element steps. -/
theorem interiorMassMatrix_eq_tridiag {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (j k : Fin N) :
    interiorMassMatrix y j k =
      if j = k then (meshStep y j.castSucc + meshStep y j.succ) / 3
      else if j.val + 1 = k.val then meshStep y j.succ / 6
      else if k.val + 1 = j.val then meshStep y j.castSucc / 6 else 0 := by
  rw [interiorMassMatrix_apply, FiniteElement.p1MassMatrix_eq_sum_elem hy]
  have hstep (e : Fin (N + 1)) : ∑ r : Fin 2, ∑ s : Fin 2,
      (if FiniteElement.p1LocalToGlobal e r = j.succ.castSucc ∧
          FiniteElement.p1LocalToGlobal e s = k.succ.castSucc then
        FiniteElement.elementP1MassMatrix (y e.castSucc) (y e.succ) r s else 0) =
      (if e = j.succ ∧ e.castSucc = k.succ.castSucc then meshStep y e / 3 else 0) +
      (if e = j.succ ∧ e.succ = k.succ.castSucc then meshStep y e / 6 else 0) +
      (if e = j.castSucc ∧ e.castSucc = k.succ.castSucc then meshStep y e / 6 else 0) +
      (if e = j.castSucc ∧ e.succ = k.succ.castSucc then meshStep y e / 3 else 0) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      FiniteElement.elementP1MassMatrix_eq (hy e.castSucc_lt_succ).ne, meshStep_apply]
    simp only [FiniteElement.p1LocalToGlobal_zero, FiniteElement.p1LocalToGlobal_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_inj,
      show e.succ = j.succ.castSucc ↔ e = j.castSucc by simp [Fin.ext_iff]]; ring
  have hc (e₀ : Fin (N + 1)) (P : Fin (N + 1) → Prop) [DecidablePred P] (v : Fin (N + 1) → ℝ) :
      (∑ e : Fin (N + 1), if e = e₀ ∧ P e then v e else 0) = if P e₀ then v e₀ else 0 := by
    rw [Finset.sum_eq_single e₀ (fun e _ he ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 he)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; by_cases hP : P e₀ <;> simp [hP]
  simp_rw [hstep, Finset.sum_add_distrib]
  rw [hc j.succ, hc j.succ, hc j.castSucc, hc j.castSucc]
  simp only [show j.succ.castSucc = k.succ.castSucc ↔ j = k by simp [Fin.ext_iff],
    show j.succ.succ = k.succ.castSucc ↔ j.val + 1 = k.val by simp [Fin.ext_iff],
    show j.castSucc.castSucc = k.succ.castSucc ↔ k.val + 1 = j.val by simp [Fin.ext_iff]; omega,
    show j.castSucc.succ = k.succ.castSucc ↔ j = k by simp [Fin.ext_iff]]
  by_cases hj : j = k
  · subst hj; simp; ring
  · by_cases h1 : j.val + 1 = k.val
    · simp [hj, h1, show k.val + 1 ≠ j.val by omega]
    · by_cases h2 : k.val + 1 = j.val <;> simp [hj, h1, h2]
/-- On `FreeKnotSpline.uniformKnots a b N`, `interiorMassMatrix` is `(b - a) • poissonP1Mass N`. -/
theorem interiorMassMatrix_uniformKnots {a b : ℝ} (hab : a < b) (N : ℕ) :
    interiorMassMatrix (FreeKnotSpline.uniformKnots a b N) = (b - a) • Matrix.poissonP1Mass N := by
  have hy := FreeKnotSpline.strictMono_uniformKnots hab N
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  ext j k
  rw [interiorMassMatrix_eq_tridiag hy, Matrix.smul_apply, smul_eq_mul, Matrix.poissonP1Mass_apply,
    Matrix.massTridiag_apply, meshStep_uniformKnots, meshStep_uniformKnots]
  by_cases hj : j = k
  · subst hj; simp; field_simp [hN]; ring
  · have hjk_val : j.val ≠ k.val := fun h ↦ hj (Fin.ext h)
    by_cases h1 : j.val + 1 = k.val
    · simp [hj, hjk_val, h1]; field_simp [hN]
    · by_cases h2 : k.val + 1 = j.val <;> simp [hj, hjk_val, h1, h2]; field_simp [hN]

private def p1InteriorPad (u : Fin N → ℝ) : Fin (N + 2) → ℝ := Fin.cases 0 (Fin.lastCases 0 u)
private lemma sum_p1InteriorPad_mul (u : Fin N → ℝ) (g : Fin (N + 2) → ℝ) :
    (∑ i : Fin (N + 2), p1InteriorPad u i * g i) = ∑ j : Fin N, u j * g j.succ.castSucc := by
  have hl : p1InteriorPad u (Fin.last (N + 1)) = 0 := by
    dsimp only [p1InteriorPad]; rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  rw [Fin.sum_univ_succ, show p1InteriorPad u 0 = 0 from Fin.cases_zero, zero_mul, zero_add,
    Fin.sum_univ_castSucc, Fin.succ_last, hl, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [p1InteriorPad]; rw [Fin.cases_succ, Fin.lastCases_castSucc, Fin.succ_castSucc]
/-- Strict positive definiteness of `interiorMassMatrix y` for any strictly increasing mesh `y`. -/
theorem posDef_interiorMassMatrix {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (interiorMassMatrix y).PosDef := by
  have hM := FiniteElement.posDef_p1MassMatrix hy
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_interiorMassMatrix y), fun u hu ↦ ?_⟩
  have hpad_ne : p1InteriorPad u ≠ 0 := fun h0 ↦ hu (funext fun j ↦ by
    have hi := congr_fun h0 j.castSucc.succ
    dsimp only [p1InteriorPad, Pi.zero_apply] at hi
    rwa [Fin.cases_succ, Fin.lastCases_castSucc] at hi)
  have hpos := hM.2 hpad_ne; rw [star_trivial] at hpos ⊢
  suffices p1InteriorPad u ⬝ᵥ (FiniteElement.p1MassMatrix y *ᵥ p1InteriorPad u) =
      u ⬝ᵥ (interiorMassMatrix y *ᵥ u) by rwa [← this]
  simp only [dotProduct, Matrix.mulVec]; rw [sum_p1InteriorPad_mul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (u j * ·) ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, sum_p1InteriorPad_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Matrix-vector product `(interiorMassMatrix y *ᵥ u) k = ∫ x in a..b, u_h(x) φ_k(x) dx`. -/
theorem mulVec_interiorMassMatrix_apply {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (u : Fin N → ℝ) (k : Fin N) :
    (interiorMassMatrix y *ᵥ u) k = ∫ x in a..b, feExpansion y u x * nonlocalInteriorHat y k x := by
  rw [show (fun x ↦ feExpansion y u x * nonlocalInteriorHat y k x) = fun x ↦ ∑ j : Fin N,
      u j * (nonlocalInteriorHat y j x * nonlocalInteriorHat y k x) by
        ext x; simp [feExpansion_apply, Finset.sum_mul, mul_assoc],
    intervalIntegral.integral_finsetSum (f := fun j x ↦
      u j * (nonlocalInteriorHat y j x * nonlocalInteriorHat y k x)) fun j _ ↦
        (((continuous_nonlocalInteriorHat hy.strictMono j).mul
          (continuous_nonlocalInteriorHat hy.strictMono k)).intervalIntegrable a b).const_mul _]
  simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← interiorMassMatrix_apply_eq_integral hy j k,
    (isSymm_interiorMassMatrix y).apply j k, mul_comm]
/-- Bilinear form identity `v ⬝ᵥ (interiorMassMatrix y *ᵥ u) = ∫ x in a..b, u_h(x) v_h(x) dx`. -/
theorem dotProduct_interiorMassMatrix_mulVec {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (u v : Fin N → ℝ) :
    v ⬝ᵥ (interiorMassMatrix y *ᵥ u) = ∫ x in a..b, feExpansion y u x * feExpansion y v x := by
  simp_rw [dotProduct, mulVec_interiorMassMatrix_apply hy u, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (f := fun k x ↦
      v k * (feExpansion y u x * nonlocalInteriorHat y k x)) fun k _ ↦
    (((continuous_feExpansion hy.strictMono u).mul
      (continuous_nonlocalInteriorHat hy.strictMono k)).intervalIntegrable a b).const_mul (v k)]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [feExpansion_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end MassAndExpansion

/-! ### 3. Nodal Interpolation, Weighted Mass, and Galerkin Solvability -/
section GalerkinSolvability
variable {N : ℕ}
/-- Global nodal interpolant `I_h f(x) = ∑_{i=0}^{N+1} f(y_i) φ_i(x)`. -/
def p1NodalInterpolant (y : Fin (N + 2) → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (N + 2), f (y i) * FiniteElement.globalHatBasis y i x
/-- Definitional expansion of `p1NodalInterpolant`. -/
theorem p1NodalInterpolant_def (y : Fin (N + 2) → ℝ) (f : ℝ → ℝ) : p1NodalInterpolant y f =
    fun x ↦ ∑ i : Fin (N + 2), f (y i) * FiniteElement.globalHatBasis y i x := by rfl
/-- Pointwise evaluation formula for `p1NodalInterpolant`. -/
@[simp, grind =] theorem p1NodalInterpolant_apply (y : Fin (N + 2) → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    p1NodalInterpolant y f x = ∑ i : Fin (N + 2), f (y i) * FiniteElement.globalHatBasis y i x :=
  by rfl
/-- Exact nodal interpolation `p1NodalInterpolant y f (y_i) = f(y_i)` at every mesh node. -/
theorem p1NodalInterpolant_knot {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (f : ℝ → ℝ)
    (i : Fin (N + 2)) : p1NodalInterpolant y f (y i) = f (y i) := by
  rw [p1NodalInterpolant_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [FiniteElement.globalHatBasis, FreeKnotSpline.hatBasis_knot hy j i,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hji), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    FiniteElement.globalHatBasis, FreeKnotSpline.hatBasis_knot hy i i,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
/-- Continuity of `p1NodalInterpolant y f` on `[a, b]` for an interval subdivision `y`. -/
theorem continuousOn_p1NodalInterpolant {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (f : ℝ → ℝ) :
    ContinuousOn (p1NodalInterpolant y f) (Set.Icc a b) := by
  rw [p1NodalInterpolant_def]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_const.mul (by
      simpa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last] using
        FreeKnotSpline.continuousOn_hatBasis hy.strictMono i)
/-- `L²(a, b)` load vector `(l2ProjLoadVec a b y g)_k = ∫ x in a..b, g(x) φ_k(x) dx`. -/
def l2ProjLoadVec (a b : ℝ) (y : Fin (N + 2) → ℝ) (g : ℝ → ℝ) (k : Fin N) : ℝ :=
  ∫ x in a..b, g x * nonlocalInteriorHat y k x
/-- Definitional expansion of `l2ProjLoadVec`. -/
theorem l2ProjLoadVec_def (a b : ℝ) (y : Fin (N + 2) → ℝ) (g : ℝ → ℝ) :
    l2ProjLoadVec a b y g = fun k ↦ ∫ x in a..b, g x * nonlocalInteriorHat y k x := by rfl
/-- Entrywise evaluation of `l2ProjLoadVec`. -/
@[simp, grind =] theorem l2ProjLoadVec_apply (a b : ℝ) (y : Fin (N + 2) → ℝ) (g : ℝ → ℝ)
    (k : Fin N) : l2ProjLoadVec a b y g k = ∫ x in a..b, g x * nonlocalInteriorHat y k x := by rfl
/-- Interpolated Galerkin load vector `f_k = (I_h f, φ_k)_Ω`. -/
def nonlocalInterpLoadVec (a b : ℝ) (y : Fin (N + 2) → ℝ) (f : ℝ → ℝ) : Fin N → ℝ :=
  l2ProjLoadVec a b y (p1NodalInterpolant y f)
/-- Definitional expansion of `nonlocalInterpLoadVec`. -/
theorem nonlocalInterpLoadVec_def (a b : ℝ) (y : Fin (N + 2) → ℝ) (f : ℝ → ℝ) :
    nonlocalInterpLoadVec a b y f = l2ProjLoadVec a b y (p1NodalInterpolant y f) := by rfl
/-- Entrywise evaluation of `nonlocalInterpLoadVec`. -/
@[simp, grind =] theorem nonlocalInterpLoadVec_apply (a b : ℝ) (y : Fin (N + 2) → ℝ)
    (f : ℝ → ℝ) (k : Fin N) : nonlocalInterpLoadVec a b y f k =
      ∫ x in a..b, p1NodalInterpolant y f x * nonlocalInteriorHat y k x := by rfl
/-- Exact mass-matrix quadrature formula for `nonlocalInterpLoadVec`. -/
theorem nonlocalInterpLoadVec_apply_eq_sum {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (f : ℝ → ℝ) (k : Fin N) :
    nonlocalInterpLoadVec a b y f k =
      ∑ i : Fin (N + 2), FiniteElement.p1MassMatrix y k.succ.castSucc i * f (y i) := by
  have hcont (i : Fin (N + 2)) : ContinuousOn (FiniteElement.globalHatBasis y i) (Set.Icc a b) := by
    simpa [FiniteElement.globalHatBasis, hy.isIntervalSubdivision.apply_zero,
      hy.isIntervalSubdivision.apply_last] using
      FreeKnotSpline.continuousOn_hatBasis hy.strictMono i
  rw [nonlocalInterpLoadVec_apply, show (fun x ↦ p1NodalInterpolant y f x *
      nonlocalInteriorHat y k x) = fun x ↦ ∑ i : Fin (N + 2),
        f (y i) * (FiniteElement.globalHatBasis y i x * nonlocalInteriorHat y k x) by
      ext x; simp [p1NodalInterpolant_apply, Finset.sum_mul, mul_assoc],
    intervalIntegral.integral_finsetSum (f := fun i x ↦
      f (y i) * (FiniteElement.globalHatBasis y i x * nonlocalInteriorHat y k x)) fun i _ ↦
        (((hcont i).mul
          (continuous_nonlocalInteriorHat hy.strictMono k).continuousOn).intervalIntegrable_of_Icc
            hy.isIntervalSubdivision.le).const_mul (f (y i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, FiniteElement.p1MassMatrix_apply_eq_integral hy,
    mul_comm (f (y i))]; simp_rw [nonlocalInteriorHat_apply]
  exact congrArg (· * f (y i)) (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _)

private lemma forall_dotProduct_eq_iff {w₁ w₂ : Fin N → ℝ} :
    (∀ c : Fin N → ℝ, c ⬝ᵥ w₁ = c ⬝ᵥ w₂) ↔ w₁ = w₂ :=
  ⟨fun h ↦ funext fun k ↦ by simpa using h (Pi.single k 1), fun h _ ↦ h ▸ rfl⟩
private lemma existsUnique_mulVec_of_posDef {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    (rhs : Fin N → ℝ) : ∃! u : Fin N → ℝ, M *ᵥ u = rhs := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  refine ⟨M⁻¹ *ᵥ rhs, ?_, fun u hu ↦ hM.mulVec_injective ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
private lemma integral_mul_feExpansion {a b : ℝ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) (v : Fin N → ℝ) :
    (∫ x in a..b, g x * feExpansion y v x) = v ⬝ᵥ l2ProjLoadVec a b y g := by
  rw [show (fun x ↦ g x * feExpansion y v x) = fun x ↦ ∑ k : Fin N,
      v k * (g x * nonlocalInteriorHat y k x) by
        ext x; simp only [feExpansion_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun k _ ↦
      (hg.mul_continuousOn (continuous_nonlocalInteriorHat hy k).continuousOn).const_mul (v k)]
  simp only [dotProduct, l2ProjLoadVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
private lemma feSpace_eq_integral_iff {a b : ℝ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {B : (ℝ → ℝ) → ℝ} {w : Fin N → ℝ} (hB : ∀ c : Fin N → ℝ, B (feExpansion y c) = c ⬝ᵥ w)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    (∀ v ∈ nonlocalFESpace y, B v = ∫ x in a..b, g x * v x) ↔ w = l2ProjLoadVec a b y g := by
  rw [← forall_dotProduct_eq_iff]; refine ⟨fun h c ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa only [hB c, integral_mul_feExpansion hy hg c] using
      h (feExpansion y c) (feExpansion_mem_nonlocalFESpace y c)
  · obtain ⟨c, rfl⟩ := exists_feExpansion_of_mem_nonlocalFESpace.mp hv
    rw [hB c, integral_mul_feExpansion hy hg c, h]

private abbrev hatSlice (δ : ℝ) (ρ : ℝ → ℝ) (y : Fin (N + 2) → ℝ) (j k : Fin N) : ℝ → ℝ :=
  fun x ↦ ∫ s in (-δ)..δ, (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
    (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|
private lemma hatSlice_eq (δ : ℝ) (ρ : ℝ → ℝ) (y : Fin (N + 2) → ℝ) (j k : Fin N) :
    hatSlice δ ρ y j k = fun x ↦ ∫ s in (-δ)..δ,
      (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s| := rfl
private lemma hat_shift_univ {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (j k : Fin N) : Integrable (fun p : ℝ × ℝ ↦
      (nonlocalInteriorHat y j (p.1 + p.2) - nonlocalInteriorHat y j p.1) *
        (nonlocalInteriorHat y k (p.1 + p.2) - nonlocalInteriorHat y k p.1) * ρ |p.2|)
      (volume.prod (volume.restrict (Set.Ioc (-δ) δ))) :=
  integrable_nonlocalBilin_shift_univ hδ (hasCompactSupport_nonlocalInteriorHat hy j)
    (nonlocalInteriorHat_lipschitzWith hy j) (hasCompactSupport_nonlocalInteriorHat hy k)
    (nonlocalInteriorHat_lipschitzWith hy k) hρ_int
private lemma ae_nonlocalBilin_slice_bilin {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (u v : Fin N → ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), (∫ s in (-δ)..δ, (feExpansion y u (x + s) - feExpansion y u x) *
        (feExpansion y v (x + s) - feExpansion y v x) * ρ |s|) =
      ∑ k : Fin N, ∑ j : Fin N, v k * u j * hatSlice δ ρ y j k x := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), ∀ p : Fin N × Fin N, IntervalIntegrable
      (fun s ↦ (nonlocalInteriorHat y p.1 (x + s) - nonlocalInteriorHat y p.1 x) *
        (nonlocalInteriorHat y p.2 (x + s) - nonlocalInteriorHat y p.2 x) * ρ |s|) volume (-δ) δ :=
    ae_all_iff.mpr fun ⟨j, k⟩ ↦ ((hat_shift_univ hδ hρ_int hy j k).prod_right_ae).mono fun _ hx ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hx
  filter_upwards [hae] with x hslice
  have hsum (s : ℝ) : (feExpansion y u (x + s) - feExpansion y u x) *
      (feExpansion y v (x + s) - feExpansion y v x) * ρ |s| = ∑ k : Fin N, ∑ j : Fin N,
        v k * u j * ((nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
          (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|) := by
    simp only [feExpansion_apply]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [intervalIntegral.integral_congr fun s _ ↦ hsum s, intervalIntegral.integral_finsetSum
    fun k _ ↦ intervalIntegrable_iff.mpr (integrable_finsetSum Finset.univ fun j _ ↦
      ((hslice (j, k)).const_mul (v k * u j)).def')]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hslice (j, k)).const_mul (v k * u j)]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
/-- Bilinear expansion of `nonlocalBilinΩ` on `feExpansion`. -/
theorem nonlocalBilinΩ_feExpansion (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (u v : Fin N → ℝ) :
    nonlocalBilinΩ a b δ ρ (feExpansion y u) (feExpansion y v) =
      v ⬝ᵥ (nonlocalStiffnessΩ a b δ ρ y *ᵥ u) := by
  have hint (j k : Fin N) : IntervalIntegrable (hatSlice δ ρ y j k) volume a b := by
    rw [intervalIntegrable_iff, IntegrableOn, hatSlice_eq]
    simpa only [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)] using
      (integrable_nonlocalBilin_shift_uIoc (a := a) (b := b) hδ
        (hasCompactSupport_nonlocalInteriorHat hy j) (nonlocalInteriorHat_lipschitzWith hy j)
        (hasCompactSupport_nonlocalInteriorHat hy k) (nonlocalInteriorHat_lipschitzWith hy k)
        hρ_int).integral_prod_left
  rw [nonlocalBilinΩ_apply, intervalIntegral.integral_congr_ae
      ((ae_nonlocalBilin_slice_bilin hδ hρ_int hy u v).mono fun _ hx _ ↦ hx),
    intervalIntegral.integral_finsetSum fun k _ ↦ intervalIntegrable_iff.mpr
      (integrable_finsetSum Finset.univ fun j _ ↦ ((hint j k).const_mul (v k * u j)).def'),
    Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint j k).const_mul (v k * u j),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, (isSymm_nonlocalStiffnessΩ a b δ ρ y).apply j k,
    nonlocalStiffnessΩ_apply, nonlocalBilinΩ_apply]; ring
/-- Bilinear expansion of `nonlocalBilinℝ` on `feExpansion`. -/
theorem nonlocalBilinℝ_feExpansion {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (u v : Fin N → ℝ) :
    nonlocalBilinℝ δ ρ (feExpansion y u) (feExpansion y v) =
      v ⬝ᵥ (nonlocalStiffnessℝ δ ρ y *ᵥ u) := by
  have hint (j k : Fin N) : Integrable (hatSlice δ ρ y j k) volume := by
    rw [hatSlice_eq]
    simpa only [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)] using
      (hat_shift_univ hδ hρ_int hy j k).integral_prod_left
  rw [nonlocalBilinℝ_apply, integral_congr_ae (ae_nonlocalBilin_slice_bilin hδ hρ_int hy u v),
    integral_finsetSum Finset.univ
      fun k _ ↦ integrable_finsetSum _ fun j _ ↦ (hint j k).const_mul (v k * u j), Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint j k).const_mul (v k * u j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, (isSymm_nonlocalStiffnessℝ δ ρ y).apply j k,
    nonlocalStiffnessℝ_apply, nonlocalBilinℝ_apply]; ring
/-- Bounded-domain Galerkin variational-to-matrix equivalence. -/
theorem nonlocalFEM_Ω_variational_iff_matrix {a b δ : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) (f : ℝ → ℝ) (u : Fin N → ℝ) :
    (∀ v ∈ nonlocalFESpace y,
        nonlocalBilinΩ a b δ ρ (feExpansion y u) v = ∫ x in a..b, p1NodalInterpolant y f x * v x) ↔
      nonlocalStiffnessΩ a b δ ρ y *ᵥ u = nonlocalInterpLoadVec a b y f := by
  rw [nonlocalInterpLoadVec_def]
  exact feSpace_eq_integral_iff hy.strictMono (nonlocalBilinΩ_feExpansion a b hδ hρ_int
    hy.strictMono u) ((continuousOn_p1NodalInterpolant hy f).intervalIntegrable_of_Icc
      hy.isIntervalSubdivision.le)
/-- Full-line Galerkin variational-to-matrix equivalence. -/
theorem nonlocalFEM_ℝ_variational_iff_matrix {a b δ : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) (f : ℝ → ℝ) (u : Fin N → ℝ) :
    (∀ v ∈ nonlocalFESpace y,
        nonlocalBilinℝ δ ρ (feExpansion y u) v = ∫ x in a..b, p1NodalInterpolant y f x * v x) ↔
      nonlocalStiffnessℝ δ ρ y *ᵥ u = nonlocalInterpLoadVec a b y f := by
  rw [nonlocalInterpLoadVec_def]
  exact feSpace_eq_integral_iff hy.strictMono (nonlocalBilinℝ_feExpansion hδ hρ_int hy.strictMono u)
    ((continuousOn_p1NodalInterpolant hy f).intervalIntegrable_of_Icc hy.isIntervalSubdivision.le)
/-- Unique solvability of the bounded-domain `P¹₀` Galerkin problem. -/
theorem existsUnique_nonlocalFEM_Ω {a b δ : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hδ : 0 < δ) {ρ : ℝ → ℝ}
    (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s) (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_pos : 0 < volume {s ∈ Set.Ioo 0 δ | 0 < ρ s}) (f : ℝ → ℝ) :
    ∃! u : Fin N → ℝ, ∀ v ∈ nonlocalFESpace y,
      nonlocalBilinΩ a b δ ρ (feExpansion y u) v = ∫ x in a..b, p1NodalInterpolant y f x * v x := by
  simp_rw [nonlocalFEM_Ω_variational_iff_matrix hy hδ.le hρ_int f]
  exact existsUnique_mulVec_of_posDef (posDef_nonlocalStiffnessΩ hδ hρ hρ_int hρ_pos hy)
    (nonlocalInterpLoadVec a b y f)
/-- Unique solvability of the full-line `P¹₀` Galerkin problem. -/
theorem existsUnique_nonlocalFEM_ℝ {a b δ : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hδ : 0 < δ) {ρ : ℝ → ℝ}
    (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s) (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_pos : 0 < volume {s ∈ Set.Ioo 0 δ | 0 < ρ s}) (f : ℝ → ℝ) :
    ∃! u : Fin N → ℝ, ∀ v ∈ nonlocalFESpace y,
      nonlocalBilinℝ δ ρ (feExpansion y u) v = ∫ x in a..b, p1NodalInterpolant y f x * v x := by
  simp_rw [nonlocalFEM_ℝ_variational_iff_matrix hy hδ.le hρ_int f]
  exact existsUnique_mulVec_of_posDef
    (posDef_nonlocalStiffnessℝ hδ hρ hρ_int hρ_pos hy.strictMono) (nonlocalInterpLoadVec a b y f)

/-- Weighted interior `P¹₀` mass matrix `(M_w)_{jk} = ∫_a^b w φ_j φ_k dx`. -/
def weightedMassMatrix (a b : ℝ) (y : Fin (N + 2) → ℝ) (w : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ ∫ x in a..b, w x * nonlocalInteriorHat y j x * nonlocalInteriorHat y k x
/-- Definitional expansion of `weightedMassMatrix`. -/
theorem weightedMassMatrix_def (a b : ℝ) (y : Fin (N + 2) → ℝ) (w : ℝ → ℝ) :
    weightedMassMatrix a b y w = Matrix.of fun j k ↦
      ∫ x in a..b, w x * nonlocalInteriorHat y j x * nonlocalInteriorHat y k x := by rfl
/-- Entrywise evaluation of `weightedMassMatrix`. -/
@[simp, grind =] theorem weightedMassMatrix_apply (a b : ℝ) (y : Fin (N + 2) → ℝ) (w : ℝ → ℝ)
    (j k : Fin N) : weightedMassMatrix a b y w j k =
      ∫ x in a..b, w x * nonlocalInteriorHat y j x * nonlocalInteriorHat y k x := by rfl
/-- Symmetry of `weightedMassMatrix a b y w`. -/
theorem isSymm_weightedMassMatrix (a b : ℝ) (y : Fin (N + 2) → ℝ) (w : ℝ → ℝ) :
    (weightedMassMatrix a b y w).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, weightedMassMatrix_apply]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
/-- Unit weight `w = 1` recovers `interiorMassMatrix y` on a subdivision `y` of `[a, b]`. -/
theorem weightedMassMatrix_one {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) :
    weightedMassMatrix a b y (fun _ ↦ 1) = interiorMassMatrix y := by
  ext j k; simp only [weightedMassMatrix_apply, one_mul, interiorMassMatrix_apply_eq_integral hy]
/-- Bilinear form expansion `v ⬝ᵥ (weightedMassMatrix a b y w *ᵥ u) = ∫_a^b w u_h v_h dx`. -/
theorem dotProduct_weightedMassMatrix_mulVec {a b : ℝ} (hab : a ≤ b) {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc a b) volume)
    (u v : Fin N → ℝ) :
    v ⬝ᵥ (weightedMassMatrix a b y w *ᵥ u) =
      ∫ x in a..b, w x * feExpansion y u x * feExpansion y v x := by
  have hint (j k : Fin N) : IntervalIntegrable
      (fun x ↦ w x * nonlocalInteriorHat y j x * nonlocalInteriorHat y k x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hw_ioc : IntegrableOn w (Set.Ioc a b) volume := hw_int.mono_set Set.Ioc_subset_Icc_self
    refine Integrable.mono' hw_ioc.norm
      ((hw_ioc.aestronglyMeasurable.mul
        (continuous_nonlocalInteriorHat hy j).aestronglyMeasurable.restrict).mul
        (continuous_nonlocalInteriorHat hy k).aestronglyMeasurable.restrict)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (nonlocalInteriorHat_nonneg hy j x),
      Real.norm_of_nonneg (nonlocalInteriorHat_nonneg hy k x)]
    have hjk : nonlocalInteriorHat y j x * nonlocalInteriorHat y k x ≤ 1 := by
      nlinarith [nonlocalInteriorHat_nonneg hy j x, nonlocalInteriorHat_le_one hy j x,
        nonlocalInteriorHat_nonneg hy k x, nonlocalInteriorHat_le_one hy k x]
    calc ‖w x‖ * nonlocalInteriorHat y j x * nonlocalInteriorHat y k x
        = ‖w x‖ * (nonlocalInteriorHat y j x * nonlocalInteriorHat y k x) := by ring
      _ ≤ ‖w x‖ * 1 := mul_le_mul_of_nonneg_left hjk (norm_nonneg _)
      _ = ‖w x‖ := mul_one _
  rw [show (fun x ↦ w x * feExpansion y u x * feExpansion y v x) = fun x ↦ ∑ k : Fin N,
      ∑ j : Fin N, v k * u j * (w x * nonlocalInteriorHat y j x * nonlocalInteriorHat y k x) by
        ext x; simp only [feExpansion_apply]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun k _ ↦ intervalIntegrable_iff.mpr
      (integrable_finsetSum Finset.univ fun j _ ↦ ((hint j k).const_mul (v k * u j)).def')]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint j k).const_mul (v k * u j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, (isSymm_weightedMassMatrix a b y w).apply j k,
    weightedMassMatrix_apply]; ring
/-- Positive semidefiniteness of `weightedMassMatrix a b y w` for integrable `w ≥ 0` on `[a, b]`.
-/
theorem posSemidef_weightedMassMatrix {a b : ℝ} (hab : a ≤ b) {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc a b) volume)
    (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) : (weightedMassMatrix a b y w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedMassMatrix a b y w), fun u ↦ ?_⟩
  rw [star_trivial, dotProduct_weightedMassMatrix_mulVec hab hy hw_int u u]
  refine intervalIntegral.integral_nonneg hab fun x hx ↦ ?_
  rw [show w x * feExpansion y u x * feExpansion y u x = w x * (feExpansion y u x) ^ 2 by ring]
  exact mul_nonneg (hw_nonneg x hx) (sq_nonneg _)
/-- Strict positive definiteness of `nonlocalStiffnessℝ δ ρ y + c • weightedMassMatrix a b y w`. -/
theorem posDef_add_smul_weightedMassMatrix {a b δ c : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_pos : 0 < volume {s ∈ Set.Ioo 0 δ | 0 < ρ s}) {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc a b) volume)
    (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) (hc : 0 ≤ c) :
    (nonlocalStiffnessℝ δ ρ y + c • weightedMassMatrix a b y w).PosDef :=
  (posDef_nonlocalStiffnessℝ hδ hρ hρ_int hρ_pos hy).add_posSemidef
    ((posSemidef_weightedMassMatrix hab hy hw_int hw_nonneg).smul hc)
/-- Unique solvability of the discrete weighted nonlocal linear system. -/
theorem existsUnique_weightedNonlocalSystem {a b δ c : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_pos : 0 < volume {s ∈ Set.Ioo 0 δ | 0 < ρ s}) {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc a b) volume)
    (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) (hc : 0 ≤ c) (b_load : Fin N → ℝ) :
    ∃! u : Fin N → ℝ,
      (nonlocalStiffnessℝ δ ρ y + c • weightedMassMatrix a b y w) *ᵥ u = b_load :=
  existsUnique_mulVec_of_posDef
    (posDef_add_smul_weightedMassMatrix hab hδ hρ hρ_int hρ_pos hy hw_int hw_nonneg hc) b_load

/-- Integrability of `helmholtzPotPiecewise` on every compact interval `[a, b]`. -/
theorem integrableOn_helmholtzPotPiecewise (a b : ℝ) :
    IntegrableOn helmholtzPotPiecewise (Set.Icc a b) volume := by
  have hmeas : Measurable helmholtzPotPiecewise := by
    rw [helmholtzPotPiecewise_def]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  refine Integrable.mono'
    (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
    hmeas.aestronglyMeasurable.restrict (.of_forall fun x ↦ ?_)
  rw [helmholtzPotPiecewise_apply]; split_ifs <;> norm_num

/-- Unique solvability of the discrete nonlocal Helmholtz system with discontinuous potential
`helmholtzPotPiecewise` and `smallHorizonFracKernel δ α` on `[-L, L]`. -/
theorem existsUnique_helmholtzPiecewiseFEM {L δ α : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hα : α < 2)
    (k : ℝ) {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (b_load : Fin N → ℝ) :
    ∃! u : Fin N → ℝ,
      (nonlocalStiffnessℝ δ (smallHorizonFracKernel δ α) y +
          (2 * k ^ 2) • weightedMassMatrix (-L) L y helmholtzPotPiecewise) *ᵥ u = b_load := by
  have hρ_pos : 0 < volume {s ∈ Set.Ioo 0 δ | 0 < smallHorizonFracKernel δ α s} := by
    rw [show {s ∈ Set.Ioo 0 δ | 0 < smallHorizonFracKernel δ α s} = Set.Ioo 0 δ from
      Set.ext fun s ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, smallHorizonFracKernel_pos hδ hα h.1⟩⟩,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ)
  exact existsUnique_weightedNonlocalSystem (by linarith) hδ
    (fun _ hs ↦ (smallHorizonFracKernel_pos hδ hα hs.1).le)
    (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ hα) hρ_pos hy
    (integrableOn_helmholtzPotPiecewise (-L) L)
    (fun x _ ↦ by rw [helmholtzPotPiecewise_apply]; split_ifs <;> norm_num) (by positivity) b_load

end GalerkinSolvability

/-! ### 4. Semi-Implicit Nonlocal Allen–Cahn Fully Discrete FEM Scheme -/
section AllenCahnScheme
variable {N : ℕ}
/-- Backward-Euler quotient `(u^n(x) - u^{n-1}(x)) / τ`. -/
def backwardEulerDiff (τ : ℝ) (uPrev uCurr : ℝ → ℝ) (x : ℝ) : ℝ := (uCurr x - uPrev x) / τ
/-- Definitional expansion of `backwardEulerDiff`. -/
theorem backwardEulerDiff_def (τ : ℝ) (uPrev uCurr : ℝ → ℝ) :
    backwardEulerDiff τ uPrev uCurr = fun x ↦ (uCurr x - uPrev x) / τ := by rfl
/-- Pointwise evaluation of `backwardEulerDiff`. -/
@[simp, grind =] theorem backwardEulerDiff_apply (τ : ℝ) (uPrev uCurr : ℝ → ℝ) (x : ℝ) :
    backwardEulerDiff τ uPrev uCurr x = (uCurr x - uPrev x) / τ := by rfl
/-- Explicit cubic nonlinear load vector `F_k = ∫_a^b f(u_h) φ_k dx`. -/
def allenCahnNonlinearVec (a b : ℝ) (y : Fin (N + 2) → ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  l2ProjLoadVec a b y (fun x ↦ allenCahnReaction (feExpansion y u x))
/-- Definitional expansion of `allenCahnNonlinearVec`. -/
theorem allenCahnNonlinearVec_def (a b : ℝ) (y : Fin (N + 2) → ℝ) (u : Fin N → ℝ) :
    allenCahnNonlinearVec a b y u =
      l2ProjLoadVec a b y (fun x ↦ allenCahnReaction (feExpansion y u x)) := by rfl
/-- Entrywise evaluation of `allenCahnNonlinearVec`. -/
@[simp, grind =] theorem allenCahnNonlinearVec_apply (a b : ℝ) (y : Fin (N + 2) → ℝ)
    (u : Fin N → ℝ) (k : Fin N) : allenCahnNonlinearVec a b y u k =
      ∫ x in a..b, allenCahnReaction (feExpansion y u x) * nonlocalInteriorHat y k x := by rfl
/-- Semi-implicit Allen–Cahn system matrix `M + τ ε² S_δ`. -/
def allenCahnStepMatrix (y : Fin (N + 2) → ℝ) (δ τ ε : ℝ) (ρ : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  interiorMassMatrix y + (τ * ε ^ 2) • nonlocalStiffnessℝ δ ρ y
/-- Definitional expansion of `allenCahnStepMatrix`. -/
theorem allenCahnStepMatrix_def (y : Fin (N + 2) → ℝ) (δ τ ε : ℝ) (ρ : ℝ → ℝ) :
    allenCahnStepMatrix y δ τ ε ρ =
      interiorMassMatrix y + (τ * ε ^ 2) • nonlocalStiffnessℝ δ ρ y := by rfl
/-- Entrywise evaluation of `allenCahnStepMatrix`. -/
@[simp, grind =] theorem allenCahnStepMatrix_apply (y : Fin (N + 2) → ℝ) (δ τ ε : ℝ) (ρ : ℝ → ℝ)
    (j k : Fin N) : allenCahnStepMatrix y δ τ ε ρ j k =
      interiorMassMatrix y j k + τ * ε ^ 2 * nonlocalStiffnessℝ δ ρ y j k := by rfl
/-- Symmetry of `allenCahnStepMatrix y δ τ ε ρ`. -/
theorem isSymm_allenCahnStepMatrix (y : Fin (N + 2) → ℝ) (δ τ ε : ℝ) (ρ : ℝ → ℝ) :
    (allenCahnStepMatrix y δ τ ε ρ).IsSymm := by
  rw [allenCahnStepMatrix_def]
  exact (isSymm_interiorMassMatrix y).add ((isSymm_nonlocalStiffnessℝ δ ρ y).smul (τ * ε ^ 2))
/-- Variational-to-matrix equivalence for the `L²(a, b)` initial projection. -/
theorem allenCahnInitProj_iff {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) {u₀ : ℝ → ℝ}
    (hu₀ : IntervalIntegrable u₀ volume a b) (u₀_h : Fin N → ℝ) :
    (∀ v ∈ nonlocalFESpace y, ∫ x in a..b, feExpansion y u₀_h x * v x = ∫ x in a..b, u₀ x * v x) ↔
      interiorMassMatrix y *ᵥ u₀_h = l2ProjLoadVec a b y u₀ :=
  feSpace_eq_integral_iff hy.strictMono
    (fun c ↦ (dotProduct_interiorMassMatrix_mulVec hy u₀_h c).symm) hu₀
/-- Unique solvability of the `L²(a, b)` initial projection. -/
theorem existsUnique_allenCahnInitProj {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) {u₀ : ℝ → ℝ}
    (hu₀ : IntervalIntegrable u₀ volume a b) :
    ∃! u₀_h : Fin N → ℝ, ∀ v ∈ nonlocalFESpace y,
      ∫ x in a..b, feExpansion y u₀_h x * v x = ∫ x in a..b, u₀ x * v x := by
  simp_rw [allenCahnInitProj_iff hy hu₀]
  exact existsUnique_mulVec_of_posDef (posDef_interiorMassMatrix hy.strictMono)
    (l2ProjLoadVec a b y u₀)
/-- Equivalence between one step of the variational semi-implicit Allen–Cahn scheme and its matrix
equation. -/
theorem allenCahnStep_variational_iff_matrix {a b δ τ : ℝ} (ε : ℝ) {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hτ : 0 < τ) (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) (uPrev uCurr : Fin N → ℝ) :
    (∀ v ∈ nonlocalFESpace y,
        (∫ x in a..b, backwardEulerDiff τ (feExpansion y uPrev) (feExpansion y uCurr) x * v x) +
          ε ^ 2 * nonlocalBilinℝ δ ρ (feExpansion y uCurr) v +
          (∫ x in a..b, allenCahnReaction (feExpansion y uPrev x) * v x) = 0) ↔
      allenCahnStepMatrix y δ τ ε ρ *ᵥ uCurr =
        interiorMassMatrix y *ᵥ uPrev - τ • allenCahnNonlinearVec a b y uPrev := by
  have hreact_int : IntervalIntegrable (fun x ↦ allenCahnReaction (feExpansion y uPrev x))
      volume a b := (contDiff_allenCahnReaction.continuous.comp
        (continuous_feExpansion hy.strictMono uPrev)).intervalIntegrable a b
  have hiff (c : Fin N → ℝ) :
      ((∫ x in a..b, backwardEulerDiff τ (feExpansion y uPrev) (feExpansion y uCurr) x *
          feExpansion y c x) + ε ^ 2 * nonlocalBilinℝ δ ρ (feExpansion y uCurr) (feExpansion y c) +
        (∫ x in a..b, allenCahnReaction (feExpansion y uPrev x) * feExpansion y c x) = 0) ↔
      c ⬝ᵥ (allenCahnStepMatrix y δ τ ε ρ *ᵥ uCurr) =
        c ⬝ᵥ (interiorMassMatrix y *ᵥ uPrev - τ • allenCahnNonlinearVec a b y uPrev) := by
    rw [show (fun x ↦ backwardEulerDiff τ (feExpansion y uPrev) (feExpansion y uCurr) x *
        feExpansion y c x) = fun x ↦ τ⁻¹ * (feExpansion y uCurr x * feExpansion y c x -
          feExpansion y uPrev x * feExpansion y c x) by ext x; rw [backwardEulerDiff_apply]; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun x ↦ feExpansion y uCurr x * feExpansion y c x)
        (g := fun x ↦ feExpansion y uPrev x * feExpansion y c x)
        (((continuous_feExpansion hy.strictMono uCurr).mul
          (continuous_feExpansion hy.strictMono c)).intervalIntegrable a b)
        (((continuous_feExpansion hy.strictMono uPrev).mul
          (continuous_feExpansion hy.strictMono c)).intervalIntegrable a b),
      ← dotProduct_interiorMassMatrix_mulVec hy uCurr c,
      ← dotProduct_interiorMassMatrix_mulVec hy uPrev c,
      nonlocalBilinℝ_feExpansion hδ hρ_int hy.strictMono uCurr c,
      integral_mul_feExpansion hy.strictMono hreact_int c, ← allenCahnNonlinearVec_def,
      show τ⁻¹ * (c ⬝ᵥ (interiorMassMatrix y *ᵥ uCurr) - c ⬝ᵥ (interiorMassMatrix y *ᵥ uPrev)) +
          ε ^ 2 * (c ⬝ᵥ (nonlocalStiffnessℝ δ ρ y *ᵥ uCurr)) +
          c ⬝ᵥ allenCahnNonlinearVec a b y uPrev =
        τ⁻¹ * (c ⬝ᵥ (allenCahnStepMatrix y δ τ ε ρ *ᵥ uCurr) -
          c ⬝ᵥ (interiorMassMatrix y *ᵥ uPrev - τ • allenCahnNonlinearVec a b y uPrev)) by
        rw [allenCahnStepMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hτ_ne : τ ≠ 0 := hτ.ne'
        field_simp [hτ_ne]; ring,
      mul_eq_zero, or_iff_right (inv_ne_zero hτ.ne'), sub_eq_zero]
  rw [← forall_dotProduct_eq_iff]; refine ⟨fun h c ↦ ?_, fun h v hv ↦ ?_⟩
  · exact (hiff c).mp (h _ (feExpansion_mem_nonlocalFESpace y c))
  · obtain ⟨c, rfl⟩ := exists_feExpansion_of_mem_nonlocalFESpace.mp hv; exact (hiff c).mpr (h c)
/-- Strict positive definiteness of `allenCahnStepMatrix y δ τ ε ρ`. -/
theorem posDef_allenCahnStepMatrix {y : Fin (N + 2) → ℝ} (hy : StrictMono y) {δ τ : ℝ} (ε : ℝ)
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_nonneg : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s) : (allenCahnStepMatrix y δ τ ε ρ).PosDef := by
  rw [allenCahnStepMatrix_def]
  exact (posDef_interiorMassMatrix hy).add_posSemidef
    ((posSemidef_nonlocalStiffnessℝ hδ hρ_nonneg hρ_int hy).smul (by positivity))
/-- Invertibility (`IsUnit`) of `allenCahnStepMatrix y δ τ ε ρ`. -/
theorem isUnit_allenCahnStepMatrix {y : Fin (N + 2) → ℝ} (hy : StrictMono y) {δ τ : ℝ} (ε : ℝ)
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_nonneg : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s) : IsUnit (allenCahnStepMatrix y δ τ ε ρ) :=
  (posDef_allenCahnStepMatrix hy ε hτ hδ hρ_int hρ_nonneg).isUnit
/-- Multi-step discrete variational trajectory predicate. -/
def IsAllenCahnDiscreteTrajectory (a b δ τ ε : ℝ) (ρ u₀ : ℝ → ℝ) (y : Fin (N + 2) → ℝ)
    (nSteps : ℕ) (U : Fin (nSteps + 1) → Fin N → ℝ) : Prop :=
  (∀ v ∈ nonlocalFESpace y, ∫ x in a..b, feExpansion y (U 0) x * v x = ∫ x in a..b, u₀ x * v x) ∧
    ∀ n : Fin nSteps, ∀ v ∈ nonlocalFESpace y,
      (∫ x in a..b,
          backwardEulerDiff τ (feExpansion y (U n.castSucc)) (feExpansion y (U n.succ)) x * v x) +
        ε ^ 2 * nonlocalBilinℝ δ ρ (feExpansion y (U n.succ)) v +
        (∫ x in a..b, allenCahnReaction (feExpansion y (U n.castSucc) x) * v x) = 0
/-- Characterization of `IsAllenCahnDiscreteTrajectory`. -/
@[simp, grind =] theorem isAllenCahnDiscreteTrajectory_iff {a b δ τ ε : ℝ} {ρ u₀ : ℝ → ℝ}
    {y : Fin (N + 2) → ℝ} {nSteps : ℕ} {U : Fin (nSteps + 1) → Fin N → ℝ} :
    IsAllenCahnDiscreteTrajectory a b δ τ ε ρ u₀ y nSteps U ↔
      (∀ v ∈ nonlocalFESpace y,
          ∫ x in a..b, feExpansion y (U 0) x * v x = ∫ x in a..b, u₀ x * v x) ∧
        ∀ n : Fin nSteps, ∀ v ∈ nonlocalFESpace y,
          (∫ x in a..b, backwardEulerDiff τ (feExpansion y (U n.castSucc))
              (feExpansion y (U n.succ)) x * v x) +
            ε ^ 2 * nonlocalBilinℝ δ ρ (feExpansion y (U n.succ)) v +
            (∫ x in a..b, allenCahnReaction (feExpansion y (U n.castSucc) x) * v x) = 0 := by rfl
/-- Trajectory-level equivalence with the matrix recurrence. -/
theorem isAllenCahnDiscreteTrajectory_iff_matrix {a b δ τ : ℝ} (ε : ℝ) {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hτ : 0 < τ) (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) {u₀ : ℝ → ℝ}
    (hu₀ : IntervalIntegrable u₀ volume a b) (nSteps : ℕ) (U : Fin (nSteps + 1) → Fin N → ℝ) :
    IsAllenCahnDiscreteTrajectory a b δ τ ε ρ u₀ y nSteps U ↔
      interiorMassMatrix y *ᵥ U 0 = l2ProjLoadVec a b y u₀ ∧
        ∀ n : Fin nSteps, allenCahnStepMatrix y δ τ ε ρ *ᵥ U n.succ =
          interiorMassMatrix y *ᵥ U n.castSucc - τ • allenCahnNonlinearVec a b y (U n.castSucc) :=
  by rw [isAllenCahnDiscreteTrajectory_iff, allenCahnInitProj_iff hy hu₀ (U 0)]
     exact and_congr_right' (forall_congr' fun n ↦
       allenCahnStep_variational_iff_matrix ε hy hτ hδ hρ_int (U n.castSucc) (U n.succ))
/-- Unique existence of the full multi-step discrete Allen–Cahn trajectory. -/
theorem existsUnique_allenCahnTrajectory {a b δ τ : ℝ} (ε : ℝ) {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hτ : 0 < τ) (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_nonneg : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s) {u₀ : ℝ → ℝ}
    (hu₀ : IntervalIntegrable u₀ volume a b) (nSteps : ℕ) :
    ∃! U : Fin (nSteps + 1) → Fin N → ℝ,
      IsAllenCahnDiscreteTrajectory a b δ τ ε ρ u₀ y nSteps U := by
  simp_rw [isAllenCahnDiscreteTrajectory_iff_matrix ε hy hτ hδ hρ_int hu₀ nSteps]
  induction nSteps with
  | zero =>
    obtain ⟨u0, hu0, hu0_uniq⟩ := existsUnique_mulVec_of_posDef
      (posDef_interiorMassMatrix hy.strictMono) (l2ProjLoadVec a b y u₀)
    exact ⟨fun _ ↦ u0, ⟨hu0, fun n ↦ Fin.elim0 n⟩,
      fun U' hU' ↦ funext fun i ↦ Fin.eq_zero i ▸ hu0_uniq (U' 0) hU'.1⟩
  | succ m ih =>
    obtain ⟨Uprev, hUprev, hUprev_uniq⟩ := ih
    obtain ⟨ulast, hulast, hulast_uniq⟩ := existsUnique_mulVec_of_posDef
      (posDef_allenCahnStepMatrix hy.strictMono ε hτ.le hδ hρ_int hρ_nonneg)
      (interiorMassMatrix y *ᵥ Uprev (Fin.last m) -
        τ • allenCahnNonlinearVec a b y (Uprev (Fin.last m)))
    refine ⟨Fin.snoc Uprev ulast, ?_, fun U' hU' ↦ ?_⟩
    · refine ⟨?_, fun n ↦ Fin.lastCases ?_ (fun k ↦ ?_) n⟩
      · simpa only [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
          Fin.snoc_castSucc] using hUprev.1
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]; exact hulast
      · rw [show k.castSucc.castSucc = (k.castSucc : Fin (m + 1)).castSucc from rfl,
          Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hUprev.2 k
    · have hinit_eq : Fin.init U' = Uprev := hUprev_uniq (Fin.init U') ⟨hU'.1, fun k ↦ by
        change allenCahnStepMatrix y δ τ ε ρ *ᵥ U' k.castSucc.succ = _
        rw [Fin.succ_castSucc]; exact hU'.2 k.castSucc⟩
      have hstep := hU'.2 (Fin.last m); rw [Fin.succ_last] at hstep
      rw [← show Fin.init U' (Fin.last m) = U' (Fin.last m).castSucc from rfl, hinit_eq] at hstep
      rw [← Fin.snoc_init_self U', hinit_eq, hulast_uniq (U' (Fin.last (m + 1))) hstep]
/-- Concrete trajectory instantiation for `Ω = (-1, 1)`, `ε = 1 / 100`, `allenCahnInitData`, and
`smallHorizonFracKernel δ α`. -/
theorem existsUnique_allenCahnBenchmarkTrajectory (N nSteps : ℕ) {δ τ α : ℝ} (hδ : 0 < δ)
    (hτ : 0 < τ) (hα : α < 2) : ∃! U : Fin (nSteps + 1) → Fin N → ℝ,
      IsAllenCahnDiscreteTrajectory (-1) 1 δ τ (1 / 100) (smallHorizonFracKernel δ α)
        allenCahnInitData (FreeKnotSpline.uniformKnots (-1) 1 N) nSteps U :=
  existsUnique_allenCahnTrajectory (1 / 100)
    (FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots (by norm_num : (-1 : ℝ) < 1) N)
    hτ hδ.le (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ hα)
    (fun s hs ↦ (smallHorizonFracKernel_pos hδ hα hs.1).le)
    (contDiff_and_integrable_allenCahnInitData.2.intervalIntegrable) nSteps
end AllenCahnScheme
end Papers.arxiv_2407_08988
