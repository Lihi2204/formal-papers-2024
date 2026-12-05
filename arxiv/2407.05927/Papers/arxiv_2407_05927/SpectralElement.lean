module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soonpil Kang, James F. Kelly, Anthony P.
   Austin, Francis X. Giraldo, "Multiscale Modeling Framework using Element-based Galerkin
   Methods for Moist Atmospheric Limited-Area Simulations", arXiv:2407.05927 (v1),
   https://arxiv.org/abs/2407.05927v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spectral Element Discretization and Nonconforming Vertical Grid Projections

Formalizes the continuous element-based Galerkin (spectral element) discretization and the
element-wise least-squares projections between nonconforming vertical grids under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2407_05927.lglLagrangePoly`,
  `Papers.arxiv_2407_05927.sum_gaussLobattoWeights_eq_two`,
  `Papers.arxiv_2407_05927.integral_lglLagrangePoly_eq_weight`: cardinal Lagrange basis
  polynomials on `[-1, 1]` over canonical `Quadrature.gaussLobattoNodes` and
  `Quadrature.gaussLobattoWeights`, with weight-sum normalization and Lagrange interpolation
  identities.
* `Papers.arxiv_2407_05927.tensorLagrangeBasis`, `Papers.arxiv_2407_05927.elemProjection`,
  `Papers.arxiv_2407_05927.cgSpectralSubmodule`, `Papers.arxiv_2407_05927.lglDomainQuad`,
  `Papers.arxiv_2407_05927.elemCoLocatedMass`, `Papers.arxiv_2407_05927.dssAssembleMatrix`,
  `Papers.arxiv_2407_05927.dssAssembleVec`, `Papers.arxiv_2407_05927.dssGlobalMass`,
  `Papers.arxiv_2407_05927.semiDiscreteTendency`,
  `Papers.arxiv_2407_05927.IsDiscreteWeakForm`,
  `Papers.arxiv_2407_05927.isDiscreteWeakForm_iff_dssGlobalMass_mulVec`,
  `Papers.arxiv_2407_05927.isDiscreteWeakForm_iff_semiDiscreteTendency`: tensor-product LGL
  basis, continuous Galerkin `H^1` spectral finite element submodule, co-located LGL domain
  quadrature, diagonal element mass matrices, direct stiffness summation (DSS) assembly into a
  symmetric positive-definite invertible global mass matrix, and the discrete weak variational
  formulation and its equivalence to the DSS matrix-vector and semi-discrete tendency equations.
* `Papers.arxiv_2407_05927.subElemScale`, `Papers.arxiv_2407_05927.subElemOffset`,
  `Papers.arxiv_2407_05927.subElemMap`, `Papers.arxiv_2407_05927.lspMass1D`,
  `Papers.arxiv_2407_05927.sspMass1D`, `Papers.arxiv_2407_05927.mixedGramS2L`,
  `Papers.arxiv_2407_05927.mixedGramL2S`, `Papers.arxiv_2407_05927.projS2L`,
  `Papers.arxiv_2407_05927.projL2S`: affine vertical sub-element maps, composite interval
  integral splitting, and nonconforming vertical `S → L` and `L → S` least-squares projection
  operators with weighted discrete-`L^2` adjointness, strict least-squares optimality, exact mass
  conservation, constant preservation, and degree `N - 1` round-trip polynomial reproduction.

## Source correspondence

Formalizes compiled sections of `arXiv:2407.05927v1`:

* `sections/EBG.tex`: element-based Galerkin approximation, tensor-product LGL basis, continuous
  Galerkin space
  `\mathcal{V}_N`, discrete weak variational formulation, LGL domain
  quadrature, co-located LGL mass matrix diagonality, and DSS global
  assembly and equivalence to the semi-discrete ODE.
* `sections/Nonconforming_Grids.tex`:
  affine sub-element natural coordinate relation, nonconforming vertical projection matrices,
  mixed quadrature formulas, and the
  `N = 4`, `N_{S/L} = 2` grid configuration.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_05927

open MeasureTheory Matrix Polynomial Quadrature Set TopologicalSpace
open scoped BigOperators ENNReal Polynomial

/-! ### 1. Reference `[-1, 1]` Legendre–Gauss–Lobatto Lagrange basis -/

/-- For `1 ≤ N`, the reference LGL weights on `[-1, 1]` sum to `2`. -/
theorem sum_gaussLobattoWeights_eq_two {N : ℕ} (hN : 1 ≤ N) :
    ∑ α : Fin (N + 1), gaussLobattoWeights N α = 2 := by
  have h := sum_gaussLobattoWeights_mul_eval hN (q := 1) (by simp)
  simp only [Polynomial.eval_one, mul_one, intervalIntegral.integral_const,
    sub_neg_eq_add, smul_eq_mul] at h
  linarith

/-- The `α`-th degree-`N` cardinal Lagrange polynomial `h_α` at the LGL nodes on `[-1, 1]`. -/
def lglLagrangePoly (N : ℕ) (α : Fin (N + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (gaussLobattoNodes N) α

theorem lglLagrangePoly_def (N : ℕ) (α : Fin (N + 1)) :
    lglLagrangePoly N α = Lagrange.basis Finset.univ (gaussLobattoNodes N) α := by rfl

/-- Cardinal Kronecker-delta property of the LGL Lagrange basis polynomials at the LGL nodes. -/
@[simp, grind =]
theorem lglLagrangePoly_eval_node (N : ℕ) (α β : Fin (N + 1)) :
    (lglLagrangePoly N α).eval (gaussLobattoNodes N β) = if α = β then 1 else 0 := by
  rw [lglLagrangePoly_def]
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (injective_gaussLobattoNodes N).injOn (Finset.mem_univ α)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ β)

/-- Every LGL Lagrange basis polynomial `lglLagrangePoly N α` has degree at most `N`. -/
theorem natDegree_lglLagrangePoly_le (N : ℕ) (α : Fin (N + 1)) :
    (lglLagrangePoly N α).natDegree ≤ N := by
  rw [lglLagrangePoly_def]
  have hd := Lagrange.natDegree_basis (injective_gaussLobattoNodes N).injOn (Finset.mem_univ α)
  simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd; exact hd.le

/-- Partition of unity for the LGL Lagrange basis polynomials on `ℝ`. -/
@[simp]
theorem sum_lglLagrangePoly_eval (N : ℕ) (ζ : ℝ) :
    ∑ α : Fin (N + 1), (lglLagrangePoly N α).eval ζ = 1 := by
  simp_rw [lglLagrangePoly_def]
  rw [← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (injective_gaussLobattoNodes N).injOn Finset.univ_nonempty,
    Polynomial.eval_one]

/-- Exact nodal Lagrange reproduction for any polynomial `p : ℝ[X]` of degree at most `N`. -/
theorem sum_nodal_lglLagrangePoly_eval (N : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N) (ζ : ℝ) :
    ∑ α : Fin (N + 1),
      p.eval (gaussLobattoNodes N α) * (lglLagrangePoly N α).eval ζ = p.eval ζ := by
  have h := Lagrange.nodalReconstruct_eval_poly (injective_gaussLobattoNodes N) hp ζ
  rw [Lagrange.nodalReconstruct_apply] at h
  simpa only [lglLagrangePoly_def, smul_eq_mul, mul_comm] using h

/-- For `1 ≤ N`, the integral of `lglLagrangePoly N α` over `[-1, 1]` equals
`gaussLobattoWeights N α`. -/
theorem integral_lglLagrangePoly_eq_weight {N : ℕ} (hN : 1 ≤ N) (α : Fin (N + 1)) :
    ∫ ζ in (-1 : ℝ)..1, (lglLagrangePoly N α).eval ζ = gaussLobattoWeights N α := by
  have hdeg : (lglLagrangePoly N α).natDegree ≤ 2 * N - 1 :=
    (natDegree_lglLagrangePoly_le N α).trans (by omega)
  rw [← sum_gaussLobattoWeights_mul_eval hN hdeg]; simp [lglLagrangePoly_eval_node]

/-! ### 2. Tensor-product spectral basis, `𝒱_N`, co-located quadrature, and DSS assembly -/

/-- Multi-dimensional tensor-product LGL Lagrange basis function
`ψ_α(ξ) = ∏_{r=1}^d h_{α_r}(ξ_r)` on `[-1, 1]^d`. -/
def tensorLagrangeBasis (N d : ℕ) (α : Fin d → Fin (N + 1)) (ξ : Fin d → ℝ) : ℝ :=
  ∏ r : Fin d, (lglLagrangePoly N (α r)).eval (ξ r)

theorem tensorLagrangeBasis_def (N d : ℕ) (α : Fin d → Fin (N + 1)) (ξ : Fin d → ℝ) :
    tensorLagrangeBasis N d α ξ = ∏ r : Fin d, (lglLagrangePoly N (α r)).eval (ξ r) := by rfl

/-- Tensor-product reference LGL node `r ↦ gaussLobattoNodes N (β r)` in `[-1, 1]^d`. -/
def tensorLglNode (N d : ℕ) (β : Fin d → Fin (N + 1)) : Fin d → ℝ :=
  fun r ↦ gaussLobattoNodes N (β r)

@[simp, grind =]
theorem tensorLglNode_apply (N d : ℕ) (β : Fin d → Fin (N + 1)) (r : Fin d) :
    tensorLglNode N d β r = gaussLobattoNodes N (β r) := by rfl

/-- Number of distinct tensor-product LGL basis nodes per `d`-dimensional element:
`Nat.card (Set.range (tensorLglNode N d)) = (N + 1)^d`. -/
theorem card_range_tensorLglNode (N d : ℕ) :
    Nat.card (Set.range (tensorLglNode N d)) = (N + 1) ^ d := by
  have hinj : Function.Injective (tensorLglNode N d) := fun α β h ↦
    funext fun r ↦ injective_gaussLobattoNodes N (congrFun h r)
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card]; simp

/-- Cardinal Kronecker-delta property of `tensorLagrangeBasis` at the tensor-product LGL nodes. -/
@[simp, grind =]
theorem tensorLagrangeBasis_eval_node (N d : ℕ) (α β : Fin d → Fin (N + 1)) :
    tensorLagrangeBasis N d α (tensorLglNode N d β) = if α = β then 1 else 0 := by
  rw [tensorLagrangeBasis_def]
  split_ifs with h
  · subst h; exact Finset.prod_eq_one fun r _ ↦ by simp
  · obtain ⟨r, hr⟩ : ∃ r : Fin d, α r ≠ β r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Partition of unity for the `d`-dimensional tensor-product LGL basis on `ℝ^d`. -/
@[simp]
theorem sum_tensorLagrangeBasis (N d : ℕ) (ξ : Fin d → ℝ) :
    ∑ α : Fin d → Fin (N + 1), tensorLagrangeBasis N d α ξ = 1 := by
  simp_rw [tensorLagrangeBasis_def]
  rw [(Fintype.prod_sum fun (r : Fin d) (j : Fin (N + 1)) ↦
    (lglLagrangePoly N j).eval (ξ r)).symm]
  exact Finset.prod_eq_one fun r _ ↦ sum_lglLagrangePoly_eval N (ξ r)

/-- Element-wise vector-valued spectral projection `q_N(ξ) = ∑_j ψ_j(ξ) • q_j^{(e)}`. -/
def elemProjection {V : Type*} [AddCommMonoid V] [Module ℝ V] (N d : ℕ)
    (qElem : (Fin d → Fin (N + 1)) → V) (ξ : Fin d → ℝ) : V :=
  ∑ j : Fin d → Fin (N + 1), tensorLagrangeBasis N d j ξ • qElem j

theorem elemProjection_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (N d : ℕ)
    (qElem : (Fin d → Fin (N + 1)) → V) (ξ : Fin d → ℝ) :
    elemProjection N d qElem ξ =
      ∑ j : Fin d → Fin (N + 1), tensorLagrangeBasis N d j ξ • qElem j := by rfl

/-- `elemProjection` interpolates `qElem α` at each tensor LGL node `α`. -/
@[simp, grind =]
theorem elemProjection_eval_node {V : Type*} [AddCommMonoid V] [Module ℝ V] (N d : ℕ)
    (qElem : (Fin d → Fin (N + 1)) → V) (α : Fin d → Fin (N + 1)) :
    elemProjection N d qElem (tensorLglNode N d α) = qElem α := by
  rw [elemProjection_def]; simp [tensorLagrangeBasis_eval_node]

/-- `elemProjection` reproduces constant fields everywhere on `ℝ^d`. -/
@[simp]
theorem elemProjection_const {V : Type*} [AddCommMonoid V] [Module ℝ V] (N d : ℕ)
    (v : V) (ξ : Fin d → ℝ) :
    elemProjection N d (fun _ ↦ v) ξ = v := by
  rw [elemProjection_def, ← Finset.sum_smul, sum_tensorLagrangeBasis, one_smul]

/-- Continuous Galerkin spectral finite element Sobolev space
`𝒱_N = {ψ ∈ H^1(Ω) | ∀ e, ψ|_{Ω_e} ∈ 𝒬_N(Ω_e)}` modeled as a genuine `ℝ`-submodule of
`TauCeti.W1p MeasureTheory.volume Ω 2` over hyperrectangular elements
`Ω_e = FiniteElement.openBox (a e) (b e) ⊆ Ω`. -/
def cgSpectralSubmodule (d N Ne : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (a b : Fin Ne → Fin d → ℝ)
    (hsub : ∀ e : Fin Ne, FiniteElement.openBox (a e) (b e) ≤ Ω) :
    Submodule ℝ (TauCeti.W1p volume Ω 2) where
  carrier := {u | ∀ e : Fin Ne,
    ∃ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ N),
      ∀ᵐ x ∂volume.restrict (FiniteElement.openBox (a e) (b e) : Set _),
        TauCeti.W1p.value (TauCeti.W1p.restrictL (hsub e) u) x = q x}
  zero_mem' e := by
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    have hr0 : TauCeti.W1p.restrictL (hsub e) (0 : TauCeti.W1p volume Ω 2) = 0 :=
      map_zero (TauCeti.W1p.restrictL (hsub e))
    have hv0 : TauCeti.W1p.value
        (0 : TauCeti.W1p volume (FiniteElement.openBox (a e) (b e)) 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [hr0, hv0]
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (FiniteElement.openBox (a e) (b e) : Set (EuclideanSpace ℝ (Fin d))))]
      with _ hx using hx
  add_mem' {u v} hu hv e := by
    obtain ⟨qu, hqu_mem, hqu⟩ := hu e; obtain ⟨qv, hqv_mem, hqv⟩ := hv e
    refine ⟨qu + qv, Submodule.add_mem _ hqu_mem hqv_mem, ?_⟩
    rw [map_add]
    filter_upwards [TauCeti.W1p.value_add_ae (TauCeti.W1p.restrictL (hsub e) u)
      (TauCeti.W1p.restrictL (hsub e) v), hqu, hqv] with x hadd hxu hxv
    rw [hadd, Pi.add_apply, hxu, hxv, Pi.add_apply]
  smul_mem' c {u} hu e := by
    obtain ⟨qu, hqu_mem, hqu⟩ := hu e
    refine ⟨c • qu, Submodule.smul_mem _ c hqu_mem, ?_⟩
    rw [map_smul]
    filter_upwards [TauCeti.W1p.value_smul_ae c (TauCeti.W1p.restrictL (hsub e) u), hqu]
      with x hsmul hxu
    rw [hsmul, Pi.smul_apply, hxu, Pi.smul_apply]

@[simp, grind =]
theorem mem_cgSpectralSubmodule_iff {d N Ne : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {a b : Fin Ne → Fin d → ℝ}
    {hsub : ∀ e : Fin Ne, FiniteElement.openBox (a e) (b e) ≤ Ω}
    {u : TauCeti.W1p volume Ω 2} :
    u ∈ cgSpectralSubmodule d N Ne Ω a b hsub ↔
      ∀ e : Fin Ne, ∃ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ N),
        ∀ᵐ x ∂volume.restrict (FiniteElement.openBox (a e) (b e) : Set _),
          TauCeti.W1p.value (TauCeti.W1p.restrictL (hsub e) u) x = q x := by rfl

/-- Every global tensor-product polynomial `q ∈ coordPolySubmodule (fun _ ↦ N)` restricts on any
bounded open domain `Ω ⊂ ℝ^d` to an element of `cgSpectralSubmodule`. -/
theorem exists_mem_cgSpectralSubmodule_of_mem_coordPolySubmodule
    {d N Ne : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (a b : Fin Ne → Fin d → ℝ)
    (hsub : ∀ e : Fin Ne, FiniteElement.openBox (a e) (b e) ≤ Ω)
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ N)) :
    ∃ u ∈ cgSpectralSubmodule d N Ne Ω a b hsub,
      (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] q := by
  have hcd : ContDiff ℝ 1 q :=
    (FiniteElement.contDiff_of_mem_coordPolySubmodule hq).of_le (by simp)
  obtain ⟨u, hu_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hcd.contDiffOn
    hΩb.isCompact_closure subset_closure (Set.subset_univ _)
  exact ⟨u, fun e ↦ ⟨q, hq, (TauCeti.W1p.value_restrictL_ae (hsub e) u).trans
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (hsub e)) hu_val)⟩, hu_val⟩

private theorem eq_zero_on_open_of_ae_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set _), f x = 0) : ∀ x ∈ Ω, f x = 0 := by
  intro x hx; by_contra hne
  have hpos : 0 < volume ((Ω : Set _) ∩ {y | f y ≠ 0}) :=
    (Ω.isOpen.inter (isOpen_ne.preimage hf)).measure_pos volume ⟨x, hx, hne⟩
  rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae
  have hmeas0 : volume {y | y ∈ (Ω : Set _) ∧ f y ≠ 0} = 0 := by simpa [ae_iff, not_imp] using hae
  exact hpos.ne' (measure_mono_null (fun _ hy ↦ hy) hmeas0)

private theorem linear_indep_ae_on_openBox {d : ℕ} (hd : 1 ≤ d)
    {a₀ b₀ : Fin d → ℝ} (hab₀ : ∀ r : Fin d, a₀ r < b₀ r) {c₁ c₂ : ℝ}
    (hae : ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume.restrict
      (FiniteElement.openBox a₀ b₀ : Set (EuclideanSpace ℝ (Fin d))),
      c₁ + c₂ * x ⟨0, hd⟩ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let r₀ : Fin d := ⟨0, hd⟩
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun r ↦ (2 * a₀ r + b₀ r) / 3
  let x₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun r ↦ (a₀ r + 2 * b₀ r) / 3
  have hx₁ : x₁ ∈ FiniteElement.openBox a₀ b₀ := FiniteElement.mem_openBox_iff.mpr fun r ↦ by
    have h := hab₀ r; change a₀ r < (2 * a₀ r + b₀ r) / 3 ∧ (2 * a₀ r + b₀ r) / 3 < b₀ r
    constructor <;> linarith
  have hx₂ : x₂ ∈ FiniteElement.openBox a₀ b₀ := FiniteElement.mem_openBox_iff.mpr fun r ↦ by
    have h := hab₀ r; change a₀ r < (a₀ r + 2 * b₀ r) / 3 ∧ (a₀ r + 2 * b₀ r) / 3 < b₀ r
    constructor <;> linarith
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ c₁ + c₂ * x r₀ :=
    continuous_const.add (continuous_const.mul (EuclideanSpace.proj r₀).continuous)
  have heq1 := eq_zero_on_open_of_ae_zero hcont hae x₁ hx₁
  have heq2 := eq_zero_on_open_of_ae_zero hcont hae x₂ hx₂
  change c₁ + c₂ * ((2 * a₀ r₀ + b₀ r₀) / 3) = 0 at heq1
  change c₁ + c₂ * ((a₀ r₀ + 2 * b₀ r₀) / 3) = 0 at heq2
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp (show c₂ * ((b₀ r₀ - a₀ r₀) / 3) = 0 by linarith)
    ).resolve_right (by linarith [hab₀ r₀])
  exact ⟨by subst hc₂; linarith, hc₂⟩

/-- Non-degenerate inhabitation of `cgSpectralSubmodule` on any bounded open hyperrectangle
`openBox a₀ b₀` (`a₀ < b₀`) with subcells `openBox (a e) (b e) ⊆ openBox a₀ b₀`: for `1 ≤ d`
and `1 ≤ N`, `cgSpectralSubmodule` contains linearly independent constant and coordinate modes. -/
theorem nontrivial_cgSpectralSubmodule_on_openBox
    {d N Ne : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {a₀ b₀ : Fin d → ℝ} (hab₀ : ∀ r : Fin d, a₀ r < b₀ r)
    (a b : Fin Ne → Fin d → ℝ)
    (hsub : ∀ e : Fin Ne,
      FiniteElement.openBox (a e) (b e) ≤ FiniteElement.openBox a₀ b₀) :
    ∃ u v : TauCeti.W1p volume (FiniteElement.openBox a₀ b₀) 2,
      u ∈ cgSpectralSubmodule d N Ne (FiniteElement.openBox a₀ b₀) a b hsub ∧
      v ∈ cgSpectralSubmodule d N Ne (FiniteElement.openBox a₀ b₀) a b hsub ∧
      u ≠ 0 ∧ v ≠ 0 ∧ ∀ c : ℝ, v ≠ c • u := by
  have hΩb := FiniteElement.isBounded_openBox a₀ b₀
  have h1_mem : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ∈
      FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ N) := by
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = FiniteElement.monomialFun (fun _ ↦ 0)
      by ext x; simp [FiniteElement.monomialFun_def]]
    exact FiniteElement.monomialFun_mem_coordPolySubmodule fun _ ↦ Nat.zero_le N
  let r₀ : Fin d := ⟨0, hd⟩
  have hx_mem : (fun x : EuclideanSpace ℝ (Fin d) ↦ x r₀) ∈
      FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ N) := by
    have hEq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x r₀) =
        FiniteElement.monomialFun (fun r ↦ if r = r₀ then 1 else 0) := by
      ext x; rw [FiniteElement.monomialFun_def, Finset.prod_eq_single r₀]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    rw [hEq]; refine FiniteElement.monomialFun_mem_coordPolySubmodule fun r ↦ ?_
    split_ifs <;> omega
  obtain ⟨u, hu_mem, hu_ae⟩ :=
    exists_mem_cgSpectralSubmodule_of_mem_coordPolySubmodule hΩb a b hsub h1_mem
  obtain ⟨v, hv_mem, hv_ae⟩ :=
    exists_mem_cgSpectralSubmodule_of_mem_coordPolySubmodule hΩb a b hsub hx_mem
  have hz_ae := Lp.coeFn_zero ℝ 2
    (volume.restrict (FiniteElement.openBox a₀ b₀ : Set (EuclideanSpace ℝ (Fin d))))
  refine ⟨u, v, hu_mem, hv_mem, ?_, ?_, ?_⟩
  · intro hu_eq
    have hu_val : TauCeti.W1p.value u = 0 := by rw [← TauCeti.W1p.valueL_apply, hu_eq, map_zero]
    have hae : ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume.restrict
        (FiniteElement.openBox a₀ b₀ : Set (EuclideanSpace ℝ (Fin d))),
        (1 : ℝ) + 0 * x ⟨0, hd⟩ = 0 := by
      filter_upwards [hu_ae, hz_ae] with x hxu hz
      have hx0 : TauCeti.W1p.value u x = 0 := by rw [hu_val]; exact hz
      linarith
    exact one_ne_zero (linear_indep_ae_on_openBox hd hab₀ hae).1
  · intro hv_eq
    have hv_val : TauCeti.W1p.value v = 0 := by rw [← TauCeti.W1p.valueL_apply, hv_eq, map_zero]
    have hae : ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume.restrict
        (FiniteElement.openBox a₀ b₀ : Set (EuclideanSpace ℝ (Fin d))),
        (0 : ℝ) + 1 * x ⟨0, hd⟩ = 0 := by
      filter_upwards [hv_ae, hz_ae] with x hxv hz
      have hx0 : TauCeti.W1p.value v x = 0 := by rw [hv_val]; exact hz
      change (0 : ℝ) + 1 * x r₀ = 0; linarith
    exact one_ne_zero (linear_indep_ae_on_openBox hd hab₀ hae).2
  · intro c hv_eq
    have hv_val : TauCeti.W1p.value v = TauCeti.W1p.value (c • u) :=
      congrArg TauCeti.W1p.value hv_eq
    have hae : ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume.restrict
        (FiniteElement.openBox a₀ b₀ : Set (EuclideanSpace ℝ (Fin d))),
        (-c) + 1 * x ⟨0, hd⟩ = 0 := by
      filter_upwards [hu_ae, hv_ae, TauCeti.W1p.value_smul_ae c u] with x hxu hxv hsmul
      have hxc : TauCeti.W1p.value v x = TauCeti.W1p.value (c • u) x := by rw [hv_val]
      rw [hxv, hsmul, Pi.smul_apply, hxu, smul_eq_mul, mul_one] at hxc
      change (-c) + 1 * x r₀ = 0; linarith
    exact one_ne_zero (linear_indep_ae_on_openBox hd hab₀ hae).2

/-- Tensor-product reference LGL quadrature weight `∏_{r=1}^d w_{α_r}` on `[-1, 1]^d`. -/
def elemTensorWeight (N d : ℕ) (α : Fin d → Fin (N + 1)) : ℝ :=
  ∏ r : Fin d, gaussLobattoWeights N (α r)

theorem elemTensorWeight_def (N d : ℕ) (α : Fin d → Fin (N + 1)) :
    elemTensorWeight N d α = ∏ r : Fin d, gaussLobattoWeights N (α r) := by rfl

theorem elemTensorWeight_pos {N d : ℕ} (hN : 1 ≤ N) (α : Fin d → Fin (N + 1)) :
    0 < elemTensorWeight N d α := by
  rw [elemTensorWeight_def]; exact Finset.prod_pos fun r _ ↦ gaussLobattoWeights_pos hN (α r)

/-- `d`-dimensional LGL domain quadrature `∑_{e=1}^{N_e} ∑_α w_α J^{(e)}_α f^{(e)}_α`. -/
def lglDomainQuad (N d Ne : ℕ) (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ)
    (f : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) : ℝ :=
  ∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1), elemTensorWeight N d α * jacDet e α * f e α

theorem lglDomainQuad_def (N d Ne : ℕ) (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ)
    (f : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) :
    lglDomainQuad N d Ne jacDet f =
      ∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1), elemTensorWeight N d α * jacDet e α * f e α := by
  rfl

/-- Explicit 3D LGL domain quadrature with directional polynomial orders `(Nξ, Nη, Nζ)`. -/
def lglDomainQuad3D (Nξ Nη Nζ Ne : ℕ)
    (jacDet : Fin Ne → Fin (Nξ + 1) → Fin (Nη + 1) → Fin (Nζ + 1) → ℝ)
    (f : Fin Ne → Fin (Nξ + 1) → Fin (Nη + 1) → Fin (Nζ + 1) → ℝ) : ℝ :=
  ∑ e : Fin Ne, ∑ i : Fin (Nξ + 1), ∑ j : Fin (Nη + 1), ∑ k : Fin (Nζ + 1),
    (gaussLobattoWeights Nξ i * gaussLobattoWeights Nη j * gaussLobattoWeights Nζ k) *
      jacDet e i j k * f e i j k

theorem lglDomainQuad3D_def (Nξ Nη Nζ Ne : ℕ)
    (jacDet : Fin Ne → Fin (Nξ + 1) → Fin (Nη + 1) → Fin (Nζ + 1) → ℝ)
    (f : Fin Ne → Fin (Nξ + 1) → Fin (Nη + 1) → Fin (Nζ + 1) → ℝ) :
    lglDomainQuad3D Nξ Nη Nζ Ne jacDet f =
      ∑ e : Fin Ne, ∑ i : Fin (Nξ + 1), ∑ j : Fin (Nη + 1), ∑ k : Fin (Nζ + 1),
        (gaussLobattoWeights Nξ i * gaussLobattoWeights Nη j * gaussLobattoWeights Nζ k) *
          jacDet e i j k * f e i j k := by rfl

private def finThreeTupleEquiv (X : Type*) : (Fin 3 → X) ≃ X × X × X where
  toFun α := (α 0, α 1, α 2)
  invFun ijk := ![ijk.1, ijk.2.1, ijk.2.2]
  left_inv α := by ext r; fin_cases r <;> rfl
  right_inv _ := rfl

/-- At `d = 3` and isotropic order `N`, `lglDomainQuad` agrees with `lglDomainQuad3D`. -/
theorem lglDomainQuad_three_eq_lglDomainQuad3D (N Ne : ℕ)
    (jacDet : Fin Ne → (Fin 3 → Fin (N + 1)) → ℝ)
    (f : Fin Ne → (Fin 3 → Fin (N + 1)) → ℝ) :
    lglDomainQuad N 3 Ne jacDet f =
      lglDomainQuad3D N N N Ne (fun e i j k ↦ jacDet e ![i, j, k])
        (fun e i j k ↦ f e ![i, j, k]) := by
  rw [lglDomainQuad_def, lglDomainQuad3D_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← (finThreeTupleEquiv (Fin (N + 1))).symm.sum_comp]; simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hw : elemTensorWeight N 3 ![i, j, k] =
      gaussLobattoWeights N i * gaussLobattoWeights N j * gaussLobattoWeights N k := by
    rw [elemTensorWeight_def, Fin.prod_univ_three]; rfl
  change elemTensorWeight N 3 ![i, j, k] * jacDet e ![i, j, k] * f e ![i, j, k] = _; rw [hw]

/-- Co-located LGL element mass matrix `M^{(e)}_{αβ} = ∑_γ w_γ J^{(e)}_γ ψ_α(ξ_γ) ψ_β(ξ_γ)`. -/
def elemCoLocatedMass (N d : ℕ) (jacDet : (Fin d → Fin (N + 1)) → ℝ) :
    Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ :=
  Matrix.of fun α β ↦ ∑ γ : Fin d → Fin (N + 1),
    elemTensorWeight N d γ * jacDet γ *
      (tensorLagrangeBasis N d α (tensorLglNode N d γ) *
        tensorLagrangeBasis N d β (tensorLglNode N d γ))

theorem elemCoLocatedMass_def (N d : ℕ) (jacDet : (Fin d → Fin (N + 1)) → ℝ) :
    elemCoLocatedMass N d jacDet = Matrix.of fun α β ↦ ∑ γ : Fin d → Fin (N + 1),
      elemTensorWeight N d γ * jacDet γ *
        (tensorLagrangeBasis N d α (tensorLglNode N d γ) *
          tensorLagrangeBasis N d β (tensorLglNode N d γ)) := by rfl

/-- **Diagonality of the co-located LGL element mass matrix**: by the cardinal Kronecker-delta
property, `elemCoLocatedMass` equals
`Matrix.diagonal (fun α ↦ (∏ r, gaussLobattoWeights N (α r)) * J)`. -/
theorem elemCoLocatedMass_eq_diagonal (N d : ℕ) (jacDet : (Fin d → Fin (N + 1)) → ℝ) :
    elemCoLocatedMass N d jacDet =
      Matrix.diagonal (fun α ↦ (∏ r : Fin d, gaussLobattoWeights N (α r)) * jacDet α) := by
  ext α β; rw [elemCoLocatedMass_def, Matrix.of_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rw [Finset.sum_eq_single α]
    · simp [elemTensorWeight_def]
    · intro γ _ hγα; simp [tensorLagrangeBasis_eval_node, hγα.symm]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  · refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases hαγ : α = γ
    · subst hαγ; simp [tensorLagrangeBasis_eval_node, Ne.symm h]
    · simp [tensorLagrangeBasis_eval_node, hαγ]

/-- Off-diagonal entries of `elemCoLocatedMass` vanish. -/
theorem elemCoLocatedMass_apply_of_ne (N d : ℕ) (jacDet : (Fin d → Fin (N + 1)) → ℝ)
    {α β : Fin d → Fin (N + 1)} (h : α ≠ β) : elemCoLocatedMass N d jacDet α β = 0 := by
  rw [elemCoLocatedMass_eq_diagonal, Matrix.diagonal_apply_ne _ h]

/-- Diagonal entries of `elemCoLocatedMass` are strictly positive when `1 ≤ N` and
`0 < jacDet α`. -/
theorem elemCoLocatedMass_diag_pos {N d : ℕ} (hN : 1 ≤ N)
    {jacDet : (Fin d → Fin (N + 1)) → ℝ} (α : Fin d → Fin (N + 1)) (hJ : 0 < jacDet α) :
    0 < elemCoLocatedMass N d jacDet α α := by
  rw [elemCoLocatedMass_eq_diagonal, Matrix.diagonal_apply_eq, ← elemTensorWeight_def]
  exact mul_pos (elemTensorWeight_pos hN α) hJ

/-- Direct stiffness summation (DSS) global matrix assembly `⋀_{e=1}^{N_e} M^{(e)}`. -/
def dssAssembleMatrix {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (Me : Fin Ne → Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ) :
    Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun I J ↦ ∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1), ∑ β : Fin d → Fin (N + 1),
    if locToGlob e α = I ∧ locToGlob e β = J then Me e α β else 0

@[simp, grind =]
theorem dssAssembleMatrix_apply {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (Me : Fin Ne → Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ) (I J : Fin Np) :
    dssAssembleMatrix locToGlob Me I J =
      ∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1), ∑ β : Fin d → Fin (N + 1),
        if locToGlob e α = I ∧ locToGlob e β = J then Me e α β else 0 := by rfl

/-- Direct stiffness summation (DSS) global vector assembly `⋀_{e=1}^{N_e} R^{(e)}`. -/
def dssAssembleVec {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (Re : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) : Fin Np → ℝ :=
  fun I ↦ ∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1), if locToGlob e α = I then Re e α else 0

@[simp, grind =]
theorem dssAssembleVec_apply {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (Re : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (I : Fin Np) :
    dssAssembleVec locToGlob Re I =
      ∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1), if locToGlob e α = I then Re e α else 0 := by rfl

/-- **DSS linear functional assembly identity** for `dssAssembleVec`. -/
theorem dotProduct_dssAssembleVec {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (Re : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (v : Fin Np → ℝ) :
    dssAssembleVec locToGlob Re ⬝ᵥ v = ∑ e : Fin Ne, Re e ⬝ᵥ fun α ↦ v (locToGlob e α) := by
  simp only [dotProduct, dssAssembleVec_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (locToGlob e α)]
  · simp
  · intro I _ hI; simp [hI.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix-vector application of `dssAssembleMatrix` factors via `dssAssembleVec`. -/
theorem dssAssembleMatrix_mulVec {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (Me : Fin Ne → Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ) (u : Fin Np → ℝ) :
    dssAssembleMatrix locToGlob Me *ᵥ u =
      dssAssembleVec locToGlob (fun e ↦ Me e *ᵥ fun β ↦ u (locToGlob e β)) := by
  ext I; simp only [mulVec, dotProduct, dssAssembleMatrix_apply, dssAssembleVec_apply]
  have hpull : (∑ J : Fin Np,
      (∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1), ∑ β : Fin d → Fin (N + 1),
        if locToGlob e α = I ∧ locToGlob e β = J then Me e α β else 0) * u J) =
      ∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1), ∑ β : Fin d → Fin (N + 1),
        ∑ J : Fin Np, (if locToGlob e α = I ∧ locToGlob e β = J then Me e α β else 0) * u J := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hpull]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : locToGlob e α = I
  · rw [ite_eq_left hα]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_eq_single (locToGlob e β)]
    · simp [hα]
    · intro J _ hJ; simp [hJ.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hα]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hα]

/-- **DSS bilinear energy assembly identity**: the global bilinear pairing of
`dssAssembleMatrix locToGlob Me` equals the sum of element-wise bilinear pairings. -/
theorem dotProduct_mulVec_dssAssembleMatrix {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (Me : Fin Ne → Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ) (u v : Fin Np → ℝ) :
    (dssAssembleMatrix locToGlob Me *ᵥ u) ⬝ᵥ v =
      ∑ e : Fin Ne, (Me e *ᵥ fun β ↦ u (locToGlob e β)) ⬝ᵥ fun α ↦ v (locToGlob e α) := by
  rw [dssAssembleMatrix_mulVec, dotProduct_dssAssembleVec]

/-- Assembled global co-located LGL mass matrix `M = ⋀_{e=1}^{N_e} M^{(e)}`. -/
def dssGlobalMass {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) : Matrix (Fin Np) (Fin Np) ℝ :=
  dssAssembleMatrix locToGlob (fun e ↦ elemCoLocatedMass N d (jacDet e))

theorem dssGlobalMass_def {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) :
    dssGlobalMass locToGlob jacDet =
      dssAssembleMatrix locToGlob (fun e ↦ elemCoLocatedMass N d (jacDet e)) := by rfl

/-- Diagonal entries of `dssGlobalMass`. -/
def dssGlobalMassDiag {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (I : Fin Np) : ℝ :=
  ∑ e : Fin Ne, ∑ α : Fin d → Fin (N + 1),
    if locToGlob e α = I then elemTensorWeight N d α * jacDet e α else 0

/-- `dssGlobalMass` equals `Matrix.diagonal (dssGlobalMassDiag locToGlob jacDet)`. -/
theorem dssGlobalMass_eq_diagonal {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) :
    dssGlobalMass locToGlob jacDet = Matrix.diagonal (dssGlobalMassDiag locToGlob jacDet) := by
  ext I J; rw [dssGlobalMass, dssAssembleMatrix_apply, Matrix.diagonal_apply]
  split_ifs with hIJ
  · subst hIJ; rw [dssGlobalMassDiag]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : locToGlob e α = I
    · rw [Finset.sum_eq_single α]
      · simp [hα, elemCoLocatedMass_eq_diagonal, elemTensorWeight_def]
      · intro β _ hβα; simp [elemCoLocatedMass_apply_of_ne _ _ _ hβα.symm]
      · intro h; exact absurd (Finset.mem_univ α) h
    · simp [hα]
  · refine Finset.sum_eq_zero fun e _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with h
    · exact elemCoLocatedMass_apply_of_ne N d (jacDet e)
        (fun hEq ↦ hIJ (h.1.symm.trans (hEq ▸ h.2)))
    · rfl

/-- The DSS-assembled co-located LGL global mass matrix is diagonal (`Matrix.IsDiag`). -/
theorem isDiag_dssGlobalMass {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) : (dssGlobalMass locToGlob jacDet).IsDiag := by
  rw [dssGlobalMass_eq_diagonal]; exact Matrix.isDiag_diagonal _

/-- When `1 ≤ N`, `0 < jacDet e α`, and `Function.uncurry locToGlob` is surjective, every diagonal
entry of `dssGlobalMass` is strictly positive. -/
theorem dssGlobalMassDiag_pos {Ne N d Np : ℕ} (hN : 1 ≤ N)
    {locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np}
    (hsurj : Function.Surjective (Function.uncurry locToGlob))
    {jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ}
    (hJ : ∀ e α, 0 < jacDet e α) (I : Fin Np) : 0 < dssGlobalMassDiag locToGlob jacDet I := by
  obtain ⟨⟨e₀, α₀⟩, hI⟩ := hsurj I; rw [dssGlobalMassDiag]
  refine Finset.sum_pos' (fun e _ ↦ Finset.sum_nonneg fun α _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · split_ifs <;> [exact mul_nonneg (elemTensorWeight_pos hN α).le (hJ e α).le; exact le_rfl]
  · refine Finset.sum_pos' (fun α _ ↦ ?_) ⟨α₀, Finset.mem_univ α₀, ?_⟩
    · split_ifs <;> [exact mul_nonneg (elemTensorWeight_pos hN α).le (hJ e₀ α).le; exact le_rfl]
    · change 0 < if locToGlob e₀ α₀ = I then elemTensorWeight N d α₀ * jacDet e₀ α₀ else 0
      change locToGlob e₀ α₀ = I at hI; rw [ite_eq_left hI]
      exact mul_pos (elemTensorWeight_pos hN α₀) (hJ e₀ α₀)

/-- Under `1 ≤ N`, positive Jacobians, and surjective `Function.uncurry locToGlob`,
`dssGlobalMass` is symmetric positive definite. -/
theorem posDef_dssGlobalMass {Ne N d Np : ℕ} (hN : 1 ≤ N)
    {locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np}
    (hsurj : Function.Surjective (Function.uncurry locToGlob))
    {jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ}
    (hJ : ∀ e α, 0 < jacDet e α) : (dssGlobalMass locToGlob jacDet).PosDef := by
  rw [dssGlobalMass_eq_diagonal]
  exact Matrix.posDef_diagonal_iff.mpr (dssGlobalMassDiag_pos hN hsurj hJ)

/-- `dssGlobalMass` is symmetric. -/
theorem isSymm_dssGlobalMass {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) : (dssGlobalMass locToGlob jacDet).IsSymm := by
  rw [dssGlobalMass_eq_diagonal]; exact Matrix.isSymm_diagonal _

private theorem inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i : ι, w i ≠ 0) : (Matrix.diagonal w)⁻¹ = Matrix.diagonal (fun i ↦ (w i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  rw [show (fun i : ι ↦ (w i)⁻¹ * w i) = fun _ ↦ 1 from funext fun i ↦ inv_mul_cancel₀ (hw i),
    Matrix.diagonal_one]

/-- Under `1 ≤ N`, positive Jacobians, and surjective `Function.uncurry locToGlob`,
`dssGlobalMass` is invertible (`IsUnit`). -/
theorem isUnit_dssGlobalMass {Ne N d Np : ℕ} (hN : 1 ≤ N)
    {locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np}
    (hsurj : Function.Surjective (Function.uncurry locToGlob))
    {jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ}
    (hJ : ∀ e α, 0 < jacDet e α) : IsUnit (dssGlobalMass locToGlob jacDet) := by
  rw [Matrix.isUnit_iff_isUnit_det, dssGlobalMass_eq_diagonal,
    Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact (Finset.prod_pos fun I _ ↦ dssGlobalMassDiag_pos hN hsurj hJ I).ne'

/-- Semi-discrete time tendency `∂q/∂t = M⁻¹ R(q_N)`. -/
def semiDiscreteTendency {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (R : Fin Np → ℝ) : Fin Np → ℝ :=
  (dssGlobalMass locToGlob jacDet)⁻¹ *ᵥ R

theorem semiDiscreteTendency_def {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (R : Fin Np → ℝ) :
    semiDiscreteTendency locToGlob jacDet R = (dssGlobalMass locToGlob jacDet)⁻¹ *ᵥ R := by rfl

/-- Explicit `O(1)` diagonal-inversion formula `(M⁻¹ R)_I = M_{II}⁻¹ R_I` and semi-discrete ODE
matrix identity `M *ᵥ (M⁻¹ *ᵥ R) = R`. -/
theorem dssGlobalMass_mulVec_semiDiscreteTendency {Ne N d Np : ℕ} (hN : 1 ≤ N)
    {locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np}
    (hsurj : Function.Surjective (Function.uncurry locToGlob))
    {jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ}
    (hJ : ∀ e α, 0 < jacDet e α) (R : Fin Np → ℝ) :
    dssGlobalMass locToGlob jacDet *ᵥ semiDiscreteTendency locToGlob jacDet R = R ∧
      ∀ I : Fin Np,
        semiDiscreteTendency locToGlob jacDet R I =
          (dssGlobalMassDiag locToGlob jacDet I)⁻¹ * R I := by
  have hne : ∀ I : Fin Np, dssGlobalMassDiag locToGlob jacDet I ≠ 0 :=
    fun I ↦ (dssGlobalMassDiag_pos hN hsurj hJ I).ne'
  have hinv : (dssGlobalMass locToGlob jacDet)⁻¹ =
      Matrix.diagonal (fun I ↦ (dssGlobalMassDiag locToGlob jacDet I)⁻¹) := by
    rw [dssGlobalMass_eq_diagonal]; exact inv_diagonal_of_ne_zero hne
  refine ⟨?_, fun I ↦ by rw [semiDiscreteTendency_def, hinv, Matrix.mulVec_diagonal]⟩
  rw [semiDiscreteTendency_def, mulVec_mulVec, dssGlobalMass_eq_diagonal,
    inv_diagonal_of_ne_zero hne, Matrix.diagonal_mul_diagonal]
  rw [show (fun I : Fin Np ↦
      dssGlobalMassDiag locToGlob jacDet I * (dssGlobalMassDiag locToGlob jacDet I)⁻¹) = fun _ ↦ 1
    from funext fun I ↦ mul_inv_cancel₀ (hne I), Matrix.diagonal_one, one_mulVec]

/-- Discrete weak variational formulation of the semi-discrete governing equation over co-located
LGL quadrature: for every global continuous Galerkin test vector `v : Fin Np → ℝ`, the LGL domain
quadrature of the element-wise test projection against the time-tendency projection equals the LGL
domain quadrature of the test projection against the source term `Se`. -/
def IsDiscreteWeakForm {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ)
    (Se : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (dqdt : Fin Np → ℝ) : Prop :=
  ∀ v : Fin Np → ℝ,
    lglDomainQuad N d Ne jacDet
      (fun e γ ↦ elemProjection N d (fun α ↦ v (locToGlob e α)) (tensorLglNode N d γ) *
        elemProjection N d (fun β ↦ dqdt (locToGlob e β)) (tensorLglNode N d γ)) =
    lglDomainQuad N d Ne jacDet
      (fun e γ ↦ elemProjection N d (fun α ↦ v (locToGlob e α)) (tensorLglNode N d γ) * Se e γ)

@[simp, grind =]
theorem isDiscreteWeakForm_iff {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ)
    (Se : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (dqdt : Fin Np → ℝ) :
    IsDiscreteWeakForm locToGlob jacDet Se dqdt ↔
      ∀ v : Fin Np → ℝ,
        lglDomainQuad N d Ne jacDet
          (fun e γ ↦ elemProjection N d (fun α ↦ v (locToGlob e α)) (tensorLglNode N d γ) *
            elemProjection N d (fun β ↦ dqdt (locToGlob e β)) (tensorLglNode N d γ)) =
        lglDomainQuad N d Ne jacDet
          (fun e γ ↦ elemProjection N d (fun α ↦ v (locToGlob e α)) (tensorLglNode N d γ) *
            Se e γ) := Iff.rfl

/-- **Equivalence between the discrete weak form and the DSS global mass-matrix system**:
`IsDiscreteWeakForm` holds if and only if `dssGlobalMass *ᵥ dqdt` equals the DSS-assembled
weighted source vector. -/
theorem isDiscreteWeakForm_iff_dssGlobalMass_mulVec {Ne N d Np : ℕ}
    (locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np)
    (jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ)
    (Se : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (dqdt : Fin Np → ℝ) :
    IsDiscreteWeakForm locToGlob jacDet Se dqdt ↔
      dssGlobalMass locToGlob jacDet *ᵥ dqdt =
        dssAssembleVec locToGlob (fun e α ↦ elemTensorWeight N d α * jacDet e α * Se e α) := by
  have hlhs : ∀ v : Fin Np → ℝ,
      lglDomainQuad N d Ne jacDet
        (fun e γ ↦ elemProjection N d (fun α ↦ v (locToGlob e α)) (tensorLglNode N d γ) *
          elemProjection N d (fun β ↦ dqdt (locToGlob e β)) (tensorLglNode N d γ)) =
      (dssGlobalMass locToGlob jacDet *ᵥ dqdt) ⬝ᵥ v := fun v ↦ by
    rw [dssGlobalMass_def, dotProduct_mulVec_dssAssembleMatrix, lglDomainQuad_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [elemCoLocatedMass_eq_diagonal]
    simp only [elemProjection_eval_node, dotProduct, Matrix.mulVec_diagonal,
      ← elemTensorWeight_def]
    exact Finset.sum_congr rfl fun γ _ ↦ by ring
  have hrhs : ∀ v : Fin Np → ℝ,
      lglDomainQuad N d Ne jacDet
        (fun e γ ↦ elemProjection N d (fun α ↦ v (locToGlob e α)) (tensorLglNode N d γ) *
          Se e γ) =
      dssAssembleVec locToGlob (fun e α ↦ elemTensorWeight N d α * jacDet e α * Se e α) ⬝ᵥ v :=
    fun v ↦ by
      rw [dotProduct_dssAssembleVec, lglDomainQuad_def]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [elemProjection_eval_node, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [isDiscreteWeakForm_iff]; simp_rw [hlhs, hrhs]
  refine ⟨fun h ↦ funext fun I ↦ ?_, fun h _ ↦ by rw [h]⟩
  simpa [dotProduct, Pi.single_apply] using h (Pi.single I 1)

/-- **Equivalence between the discrete weak form and the inverted-mass semi-discrete ODE**: under
`1 ≤ N`, surjective local-to-global assembly, and positive element Jacobians, `IsDiscreteWeakForm`
is equivalent to `dqdt = semiDiscreteTendency locToGlob jacDet R`. -/
theorem isDiscreteWeakForm_iff_semiDiscreteTendency {Ne N d Np : ℕ} (hN : 1 ≤ N)
    {locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np}
    (hsurj : Function.Surjective (Function.uncurry locToGlob))
    {jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ} (hJ : ∀ e α, 0 < jacDet e α)
    (Se : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (dqdt : Fin Np → ℝ) :
    IsDiscreteWeakForm locToGlob jacDet Se dqdt ↔
      dqdt = semiDiscreteTendency locToGlob jacDet
        (dssAssembleVec locToGlob (fun e α ↦ elemTensorWeight N d α * jacDet e α * Se e α)) := by
  let R := dssAssembleVec locToGlob (fun e α ↦ elemTensorWeight N d α * jacDet e α * Se e α)
  rw [isDiscreteWeakForm_iff_dssGlobalMass_mulVec]
  obtain ⟨hMR, hpt⟩ := dssGlobalMass_mulVec_semiDiscreteTendency hN hsurj hJ R
  refine ⟨fun h ↦ funext fun I ↦ ?_, fun h ↦ by rw [h]; exact hMR⟩
  have hne : dssGlobalMassDiag locToGlob jacDet I ≠ 0 :=
    (dssGlobalMassDiag_pos hN hsurj hJ I).ne'
  have hI : dssGlobalMassDiag locToGlob jacDet I * dqdt I = R I := by
    simpa only [dssGlobalMass_eq_diagonal, Matrix.mulVec_diagonal] using congrFun h I
  rw [hpt I, ← hI, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ### 3. Nonconforming vertical grids and element-wise least-squares projections -/

/-- Vertical sub-element scaling coefficient `s = 1 / N_{S/L}`. -/
def subElemScale (nSL : ℕ) : ℝ := 1 / (nSL : ℝ)

theorem subElemScale_def (nSL : ℕ) : subElemScale nSL = 1 / (nSL : ℝ) := by rfl

/-- Vertical sub-element offset `o^{(k)} = (2k - 1) s - 1` (0-indexed over `k : Fin nSL`). -/
def subElemOffset (nSL : ℕ) (k : Fin nSL) : ℝ :=
  (2 * ((k.val : ℝ) + 1) - 1) * subElemScale nSL - 1

theorem subElemOffset_def (nSL : ℕ) (k : Fin nSL) :
    subElemOffset nSL k = (2 * ((k.val : ℝ) + 1) - 1) * subElemScale nSL - 1 := by rfl

/-- Affine natural-coordinate map `ζ̂ = s ζ̃^{(k)} + o^{(k)}` from the `k`-th SSP sub-element
`[-1, 1]` into the parent LSP reference element `[-1, 1]`. -/
def subElemMap (nSL : ℕ) (k : Fin nSL) (ζTilde : ℝ) : ℝ :=
  subElemScale nSL * ζTilde + subElemOffset nSL k

theorem subElemMap_def (nSL : ℕ) (k : Fin nSL) (ζTilde : ℝ) :
    subElemMap nSL k ζTilde = subElemScale nSL * ζTilde + subElemOffset nSL k := by rfl

theorem subElemScale_pos {nSL : ℕ} (hnSL : 1 ≤ nSL) : 0 < subElemScale nSL := by
  rw [subElemScale_def]; exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega))

/-- Left endpoint of the first sub-element (`k = 0`) maps `-1` to `-1`. -/
@[simp, grind =]
theorem subElemMap_zero_neg_one {nSL : ℕ} (hnSL : 1 ≤ nSL) :
    subElemMap nSL ⟨0, hnSL⟩ (-1) = -1 := by
  rw [subElemMap_def, subElemOffset_def]; simp; ring

/-- Right endpoint of the final sub-element (`k = nSL - 1`) maps `1` to `1`. -/
@[simp, grind =]
theorem subElemMap_last_one {nSL : ℕ} (hnSL : 1 ≤ nSL) :
    subElemMap nSL ⟨nSL - 1, Nat.sub_lt hnSL Nat.zero_lt_one⟩ 1 = 1 := by
  have hne : (nSL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((nSL - 1 : ℕ) : ℝ) + 1 = (nSL : ℝ) := by exact_mod_cast Nat.sub_add_cancel hnSL
  rw [subElemMap_def, subElemOffset_def, subElemScale_def]; simp only [hcast]
  field_simp [hne]; ring

/-- Adjacent vertical sub-elements meet continuously:
`subElemMap nSL k 1 = subElemMap nSL k' (-1)` whenever `k'.val = k.val + 1`. -/
theorem subElemMap_interface {nSL : ℕ} (k k' : Fin nSL) (hk : k'.val = k.val + 1) :
    subElemMap nSL k 1 = subElemMap nSL k' (-1) := by
  rw [subElemMap_def, subElemMap_def, subElemOffset_def, subElemOffset_def, hk]; push_cast; ring

/-- Every sub-element maps `[-1, 1]` into the parent reference interval `[-1, 1]`. -/
theorem subElemMap_mem_Icc {nSL : ℕ} (k : Fin nSL) {ζTilde : ℝ}
    (hζ : ζTilde ∈ Set.Icc (-1 : ℝ) 1) :
    subElemMap nSL k ζTilde ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnSL_pos : (0 : ℝ) < (nSL : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hs_pos : 0 < subElemScale nSL := by rw [subElemScale_def]; exact one_div_pos.mpr hnSL_pos
  have hk_le : (k.val : ℝ) + 1 ≤ (nSL : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  have hlo : subElemMap nSL k (-1) = 2 * (k.val : ℝ) * subElemScale nSL - 1 := by
    rw [subElemMap_def, subElemOffset_def]; ring
  have hhi : subElemMap nSL k 1 = 2 * ((k.val : ℝ) + 1) * subElemScale nSL - 1 := by
    rw [subElemMap_def, subElemOffset_def]; ring
  have hmono_lo : subElemMap nSL k (-1) ≤ subElemMap nSL k ζTilde := by
    rw [subElemMap_def, subElemMap_def]; nlinarith [hζ.1, hs_pos]
  have hmono_hi : subElemMap nSL k ζTilde ≤ subElemMap nSL k 1 := by
    rw [subElemMap_def, subElemMap_def]; nlinarith [hζ.2, hs_pos]
  have hhi_le : 2 * ((k.val : ℝ) + 1) * subElemScale nSL - 1 ≤ 1 := by
    rw [subElemScale_def]
    have hmul : ((k.val : ℝ) + 1) * (1 / (nSL : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hnSL_pos]; exact hk_le
    linarith
  exact ⟨by nlinarith [hlo, hmono_lo, hk_nn, hs_pos], hmono_hi.trans (hhi ▸ hhi_le)⟩

/-- Image inclusion `subElemMap nSL k '' [-1, 1] ⊆ [-1, 1]`. -/
theorem image_subElemMap_Icc_subset {nSL : ℕ} (k : Fin nSL) :
    subElemMap nSL k '' Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := by
  rintro _ ⟨ζTilde, hζ, rfl⟩; exact subElemMap_mem_Icc k hζ

/-- At `nSL = 1`, `subElemMap 1 0` is the identity on `ℝ`. -/
@[simp, grind =]
theorem subElemMap_one (k : Fin 1) (ζTilde : ℝ) : subElemMap 1 k ζTilde = ζTilde := by
  fin_cases k; rw [subElemMap_def, subElemOffset_def, subElemScale_def]; norm_num

/-- **Composite interval integral splitting** across the `nSL` vertical sub-elements of
`[-1, 1]`. -/
theorem integral_eq_sum_subElemMap {nSL : ℕ} (hnSL : 1 ≤ nSL) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    ∫ ζ in (-1 : ℝ)..1, f ζ =
      ∑ k : Fin nSL, subElemScale nSL * ∫ ζTilde in (-1 : ℝ)..1, f (subElemMap nSL k ζTilde) := by
  let v : ℕ → ℝ := fun m ↦ 2 * (m : ℝ) * subElemScale nSL - 1
  have hv0 : v 0 = -1 := by simp [v]
  have hvn : v nSL = 1 := by
    have hne : (nSL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [v]; rw [subElemScale_def]; field_simp [hne]; ring
  have hs_pos : 0 < subElemScale nSL := subElemScale_pos hnSL
  have hint : ∀ m < nSL, IntervalIntegrable f volume (v m) (v (m + 1)) := fun m hm ↦ by
    have hle : v m ≤ v (m + 1) := by dsimp only [v]; push_cast; nlinarith
    have hlo : -1 ≤ v m := by have := Nat.cast_nonneg (α := ℝ) m; dsimp only [v]; nlinarith
    have hhi : v (m + 1) ≤ 1 := by
      rw [← hvn]; dsimp only [v]
      have hmn : ((m + 1 : ℕ) : ℝ) ≤ (nSL : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
      nlinarith
    refine hf.mono_set ?_
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc hlo hhi
  have hsplit := (intervalIntegral.sum_integral_adjacent_intervals hint).symm
  rw [hv0, hvn, ← Fin.sum_univ_eq_sum_range] at hsplit; rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul := intervalIntegral.smul_integral_comp_mul_add (f := f) (a := -1) (b := 1)
    (subElemScale nSL) (subElemOffset nSL k)
  rw [show subElemScale nSL * (-1) + subElemOffset nSL k = v k.val by
      dsimp only [v]; rw [subElemOffset_def]; ring,
    show subElemScale nSL * 1 + subElemOffset nSL k = v (k.val + 1) by
      dsimp only [v]; rw [subElemOffset_def]; push_cast; ring, smul_eq_mul] at hsmul
  simpa only [subElemMap_def] using hsmul.symm

/-- Diagonal 1D LGL mass matrix `M̂` on a single LSP vertical element. -/
def lspMass1D (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (gaussLobattoWeights N)

theorem lspMass1D_def (N : ℕ) : lspMass1D N = Matrix.diagonal (gaussLobattoWeights N) := by rfl

/-- Block-diagonal 1D LGL mass matrix `M̃` across the `nSL` SSP vertical sub-elements. -/
def sspMass1D (N nSL : ℕ) : Matrix (Fin nSL × Fin (N + 1)) (Fin nSL × Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun kj ↦ gaussLobattoWeights N kj.2)

theorem sspMass1D_def (N nSL : ℕ) :
    sspMass1D N nSL = Matrix.diagonal (fun kj ↦ gaussLobattoWeights N kj.2) := by rfl

/-- Mixed quadrature matrix `G^{S→L}_{i,(k,j)} = s h_i(s ζ̃_j + o^{(k)}) w_j`. -/
def mixedGramS2L (N nSL : ℕ) : Matrix (Fin (N + 1)) (Fin nSL × Fin (N + 1)) ℝ :=
  Matrix.of fun i kj ↦ subElemScale nSL *
    (lglLagrangePoly N i).eval (subElemMap nSL kj.1 (gaussLobattoNodes N kj.2)) *
    gaussLobattoWeights N kj.2

@[simp, grind =]
theorem mixedGramS2L_apply (N nSL : ℕ) (i : Fin (N + 1)) (kj : Fin nSL × Fin (N + 1)) :
    mixedGramS2L N nSL i kj = subElemScale nSL *
      (lglLagrangePoly N i).eval (subElemMap nSL kj.1 (gaussLobattoNodes N kj.2)) *
      gaussLobattoWeights N kj.2 := by rfl

/-- Sub-element block-sum representation of `mixedGramS2L *ᵥ q`: summing over `k` and `j` recovers
`s ∑_{k=1}^{N_{S/L}} ∑_j ψ̂_i(s ζ̃^{(k)}_j + o^{(k)}) w_j q_{kj}`. -/
theorem mixedGramS2L_mulVec_eq_sum_subElem (N nSL : ℕ)
    (q : Fin nSL × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (mixedGramS2L N nSL *ᵥ q) i = subElemScale nSL * ∑ k : Fin nSL, ∑ j : Fin (N + 1),
      (lglLagrangePoly N i).eval (subElemMap nSL k (gaussLobattoNodes N j)) *
        gaussLobattoWeights N j * q (k, j) := by
  simp only [mulVec, dotProduct, mixedGramS2L_apply, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mixed quadrature matrix `G^{L→S}_{(k,i),j} = h_j(s ζ̃_i + o^{(k)}) w_i`. -/
def mixedGramL2S (N nSL : ℕ) : Matrix (Fin nSL × Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun ki j ↦
    (lglLagrangePoly N j).eval (subElemMap nSL ki.1 (gaussLobattoNodes N ki.2)) *
      gaussLobattoWeights N ki.2

@[simp, grind =]
theorem mixedGramL2S_apply (N nSL : ℕ) (ki : Fin nSL × Fin (N + 1)) (j : Fin (N + 1)) :
    mixedGramL2S N nSL ki j =
      (lglLagrangePoly N j).eval (subElemMap nSL ki.1 (gaussLobattoNodes N ki.2)) *
        gaussLobattoWeights N ki.2 := by rfl

/-- Element-wise SSP-to-LSP projection matrix `P^{S→L} = M̂⁻¹ G^{S→L}`. -/
def projS2L (N nSL : ℕ) : Matrix (Fin (N + 1)) (Fin nSL × Fin (N + 1)) ℝ :=
  (lspMass1D N)⁻¹ * mixedGramS2L N nSL

theorem projS2L_def (N nSL : ℕ) : projS2L N nSL = (lspMass1D N)⁻¹ * mixedGramS2L N nSL := by rfl

/-- Element-wise LSP-to-SSP projection matrix `P^{L→S} = M̃⁻¹ G^{L→S}`. -/
def projL2S (N nSL : ℕ) : Matrix (Fin nSL × Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (sspMass1D N nSL)⁻¹ * mixedGramL2S N nSL

theorem projL2S_def (N nSL : ℕ) :
    projL2S N nSL = (sspMass1D N nSL)⁻¹ * mixedGramL2S N nSL := by rfl

/-- Row/column dimensions `(N + 1)` and `nSL * (N + 1)` of `projS2L` and `projL2S`, and exact
characterization that the projection matrices are non-square if and only if `nSL ≠ 1`. -/
theorem card_projIndex_and_nonSquare_iff (N nSL : ℕ) :
    Fintype.card (Fin (N + 1)) = N + 1 ∧
      Fintype.card (Fin nSL × Fin (N + 1)) = nSL * (N + 1) ∧
      (Fintype.card (Fin (N + 1)) ≠ Fintype.card (Fin nSL × Fin (N + 1)) ↔ nSL ≠ 1) := by
  refine ⟨by simp, by simp, ?_⟩; simp only [Fintype.card_prod, Fintype.card_fin]
  exact ⟨fun h h1 ↦ by subst h1; simp at h, fun h hEq ↦
    h (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos N) (by linarith))⟩

/-- Closed-form entry formula for `projL2S` (`1 ≤ N`). -/
theorem projL2S_apply {N : ℕ} (hN : 1 ≤ N) (nSL : ℕ) (k : Fin nSL) (i j : Fin (N + 1)) :
    projL2S N nSL (k, i) j =
      (lglLagrangePoly N j).eval (subElemMap nSL k (gaussLobattoNodes N i)) := by
  have hw : ∀ kj : Fin nSL × Fin (N + 1), gaussLobattoWeights N kj.2 ≠ 0 :=
    fun kj ↦ (gaussLobattoWeights_pos hN kj.2).ne'
  rw [projL2S_def, sspMass1D_def, inv_diagonal_of_ne_zero hw, Matrix.diagonal_mul,
    mixedGramL2S_apply]
  have hi : gaussLobattoWeights N i ≠ 0 := (gaussLobattoWeights_pos hN i).ne'
  field_simp [hi]

/-- Closed-form entry formula for `projS2L` (`1 ≤ N`). -/
theorem projS2L_apply {N : ℕ} (hN : 1 ≤ N) (nSL : ℕ)
    (i : Fin (N + 1)) (k : Fin nSL) (j : Fin (N + 1)) :
    projS2L N nSL i (k, j) = (gaussLobattoWeights N i)⁻¹ * (subElemScale nSL *
      (lglLagrangePoly N i).eval (subElemMap nSL k (gaussLobattoNodes N j)) *
      gaussLobattoWeights N j) := by
  have hw : ∀ α : Fin (N + 1), gaussLobattoWeights N α ≠ 0 :=
    fun α ↦ (gaussLobattoWeights_pos hN α).ne'
  rw [projS2L_def, lspMass1D_def, inv_diagonal_of_ne_zero hw, Matrix.diagonal_mul,
    mixedGramS2L_apply]

/-- **Exact polynomial evaluation by `projL2S`**: for `1 ≤ N` and `p.natDegree ≤ N`, `projL2S`
evaluates `p` exactly at all SSP sub-element LGL nodes. -/
theorem projL2S_mulVec_eval_poly {N : ℕ} (hN : 1 ≤ N) (nSL : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) (k : Fin nSL) (i : Fin (N + 1)) :
    (projL2S N nSL *ᵥ fun j ↦ p.eval (gaussLobattoNodes N j)) (k, i) =
      p.eval (subElemMap nSL k (gaussLobattoNodes N i)) := by
  simp only [mulVec, dotProduct]
  simp_rw [projL2S_apply hN nSL k i, mul_comm ((lglLagrangePoly N _).eval _)]
  exact sum_nodal_lglLagrangePoly_eval N hp (subElemMap nSL k (gaussLobattoNodes N i))

/-- **Conforming `nSL = 1` identity theorem**: when `N_{S/L} = 1`, `projL2S` and `projS2L` reduce
to mutually inverse identity operators. -/
theorem projS2L_projL2S_conforming_one {N : ℕ} (hN : 1 ≤ N) :
    (∀ (Q : Fin (N + 1) → ℝ) (i : Fin (N + 1)), (projL2S N 1 *ᵥ Q) (0, i) = Q i) ∧
      (∀ (q : Fin 1 × Fin (N + 1) → ℝ) (i : Fin (N + 1)), (projS2L N 1 *ᵥ q) i = q (0, i)) ∧
      projS2L N 1 * projL2S N 1 = 1 ∧ projL2S N 1 * projS2L N 1 = 1 := by
  have hL : ∀ (Q : Fin (N + 1) → ℝ) (i : Fin (N + 1)), (projL2S N 1 *ᵥ Q) (0, i) = Q i := by
    intro Q i; simp only [mulVec, dotProduct, projL2S_apply hN 1 0 i, subElemMap_one,
      lglLagrangePoly_eval_node]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hS : ∀ (q : Fin 1 × Fin (N + 1) → ℝ) (i : Fin (N + 1)),
      (projS2L N 1 *ᵥ q) i = q (0, i) := by
    intro q i; have hw : gaussLobattoWeights N i ≠ 0 := (gaussLobattoWeights_pos hN i).ne'
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.sum_eq_single i]
    · rw [projS2L_apply hN 1 i 0 i, subElemMap_one, subElemScale_def]
      simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_mul,
        lglLagrangePoly_eval_node, ↓reduceIte]; field_simp [hw]
    · intro j _ hj
      rw [projS2L_apply hN 1 i 0 j, subElemMap_one, lglLagrangePoly_eval_node]; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨hL, hS, ?_, ?_⟩
  · ext i j
    have hv := congrFun (funext fun r ↦ by rw [← mulVec_mulVec, hS _ r, hL _ r] :
      (projS2L N 1 * projL2S N 1) *ᵥ Pi.single j (1 : ℝ) = Pi.single j 1) i
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hv
  · ext ⟨k, i⟩ ⟨k', j⟩; rw [Subsingleton.elim k 0, Subsingleton.elim k' 0]
    have hv := congrFun (funext fun r : Fin 1 × Fin (N + 1) ↦ by
      rw [show r = (0, r.2) from Prod.ext (Subsingleton.elim r.1 0) rfl,
        ← mulVec_mulVec, hL _ r.2, hS _ r.2] :
      (projL2S N 1 * projS2L N 1) *ᵥ Pi.single ((0 : Fin 1), j) (1 : ℝ) =
        Pi.single ((0 : Fin 1), j) 1) (0, i)
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, Prod.mk.injEq, eq_comm] using hv

/-- **Weighted discrete-`L^2` adjointness** of `projS2L` and `projL2S`: `projS2L` is the exact
adjoint of `projL2S` with respect to the parent and sub-element LGL quadrature inner products. -/
theorem weightedInner_projS2L_eq_weightedInner_projL2S {N : ℕ} (hN : 1 ≤ N) (nSL : ℕ)
    (q : Fin nSL × Fin (N + 1) → ℝ) (Q : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), gaussLobattoWeights N i * (projS2L N nSL *ᵥ q) i * Q i =
      ∑ kj : Fin nSL × Fin (N + 1),
        (subElemScale nSL * gaussLobattoWeights N kj.2) * q kj * (projL2S N nSL *ᵥ Q) kj := by
  have cancel_w : ∀ i : Fin (N + 1),
      gaussLobattoWeights N i * (projS2L N nSL *ᵥ q) i = (mixedGramS2L N nSL *ᵥ q) i := fun i ↦ by
    have hw : gaussLobattoWeights N i ≠ 0 := (gaussLobattoWeights_pos hN i).ne'
    simp only [mulVec, dotProduct]
    have hrow : ∀ kj : Fin nSL × Fin (N + 1),
        projS2L N nSL i kj = (gaussLobattoWeights N i)⁻¹ * mixedGramS2L N nSL i kj :=
      fun ⟨k, j⟩ ↦ by rw [projS2L_apply hN nSL i k j, mixedGramS2L_apply]
    simp_rw [hrow, mul_assoc, ← Finset.mul_sum]; rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  simp_rw [cancel_w]; simp only [mulVec, dotProduct, mixedGramS2L_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ⟨k, j⟩ _ ↦ ?_
  simp_rw [projL2S_apply hN nSL k j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem poly_eval_intervalIntegrable (p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun ζ ↦ p.eval ζ) volume a b :=
  (continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt).intervalIntegrable a b

private theorem natDegree_comp_linear_le (p : ℝ[X]) (s o : ℝ) :
    (p.comp (Polynomial.C s * Polynomial.X + Polynomial.C o)).natDegree ≤ p.natDegree := by
  have hlin : (Polynomial.C s * Polynomial.X + Polynomial.C o).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le s Polynomial.X).trans Polynomial.natDegree_X_le) (by simp))
  exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans (by simp)

/-- **Exact round-trip polynomial reproduction (`L → S → L`)**: for `1 ≤ N`, `1 ≤ nSL`, and every
polynomial `p : ℝ[X]` of degree at most `N - 1`, projecting nodal values from LSP to SSP via
`projL2S` and back to LSP via `projS2L` reproduces `p` at all LGL nodes. -/
theorem projS2L_mulVec_projL2S_mulVec_eval_poly {N nSL : ℕ} (hN : 1 ≤ N) (hnSL : 1 ≤ nSL)
    {p : ℝ[X]} (hp : p.natDegree ≤ N - 1) :
    projS2L N nSL *ᵥ (projL2S N nSL *ᵥ fun j ↦ p.eval (gaussLobattoNodes N j)) =
      fun j ↦ p.eval (gaussLobattoNodes N j) := by
  have hpN : p.natDegree ≤ N := hp.trans (Nat.sub_le N 1)
  ext i; have hw : gaussLobattoWeights N i ≠ 0 := (gaussLobattoWeights_pos hN i).ne'
  let qPoly : ℝ[X] := lglLagrangePoly N i * p
  have hq_deg : qPoly.natDegree ≤ 2 * N - 1 := by
    have hhi := natDegree_lglLagrangePoly_le N i
    exact Polynomial.natDegree_mul_le.trans (by omega)
  rw [show projL2S N nSL *ᵥ (fun j ↦ p.eval (gaussLobattoNodes N j)) =
      fun kj ↦ p.eval (subElemMap nSL kj.1 (gaussLobattoNodes N kj.2)) from
    funext fun ⟨k, j⟩ ↦ projL2S_mulVec_eval_poly hN nSL hpN k j]
  have hlhs : (projS2L N nSL *ᵥ fun kj : Fin nSL × Fin (N + 1) ↦
      p.eval (subElemMap nSL kj.1 (gaussLobattoNodes N kj.2))) i =
      (gaussLobattoWeights N i)⁻¹ * ∑ k : Fin nSL, subElemScale nSL *
        ∑ j : Fin (N + 1), gaussLobattoWeights N j *
          qPoly.eval (subElemMap nSL k (gaussLobattoNodes N j)) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, qPoly,
      Polynomial.eval_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [projS2L_apply hN nSL i k j]; ring
  rw [hlhs]
  have hsub_quad : ∀ k : Fin nSL,
      ∑ j : Fin (N + 1), gaussLobattoWeights N j *
        qPoly.eval (subElemMap nSL k (gaussLobattoNodes N j)) =
        ∫ ζTilde in (-1 : ℝ)..1, qPoly.eval (subElemMap nSL k ζTilde) := fun k ↦ by
    let rk : ℝ[X] := qPoly.comp
      (Polynomial.C (subElemScale nSL) * Polynomial.X + Polynomial.C (subElemOffset nSL k))
    have hrk : rk.natDegree ≤ 2 * N - 1 :=
      (natDegree_comp_linear_le qPoly (subElemScale nSL) (subElemOffset nSL k)).trans hq_deg
    have hquad := sum_gaussLobattoWeights_mul_eval hN hrk
    simpa only [rk, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, subElemMap_def] using hquad
  simp_rw [hsub_quad]
  rw [← integral_eq_sum_subElemMap hnSL (poly_eval_intervalIntegrable qPoly (-1) 1),
    ← sum_gaussLobattoWeights_mul_eval hN hq_deg]
  have hparent : ∑ α : Fin (N + 1),
      gaussLobattoWeights N α * qPoly.eval (gaussLobattoNodes N α) =
      gaussLobattoWeights N i * p.eval (gaussLobattoNodes N i) := by
    rw [Finset.sum_eq_single i]
    · simp [qPoly]
    · intro α _ hαi; simp [qPoly, lglLagrangePoly_eval_node, hαi.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hparent, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- **Conforming (`nSL = 1`) strict least-squares optimality**: `projS2L N 1 *ᵥ q` uniquely
minimizes `∑ kj, (subElemScale 1 * gaussLobattoWeights N kj.2) * ((projL2S N 1 *ᵥ Q) kj - q kj)^2`
over all `Q : Fin (N + 1) → ℝ`. -/
theorem projS2L_conforming_leastSquares_optimality {N : ℕ} (hN : 1 ≤ N)
    (q : Fin 1 × Fin (N + 1) → ℝ) (Q : Fin (N + 1) → ℝ) :
    (∑ kj : Fin 1 × Fin (N + 1), (subElemScale 1 * gaussLobattoWeights N kj.2) *
        ((projL2S N 1 *ᵥ (projS2L N 1 *ᵥ q)) kj - q kj) ^ 2) ≤
      ∑ kj : Fin 1 × Fin (N + 1), (subElemScale 1 * gaussLobattoWeights N kj.2) *
        ((projL2S N 1 *ᵥ Q) kj - q kj) ^ 2 ∧
    (Q ≠ projS2L N 1 *ᵥ q →
      (∑ kj : Fin 1 × Fin (N + 1), (subElemScale 1 * gaussLobattoWeights N kj.2) *
          ((projL2S N 1 *ᵥ (projS2L N 1 *ᵥ q)) kj - q kj) ^ 2) <
        ∑ kj : Fin 1 × Fin (N + 1), (subElemScale 1 * gaussLobattoWeights N kj.2) *
          ((projL2S N 1 *ᵥ Q) kj - q kj) ^ 2) := by
  obtain ⟨hL, hS, _, _⟩ := projS2L_projL2S_conforming_one hN
  have hzero : ∑ kj : Fin 1 × Fin (N + 1), (subElemScale 1 * gaussLobattoWeights N kj.2) *
      ((projL2S N 1 *ᵥ (projS2L N 1 *ᵥ q)) kj - q kj) ^ 2 = 0 :=
    Finset.sum_eq_zero fun ⟨k, j⟩ _ ↦ by
      rw [Subsingleton.elim k 0, hL _ j, hS _ j, sub_self, sq, mul_zero, mul_zero]
  rw [hzero]; have hs : subElemScale 1 = 1 := by rw [subElemScale_def]; norm_num
  have hnn : ∀ j : Fin (N + 1), 0 ≤ subElemScale 1 * gaussLobattoWeights N j := fun j ↦ by
    rw [hs, one_mul]; exact (gaussLobattoWeights_pos hN j).le
  refine ⟨Finset.sum_nonneg fun ⟨_, j⟩ _ ↦ mul_nonneg (hnn j) (sq_nonneg _), fun hne ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (N + 1), Q j₀ ≠ (projS2L N 1 *ᵥ q) j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  refine Finset.sum_pos' (fun ⟨_, j⟩ _ ↦ mul_nonneg (hnn j) (sq_nonneg _))
    ⟨(0, j₀), Finset.mem_univ _, ?_⟩
  rw [hs, one_mul, hL Q j₀, ← hS q j₀]
  exact mul_pos (gaussLobattoWeights_pos hN j₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))

/-- Co-located LGL discrete least-squares functional for the `S → L` Galerkin projection. -/
def s2lLeastSquaresFunctional (N nSL : ℕ) (q : Fin nSL × Fin (N + 1) → ℝ)
    (Q : Fin (N + 1) → ℝ) : ℝ :=
  (∑ i : Fin (N + 1), gaussLobattoWeights N i * (Q i) ^ 2) -
    2 * (∑ kj : Fin nSL × Fin (N + 1),
      (subElemScale nSL * gaussLobattoWeights N kj.2) * q kj * (projL2S N nSL *ᵥ Q) kj) +
    ∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) * (q kj) ^ 2

/-- **Unconditional discrete-`L^2` Ritz least-squares optimality of `projS2L`**: for every
`1 ≤ N`, `nSL : ℕ`, `q`, and `Q : Fin (N + 1) → ℝ`, `projS2L N nSL *ᵥ q` is the unique strict
global minimizer of `s2lLeastSquaresFunctional N nSL q` over all `Q : Fin (N + 1) → ℝ`. -/
theorem projS2L_ritz_leastSquares_optimality {N : ℕ} (hN : 1 ≤ N) (nSL : ℕ)
    (q : Fin nSL × Fin (N + 1) → ℝ) (Q : Fin (N + 1) → ℝ) :
    s2lLeastSquaresFunctional N nSL q Q -
        s2lLeastSquaresFunctional N nSL q (projS2L N nSL *ᵥ q) =
      ∑ i : Fin (N + 1), gaussLobattoWeights N i * (Q i - (projS2L N nSL *ᵥ q) i) ^ 2 ∧
      s2lLeastSquaresFunctional N nSL q (projS2L N nSL *ᵥ q) ≤
        s2lLeastSquaresFunctional N nSL q Q ∧
      (Q ≠ projS2L N nSL *ᵥ q →
        s2lLeastSquaresFunctional N nSL q (projS2L N nSL *ᵥ q) <
          s2lLeastSquaresFunctional N nSL q Q) := by
  have hdiff : s2lLeastSquaresFunctional N nSL q Q -
      s2lLeastSquaresFunctional N nSL q (projS2L N nSL *ᵥ q) =
      ∑ i : Fin (N + 1), gaussLobattoWeights N i * (Q i - (projS2L N nSL *ᵥ q) i) ^ 2 := by
    rw [s2lLeastSquaresFunctional, s2lLeastSquaresFunctional,
      ← weightedInner_projS2L_eq_weightedInner_projL2S hN nSL q Q,
      ← weightedInner_projS2L_eq_weightedInner_projL2S hN nSL q (projS2L N nSL *ᵥ q)]
    have hpt : ∀ i : Fin (N + 1),
        gaussLobattoWeights N i * (Q i - (projS2L N nSL *ᵥ q) i) ^ 2 =
          gaussLobattoWeights N i * (Q i) ^ 2 -
            2 * (gaussLobattoWeights N i * (projS2L N nSL *ᵥ q) i * Q i) +
            gaussLobattoWeights N i * ((projS2L N nSL *ᵥ q) i) ^ 2 := fun _ ↦ by ring
    have hsq : ∀ i : Fin (N + 1),
        gaussLobattoWeights N i * (projS2L N nSL *ᵥ q) i * (projS2L N nSL *ᵥ q) i =
          gaussLobattoWeights N i * ((projS2L N nSL *ᵥ q) i) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, hsq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hnn : 0 ≤ ∑ i : Fin (N + 1),
      gaussLobattoWeights N i * (Q i - (projS2L N nSL *ᵥ q) i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (gaussLobattoWeights_pos hN i).le (sq_nonneg _)
  refine ⟨hdiff, by linarith, fun hne ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (N + 1), Q i₀ ≠ (projS2L N nSL *ᵥ q) i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hpos : 0 < ∑ i : Fin (N + 1),
      gaussLobattoWeights N i * (Q i - (projS2L N nSL *ᵥ q) i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (gaussLobattoWeights_pos hN i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (gaussLobattoWeights_pos hN i₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))⟩
  linarith

/-- **Strict least-squares optimality over the degree `≤ N - 1` polynomial subspace**: for
`1 ≤ N`, `1 ≤ nSL`, and any `q` whose projection `projS2L N nSL *ᵥ q` represents a polynomial `p₀`
of degree at most `N - 1`, `projS2L N nSL *ᵥ q` minimizes
`∑ kj, (s w_j) ((P^{L→S} Q)_{k,j} - q_{k,j})^2` over all degree `≤ N - 1` polynomial vectors
`Q j = p(ζ_j)`. -/
theorem projS2L_sspResidualSq_optimality_of_natDegree_le {N nSL : ℕ}
    (hN : 1 ≤ N) (hnSL : 1 ≤ nSL) (q : Fin nSL × Fin (N + 1) → ℝ) {p₀ p : ℝ[X]}
    (hp₀ : p₀.natDegree ≤ N - 1) (hp : p.natDegree ≤ N - 1)
    (hq_proj : projS2L N nSL *ᵥ q = fun j ↦ p₀.eval (gaussLobattoNodes N j)) :
    (∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) *
        ((projL2S N nSL *ᵥ fun j ↦ p.eval (gaussLobattoNodes N j)) kj - q kj) ^ 2) -
      (∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) *
        ((projL2S N nSL *ᵥ (projS2L N nSL *ᵥ q)) kj - q kj) ^ 2) =
      ∑ i : Fin (N + 1), gaussLobattoWeights N i *
        (p.eval (gaussLobattoNodes N i) - (projS2L N nSL *ᵥ q) i) ^ 2 := by
  have heq_func : ∀ {r : ℝ[X]}, r.natDegree ≤ N - 1 →
      ∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) *
        ((projL2S N nSL *ᵥ fun j ↦ r.eval (gaussLobattoNodes N j)) kj - q kj) ^ 2 =
      s2lLeastSquaresFunctional N nSL q (fun j ↦ r.eval (gaussLobattoNodes N j)) := by
    intro r hr
    have hrN : r.natDegree ≤ N := hr.trans (Nat.sub_le N 1)
    have hr2 : (r * r).natDegree ≤ 2 * N - 1 := Polynomial.natDegree_mul_le.trans (by omega)
    have hnorm : ∑ i : Fin (N + 1),
        gaussLobattoWeights N i * (r.eval (gaussLobattoNodes N i)) ^ 2 =
        ∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) *
          ((projL2S N nSL *ᵥ fun j ↦ r.eval (gaussLobattoNodes N j)) kj) ^ 2 := by
      calc ∑ i : Fin (N + 1), gaussLobattoWeights N i * (r.eval (gaussLobattoNodes N i)) ^ 2
          = ∫ ζ in (-1 : ℝ)..1, (r * r).eval ζ := by
            rw [← sum_gaussLobattoWeights_mul_eval hN hr2]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
        _ = ∑ k : Fin nSL, subElemScale nSL *
              ∫ ζTilde in (-1 : ℝ)..1, (r * r).eval (subElemMap nSL k ζTilde) :=
            integral_eq_sum_subElemMap hnSL (poly_eval_intervalIntegrable (r * r) (-1) 1)
        _ = _ := by
            rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            let rk : ℝ[X] := (r * r).comp
              (Polynomial.C (subElemScale nSL) * Polynomial.X +
                Polynomial.C (subElemOffset nSL k))
            have hrk : rk.natDegree ≤ 2 * N - 1 :=
              (natDegree_comp_linear_le (r * r)
                (subElemScale nSL) (subElemOffset nSL k)).trans hr2
            have hquad := sum_gaussLobattoWeights_mul_eval hN hrk
            have hint_eq : (∫ ζTilde in (-1 : ℝ)..1, (r * r).eval (subElemMap nSL k ζTilde)) =
                ∫ ζTilde in (-1 : ℝ)..1, rk.eval ζTilde :=
              intervalIntegral.integral_congr fun _ _ ↦ by
                simp [rk, Polynomial.eval_comp, subElemMap_def]
            rw [hint_eq, ← hquad, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [projL2S_mulVec_eval_poly hN nSL hrN k j]
            simp only [rk, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X, subElemMap_def, sq]; ring
    rw [s2lLeastSquaresFunctional, hnorm]
    have hpt : ∀ kj : Fin nSL × Fin (N + 1),
        (subElemScale nSL * gaussLobattoWeights N kj.2) *
          ((projL2S N nSL *ᵥ fun j ↦ r.eval (gaussLobattoNodes N j)) kj - q kj) ^ 2 =
        (subElemScale nSL * gaussLobattoWeights N kj.2) *
          ((projL2S N nSL *ᵥ fun j ↦ r.eval (gaussLobattoNodes N j)) kj) ^ 2 -
          2 * ((subElemScale nSL * gaussLobattoWeights N kj.2) * q kj *
            (projL2S N nSL *ᵥ fun j ↦ r.eval (gaussLobattoNodes N j)) kj) +
          (subElemScale nSL * gaussLobattoWeights N kj.2) * (q kj) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have heq0 := heq_func hp₀; rw [← hq_proj] at heq0
  rw [heq_func hp, heq0]
  exact (projS2L_ritz_leastSquares_optimality hN nSL q (fun j ↦ p.eval (gaussLobattoNodes N j))).1

/-- **Exact continuous-`L^2` least-squares optimality of `projS2L` over degree `≤ N - 1`
polynomials**: for `1 ≤ N`, `1 ≤ nSL`, any sub-element polynomials `qPoly k` with
`(qPoly k).natDegree ≤ N - 1` (`q (k, j) = (qPoly k).eval (gaussLobattoNodes N j)`), and any
coarse polynomial `p` with `p.natDegree ≤ N - 1` (when `projS2L N nSL *ᵥ q` evaluates `p₀` of
degree `≤ N - 1`), `projS2L N nSL *ᵥ q` strictly minimizes the exact sub-element `L^2` error
`∑ k : Fin nSL, subElemScale nSL * ∫ ζTilde in -1..1, (p(s ζTilde + o^{(k)}) - qPoly_k)^2`. -/
theorem projS2L_continuousL2_leastSquares_optimality {N nSL : ℕ}
    (hN : 1 ≤ N) (hnSL : 1 ≤ nSL) (qPoly : Fin nSL → ℝ[X])
    (hqPoly : ∀ k : Fin nSL, (qPoly k).natDegree ≤ N - 1)
    {p₀ p : ℝ[X]} (hp₀ : p₀.natDegree ≤ N - 1) (hp : p.natDegree ≤ N - 1)
    (hq_proj : projS2L N nSL *ᵥ (fun kj ↦ (qPoly kj.1).eval (gaussLobattoNodes N kj.2)) =
      fun j ↦ p₀.eval (gaussLobattoNodes N j)) :
    (∑ k : Fin nSL, subElemScale nSL *
        ∫ ζTilde in (-1 : ℝ)..1,
          (p.eval (subElemMap nSL k ζTilde) - (qPoly k).eval ζTilde) ^ 2) -
      (∑ k : Fin nSL, subElemScale nSL *
        ∫ ζTilde in (-1 : ℝ)..1,
          (p₀.eval (subElemMap nSL k ζTilde) - (qPoly k).eval ζTilde) ^ 2) =
      ∑ i : Fin (N + 1), gaussLobattoWeights N i *
        (p.eval (gaussLobattoNodes N i) - p₀.eval (gaussLobattoNodes N i)) ^ 2 := by
  let q : Fin nSL × Fin (N + 1) → ℝ := fun kj ↦ (qPoly kj.1).eval (gaussLobattoNodes N kj.2)
  have hint_eq_sum : ∀ {r : ℝ[X]}, r.natDegree ≤ N - 1 →
      ∑ k : Fin nSL, subElemScale nSL *
        ∫ ζTilde in (-1 : ℝ)..1,
          (r.eval (subElemMap nSL k ζTilde) - (qPoly k).eval ζTilde) ^ 2 =
      ∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) *
        ((projL2S N nSL *ᵥ fun j ↦ r.eval (gaussLobattoNodes N j)) kj - q kj) ^ 2 := by
    intro r hr
    have hrN : r.natDegree ≤ N := hr.trans (Nat.sub_le N 1)
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    let dk : ℝ[X] := r.comp
      (Polynomial.C (subElemScale nSL) * Polynomial.X + Polynomial.C (subElemOffset nSL k)) -
      qPoly k
    have hdk_deg : dk.natDegree ≤ N - 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((natDegree_comp_linear_le r (subElemScale nSL) (subElemOffset nSL k)).trans hr) (hqPoly k))
    have hdk2 : (dk * dk).natDegree ≤ 2 * N - 1 := Polynomial.natDegree_mul_le.trans (by omega)
    have hquad := sum_gaussLobattoWeights_mul_eval hN hdk2
    have hint_eq : (∫ ζTilde in (-1 : ℝ)..1,
        (r.eval (subElemMap nSL k ζTilde) - (qPoly k).eval ζTilde) ^ 2) =
        ∫ ζTilde in (-1 : ℝ)..1, (dk * dk).eval ζTilde :=
      intervalIntegral.integral_congr fun _ _ ↦ by
        simp [dk, Polynomial.eval_comp, subElemMap_def, sq]
    rw [hint_eq, ← hquad, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [projL2S_mulVec_eval_poly hN nSL hrN k j]
    simp only [dk, q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, subElemMap_def, sq]; ring
  rw [hint_eq_sum hp, hint_eq_sum hp₀]
  have hopt := projS2L_sspResidualSq_optimality_of_natDegree_le hN hnSL q hp₀ hp hq_proj
  dsimp only [q] at hopt ⊢; simpa only [hq_proj] using hopt

/-- **Strict discrete-`L^2` least-squares optimality of `projL2S`**: for `1 ≤ N`, `1 ≤ nSL`, any
coarse vector `Q : Fin (N + 1) → ℝ`, and any fine vector `q : Fin nSL × Fin (N + 1) → ℝ`,
`projL2S N nSL *ᵥ Q` uniquely minimizes the sub-element LGL discrete-`L^2` squared error to the
coarse spectral expansion `ζ ↦ ∑ j, Q j * (lglLagrangePoly N j).eval ζ`. -/
theorem projL2S_discreteL2_leastSquares_optimality {N nSL : ℕ}
    (hN : 1 ≤ N) (hnSL : 1 ≤ nSL) (Q : Fin (N + 1) → ℝ) (q : Fin nSL × Fin (N + 1) → ℝ) :
    (∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) *
        (q kj - ∑ j : Fin (N + 1), Q j *
          (lglLagrangePoly N j).eval (subElemMap nSL kj.1 (gaussLobattoNodes N kj.2))) ^ 2) =
      ∑ kj : Fin nSL × Fin (N + 1),
        (subElemScale nSL * gaussLobattoWeights N kj.2) * (q kj - (projL2S N nSL *ᵥ Q) kj) ^ 2 ∧
    (q ≠ projL2S N nSL *ᵥ Q →
      0 < ∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) *
        (q kj - ∑ j : Fin (N + 1), Q j *
          (lglLagrangePoly N j).eval (subElemMap nSL kj.1 (gaussLobattoNodes N kj.2))) ^ 2) := by
  have heq : ∀ kj : Fin nSL × Fin (N + 1),
      (∑ j : Fin (N + 1),
        Q j * (lglLagrangePoly N j).eval (subElemMap nSL kj.1 (gaussLobattoNodes N kj.2))) =
      (projL2S N nSL *ᵥ Q) kj := fun ⟨k, i⟩ ↦ by
    simp only [mulVec, dotProduct, projL2S_apply hN nSL k i]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsum_eq : (∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) *
      (q kj - ∑ j : Fin (N + 1), Q j *
        (lglLagrangePoly N j).eval (subElemMap nSL kj.1 (gaussLobattoNodes N kj.2))) ^ 2) =
      ∑ kj : Fin nSL × Fin (N + 1),
        (subElemScale nSL * gaussLobattoWeights N kj.2) * (q kj - (projL2S N nSL *ᵥ Q) kj) ^ 2 :=
    Finset.sum_congr rfl fun kj _ ↦ by rw [heq kj]
  refine ⟨hsum_eq, fun hne ↦ ?_⟩; rw [hsum_eq]
  obtain ⟨kj₀, hkj₀⟩ : ∃ kj₀ : Fin nSL × Fin (N + 1), q kj₀ ≠ (projL2S N nSL *ᵥ Q) kj₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hw_pos : ∀ j : Fin (N + 1), 0 < subElemScale nSL * gaussLobattoWeights N j :=
    fun j ↦ mul_pos (subElemScale_pos hnSL) (gaussLobattoWeights_pos hN j)
  exact Finset.sum_pos' (fun kj _ ↦ mul_nonneg (hw_pos kj.2).le (sq_nonneg _))
    ⟨kj₀, Finset.mem_univ kj₀, mul_pos (hw_pos kj₀.2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hkj₀))⟩

/-- **Constant vector preservation (`L → S`)**: `projL2S` maps any constant vector `c` to `c`. -/
@[simp]
theorem projL2S_mulVec_const {N : ℕ} (hN : 1 ≤ N) (nSL : ℕ) (c : ℝ) :
    projL2S N nSL *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext ⟨k, i⟩; simpa using projL2S_mulVec_eval_poly hN nSL (p := Polynomial.C c) (by simp) k i

/-- **Constant vector preservation (`S → L`)**: for `1 ≤ N` and `1 ≤ nSL`, `projS2L` maps any
constant vector `c` to `c`. -/
@[simp]
theorem projS2L_mulVec_const {N nSL : ℕ} (hN : 1 ≤ N) (hnSL : 1 ≤ nSL) (c : ℝ) :
    projS2L N nSL *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  have h := projS2L_mulVec_projL2S_mulVec_eval_poly hN hnSL (p := Polynomial.C c) (by simp)
  simpa [projL2S_mulVec_const hN nSL c] using h

/-- **Exact discrete mass conservation (`S → L`)**: `projS2L` preserves total LGL quadrature mass
for every fine vector `q : Fin nSL × Fin (N + 1) → ℝ`. -/
theorem sum_weight_projS2L_mulVec {N : ℕ} (hN : 1 ≤ N) (nSL : ℕ)
    (q : Fin nSL × Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), gaussLobattoWeights N i * (projS2L N nSL *ᵥ q) i =
      ∑ kj : Fin nSL × Fin (N + 1), (subElemScale nSL * gaussLobattoWeights N kj.2) * q kj := by
  simpa [projL2S_mulVec_const hN nSL 1] using
    weightedInner_projS2L_eq_weightedInner_projL2S hN nSL q (fun _ ↦ 1)

/-- **Exact discrete mass conservation (`L → S`)**: for `1 ≤ N` and `1 ≤ nSL`, `projL2S` preserves
total LGL quadrature mass for every coarse vector `Q : Fin (N + 1) → ℝ`. -/
theorem sum_weight_projL2S_mulVec {N nSL : ℕ} (hN : 1 ≤ N) (hnSL : 1 ≤ nSL)
    (Q : Fin (N + 1) → ℝ) :
    ∑ kj : Fin nSL × Fin (N + 1),
        (subElemScale nSL * gaussLobattoWeights N kj.2) * (projL2S N nSL *ᵥ Q) kj =
      ∑ i : Fin (N + 1), gaussLobattoWeights N i * Q i := by
  simpa [projS2L_mulVec_const hN hnSL 1] using
    (weightedInner_projS2L_eq_weightedInner_projL2S hN nSL (fun _ ↦ 1) Q).symm

/-- Concrete nonconforming vertical grid configuration witness (`N = 4` fourth-order basis,
`5` LSP vertical elements coupled to `10` SSP vertical elements with `N_{S/L} = 2` SSP elements
per LSP element): verifies the `5 × 10` (`S → L`) and `10 × 5` (`L → S`) non-square projection
dimensions and exact cubic (`degree ≤ 3`) round-trip reproduction. -/
theorem nonconforming_fourthOrder_twoSubElem_witness :
    10 = 2 * 5 ∧
      Fintype.card (Fin (4 + 1)) = 5 ∧
      Fintype.card (Fin 2 × Fin (4 + 1)) = 10 ∧
      Fintype.card (Fin (4 + 1)) ≠ Fintype.card (Fin 2 × Fin (4 + 1)) ∧
      ∀ p : ℝ[X], p.natDegree ≤ 3 →
        projS2L 4 2 *ᵥ (projL2S 4 2 *ᵥ fun j ↦ p.eval (gaussLobattoNodes 4 j)) =
          fun j ↦ p.eval (gaussLobattoNodes 4 j) :=
  ⟨by decide, by decide, by decide, by decide,
    fun _ hp ↦ projS2L_mulVec_projL2S_mulVec_eval_poly (by decide) (by decide) hp⟩

end Papers.arxiv_2407_05927
