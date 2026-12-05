module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Massimiliano Martinelli,
   Giancarlo Sangalli, "Overlapping subspaces and singular systems with application to
   Isogeometric Analysis", arXiv:2408.17273, https://arxiv.org/abs/2408.17273v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2408_17273.CgMinres
public import Papers.arxiv_2408_17273.KrylovConvergence
public import Papers.arxiv_2408_17273.SubspaceCorrection

import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-!
# End-to-End Overlapping-Subspace Witnesses and Polar-Sector IGA Geometry

Provides concrete, intended-domain overlapping-subspace instantiations of the singular extended
system, symmetric Gauss-Seidel successive subspace correction preconditioner, and preconditioned
CG / MINRES convergence theorems on `EuclideanSpace ℝ (Fin 3)`, together with the analytical 2D
polar-sector parametric and physical domain geometry of Andrea Bressan, Massimiliano Martinelli,
and Giancarlo Sangalli, *Overlapping subspaces and singular systems with application to
Isogeometric Analysis* (`arXiv:2408.17273v1`, `DD28_arXiv.tex`).

## Main declarations

* `Papers.arxiv_2408_17273.poissonOverlapSubspaces`,
  `Papers.arxiv_2408_17273.poissonSubspaceBasis`,
  `Papers.arxiv_2408_17273.iSup_poissonOverlapSubspaces`,
  `Papers.arxiv_2408_17273.ker_sumOp_poissonOverlapSubspaces_ne_bot`,
  `Papers.arxiv_2408_17273.span_and_not_linearIndependent_poissonGeneratingFamily`: two-subspace
  overlapping decomposition $V_0 = \mathrm{span}\{e_0, e_1\}$, $V_1 = \mathrm{span}\{e_1, e_2\}$ of
  `EuclideanSpace ℝ (Fin 3)` with explicit local bases, $\ker S \ne \bot$, and linearly dependent
  generating system.
* `Papers.arxiv_2408_17273.poissonStiffness3`,
  `Papers.arxiv_2408_17273.isPrimalSelfAdjoint_poissonStiffness3`,
  `Papers.arxiv_2408_17273.isPrimalCoercive_poissonStiffness3`,
  `Papers.arxiv_2408_17273.poissonSgsPrecond`,
  `Papers.arxiv_2408_17273.poissonOverlap_sgs_end_to_end`: discrete 1D Dirichlet Poisson
  stiffness operator, exact-local-solver symmetric Gauss-Seidel SSC preconditioner, and end-to-end
  instantiation of singular-spectrum correspondence, 3-step Krylov solvability, and PCG equivalence.
* `Papers.arxiv_2408_17273.indefiniteSymmOp3`,
  `Papers.arxiv_2408_17273.isPrimalSelfAdjoint_bijective_not_coercive_indefiniteSymmOp3`,
  `Papers.arxiv_2408_17273.indefiniteOverlap_minres_end_to_end`: indefinite self-adjoint
  isomorphism on `EuclideanSpace ℝ (Fin 3)` and end-to-end preconditioned MINRES instantiation.
* `Papers.arxiv_2408_17273.igaParamDomain0`, `Papers.arxiv_2408_17273.igaParamDomainX`,
  `Papers.arxiv_2408_17273.igaParamDomainY`, `Papers.arxiv_2408_17273.igaPolarMap`,
  `Papers.arxiv_2408_17273.igaParamDomainX_subset`,
  `Papers.arxiv_2408_17273.igaParamDomainY_subset`,
  `Papers.arxiv_2408_17273.igaParamDomains_interior_overlap_nonempty`,
  `Papers.arxiv_2408_17273.igaParamDomains_fivePatch_interior_overlap_nonempty`,
  `Papers.arxiv_2408_17273.injOn_igaPolarMap`, `Papers.arxiv_2408_17273.igaPolarJacobianDet`,
  `Papers.arxiv_2408_17273.igaPolarJacobianDet_eq_fst`,
  `Papers.arxiv_2408_17273.one_le_igaPolarJacobianDet`,
  `Papers.arxiv_2408_17273.hasFDerivAt_igaPolarMap_zero`,
  `Papers.arxiv_2408_17273.hasFDerivAt_igaPolarMap_one`: 2D polar-sector parametric hierarchy,
  interior overlap, polar injectivity, Fréchet derivatives, and Jacobian determinant positivity.

## Source correspondence

* `DD28_arXiv.tex` (`arXiv:2408.17273v1`):
  * Sections 1–4 end-to-end instantiations: `poissonOverlapSubspaces`,
    `poissonSubspaceBasis`, `iSup_poissonOverlapSubspaces`,
    `ker_sumOp_poissonOverlapSubspaces_ne_bot`,
    `span_and_not_linearIndependent_poissonGeneratingFamily`, `poissonStiffness3`,
    `poissonSgsPrecond`, `poissonOverlap_sgs_end_to_end`, `indefiniteSymmOp3`,
    `indefiniteOverlap_minres_end_to_end`.
  * Section 5 (`\label{fig:2d_V0}`, lines 618–655):
    `igaParamDomain0`, `igaParamDomainX`, `igaParamDomainY`, `igaPolarMap`,
    `igaParamDomainX_subset`, `igaParamDomainY_subset`,
    `igaParamDomains_interior_overlap_nonempty`,
    `igaParamDomains_fivePatch_interior_overlap_nonempty`, `injOn_igaPolarMap`,
    `igaPolarJacobianDet`, `igaPolarJacobianDet_eq_fst`, `one_le_igaPolarJacobianDet`,
    `hasFDerivAt_igaPolarMap_zero`, `hasFDerivAt_igaPolarMap_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_17273

/-! ### 1. Overlapping Subspace Decomposition and Generating System on `EuclideanSpace ℝ (Fin 3)` -/

/-- Two-subspace overlapping decomposition of `EuclideanSpace ℝ (Fin 3)` into
$V_0 = \mathrm{span}\{e_0, e_1\}$ and $V_1 = \mathrm{span}\{e_1, e_2\}$, sharing the interior
basis vector $e_1$. -/
noncomputable def poissonOverlapSubspaces :
    Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3))
  | 0 => Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)}
  | 1 => Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 2 (1 : ℝ)}

@[simp, grind =]
theorem mem_poissonOverlapSubspaces_zero_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ poissonOverlapSubspaces 0 ↔ u 2 = 0 := by
  refine ⟨fun hu ↦ Submodule.span_induction (p := fun v _ ↦ v 2 = 0)
    (by rintro v (rfl | rfl) <;> simp) (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun c x _ hx ↦ by simp [hx]) hu, fun hu2 ↦ ?_⟩
  have hdecomp : u = u 0 • EuclideanSpace.single 0 (1 : ℝ) +
      u 1 • EuclideanSpace.single 1 (1 : ℝ) := PiLp.ext fun k ↦ by fin_cases k <;> simp [hu2]
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (by simp))))

@[simp, grind =]
theorem mem_poissonOverlapSubspaces_one_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ poissonOverlapSubspaces 1 ↔ u 0 = 0 := by
  refine ⟨fun hu ↦ Submodule.span_induction (p := fun v _ ↦ v 0 = 0)
    (by rintro v (rfl | rfl) <;> simp) (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun c x _ hx ↦ by simp [hx]) hu, fun hu0 ↦ ?_⟩
  have hdecomp : u = u 1 • EuclideanSpace.single 1 (1 : ℝ) +
      u 2 • EuclideanSpace.single 2 (1 : ℝ) := PiLp.ext fun k ↦ by fin_cases k <;> simp [hu0]
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (by simp))))

/-- Explicit 2-element coordinate bases $(e_0, e_1)$ of $V_0$ and $(e_1, e_2)$ of $V_1$ for
`poissonOverlapSubspaces`. -/
noncomputable def poissonSubspaceBasis :
    ∀ i : Fin 2, Module.Basis (Fin 2) ℝ ↥(poissonOverlapSubspaces i)
  | 0 => Module.Basis.ofEquivFun
      { toFun := fun v j ↦ v.1 ⟨j.val, by omega⟩
        invFun := fun c ↦ ⟨c 0 • EuclideanSpace.single 0 (1 : ℝ) +
          c 1 • EuclideanSpace.single 1 (1 : ℝ), by simp⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| PiLp.ext fun k ↦ by
          have hv2 := (mem_poissonOverlapSubspaces_zero_iff v).mp hv; fin_cases k <;> simp [hv2]
        right_inv := fun c ↦ funext fun j ↦ by fin_cases j <;> simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | 1 => Module.Basis.ofEquivFun
      { toFun := fun v j ↦ v.1 ⟨j.val + 1, by omega⟩
        invFun := fun c ↦ ⟨c 0 • EuclideanSpace.single 1 (1 : ℝ) +
          c 1 • EuclideanSpace.single 2 (1 : ℝ), by simp⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| PiLp.ext fun k ↦ by
          have hv0 := (mem_poissonOverlapSubspaces_one_iff v).mp hv; fin_cases k <;> simp [hv0]
        right_inv := fun c ↦ funext fun j ↦ by fin_cases j <;> simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem coe_poissonSubspaceBasis_zero_zero :
    (poissonSubspaceBasis 0 0 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 (1 : ℝ) := by
  simp [poissonSubspaceBasis]

@[simp, grind =] theorem coe_poissonSubspaceBasis_zero_one :
    (poissonSubspaceBasis 0 1 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 (1 : ℝ) := by
  simp [poissonSubspaceBasis]

@[simp, grind =] theorem coe_poissonSubspaceBasis_one_zero :
    (poissonSubspaceBasis 1 0 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 (1 : ℝ) := by
  simp [poissonSubspaceBasis]

@[simp, grind =] theorem coe_poissonSubspaceBasis_one_one :
    (poissonSubspaceBasis 1 1 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 (1 : ℝ) := by
  simp [poissonSubspaceBasis]

/-- The two overlapping subspaces $V_0 = \mathrm{span}\{e_0, e_1\}$ and
$V_1 = \mathrm{span}\{e_1, e_2\}$ span all of `EuclideanSpace ℝ (Fin 3)`. -/
theorem iSup_poissonOverlapSubspaces : (⨆ i : Fin 2, poissonOverlapSubspaces i) = ⊤ := by
  rw [eq_top_iff]; intro u _
  let u₀ : EuclideanSpace ℝ (Fin 3) :=
    u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 (1 : ℝ)
  let u₁ : EuclideanSpace ℝ (Fin 3) := u 2 • EuclideanSpace.single 2 (1 : ℝ)
  have hu₀ : u₀ ∈ poissonOverlapSubspaces 0 := by simp [u₀]
  have hu₁ : u₁ ∈ poissonOverlapSubspaces 1 := by simp [u₁]
  have hsum : u = u₀ + u₁ := PiLp.ext fun k ↦ by fin_cases k <;> simp [u₀, u₁]
  rw [hsum]
  exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hu₀) (Submodule.mem_iSup_of_mem 1 hu₁)

/-- Explicit nonzero kernel element $(e_1, -e_1) \in \underline{V}$ witnessing the overlap
$V_0 \cap V_1 = \mathrm{span}\{e_1\}$ of `poissonOverlapSubspaces`. -/
noncomputable def poissonOverlapKerWitness : ExtendedSpace poissonOverlapSubspaces :=
  subspaceEmbed poissonOverlapSubspaces 0 ⟨EuclideanSpace.single 1 (1 : ℝ), by simp⟩ +
    subspaceEmbed poissonOverlapSubspaces 1 ⟨-EuclideanSpace.single 1 (1 : ℝ), by simp⟩

@[simp, grind =] theorem coe_poissonOverlapKerWitness_zero :
    (poissonOverlapKerWitness 0 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 (1 : ℝ) := by
  rw [poissonOverlapKerWitness, PiLp.add_apply, Submodule.coe_add, subspaceEmbed_apply_same,
    subspaceEmbed_apply_ne poissonOverlapSubspaces (by decide : (0 : Fin 2) ≠ 1),
    ZeroMemClass.coe_zero, add_zero]

@[simp, grind =] theorem coe_poissonOverlapKerWitness_one :
    (poissonOverlapKerWitness 1 : EuclideanSpace ℝ (Fin 3)) = -EuclideanSpace.single 1 (1 : ℝ) := by
  rw [poissonOverlapKerWitness, PiLp.add_apply, Submodule.coe_add,
    subspaceEmbed_apply_ne poissonOverlapSubspaces (by decide : (1 : Fin 2) ≠ 0),
    subspaceEmbed_apply_same, ZeroMemClass.coe_zero, zero_add]

/-- Because $V_0 \cap V_1$ contains $e_1 \ne 0$, the sum operator $S$ on `poissonOverlapSubspaces`
has nontrivial kernel, witnessed explicitly by $(e_1, -e_1)$. -/
theorem ker_sumOp_poissonOverlapSubspaces_ne_bot :
    LinearMap.ker (sumOp poissonOverlapSubspaces) ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]; refine ⟨poissonOverlapKerWitness, ?_, fun h0 ↦ ?_⟩
  · rw [LinearMap.mem_ker, poissonOverlapKerWitness, map_add, sumOp_subspaceEmbed,
      sumOp_subspaceEmbed, add_neg_cancel]
  · have hc0 : (poissonOverlapKerWitness 0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      have hp := congr_arg (subspaceProj poissonOverlapSubspaces 0) h0
      rw [subspaceProj_apply, map_zero] at hp; rw [hp]; rfl
    rw [coe_poissonOverlapKerWitness_zero] at hc0; simp at hc0

/-- The disjoint-union family `generatingFamily poissonSubspaceBasis` spans
`EuclideanSpace ℝ (Fin 3)` (4 generators in a 3-dimensional space) and is linearly dependent. -/
theorem span_and_not_linearIndependent_poissonGeneratingFamily :
    Submodule.span ℝ (Set.range (generatingFamily poissonSubspaceBasis)) = ⊤ ∧
      ¬ LinearIndependent ℝ (generatingFamily poissonSubspaceBasis) :=
  ⟨span_range_generatingFamily poissonSubspaceBasis iSup_poissonOverlapSubspaces,
    by rw [linearIndependent_generatingFamily_iff]; exact ker_sumOp_poissonOverlapSubspaces_ne_bot⟩

/-! ### 2. Discrete 1D Poisson Operator, Symmetric Gauss-Seidel SSC, and End-to-End PCG -/

/-- Discrete 1D homogeneous-Dirichlet Poisson stiffness operator on `EuclideanSpace ℝ (Fin 3)`
associated with the three-node tridiagonal stencil $\mathrm{tridiag}(-1, 2, -1)$. -/
def poissonStiffness3 :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Module.Dual ℝ (EuclideanSpace ℝ (Fin 3)) where
  toFun u :=
    { toFun v := 2 * u 0 * v 0 - u 0 * v 1 - u 1 * v 0 + 2 * u 1 * v 1 -
        u 1 * v 2 - u 2 * v 1 + 2 * u 2 * v 2
      map_add' v w := by simp only [PiLp.add_apply]; ring
      map_smul' c v := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, LinearMap.add_apply]; ring
  map_smul' c u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem poissonStiffness3_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    poissonStiffness3 u v = 2 * u 0 * v 0 - u 0 * v 1 - u 1 * v 0 + 2 * u 1 * v 1 -
      u 1 * v 2 - u 2 * v 1 + 2 * u 2 * v 2 := rfl

/-- Discrete Dirichlet energy sum-of-squares identity
$\langle A u, u \rangle = u_0^2 + (u_0 - u_1)^2 + (u_1 - u_2)^2 + u_2^2$. -/
theorem poissonStiffness3_apply_self (u : EuclideanSpace ℝ (Fin 3)) :
    poissonStiffness3 u u = u 0 ^ 2 + (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + u 2 ^ 2 := by
  rw [poissonStiffness3_apply]; ring

/-- Symmetry of the discrete 1D Dirichlet Poisson stiffness operator `poissonStiffness3`. -/
theorem isPrimalSelfAdjoint_poissonStiffness3 : IsPrimalSelfAdjoint poissonStiffness3 := by
  rw [isPrimalSelfAdjoint_iff]; intro u v; simp only [poissonStiffness3_apply]; ring

/-- Strict positivity (coercivity) of the discrete 1D Dirichlet Poisson stiffness operator
`poissonStiffness3` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isPrimalCoercive_poissonStiffness3 : IsPrimalCoercive poissonStiffness3 := by
  rw [isPrimalCoercive_iff]; intro u hu; rw [poissonStiffness3_apply_self]; by_contra hle
  have h0 : u 0 = 0 := by
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 2)]
  have h01 : u 0 - u 1 = 0 := by
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by linarith
  exact hu (PiLp.ext fun k ↦ by fin_cases k <;> assumption)

/-- Symmetric Gauss-Seidel successive subspace correction preconditioner on
`ExtendedSpace poissonOverlapSubspaces` built from exact local subspace solvers of
`poissonStiffness3`. -/
noncomputable def poissonSgsPrecond :
    Module.Dual ℝ (ExtendedSpace poissonOverlapSubspaces) →ₗ[ℝ]
      ExtendedSpace poissonOverlapSubspaces :=
  symmGaussSeidelPrecond poissonOverlapSubspaces poissonStiffness3
    (exactLocalSolver poissonOverlapSubspaces poissonStiffness3 isPrimalCoercive_poissonStiffness3)

theorem poissonSgsPrecond_def :
    poissonSgsPrecond = symmGaussSeidelPrecond poissonOverlapSubspaces poissonStiffness3
      (exactLocalSolver poissonOverlapSubspaces poissonStiffness3
        isPrimalCoercive_poissonStiffness3) := rfl

/-- Agreement between `poissonSgsPrecond` and the two-sweep symmetrized SSC preconditioner
$\underline{B}_{\mathrm{ssc}}^{\mathrm{forw}} + \underline{B}_{\mathrm{ssc}}^{\mathrm{back}} -
\underline{B}_{\mathrm{ssc}}^{\mathrm{back}} \underline{A}
\underline{B}_{\mathrm{ssc}}^{\mathrm{forw}}$. -/
theorem poissonSgsPrecond_eq_symmTwoSweepSscPrecond :
    poissonSgsPrecond = symmTwoSweepSscPrecond poissonOverlapSubspaces poissonStiffness3
      (exactLocalSolver poissonOverlapSubspaces poissonStiffness3
        isPrimalCoercive_poissonStiffness3) := by
  rw [poissonSgsPrecond_def]
  exact symmGaussSeidelPrecond_exactLocalSolver_eq_symmTwoSweepSscPrecond
    poissonOverlapSubspaces poissonStiffness3 isPrimalCoercive_poissonStiffness3

/-- Joint end-to-end instantiation of symmetric Gauss-Seidel SSC preconditioning for the
overlapping discrete Poisson problem on `EuclideanSpace ℝ (Fin 3)`:
(1) `poissonSgsPrecond` is dual-self-adjoint and dual-coercive;
(2) the induced preconditioned operator $T = B A$ is bijective;
(3) the extended preconditioned operator $\underline{T} = \underline{B}\underline{A}$ is genuinely
singular ($0 \in \sigma(\underline{T})$ and $\underline{T}$ is not injective);
(4) the nonzero spectrum satisfies $\sigma(\underline{T}) \setminus \{0\} = \sigma(T)$;
(5) for every right-hand side $f \in V^*$, the singular Krylov subspace reaches an exact extended
and primal solution in $s \le 3$ steps, and at every step $s \in \mathbb{N}$ the extended PCG
iterate maps via $S$ to the primal PCG iterate with identical energy error. -/
theorem poissonOverlap_sgs_end_to_end :
    (IsDualSelfAdjoint poissonSgsPrecond ∧ IsDualCoercive poissonSgsPrecond) ∧
      Function.Bijective
        (precondOp poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond) ∧
      ((0 : ℝ) ∈ spectrum ℝ
          (extendedPrecondOp poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond) ∧
        ¬ Function.Injective
          (extendedPrecondOp poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond)) ∧
      spectrum ℝ
          (extendedPrecondOp poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond) \ {0} =
        spectrum ℝ (precondOp poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond) ∧
      ∀ f : Module.Dual ℝ (EuclideanSpace ℝ (Fin 3)),
        (∃ s ≤ 3, ∃ wu ∈ (extendedPrecondOp poissonOverlapSubspaces poissonStiffness3
            poissonSgsPrecond).krylovSubspace
              (poissonSgsPrecond (extendedRhs poissonOverlapSubspaces f)) s,
          extendedPrecondOp poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond wu =
            poissonSgsPrecond (extendedRhs poissonOverlapSubspaces f) ∧
            poissonStiffness3 (sumOp poissonOverlapSubspaces wu) = f) ∧
        ∀ s : ℕ,
          sumOp poissonOverlapSubspaces
              (extendedCgIterate poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond f s) =
            cgIterate poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond f s ∧
          ∀ {u : EuclideanSpace ℝ (Fin 3)}, poissonStiffness3 u = f →
            ∀ {wu : ExtendedSpace poissonOverlapSubspaces},
              extendedOp poissonOverlapSubspaces poissonStiffness3 wu =
                extendedRhs poissonOverlapSubspaces f →
              primalEnergyNorm (extendedOp poissonOverlapSubspaces poissonStiffness3)
                  (wu - extendedCgIterate poissonOverlapSubspaces poissonStiffness3
                    poissonSgsPrecond f s) =
                primalEnergyNorm poissonStiffness3
                  (u - cgIterate poissonOverlapSubspaces poissonStiffness3
                    poissonSgsPrecond f s) := by
  have hB : IsDualSelfAdjoint poissonSgsPrecond ∧ IsDualCoercive poissonSgsPrecond := by
    rw [poissonSgsPrecond_def]
    exact isDualSelfAdjoint_and_coercive_symmGaussSeidelPrecond_exactLocalSolver
      poissonOverlapSubspaces isPrimalSelfAdjoint_poissonStiffness3
      isPrimalCoercive_poissonStiffness3
  have hT := bijective_precondOp_of_bijective_and_isDualCoercive iSup_poissonOverlapSubspaces
    (bijective_of_isPrimalCoercive isPrimalCoercive_poissonStiffness3) hB.2
  have h0_mem :=
    (zero_mem_spectrum_extendedPrecondOp_iff hT.1).mpr ker_sumOp_poissonOverlapSubspaces_ne_bot
  have hnot_inj : ¬ Function.Injective
      (extendedPrecondOp poissonOverlapSubspaces poissonStiffness3 poissonSgsPrecond) := fun hinj ↦
    ker_sumOp_poissonOverlapSubspaces_ne_bot <| by
      rw [← ker_extendedPrecondOp_eq_ker_sumOp hT.1, LinearMap.ker_eq_bot]; exact hinj
  refine ⟨hB, hT, ⟨h0_mem, hnot_inj⟩, thm_preconditioner_spectrum hT, fun f ↦ ⟨?_, fun s ↦
    thm_krylov_iteration_cg iSup_poissonOverlapSubspaces isPrimalSelfAdjoint_poissonStiffness3
      isPrimalCoercive_poissonStiffness3 hB.1 hB.2 f s⟩⟩
  obtain ⟨s, hs, wu, hwu_mem, hwu_eq, hSu_eq⟩ :=
    prop_krylov_convergence iSup_poissonOverlapSubspaces hT f
  rw [finrank_euclideanSpace_fin] at hs; exact ⟨s, hs, wu, hwu_mem, hwu_eq, hSu_eq⟩

/-! ### 3. Indefinite Self-Adjoint Isomorphism and End-to-End Preconditioned MINRES -/

/-- Indefinite self-adjoint linear operator on `EuclideanSpace ℝ (Fin 3)` with diagonal signature
$(2, -1, 3)$. -/
def indefiniteSymmOp3 :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Module.Dual ℝ (EuclideanSpace ℝ (Fin 3)) where
  toFun u :=
    { toFun v := 2 * u 0 * v 0 - u 1 * v 1 + 3 * u 2 * v 2
      map_add' v w := by simp only [PiLp.add_apply]; ring
      map_smul' c v := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, LinearMap.add_apply]; ring
  map_smul' c u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem indefiniteSymmOp3_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    indefiniteSymmOp3 u v = 2 * u 0 * v 0 - u 1 * v 1 + 3 * u 2 * v 2 := rfl

/-- `indefiniteSymmOp3` is primal-self-adjoint and bijective on `EuclideanSpace ℝ (Fin 3)`, yet
not primal-coercive ($\langle A e_1, e_1 \rangle = -1 < 0$). -/
theorem isPrimalSelfAdjoint_bijective_not_coercive_indefiniteSymmOp3 :
    IsPrimalSelfAdjoint indefiniteSymmOp3 ∧
      Function.Bijective indefiniteSymmOp3 ∧ ¬ IsPrimalCoercive indefiniteSymmOp3 := by
  have hsym : IsPrimalSelfAdjoint indefiniteSymmOp3 := by
    rw [isPrimalSelfAdjoint_iff]; intro u v; simp only [indefiniteSymmOp3_apply]; ring
  have hinj : Function.Injective indefiniteSymmOp3 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have he0 : indefiniteSymmOp3 u (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by rw [hu]; rfl
    have he1 : indefiniteSymmOp3 u (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by rw [hu]; rfl
    have he2 : indefiniteSymmOp3 u (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by rw [hu]; rfl
    simp [indefiniteSymmOp3_apply] at he0 he1 he2
    exact PiLp.ext fun k ↦ by fin_cases k <;> assumption
  have hfin := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).toDualEquiv.finrank_eq
  refine ⟨hsym, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩, ?_⟩
  rw [isPrimalCoercive_iff]; push Not
  refine ⟨EuclideanSpace.single 1 (1 : ℝ), fun h0 ↦ ?_, by simp [indefiniteSymmOp3_apply]⟩
  have h1 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1 = 1 := by simp
  rw [h0] at h1; simp at h1

/-- End-to-end preconditioned MINRES instantiation for the indefinite self-adjoint operator
`indefiniteSymmOp3` on the overlapping decomposition `poissonOverlapSubspaces`, preconditioned by
the coercive self-adjoint SSC preconditioner `poissonSgsPrecond`. -/
theorem indefiniteOverlap_minres_end_to_end :
    (IsPrimalSelfAdjoint indefiniteSymmOp3 ∧
      Function.Bijective indefiniteSymmOp3 ∧ ¬ IsPrimalCoercive indefiniteSymmOp3) ∧
      Function.Bijective
        (precondOp poissonOverlapSubspaces indefiniteSymmOp3 poissonSgsPrecond) ∧
      (0 : ℝ) ∈ spectrum ℝ
        (extendedPrecondOp poissonOverlapSubspaces indefiniteSymmOp3 poissonSgsPrecond) ∧
      ∀ f : Module.Dual ℝ (EuclideanSpace ℝ (Fin 3)),
        (∃ s ≤ 3, ∃ wu ∈ (extendedPrecondOp poissonOverlapSubspaces indefiniteSymmOp3
            poissonSgsPrecond).krylovSubspace
              (poissonSgsPrecond (extendedRhs poissonOverlapSubspaces f)) s,
          extendedPrecondOp poissonOverlapSubspaces indefiniteSymmOp3 poissonSgsPrecond wu =
            poissonSgsPrecond (extendedRhs poissonOverlapSubspaces f) ∧
            indefiniteSymmOp3 (sumOp poissonOverlapSubspaces wu) = f) ∧
        ∀ s : ℕ,
          sumOp poissonOverlapSubspaces (extendedMinresIterate poissonOverlapSubspaces
              indefiniteSymmOp3 poissonSgsPrecond f s) =
            minresIterate poissonOverlapSubspaces indefiniteSymmOp3 poissonSgsPrecond f s ∧
          extendedOp poissonOverlapSubspaces indefiniteSymmOp3 (extendedMinresIterate
              poissonOverlapSubspaces indefiniteSymmOp3 poissonSgsPrecond f s) -
              extendedRhs poissonOverlapSubspaces f =
            (sumOp poissonOverlapSubspaces).dualMap (indefiniteSymmOp3
              (minresIterate poissonOverlapSubspaces indefiniteSymmOp3 poissonSgsPrecond f s) -
                f) ∧
          dualEnergyNorm poissonSgsPrecond (extendedOp poissonOverlapSubspaces indefiniteSymmOp3
              (extendedMinresIterate poissonOverlapSubspaces indefiniteSymmOp3 poissonSgsPrecond
                f s) - extendedRhs poissonOverlapSubspaces f) =
            dualEnergyNorm (inducedPrecond poissonOverlapSubspaces poissonSgsPrecond)
              (indefiniteSymmOp3
                (minresIterate poissonOverlapSubspaces indefiniteSymmOp3 poissonSgsPrecond f s) -
                  f) := by
  obtain ⟨hAsym, hAbij, hAnot⟩ := isPrimalSelfAdjoint_bijective_not_coercive_indefiniteSymmOp3
  have hB := poissonOverlap_sgs_end_to_end.1
  have hT := bijective_precondOp_of_bijective_and_isDualCoercive iSup_poissonOverlapSubspaces
    hAbij hB.2
  have h0_mem :=
    (zero_mem_spectrum_extendedPrecondOp_iff hT.1).mpr ker_sumOp_poissonOverlapSubspaces_ne_bot
  refine ⟨⟨hAsym, hAbij, hAnot⟩, hT, h0_mem, fun f ↦ ⟨?_, fun s ↦
    thm_krylov_iteration_minres iSup_poissonOverlapSubspaces hAbij hAsym hB.1 hB.2 f s⟩⟩
  obtain ⟨s, hs, wu, hwu_mem, hwu_eq, hSu_eq⟩ :=
    prop_krylov_convergence iSup_poissonOverlapSubspaces hT f
  rw [finrank_euclideanSpace_fin] at hs; exact ⟨s, hs, wu, hwu_mem, hwu_eq, hSu_eq⟩

/-! ### 4. Polar-Sector Overlapping Parametric Domains and Polar Parameterization -/

/-- Base parametric rectangle $\widehat{\Omega} = [1, 2] \times [\frac{\pi}{4}, \frac{3\pi}{4}]$
for the 2D polar-sector Isogeometric Analysis Poisson benchmark. -/
noncomputable def igaParamDomain0 : Set (ℝ × ℝ) :=
  Set.Icc 1 2 ×ˢ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)

/-- Angularly refined parametric subdomain
$\widehat{\Omega}_k^x = [1, \frac{3}{2}] \times [\frac{\pi}{4}, \frac{\pi}{4}(1 + 2^{-(k-1)})]$. -/
noncomputable def igaParamDomainX (k : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc 1 (3 / 2) ×ˢ Set.Icc (Real.pi / 4) ((Real.pi / 4) * (1 + 1 / (2 : ℝ) ^ (k - 1)))

/-- Radially refined parametric subdomain
$\widehat{\Omega}_k^y = [1, 1 + 2^{-k}] \times [\frac{\pi}{4}, \frac{5\pi}{8}]$. -/
noncomputable def igaParamDomainY (k : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc 1 (1 + 1 / (2 : ℝ) ^ k) ×ˢ Set.Icc (Real.pi / 4) (5 * Real.pi / 8)

/-- Polar parameterization $F(\rho, \theta) = (\rho \cos \theta, \rho \sin \theta)$ mapping
$(\rho, \theta) \in \mathbb{R}^2$ into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def igaPolarMap (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]

@[simp, grind =] theorem igaPolarMap_apply_zero (p : ℝ × ℝ) :
    igaPolarMap p 0 = p.1 * Real.cos p.2 := rfl

@[simp, grind =] theorem igaPolarMap_apply_one (p : ℝ × ℝ) :
    igaPolarMap p 1 = p.1 * Real.sin p.2 := rfl

/-- For every level $k \ge 1$, the angularly refined parametric patch $\widehat{\Omega}_k^x$ is
contained in the base parametric domain $\widehat{\Omega}$. -/
theorem igaParamDomainX_subset {k : ℕ} (hk : 1 ≤ k) : igaParamDomainX k ⊆ igaParamDomain0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine Set.prod_mono (Set.Icc_subset_Icc le_rfl (by norm_num)) (Set.Icc_subset_Icc le_rfl ?_)
  have hdiv : 1 / (2 : ℝ) ^ m ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  rw [Nat.add_sub_cancel_left]; nlinarith [Real.pi_pos]

/-- For every level $k \ge 1$, the radially refined parametric patch $\widehat{\Omega}_k^y$ is
contained in the base parametric domain $\widehat{\Omega}$. -/
theorem igaParamDomainY_subset {k : ℕ} (hk : 1 ≤ k) : igaParamDomainY k ⊆ igaParamDomain0 := by
  refine Set.prod_mono (Set.Icc_subset_Icc le_rfl ?_)
    (Set.Icc_subset_Icc le_rfl (by linarith [Real.pi_pos]))
  have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith [div_le_div_of_nonneg_left zero_le_one zero_lt_two (by simpa using hpow)]

/-- For every refinement level $k \ge 1$, the open interiors of $\widehat{\Omega}$,
$\widehat{\Omega}_k^x$, and $\widehat{\Omega}_k^y$ share a nonempty common overlap. -/
theorem igaParamDomains_interior_overlap_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (interior igaParamDomain0 ∩ interior (igaParamDomainX k) ∩
      interior (igaParamDomainY k)).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  let r₀ : ℝ := 1 + 1 / (2 : ℝ) ^ (m + 2)
  let θ₀ : ℝ := (Real.pi / 4) * (1 + 1 / (2 : ℝ) ^ (m + 1))
  refine ⟨(r₀, θ₀), ?_⟩
  simp only [igaParamDomain0, igaParamDomainX, igaParamDomainY, Nat.add_sub_cancel_left,
    interior_prod_eq, interior_Icc]
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hr_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 2) := by positivity
  have hr_lt : 1 / (2 : ℝ) ^ (m + 2) < 1 / (2 : ℝ) ^ (1 + m) :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hr_le : 1 / (2 : ℝ) ^ (m + 2) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by rw [pow_add]; norm_num; linarith)
  have hθ_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) := by positivity
  have hθ_lt : 1 / (2 : ℝ) ^ (m + 1) < 1 / (2 : ℝ) ^ m :=
    one_div_lt_one_div_of_lt h2m_pos (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self m))
  have hθ_le : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one zero_lt_two (by rw [pow_succ]; linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨⟨⟨⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩,
    ⟨by dsimp [θ₀]; nlinarith, by dsimp [θ₀]; nlinarith⟩⟩,
    ⟨⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩,
    ⟨by dsimp [θ₀]; nlinarith, by dsimp [θ₀]; nlinarith⟩⟩⟩,
    ⟨⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩,
    ⟨by dsimp [θ₀]; nlinarith, by dsimp [θ₀]; nlinarith⟩⟩⟩

/-- For the 5-patch two-level configuration ($\widehat{\Omega}$, $\widehat{\Omega}_1^x$,
$\widehat{\Omega}_2^x$, $\widehat{\Omega}_1^y$, $\widehat{\Omega}_2^y$), the five open interiors
have nonempty common intersection, witnessed by $(\frac{9}{8}, \frac{5\pi}{16})$. -/
theorem igaParamDomains_fivePatch_interior_overlap_nonempty :
    (interior igaParamDomain0 ∩ interior (igaParamDomainX 1) ∩ interior (igaParamDomainX 2) ∩
      interior (igaParamDomainY 1) ∩ interior (igaParamDomainY 2)).Nonempty := by
  refine ⟨(9 / 8, 5 * Real.pi / 16), ?_⟩
  simp only [igaParamDomain0, igaParamDomainX, igaParamDomainY, interior_prod_eq, interior_Icc,
    Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo]
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by norm_num; linarith⟩⟩
  · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by norm_num; linarith⟩⟩
  · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩

/-- Euclidean norm recovery $\|F(\rho, \theta)\| = \rho$ for $\rho \ge 0$. -/
theorem norm_igaPolarMap_of_nonneg {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ‖igaPolarMap p‖ = p.1 := by
  have hsq : ‖igaPolarMap p‖ ^ 2 = p.1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, igaPolarMap_apply_zero,
      igaPolarMap_apply_one]
    calc
      (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  calc
    ‖igaPolarMap p‖ = Real.sqrt (‖igaPolarMap p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (p.1 ^ 2) := by rw [hsq]
    _ = p.1 := Real.sqrt_sq hp

/-- Global injectivity of the polar parameterization $F(\rho, \theta) =
(\rho \cos \theta, \rho \sin \theta)$ on $\widehat{\Omega} = [1, 2] \times [\frac{\pi}{4},
\frac{3\pi}{4}]$. -/
theorem injOn_igaPolarMap : Set.InjOn igaPolarMap igaParamDomain0 := by
  intro p hp q hq heq
  have hp1_pos : 0 < p.1 := by linarith [hp.1.1]
  have hr : p.1 = q.1 := by
    rw [← norm_igaPolarMap_of_nonneg hp1_pos.le,
      ← norm_igaPolarMap_of_nonneg (by linarith [hq.1.1]), heq]
  have hcos : Real.cos p.2 = Real.cos q.2 := by
    have h0 : igaPolarMap p 0 = igaPolarMap q 0 := congr_arg (fun x ↦ x 0) heq
    rw [igaPolarMap_apply_zero, igaPolarMap_apply_zero, ← hr] at h0
    exact mul_left_cancel₀ hp1_pos.ne' h0
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  exact Prod.ext hr (Real.injOn_cos ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩ hcos)

/-! ### 5. Componentwise Fréchet Derivatives and Polar Jacobian Determinant -/

/-- First-component Fréchet derivative of $F(\rho, \theta) = (\rho \cos \theta, \rho \sin \theta)$:
$D(F_0)(\rho, \theta) = \cos \theta \, d\rho + (-\rho \sin \theta) \, d\theta$. -/
theorem hasFDerivAt_igaPolarMap_zero (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ igaPolarMap q 0)
      (Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).fun_mul
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).cos)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]; ring

/-- Second-component Fréchet derivative of $F(\rho, \theta) = (\rho \cos \theta, \rho \sin \theta)$:
$D(F_1)(\rho, \theta) = \sin \theta \, d\rho + (\rho \cos \theta) \, d\theta$. -/
theorem hasFDerivAt_igaPolarMap_one (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ igaPolarMap q 1)
      (Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).fun_mul
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sin)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]; ring

/-- Analytical $2 \times 2$ Jacobian determinant
$(\partial_\rho F_0)(\partial_\theta F_1) - (\partial_\theta F_0)(\partial_\rho F_1)$ of the polar
parameterization $F(\rho, \theta) = (\rho \cos \theta, \rho \sin \theta)$. -/
noncomputable def igaPolarJacobianDet (p : ℝ × ℝ) : ℝ :=
  (Real.cos p.2) * (p.1 * Real.cos p.2) - (-p.1 * Real.sin p.2) * (Real.sin p.2)

theorem igaPolarJacobianDet_def (p : ℝ × ℝ) :
    igaPolarJacobianDet p =
      (Real.cos p.2) * (p.1 * Real.cos p.2) - (-p.1 * Real.sin p.2) * (Real.sin p.2) := rfl

/-- Exact evaluation of `igaPolarJacobianDet` from the Fréchet derivatives `fderiv ℝ (F · 0) p` and
`fderiv ℝ (F · 1) p` applied to the standard basis of $\mathbb{R} \times \mathbb{R}$. -/
theorem igaPolarJacobianDet_eq_fderiv_det (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ igaPolarMap q 0) p (1, 0) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ igaPolarMap q 1) p (0, 1) -
      fderiv ℝ (fun q : ℝ × ℝ ↦ igaPolarMap q 0) p (0, 1) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ igaPolarMap q 1) p (1, 0) =
      igaPolarJacobianDet p := by
  rw [(hasFDerivAt_igaPolarMap_zero p).fderiv, (hasFDerivAt_igaPolarMap_one p).fderiv,
    igaPolarJacobianDet_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]; ring

/-- Pythagorean simplification $\det DF(\rho, \theta) = \rho$ of the polar Jacobian determinant. -/
@[simp, grind =] theorem igaPolarJacobianDet_eq_fst (p : ℝ × ℝ) : igaPolarJacobianDet p = p.1 := by
  calc
    igaPolarJacobianDet p = p.1 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by
      rw [igaPolarJacobianDet_def]; ring
    _ = p.1 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Uniform positivity lower bound $\det DF(\rho, \theta) \ge 1$ across the entire parametric
domain $\widehat{\Omega} = [1, 2] \times [\frac{\pi}{4}, \frac{3\pi}{4}]$. -/
theorem one_le_igaPolarJacobianDet {p : ℝ × ℝ} (hp : p ∈ igaParamDomain0) :
    1 ≤ igaPolarJacobianDet p := by
  rw [igaPolarJacobianDet_eq_fst]; exact hp.1.1

end Papers.arxiv_2408_17273
