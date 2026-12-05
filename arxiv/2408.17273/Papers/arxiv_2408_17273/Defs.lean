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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Abstract Overlapping-Subspace Setting, Extended Singular Systems, and Operator Intertwining

Formalizes the abstract overlapping-subspace framework of Andrea Bressan, Massimiliano Martinelli,
and Giancarlo Sangalli, *Overlapping subspaces and singular systems with application to
Isogeometric Analysis* (`arXiv:2408.17273v1`, `DD28_arXiv.tex`),
covering Section 1 (generating systems), Section 2 (extended product space, sum operator, extended
singular problem, and equivalence theorem), and the preconditioned operator intertwining and
self-adjointness/coercivity foundations of Section 3.

## Main declarations

* `Papers.arxiv_2408_17273.ExtendedSpace`: $\ell^2$-product space
  $\underline{V} = \prod_{i \in \iota} V_i$ modelled on `PiLp 2`.
* `Papers.arxiv_2408_17273.subspaceEmbed`, `Papers.arxiv_2408_17273.subspaceProj`,
  `Papers.arxiv_2408_17273.sumOp`: coordinate inclusion $V_i \to \underline{V}$, coordinate
  projection $\underline{V} \to V_i$, and sum operator $S(v_i)_i = \sum_i v_i \in V$.
* `Papers.arxiv_2408_17273.extendedBasis`, `Papers.arxiv_2408_17273.generatingFamily`:
  canonical disjoint-union basis $\underline{\Phi} = \coprod_i \Phi_i$ of $\underline{V}$ and its
  image spanning $V$.
* `Papers.arxiv_2408_17273.extendedDualEquiv`: canonical identification
  $\underline{V}^* \simeq \prod_i V_i^*$ mapping $S^* f$ to $(f|_{V_i})_i$.
* `Papers.arxiv_2408_17273.extendedOp`, `Papers.arxiv_2408_17273.extendedRhs`: extended
  pull-back operator $\underline{A} = S^* A S$ and right-hand side $\underline{f} = S^* f$.
* `Papers.arxiv_2408_17273.ker_extendedOp_eq_ker_sumOp`,
  `Papers.arxiv_2408_17273.apply_eq_iff_image_extendedSolSet`,
  `Papers.arxiv_2408_17273.thm_system_equivalent`: kernel equality $\ker \underline{A} = \ker S$
  and solution-set equivalence $A u = f \iff S(\{\underline{u} \mid \underline{A}\underline{u} =
  \underline{f}\}) = \{u\}$.
* `Papers.arxiv_2408_17273.inducedPrecond`, `Papers.arxiv_2408_17273.precondOp`,
  `Papers.arxiv_2408_17273.extendedPrecondOp`,
  `Papers.arxiv_2408_17273.precondOp_comp_sumOp`,
  `Papers.arxiv_2408_17273.krylovSubspace_precondOp_eq_map`: induced preconditioner
  $B = S \underline{B} S^*$, preconditioned operators $T = B A$ and
  $\underline{T} = \underline{B}\underline{A}$, commuting diagram $T S = S \underline{T}$, and
  Krylov subspace correspondence $K_s(T, B f) = S(K_s(\underline{T}, \underline{B}\underline{f}))$.
* `Papers.arxiv_2408_17273.IsPrimalSelfAdjoint`, `Papers.arxiv_2408_17273.IsPrimalCoercive`,
  `Papers.arxiv_2408_17273.IsDualSelfAdjoint`, `Papers.arxiv_2408_17273.IsDualCoercive`:
  self-adjointness and coercivity predicates with pull-back/push-forward inheritance and
  finite-dimensional bijectivity.

## Source correspondence

* `DD28_arXiv.tex` (`arXiv:2408.17273v1`):
  * Section 1 (`\label{eq:V}`, lines 145–166):
    `extendedBasis`, `generatingFamily`, `span_range_generatingFamily`,
    `linearIndependent_generatingFamily_iff`.
  * Section 2 (`\label{eq:product-space}`, Theorem 1 `\label{thm:system-equivalent}`, lines
    218–278):
    `ExtendedSpace`, `norm_extendedSpace`, `norm_sq_extendedSpace`, `sumOp`,
    `surjective_sumOp_iff`, `injective_dualMap_sumOp`, `extendedDualEquiv`,
    `extendedDualEquiv_dualMap_sumOp`, `extendedOp`, `extendedRhs`,
    `extendedDualEquiv_extendedOp`, `ker_extendedOp_eq_ker_sumOp`,
    `extendedOp_eq_extendedRhs_iff`, `apply_eq_iff_image_extendedSolSet`,
    `thm_system_equivalent`.
  * Section 3 (`\label{eq:defn-B-from-wB}`, lines 290–325, 360–370, 400–409):
    `inducedPrecond`, `precondOp`, `extendedPrecondOp`, `precondOp_comp_sumOp`,
    `pow_precondOp_comp_sumOp`, `pow_precondOp_inducedPrecond_apply`,
    `krylovSubspace_precondOp_eq_map`, `IsPrimalSelfAdjoint`, `IsPrimalCoercive`,
    `IsDualSelfAdjoint`, `IsDualCoercive`, `isPrimalSelfAdjoint_extendedOp`,
    `isDualSelfAdjoint_inducedPrecond`, `isDualCoercive_inducedPrecond`,
    `bijective_of_isPrimalCoercive`, `bijective_of_isDualCoercive`,
    `bijective_precondOp_of_bijective_and_isDualCoercive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_17273

open scoped InnerProductSpace

/-! ### 1. Extended Product Space and Coordinate Embeddings / Projections -/

section ProductCoordinates

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The extended product space $\underline{V} = \prod_{i \in \iota} V_i$ associated with a family
of subspaces $V_i \le V$, modelled on `PiLp 2` so that inner-product instances endow it with the
Euclidean product norm $\|\underline{v}\|_{\underline{V}} = (\sum_i \|v_i\|_V^2)^{1/2}$. -/
abbrev ExtendedSpace (V_i : ι → Submodule ℝ V) : Type _ :=
  PiLp 2 (fun i : ι ↦ ↥(V_i i))

/-- Canonical linear embedding of the $i$-th subspace $V_i$ into the $i$-th factor of the extended
space $\underline{V} = \prod_{j \in \iota} V_j$. -/
noncomputable def subspaceEmbed (V_i : ι → Submodule ℝ V) (i : ι) :
    ↥(V_i i) →ₗ[ℝ] ExtendedSpace V_i := by
  classical
  exact (WithLp.linearEquiv 2 ℝ (∀ j : ι, ↥(V_i j))).symm.toLinearMap ∘ₗ
    LinearMap.single ℝ (fun j : ι ↦ ↥(V_i j)) i

/-- Coordinate projection $\underline{V} \to V_i$ as an $\mathbb{R}$-linear map. -/
def subspaceProj (V_i : ι → Submodule ℝ V) (i : ι) :
    ExtendedSpace V_i →ₗ[ℝ] ↥(V_i i) :=
  LinearMap.proj i ∘ₗ (WithLp.linearEquiv 2 ℝ (∀ j : ι, ↥(V_i j))).toLinearMap

@[simp, grind =]
theorem subspaceProj_apply (V_i : ι → Submodule ℝ V) (i : ι) (wv : ExtendedSpace V_i) :
    subspaceProj V_i i wv = wv i :=
  rfl

/-- Evaluating `subspaceEmbed V_i i v` at index `i` recovers `v`. -/
@[simp, grind =]
theorem subspaceEmbed_apply_same (V_i : ι → Submodule ℝ V) (i : ι) (v : ↥(V_i i)) :
    subspaceEmbed V_i i v i = v := by
  classical
  simp [subspaceEmbed]

/-- Evaluating `subspaceEmbed V_i i v` at an index `j ≠ i` yields `0`. -/
theorem subspaceEmbed_apply_ne (V_i : ι → Submodule ℝ V) {i j : ι} (hij : j ≠ i) (v : ↥(V_i i)) :
    subspaceEmbed V_i i v j = 0 := by
  classical
  simpa [subspaceEmbed] using Pi.single_eq_of_ne (M := fun k : ι ↦ ↥(V_i k)) hij v

@[simp, grind =]
theorem subspaceProj_comp_subspaceEmbed_same (V_i : ι → Submodule ℝ V) (i : ι) :
    subspaceProj V_i i ∘ₗ subspaceEmbed V_i i = LinearMap.id := by
  ext v; simp

theorem subspaceProj_comp_subspaceEmbed_ne (V_i : ι → Submodule ℝ V) {i j : ι} (hij : j ≠ i) :
    subspaceProj V_i j ∘ₗ subspaceEmbed V_i i = 0 := by
  apply LinearMap.ext
  intro v
  exact subspaceEmbed_apply_ne V_i hij v

end ProductCoordinates

/-! ### 2. Sum Operator, Disjoint-Union Basis, and Generating System -/

section SumAndBasis

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- Every element of `ExtendedSpace V_i` decomposes as the finite sum of its coordinate
embeddings. -/
theorem sum_subspaceEmbed_apply (V_i : ι → Submodule ℝ V) (wv : ExtendedSpace V_i) :
    ∑ i : ι, subspaceEmbed V_i i (wv i) = wv := by
  apply WithLp.ofLp_injective 2
  funext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · exact subspaceEmbed_apply_same V_i j (wv j)
  · intro i _ hij
    exact subspaceEmbed_apply_ne V_i hij.symm (wv i)
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- The sum operator $S : \underline{V} \to V$ sending $(v_i)_{i \in \iota}$ to
$\sum_{i \in \iota} v_i \in V$. -/
def sumOp (V_i : ι → Submodule ℝ V) : ExtendedSpace V_i →ₗ[ℝ] V :=
  ∑ i : ι, (V_i i).subtype ∘ₗ subspaceProj V_i i

/-- Definitional expansion of `sumOp`. -/
theorem sumOp_def (V_i : ι → Submodule ℝ V) :
    sumOp V_i = ∑ i : ι, (V_i i).subtype ∘ₗ subspaceProj V_i i :=
  rfl

/-- Coordinate-sum evaluation formula for `sumOp`. -/
theorem sumOp_apply (V_i : ι → Submodule ℝ V) (wv : ExtendedSpace V_i) :
    sumOp V_i wv = ∑ i : ι, (wv i : V) := by
  simp [sumOp_def]

/-- Restricting the sum operator $S$ to the $i$-th embedded subspace $V_i$ yields the subspace
inclusion $V_i \hookrightarrow V$. -/
@[simp, grind =]
theorem sumOp_subspaceEmbed (V_i : ι → Submodule ℝ V) (i : ι) (v : ↥(V_i i)) :
    sumOp V_i (subspaceEmbed V_i i v) = (v : V) := by
  rw [sumOp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [subspaceEmbed_apply_ne V_i hji, ZeroMemClass.coe_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

@[simp, grind =]
theorem sumOp_comp_subspaceEmbed (V_i : ι → Submodule ℝ V) (i : ι) :
    sumOp V_i ∘ₗ subspaceEmbed V_i i = (V_i i).subtype := by
  ext v; simp

/-- The range of the sum operator $S : \underline{V} \to V$ equals the subspace sum
$\bigsqcup_{i \in \iota} V_i$. -/
theorem range_sumOp (V_i : ι → Submodule ℝ V) :
    LinearMap.range (sumOp V_i) = ⨆ i : ι, V_i i := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨wv, rfl⟩
    rw [sumOp_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (wv i).2
  · refine iSup_le fun i v hv ↦ ?_
    exact ⟨subspaceEmbed V_i i ⟨v, hv⟩, sumOp_subspaceEmbed V_i i ⟨v, hv⟩⟩

/-- The sum operator $S : \underline{V} \to V$ is surjective if and only if
$V = \sum_{i \in \iota} V_i$ (`⨆ i, V_i i = ⊤`). -/
theorem surjective_sumOp_iff (V_i : ι → Submodule ℝ V) :
    Function.Surjective (sumOp V_i) ↔ (⨆ i : ι, V_i i) = ⊤ := by
  rw [← LinearMap.range_eq_top, range_sumOp]

/-- When $V = \sum_{i \in \iota} V_i$, the dual adjoint
$S^* : V^* \to \underline{V}^*$ (`(sumOp V_i).dualMap`) is injective. -/
theorem injective_dualMap_sumOp {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤) :
    Function.Injective (sumOp V_i).dualMap :=
  LinearMap.dualMap_injective_of_surjective ((surjective_sumOp_iff V_i).mpr hV)

end SumAndBasis

section DisjointUnionBasis

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Canonical basis $\underline{\Phi} = \coprod_{i \in \iota} \Phi_i$ of the extended product space
$\underline{V}$ formed from bases $\Phi_i$ of each subspace $V_i$. -/
noncomputable def extendedBasis {V_i : ι → Submodule ℝ V} {κ : ι → Type*} [Finite ι]
    (Φ : ∀ i : ι, Module.Basis (κ i) ℝ ↥(V_i i)) :
    Module.Basis (Σ i : ι, κ i) ℝ (ExtendedSpace V_i) :=
  let _ : Fintype ι := Fintype.ofFinite ι
  (Pi.basis Φ).map (WithLp.linearEquiv 2 ℝ (∀ i : ι, ↥(V_i i))).symm

/-- Evaluating `extendedBasis Φ` on a pair `⟨i, k⟩` embeds `Φ i k` into the `i`-th coordinate of
`ExtendedSpace V_i`. -/
@[simp, grind =]
theorem extendedBasis_apply {V_i : ι → Submodule ℝ V} {κ : ι → Type*} [Finite ι]
    (Φ : ∀ i : ι, Module.Basis (κ i) ℝ ↥(V_i i)) (p : Σ i : ι, κ i) :
    extendedBasis Φ p = subspaceEmbed V_i p.1 (Φ p.1 p.2) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  apply WithLp.ofLp_injective 2
  funext j
  by_cases hj : j = p.1
  · subst hj
    simp [extendedBasis, Pi.basis_apply]
  · rw [subspaceEmbed_apply_ne V_i hj]
    simp [extendedBasis, Pi.basis_apply, Pi.single_eq_of_ne hj]

end DisjointUnionBasis

section GeneratingSystem

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- The disjoint-union generating family in $V$ indexed by $\coprod_{i \in \iota} \kappa_i$,
obtained by pushing `extendedBasis Φ` forward along the sum operator $S$. -/
noncomputable def generatingFamily {V_i : ι → Submodule ℝ V} {κ : ι → Type*}
    (Φ : ∀ i : ι, Module.Basis (κ i) ℝ ↥(V_i i)) : (Σ i : ι, κ i) → V :=
  fun p ↦ sumOp V_i (extendedBasis Φ p)

/-- Definitional expansion of `generatingFamily`. -/
theorem generatingFamily_def {V_i : ι → Submodule ℝ V} {κ : ι → Type*}
    (Φ : ∀ i : ι, Module.Basis (κ i) ℝ ↥(V_i i)) (p : Σ i : ι, κ i) :
    generatingFamily Φ p = sumOp V_i (extendedBasis Φ p) :=
  rfl

@[simp, grind =]
theorem generatingFamily_apply {V_i : ι → Submodule ℝ V} {κ : ι → Type*}
    (Φ : ∀ i : ι, Module.Basis (κ i) ℝ ↥(V_i i)) (p : Σ i : ι, κ i) :
    generatingFamily Φ p = (Φ p.1 p.2 : V) := by
  simp [generatingFamily_def]

/-- When $V = \sum_{i \in \iota} V_i$, the disjoint-union family `generatingFamily Φ` spans $V$. -/
theorem span_range_generatingFamily {V_i : ι → Submodule ℝ V} {κ : ι → Type*}
    (Φ : ∀ i : ι, Module.Basis (κ i) ℝ ↥(V_i i)) (hV : (⨆ i : ι, V_i i) = ⊤) :
    Submodule.span ℝ (Set.range (generatingFamily Φ)) = ⊤ := by
  have hcomp : generatingFamily Φ = sumOp V_i ∘ ⇑(extendedBasis Φ) := rfl
  rw [hcomp, Set.range_comp, ← Submodule.map_span, (extendedBasis Φ).span_eq,
    Submodule.map_top, range_sumOp, hV]

/-- The disjoint-union generating family `generatingFamily Φ` is linearly independent if and only
if $\ker S = \bot$ (i.e. the sum $\sum_i V_i$ is direct). -/
theorem linearIndependent_generatingFamily_iff {V_i : ι → Submodule ℝ V} {κ : ι → Type*}
    (Φ : ∀ i : ι, Module.Basis (κ i) ℝ ↥(V_i i)) :
    LinearIndependent ℝ (generatingFamily Φ) ↔ LinearMap.ker (sumOp V_i) = ⊥ := by
  rw [linearIndependent_iff', Submodule.eq_bot_iff]
  refine ⟨fun hli wv hwv ↦ ?_, fun hker s g hsum p hp ↦ ?_⟩
  · set c := (extendedBasis Φ).repr wv
    have hrepr : ∑ p ∈ c.support, c p • extendedBasis Φ p = wv :=
      (extendedBasis Φ).linearCombination_repr wv
    have hsum0 : ∑ p ∈ c.support, c p • generatingFamily Φ p = 0 := by
      have hmap :
          ∑ p ∈ c.support, c p • generatingFamily Φ p =
            sumOp V_i (∑ p ∈ c.support, c p • extendedBasis Φ p) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, generatingFamily_def]
      rw [hmap, hrepr, LinearMap.mem_ker.mp hwv]
    have hc0 : c = 0 := by
      ext p
      by_cases hp : p ∈ c.support
      · exact hli c.support c hsum0 p hp
      · exact Finsupp.notMem_support_iff.mp hp
    exact (extendedBasis Φ).repr.injective (by simpa [c] using hc0)
  · have hw0 : ∑ q ∈ s, g q • extendedBasis Φ q ∈ LinearMap.ker (sumOp V_i) := by
      rw [LinearMap.mem_ker, map_sum]
      have hcongr :
          (∑ q ∈ s, sumOp V_i (g q • extendedBasis Φ q)) =
            ∑ q ∈ s, g q • generatingFamily Φ q :=
        Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, generatingFamily_def]
      rw [hcongr, hsum]
    have hzero : ∑ q ∈ s, g q • extendedBasis Φ q = 0 := hker _ hw0
    exact linearIndependent_iff'.mp (extendedBasis Φ).linearIndependent s g hzero p hp

/-! ### 3. Dual Identification $\underline{V}^* \simeq \prod_i V_i^*$ and Extended Problem -/

/-- Canonical $\mathbb{R}$-linear isomorphism $\underline{V}^* \simeq \prod_{i \in \iota} V_i^*$
restricting a linear functional on `ExtendedSpace V_i` to each coordinate subspace $V_i$. -/
noncomputable def extendedDualEquiv (V_i : ι → Submodule ℝ V) :
    Module.Dual ℝ (ExtendedSpace V_i) ≃ₗ[ℝ] ∀ i : ι, Module.Dual ℝ ↥(V_i i) where
  toFun wg i := wg ∘ₗ subspaceEmbed V_i i
  invFun g := ∑ i : ι, (g i) ∘ₗ subspaceProj V_i i
  left_inv wg := by
    ext wv
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, subspaceProj_apply]
    rw [← map_sum, sum_subspaceEmbed_apply]
  right_inv g := by
    ext i v
    simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [subspaceEmbed_apply_ne V_i hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  map_add' _ _ := by ext i v; simp
  map_smul' _ _ := by ext i v; simp

@[simp, grind =]
theorem extendedDualEquiv_apply (V_i : ι → Submodule ℝ V)
    (wg : Module.Dual ℝ (ExtendedSpace V_i)) (i : ι) (v : ↥(V_i i)) :
    extendedDualEquiv V_i wg i v = wg (subspaceEmbed V_i i v) :=
  rfl

@[simp, grind =]
theorem extendedDualEquiv_symm_apply (V_i : ι → Submodule ℝ V)
    (g : ∀ i : ι, Module.Dual ℝ ↥(V_i i)) (wv : ExtendedSpace V_i) :
    (extendedDualEquiv V_i).symm g wv = ∑ i : ι, g i (wv i) := by
  simp [extendedDualEquiv]

/-- Under $\underline{V}^* \simeq \prod_i V_i^*$, the adjoint $S^* f$ sends $f \in V^*$ to the
tuple $(f|_{V_i})_{i \in \iota}$ of restrictions of $f$ to each subspace $V_i$. -/
@[simp, grind =]
theorem extendedDualEquiv_dualMap_sumOp (V_i : ι → Submodule ℝ V) (f : Module.Dual ℝ V) (i : ι) :
    extendedDualEquiv V_i ((sumOp V_i).dualMap f) i = f.domRestrict (V_i i) := by
  ext v
  simp

/-- The extended pull-back operator $\underline{A} = S^* A S : \underline{V} \to \underline{V}^*$
associated with $A : V \to V^*$. -/
def extendedOp (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V) :
    ExtendedSpace V_i →ₗ[ℝ] Module.Dual ℝ (ExtendedSpace V_i) :=
  (sumOp V_i).dualMap ∘ₗ A ∘ₗ sumOp V_i

/-- Definitional expansion of `extendedOp`. -/
theorem extendedOp_def (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V) :
    extendedOp V_i A = (sumOp V_i).dualMap ∘ₗ A ∘ₗ sumOp V_i :=
  rfl

@[simp, grind =]
theorem extendedOp_apply_apply (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wu wv : ExtendedSpace V_i) :
    extendedOp V_i A wu wv = A (sumOp V_i wu) (sumOp V_i wv) :=
  rfl

/-- The extended right-hand side $\underline{f} = S^* f \in \underline{V}^*$ associated with
$f \in V^*$. -/
def extendedRhs (V_i : ι → Submodule ℝ V) (f : Module.Dual ℝ V) :
    Module.Dual ℝ (ExtendedSpace V_i) :=
  (sumOp V_i).dualMap f

/-- Definitional expansion of `extendedRhs`. -/
theorem extendedRhs_def (V_i : ι → Submodule ℝ V) (f : Module.Dual ℝ V) :
    extendedRhs V_i f = (sumOp V_i).dualMap f :=
  rfl

@[simp, grind =]
theorem extendedRhs_apply (V_i : ι → Submodule ℝ V) (f : Module.Dual ℝ V)
    (wv : ExtendedSpace V_i) :
    extendedRhs V_i f wv = f (sumOp V_i wv) :=
  rfl

/-- Componentwise formula for $\underline{A}$: under $\underline{V}^* \simeq \prod_j V_j^*$, the
$j$-th component of $\underline{A}(u_i)_i$ is the restriction to $V_j$ of
$\sum_{i \in \iota} A u_i$. -/
theorem extendedDualEquiv_extendedOp (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wu : ExtendedSpace V_i) (j : ι) :
    extendedDualEquiv V_i (extendedOp V_i A wu) j =
      (∑ i : ι, A (wu i : V)).domRestrict (V_i j) := by
  ext v
  simp only [extendedDualEquiv_apply, extendedOp_apply_apply, sumOp_subspaceEmbed,
    LinearMap.domRestrict_apply]
  rw [sumOp_apply, map_sum, LinearMap.sum_apply]

/-! ### 4. Equivalence of Original and Extended Problems -/

/-- When $V = \sum_{i \in \iota} V_i$ and $A : V \to V^*$ is injective, the kernel of the extended
operator $\underline{A} = S^* A S$ coincides with $\ker S$. -/
theorem ker_extendedOp_eq_ker_sumOp {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤)
    {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : Function.Injective A) :
    LinearMap.ker (extendedOp V_i A) = LinearMap.ker (sumOp V_i) := by
  ext wu
  simp only [LinearMap.mem_ker, extendedOp_def, LinearMap.comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero, map_zero]⟩
  have hAS : A (sumOp V_i wu) = 0 :=
    (injective_dualMap_sumOp hV) (by simpa using h)
  exact hA (by simpa using hAS)

/-- When $V = \sum_{i \in \iota} V_i$, $\underline{u} \in \underline{V}$ solves the extended
problem $\underline{A}\underline{u} = \underline{f}$ if and only if $A (S \underline{u}) = f$. -/
theorem extendedOp_eq_extendedRhs_iff {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤)
    (A : V →ₗ[ℝ] Module.Dual ℝ V) (f : Module.Dual ℝ V) (wu : ExtendedSpace V_i) :
    extendedOp V_i A wu = extendedRhs V_i f ↔ A (sumOp V_i wu) = f :=
  (injective_dualMap_sumOp hV).eq_iff

/-- When $V = \sum_{i \in \iota} V_i$ and $A : V \to V^*$ is bijective, $A u = f$ holds if and
only if the image under $S$ of the extended solution set
$\{\underline{u} \in \underline{V} \mid \underline{A}\underline{u} = \underline{f}\}$ equals the
singleton $\{u\}$. -/
theorem apply_eq_iff_image_extendedSolSet {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤)
    {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : Function.Bijective A) (u : V) (f : Module.Dual ℝ V) :
    A u = f ↔
      sumOp V_i '' {wu : ExtendedSpace V_i | extendedOp V_i A wu = extendedRhs V_i f} = {u} := by
  have hS : Function.Surjective (sumOp V_i) := (surjective_sumOp_iff V_i).mpr hV
  refine ⟨fun huf ↦ ?_, fun himg ↦ ?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨wu, hwu, rfl⟩
      rw [Set.mem_singleton_iff]
      have hAS : A (sumOp V_i wu) = f :=
        (extendedOp_eq_extendedRhs_iff hV A f wu).mp hwu
      exact hA.1 (hAS.trans huf.symm)
    · rintro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      obtain ⟨wu, hwu⟩ := hS w
      exact ⟨wu, (extendedOp_eq_extendedRhs_iff hV A f wu).mpr (hwu.symm ▸ huf), hwu⟩
  · have hmem : u ∈ sumOp V_i '' {wu | extendedOp V_i A wu = extendedRhs V_i f} := by
      rw [himg]; exact Set.mem_singleton u
    rcases hmem with ⟨wu, hwu, rfl⟩
    exact (extendedOp_eq_extendedRhs_iff hV A f wu).mp hwu

/-- Equivalence between $A u = f$ on $V$ and $\underline{A}\underline{u} = \underline{f}$ on
$\underline{V}$: when $V = \sum_{i \in \iota} V_i$ and $A : V \to V^*$ is an isomorphism,
$\ker \underline{A} = \ker S$ and $A u = f$ holds if and only if
$S(\{\underline{u} \in \underline{V} \mid \underline{A}\underline{u} = \underline{f}\}) = \{u\}$. -/
theorem thm_system_equivalent {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤)
    {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : Function.Bijective A) :
    LinearMap.ker (extendedOp V_i A) = LinearMap.ker (sumOp V_i) ∧
      ∀ (u : V) (f : Module.Dual ℝ V),
        A u = f ↔
          sumOp V_i '' {wu : ExtendedSpace V_i | extendedOp V_i A wu = extendedRhs V_i f} =
            {u} :=
  ⟨ker_extendedOp_eq_ker_sumOp hV hA.1, apply_eq_iff_image_extendedSolSet hV hA⟩

/-! ### 5. Preconditioners, Operator Intertwining, and Krylov Subspace Correspondence -/

/-- Left preconditioner $B = S \underline{B} S^* : V^* \to V$ on $V$ induced by a left
preconditioner $\underline{B} : \underline{V}^* \to \underline{V}$ on $\underline{V}$. -/
def inducedPrecond (V_i : ι → Submodule ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) :
    Module.Dual ℝ V →ₗ[ℝ] V :=
  sumOp V_i ∘ₗ wB ∘ₗ (sumOp V_i).dualMap

/-- Definitional expansion of `inducedPrecond`. -/
theorem inducedPrecond_def (V_i : ι → Submodule ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) :
    inducedPrecond V_i wB = sumOp V_i ∘ₗ wB ∘ₗ (sumOp V_i).dualMap :=
  rfl

@[simp, grind =]
theorem inducedPrecond_apply (V_i : ι → Submodule ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) (f : Module.Dual ℝ V) :
    inducedPrecond V_i wB f = sumOp V_i (wB (extendedRhs V_i f)) :=
  rfl

/-- Left-preconditioned operator $T = B A : V \to V$ for the original problem. -/
def precondOp (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) : Module.End ℝ V :=
  inducedPrecond V_i wB ∘ₗ A

/-- Definitional expansion of `precondOp`. -/
theorem precondOp_def (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) :
    precondOp V_i A wB = inducedPrecond V_i wB ∘ₗ A :=
  rfl

/-- Left-preconditioned operator $\underline{T} = \underline{B}\underline{A} :
\underline{V} \to \underline{V}$ for the extended problem. -/
def extendedPrecondOp (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) :
    Module.End ℝ (ExtendedSpace V_i) :=
  wB ∘ₗ extendedOp V_i A

/-- Definitional expansion of `extendedPrecondOp`. -/
theorem extendedPrecondOp_def (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) :
    extendedPrecondOp V_i A wB = wB ∘ₗ extendedOp V_i A :=
  rfl

/-- Intertwining identity $T S = S \underline{T}$ between the original and extended
left-preconditioned operators. -/
theorem precondOp_comp_sumOp (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) :
    precondOp V_i A wB ∘ₗ sumOp V_i = sumOp V_i ∘ₗ extendedPrecondOp V_i A wB := by
  ext wu
  rfl

@[simp, grind =]
theorem sumOp_extendedPrecondOp_apply (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) (wu : ExtendedSpace V_i) :
    sumOp V_i (extendedPrecondOp V_i A wB wu) = precondOp V_i A wB (sumOp V_i wu) :=
  rfl

/-- Power intertwining identity $T^s S = S \underline{T}^s$ for every $s \in \mathbb{N}$. -/
theorem pow_precondOp_comp_sumOp (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) (s : ℕ) :
    (precondOp V_i A wB ^ s) ∘ₗ sumOp V_i = sumOp V_i ∘ₗ (extendedPrecondOp V_i A wB ^ s) := by
  induction s with
  | zero => ext wu; rfl
  | succ s ih =>
    ext wu
    simp only [LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]
    have h := LinearMap.congr_fun ih wu
    simp only [LinearMap.comp_apply] at h
    rw [h, sumOp_extendedPrecondOp_apply]

/-- Right-hand side iterate identity $T^s B f = S (\underline{T}^s \underline{B} \underline{f})$
for all $s \in \mathbb{N}$ and $f \in V^*$. -/
theorem pow_precondOp_inducedPrecond_apply (V_i : ι → Submodule ℝ V)
    (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i)
    (s : ℕ) (f : Module.Dual ℝ V) :
    (precondOp V_i A wB ^ s) (inducedPrecond V_i wB f) =
      sumOp V_i ((extendedPrecondOp V_i A wB ^ s) (wB (extendedRhs V_i f))) := by
  have h := LinearMap.congr_fun (pow_precondOp_comp_sumOp V_i A wB s) (wB (extendedRhs V_i f))
  simpa [LinearMap.comp_apply] using h

/-- Exact Krylov subspace correspondence $K_s(T, B f) = S(K_s(\underline{T},
\underline{B}\underline{f}))$ for every step index $s \in \mathbb{N}$. -/
theorem krylovSubspace_precondOp_eq_map (V_i : ι → Submodule ℝ V)
    (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i)
    (f : Module.Dual ℝ V) (s : ℕ) :
    (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s =
      ((extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s).map
        (sumOp V_i) := by
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span,
    ← Set.image_comp]
  have hfun :
      (fun j : ℕ ↦ (precondOp V_i A wB ^ j) (inducedPrecond V_i wB f)) =
        sumOp V_i ∘ fun j : ℕ ↦ (extendedPrecondOp V_i A wB ^ j) (wB (extendedRhs V_i f)) :=
    funext fun j ↦ pow_precondOp_inducedPrecond_apply V_i A wB j f
  rw [hfun]

end GeneratingSystem

/-! ### 6. Hilbert-Space Product Norm and Self-Adjointness / Coercivity Predicates -/

section InnerProductNorm

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Euclidean product norm formula $\|\underline{v}\|_{\underline{V}} =
(\sum_{i \in \iota} \|v_i\|_V^2)^{1/2}$ on `ExtendedSpace V_i`. -/
theorem norm_extendedSpace (V_i : ι → Submodule ℝ V) (wv : ExtendedSpace V_i) :
    ‖wv‖ = Real.sqrt (∑ i : ι, ‖(wv i : V)‖ ^ 2) := by
  simpa using PiLp.norm_eq_of_L2 wv

/-- Squared Euclidean product norm formula $\|\underline{v}\|_{\underline{V}}^2 =
\sum_{i \in \iota} \|v_i\|_V^2$ on `ExtendedSpace V_i`. -/
theorem norm_sq_extendedSpace (V_i : ι → Submodule ℝ V) (wv : ExtendedSpace V_i) :
    ‖wv‖ ^ 2 = ∑ i : ι, ‖(wv i : V)‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun i : ι ↦ ↥(V_i i)) wv

/-- Inner-product decomposition $\langle \underline{u}, \underline{v} \rangle_{\underline{V}} =
\sum_{i \in \iota} \langle u_i, v_i \rangle_V$ on `ExtendedSpace V_i`. -/
theorem inner_extendedSpace (V_i : ι → Submodule ℝ V) (wu wv : ExtendedSpace V_i) :
    ⟪wu, wv⟫_ℝ = ∑ i : ι, ⟪(wu i : V), (wv i : V)⟫_ℝ :=
  rfl

end InnerProductNorm

section SelfAdjointCoercive

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Symmetry (self-adjointness with respect to canonical duality) of a primal-to-dual linear
operator $A : W \to W^*$: $\langle A v, w \rangle = \langle A w, v \rangle$ for all $v, w \in W$. -/
def IsPrimalSelfAdjoint (A : W →ₗ[ℝ] Module.Dual ℝ W) : Prop :=
  ∀ v w : W, A v w = A w v

theorem isPrimalSelfAdjoint_def (A : W →ₗ[ℝ] Module.Dual ℝ W) :
    IsPrimalSelfAdjoint A ↔ ∀ v w : W, A v w = A w v :=
  Iff.rfl

@[simp, grind =]
theorem isPrimalSelfAdjoint_iff (A : W →ₗ[ℝ] Module.Dual ℝ W) :
    IsPrimalSelfAdjoint A ↔ ∀ v w : W, A v w = A w v :=
  Iff.rfl

/-- Strict positivity (coercivity on finite-dimensional spaces) of a primal-to-dual linear
operator $A : W \to W^*$: $\langle A v, v \rangle > 0$ for every nonzero $v \in W$. -/
def IsPrimalCoercive (A : W →ₗ[ℝ] Module.Dual ℝ W) : Prop :=
  ∀ v : W, v ≠ 0 → 0 < A v v

theorem isPrimalCoercive_def (A : W →ₗ[ℝ] Module.Dual ℝ W) :
    IsPrimalCoercive A ↔ ∀ v : W, v ≠ 0 → 0 < A v v :=
  Iff.rfl

@[simp, grind =]
theorem isPrimalCoercive_iff (A : W →ₗ[ℝ] Module.Dual ℝ W) :
    IsPrimalCoercive A ↔ ∀ v : W, v ≠ 0 → 0 < A v v :=
  Iff.rfl

/-- Symmetry (self-adjointness with respect to canonical duality) of a dual-to-primal linear
operator $B : W^* \to W$: $\langle B g, h \rangle = \langle B h, g \rangle$ for all
$g, h \in W^*$. -/
def IsDualSelfAdjoint (B : Module.Dual ℝ W →ₗ[ℝ] W) : Prop :=
  ∀ g h : Module.Dual ℝ W, h (B g) = g (B h)

theorem isDualSelfAdjoint_def (B : Module.Dual ℝ W →ₗ[ℝ] W) :
    IsDualSelfAdjoint B ↔ ∀ g h : Module.Dual ℝ W, h (B g) = g (B h) :=
  Iff.rfl

@[simp, grind =]
theorem isDualSelfAdjoint_iff (B : Module.Dual ℝ W →ₗ[ℝ] W) :
    IsDualSelfAdjoint B ↔ ∀ g h : Module.Dual ℝ W, h (B g) = g (B h) :=
  Iff.rfl

/-- Strict positivity (coercivity on finite-dimensional dual spaces) of a dual-to-primal linear
operator $B : W^* \to W$: $\langle B g, g \rangle > 0$ for every nonzero $g \in W^*$. -/
def IsDualCoercive (B : Module.Dual ℝ W →ₗ[ℝ] W) : Prop :=
  ∀ g : Module.Dual ℝ W, g ≠ 0 → 0 < g (B g)

theorem isDualCoercive_def (B : Module.Dual ℝ W →ₗ[ℝ] W) :
    IsDualCoercive B ↔ ∀ g : Module.Dual ℝ W, g ≠ 0 → 0 < g (B g) :=
  Iff.rfl

@[simp, grind =]
theorem isDualCoercive_iff (B : Module.Dual ℝ W →ₗ[ℝ] W) :
    IsDualCoercive B ↔ ∀ g : Module.Dual ℝ W, g ≠ 0 → 0 < g (B g) :=
  Iff.rfl

theorem IsPrimalCoercive.apply_self_nonneg {A : W →ₗ[ℝ] Module.Dual ℝ W}
    (hA : IsPrimalCoercive A) (v : W) : 0 ≤ A v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hA v hv).le

theorem IsDualCoercive.apply_self_nonneg {B : Module.Dual ℝ W →ₗ[ℝ] W}
    (hB : IsDualCoercive B) (g : Module.Dual ℝ W) : 0 ≤ g (B g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (hB g hg).le

theorem IsPrimalCoercive.injective {A : W →ₗ[ℝ] Module.Dual ℝ W} (hA : IsPrimalCoercive A) :
    Function.Injective A := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hpos : 0 < A v v := hA v hv0
  rw [LinearMap.mem_ker.mp hv, LinearMap.zero_apply] at hpos
  exact lt_irrefl 0 hpos

theorem IsDualCoercive.injective {B : Module.Dual ℝ W →ₗ[ℝ] W} (hB : IsDualCoercive B) :
    Function.Injective B := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro g hg
  by_contra hg0
  have hpos : 0 < g (B g) := hB g hg0
  rw [LinearMap.mem_ker.mp hg, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- On a finite-dimensional real vector space $W$, any coercive primal-to-dual operator
$A : W \to W^*$ is bijective. -/
theorem bijective_of_isPrimalCoercive [FiniteDimensional ℝ W]
    {A : W →ₗ[ℝ] Module.Dual ℝ W} (hA : IsPrimalCoercive A) :
    Function.Bijective A := by
  classical
  have hfin : Module.finrank ℝ W = Module.finrank ℝ (Module.Dual ℝ W) :=
    (Module.Basis.ofVectorSpace ℝ W).toDualEquiv.finrank_eq
  exact ⟨hA.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hA.injective⟩

/-- On a finite-dimensional real vector space $W$, any coercive dual-to-primal operator
$B : W^* \to W$ is bijective. -/
theorem bijective_of_isDualCoercive [FiniteDimensional ℝ W]
    {B : Module.Dual ℝ W →ₗ[ℝ] W} (hB : IsDualCoercive B) :
    Function.Bijective B := by
  classical
  have hfin : Module.finrank ℝ (Module.Dual ℝ W) = Module.finrank ℝ W :=
    (Module.Basis.ofVectorSpace ℝ W).toDualEquiv.finrank_eq.symm
  exact ⟨hB.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hB.injective⟩

end SelfAdjointCoercive

section Inheritance

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- Self-adjointness of $A : V \to V^*$ transfers to the extended operator
$\underline{A} = S^* A S : \underline{V} \to \underline{V}^*$. -/
theorem isPrimalSelfAdjoint_extendedOp (V_i : ι → Submodule ℝ V)
    {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : IsPrimalSelfAdjoint A) :
    IsPrimalSelfAdjoint (extendedOp V_i A) := fun wu wv ↦
  hA (sumOp V_i wu) (sumOp V_i wv)

/-- Self-adjointness of $\underline{B} : \underline{V}^* \to \underline{V}$ transfers to the
induced preconditioner $B = S \underline{B} S^* : V^* \to V$. -/
theorem isDualSelfAdjoint_inducedPrecond (V_i : ι → Submodule ℝ V)
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hwB : IsDualSelfAdjoint wB) :
    IsDualSelfAdjoint (inducedPrecond V_i wB) := fun g h ↦
  hwB ((sumOp V_i).dualMap g) ((sumOp V_i).dualMap h)

/-- When $V = \sum_{i \in \iota} V_i$, coercivity of $\underline{B} : \underline{V}^* \to
\underline{V}$ transfers to $B = S \underline{B} S^* : V^* \to V$. -/
theorem isDualCoercive_inducedPrecond {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤)
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hwB : IsDualCoercive wB) :
    IsDualCoercive (inducedPrecond V_i wB) := fun g hg ↦ by
  have hSg : (sumOp V_i).dualMap g ≠ 0 := fun h0 ↦
    hg (injective_dualMap_sumOp hV (by simpa using h0))
  exact hwB ((sumOp V_i).dualMap g) hSg

/-- When $V = \sum_{i \in \iota} V_i$ is finite-dimensional, $A : V \to V^*$ is bijective, and
$\underline{B} : \underline{V}^* \to \underline{V}$ is coercive, the left-preconditioned operator
$T = B A : V \to V$ is bijective. -/
theorem bijective_precondOp_of_bijective_and_isDualCoercive [FiniteDimensional ℝ V]
    {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤)
    {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : Function.Bijective A)
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hwB : IsDualCoercive wB) :
    Function.Bijective (precondOp V_i A wB) :=
  (bijective_of_isDualCoercive (isDualCoercive_inducedPrecond hV hwB)).comp hA

end Inheritance

end Papers.arxiv_2408_17273
