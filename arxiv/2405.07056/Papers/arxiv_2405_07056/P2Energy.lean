module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.WeightedGroundState
public import Papers.arxiv_2405_07056.P2Laplacian
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Energy Functional and Unique Global Minimizer for the First $[p,2]$-Eigenpair

Formalizes Sections 4.1.1 and 4.2 (`Main.tex:963-1185`) of Deidda–Segala–Putti, *Graph
$p$-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy Functions*
(`arXiv:2405.07056`, `Main.tex`): constrained $[p,2]$-to-$(\mu,\nu)$
weighted Laplacian equivalence, edge spectral energy functional `lyapEdge` and `lyapEdgeEReal`,
unit-sphere supremum representation, strict convexity on `posFirstEigenEdgeDomain`, global Hölder
and weighted AM-GM lower bound, and `\label{Thm_p-2_Lyap_Minimizer}`.

## Main declarations

- **Constrained $[p,2]$ equivalence**: `inducedP2EdgeMeasure`,
  `isNonnegEdgeMeasure_inducedP2EdgeMeasure`,
  `isP2LaplacianEigenpair_iff_constrained_weightedLaplacian`.
- **Edge energy functional**: `lyapEdge`, `lyapEdgeEReal`,
  `inv_weightedEigenvalue_zero_eq_sSup`, `lyapEdge_eq_sSup_add_edgeMass`.
- **Convexity & strict convexity**: `posFirstEigenEdgeDomain`,
  `concaveOn_weightedEigenvalue_zero`, `convex_posFirstEigenEdgeDomain`,
  `convexOn_inv_weightedEigenvalue_zero`, `HasBoundaryEdge.nonempty_edgeSet`,
  `strictConvexOn_edgeMass`, `strictConvexOn_lyapEdge`.
- **Unique global minimizer**: `optP2EdgeMeasure`,
  `isWeightedLaplacianEigenpair_optP2EdgeMeasure`, `weightedEigenvalue_zero_optP2EdgeMeasure`,
  `lyapEdge_optP2EdgeMeasure`, `lyapEdge_ge_opt`, `isMinOn_lyapEdge_optP2EdgeMeasure`,
  `isMinOn_lyapEdgeEReal_optP2EdgeMeasure`, `thm_p2_lyap_minimizer`,
  `thm_p2_lyap_minimizer_on_posDomain`.

## Source correspondence

- `Main.tex:963-996`: `inducedP2EdgeMeasure`,
  `isP2LaplacianEigenpair_iff_constrained_weightedLaplacian`.
- `Main.tex:1018-1042`: `lyapEdge`, `lyapEdgeEReal`, `inv_weightedEigenvalue_zero_eq_sSup`,
  `lyapEdge_eq_sSup_add_edgeMass`.
- `Main.tex:1050-1185`: `strictConvexOn_lyapEdge`,
  `optP2EdgeMeasure`, `lyapEdge_ge_opt`, `thm_p2_lyap_minimizer`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_07056

/-! ### 1. Constrained $[p,2]$-to-$(\mu,\nu)$ Weighted Laplacian Equivalence -/

section ConstrainedP2ToWeightedLaplacian
variable {V : Type*}

/-- Edge measure `μ(e) = |∇ f(e)|^{p - 2} / ‖f‖_{2,ν}^{p - 2}` induced by `f` in the constrained
weighted-Laplacian reformulation of the `[p,2]`-Laplacian eigenproblem (`Main.tex:989-994`). -/
noncomputable def inducedP2EdgeMeasure [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) (ν f : InternalNode B → ℝ) : G.edgeSet → ℝ :=
  fun e ↦ (edgeGradAbs G B ω f e) ^ (p - 2) / (weightedNodeNormSq B ν f) ^ ((p - 2) / 2)
lemma inducedP2EdgeMeasure_def [Fintype V] (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (p : ℝ) (ν f : InternalNode B → ℝ) : inducedP2EdgeMeasure G B ω p ν f =
      fun e ↦ (edgeGradAbs G B ω f e) ^ (p - 2) / (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) := by
  rfl
@[simp, grind =] lemma inducedP2EdgeMeasure_apply [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) (ν f : InternalNode B → ℝ) (e : G.edgeSet) :
    inducedP2EdgeMeasure G B ω p ν f e =
      (edgeGradAbs G B ω f e) ^ (p - 2) / (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) := by rfl

private lemma weightedLaplacian_smul_measure [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (c : ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ)
    (u : InternalNode B) :
    weightedLaplacian G B ω (c • μ) f u = c * weightedLaplacian G B ω μ f u := by
  rw [weightedLaplacian_def, weightedLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h <;> [simp only [Pi.smul_apply, smul_eq_mul]; skip] <;> ring

/-- For any nonnegative node weight `ν`, `inducedP2EdgeMeasure G B ω p ν f` is a nonnegative edge
measure (`Main.tex:989-994`). -/
theorem isNonnegEdgeMeasure_inducedP2EdgeMeasure [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    (f : InternalNode B → ℝ) : IsNonnegEdgeMeasure G (inducedP2EdgeMeasure G B ω p ν f) :=
  (isNonnegEdgeMeasure_iff G _).mpr fun e ↦
    div_nonneg (Real.rpow_nonneg (edgeGradAbs_nonneg G B ω f e) _)
      (Real.rpow_nonneg (weightedNodeNormSq_nonneg hν f) _)

/-- Pointwise relation between `weightedLaplacian` at `inducedP2EdgeMeasure` and `pLaplacian` for
symmetric edge weights `ω` (`Main.tex:981-994`). -/
theorem weightedLaplacian_inducedP2EdgeMeasure [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) (p : ℝ) (ν f : InternalNode B → ℝ)
    (u : InternalNode B) :
    weightedLaplacian G B ω (inducedP2EdgeMeasure G B ω p ν f) f u =
      pLaplacian G B ω p f u / (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) := by
  have heq : inducedP2EdgeMeasure G B ω p ν f =
      ((weightedNodeNormSq B ν f) ^ ((p - 2) / 2))⁻¹ • inducedEdgeMeasure G B ω p f := by
    ext e
    rw [inducedP2EdgeMeasure_apply, Pi.smul_apply, smul_eq_mul, inducedEdgeMeasure_def,
      div_eq_inv_mul]
  rw [heq, weightedLaplacian_smul_measure, ← pLaplacian_eq_weightedLaplacian_induced G B hω p f u,
    ← div_eq_inv_mul]

/-- **Section 4.1.1 Constrained Equivalence** (`Main.tex:977-995`): for symmetric edge weights `ω`,
`(lam, f)` is a `ν`-weighted `[p,2]`-Laplacian eigenpair if and only if `0 < ‖f‖_{2,ν}^2` and
`(lam, f)` is a `(μ, ν)`-weighted Laplacian eigenpair with `μ = inducedP2EdgeMeasure G B ω p ν f`.
-/
theorem isP2LaplacianEigenpair_iff_constrained_weightedLaplacian [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) (p : ℝ)
    (ν : InternalNode B → ℝ) (lam : ℝ) (f : InternalNode B → ℝ) :
    IsP2LaplacianEigenpair G B ω p ν lam f ↔
      0 < weightedNodeNormSq B ν f ∧ ∃ μ : G.edgeSet → ℝ,
        IsNonnegEdgeMeasure G μ ∧ IsWeightedLaplacianEigenpair G B ω μ ν lam f ∧
          μ = inducedP2EdgeMeasure G B ω p ν f := by
  refine ⟨fun hf ↦ ?_, fun ⟨hf_pos, μ, _, hwig, hμ_eq⟩ ↦ ?_⟩
  · have hS := hf.pos_weightedNodeNormSq
    have hC_pos : 0 < (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) := Real.rpow_pos_of_pos hS _
    refine ⟨hS, inducedP2EdgeMeasure G B ω p ν f,
      (isNonnegEdgeMeasure_iff G _).mpr fun e ↦
        div_nonneg (Real.rpow_nonneg (edgeGradAbs_nonneg G B ω f e) _) hC_pos.le,
      (isWeightedLaplacianEigenpair_iff G B ω _ ν lam f).mpr ⟨hf.ne_zero, fun u ↦ ?_⟩, rfl⟩
    rw [weightedLaplacian_inducedP2EdgeMeasure G B hω p ν f u, hf.eq u]
    field_simp [hC_pos.ne']
  · subst hμ_eq
    have hC_pos : 0 < (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) := Real.rpow_pos_of_pos hf_pos _
    refine (isP2LaplacianEigenpair_iff G B ω p ν lam f).mpr ⟨hf_pos, fun u ↦ ?_⟩
    have hu := hwig.eq u
    rw [weightedLaplacian_inducedP2EdgeMeasure G B hω p ν f u, div_eq_iff hC_pos.ne'] at hu
    linarith

end ConstrainedP2ToWeightedLaplacian

/-! ### 2. Edge Spectral Energy Functional and Unit-Sphere Supremum Representation -/

section EdgeEnergyFunctional
variable {V : Type*}

/-- Edge spectral energy functional `ℒ_{1,E}(μ) = (λ_{(μ,ν),0})⁻¹ + M_{E,p}(μ)`
(`Main.tex:1022-1025`, indexed at `0` in 0-based eigenvalue ordering). -/
noncomputable def lyapEdge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ)
    (μ : G.edgeSet → ℝ) : ℝ :=
  (weightedEigenvalue G B ω μ ν 0)⁻¹ + edgeMass G p μ
lemma lyapEdge_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ)
    (μ : G.edgeSet → ℝ) :
    lyapEdge G B ω p ν μ = (weightedEigenvalue G B ω μ ν 0)⁻¹ + edgeMass G p μ := by rfl

/-- Extended-real edge spectral energy functional taking `⊤` when `λ_{(μ,ν),0} ≤ 0` and
`(lyapEdge G B ω p ν μ : EReal)` when `0 < λ_{(μ,ν),0}` (`Main.tex:1022-1042`). -/
noncomputable def lyapEdgeEReal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ)
    (μ : G.edgeSet → ℝ) : EReal :=
  if weightedEigenvalue G B ω μ ν 0 ≤ 0 then ⊤ else (lyapEdge G B ω p ν μ : EReal)
lemma lyapEdgeEReal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ)
    (μ : G.edgeSet → ℝ) : lyapEdgeEReal G B ω p ν μ =
      if weightedEigenvalue G B ω μ ν 0 ≤ 0 then ⊤ else (lyapEdge G B ω p ν μ : EReal) := by rfl
lemma lyapEdgeEReal_eq_coe [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (p : ℝ) {ν : InternalNode B → ℝ}
    {μ : G.edgeSet → ℝ} (hpos : 0 < weightedEigenvalue G B ω μ ν 0) :
    lyapEdgeEReal G B ω p ν μ = (lyapEdge G B ω p ν μ : EReal) := by
  simp [lyapEdgeEReal_def, not_le.mpr hpos]
lemma lyapEdgeEReal_eq_top [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (p : ℝ) {ν : InternalNode B → ℝ}
    {μ : G.edgeSet → ℝ} (hle : weightedEigenvalue G B ω μ ν 0 ≤ 0) :
    lyapEdgeEReal G B ω p ν μ = ⊤ := by simp [lyapEdgeEReal_def, hle]

/-- On nonnegative edge measures `μ ∈ ℳ⁺(E)`, `edgeMass G p μ` drops the absolute values on `μ e`
(`Main.tex:616, 1031`). -/
theorem edgeMass_of_isNonnegEdgeMeasure [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : ℝ) {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) :
    edgeMass G p μ = ((p - 2) / p) * ∑ e : G.edgeSet, (μ e) ^ (p / (p - 2)) := by
  rw [edgeMass_def]; congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by rw [abs_of_nonneg ((isNonnegEdgeMeasure_iff G μ).mp hμ e)]

section SpectralZeroProperties
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
  [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
  {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
  {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0)
include hω hμ hν hν_ne

/-- Nonnegativity of `λ_{(μ,ν),0}` for `μ ∈ ℳ⁺(E)` and `ν ∈ ℳ⁺(V \ B) \ {0}`. -/
theorem weightedEigenvalue_zero_nonneg : 0 ≤ weightedEigenvalue G B ω μ ν 0 := by
  obtain ⟨f₀, _, _, _, hf₀_ray⟩ := exists_minimizer_weightedEigenvalue_zero G B hω hμ hν hν_ne
  exact hf₀_ray ▸ weightedRayleigh_nonneg hμ hν f₀

/-- Finiteness of `weightedEigenvalueEReal G B ω μ ν 0` whenever `ν ≠ 0`:
`0 < finrank(wellDefinedSubspace)`, `resolventEigenvalue 0 < 1`, and
`weightedEigenvalueEReal G B ω μ ν 0 = (weightedEigenvalue G B ω μ ν 0 : EReal)`. -/
theorem weightedEigenvalueEReal_zero_eq_coe :
    0 < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) ∧
      resolventEigenvalue G B ω μ ν 0 < 1 ∧
      weightedEigenvalueEReal G B ω μ ν 0 = (weightedEigenvalue G B ω μ ν 0 : EReal) := by
  obtain ⟨r, hr, _, e_inf, hf_spec, _, _, _, he_spec, _, _, hdecomp, _⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ hν
  obtain ⟨f₀, hf₀_W, _, hf₀_norm, _⟩ :=
    exists_minimizer_weightedEigenvalue_zero G B hω hμ hν hν_ne
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    subst hr0
    have h0 : weightedNodeBilin B ν f₀ f₀ = 0 := by
      nth_rw 2 [hdecomp f₀ hf₀_W]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [(weightedNodeBilin_isSymm B ν).eq, (he_spec j).2.2.2 f₀, mul_zero]
    rw [weightedNodeBilin_self, hf₀_norm] at h0; exact one_ne_zero h0
  have hfin : 0 < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) := lt_of_lt_of_le hr_pos hr
  have hres : resolventEigenvalue G B ω μ ν 0 < 1 := (hf_spec ⟨0, hr_pos⟩).2.1
  exact ⟨hfin, hres, by simp [weightedEigenvalueEReal_def, hfin, hres]⟩

/-- Unit-sphere supremum representation of `(λ_{(μ,ν),0})⁻¹` (`Main.tex:1028-1038`): when
`0 < λ_{(μ,ν),0}`, `0 < ‖∇ g‖_{2,μ}^2` holds on the entire `ν`-unit sphere and the supremum of
`(‖∇ g‖_{2,μ}^2)⁻¹` equals `(λ_{(μ,ν),0})⁻¹`. -/
theorem inv_weightedEigenvalue_zero_eq_sSup (hpos : 0 < weightedEigenvalue G B ω μ ν 0) :
    (weightedEigenvalue G B ω μ ν 0)⁻¹ =
      sSup ((fun g ↦ (weightedGradNormSq G B ω μ g)⁻¹) ''
        {g : InternalNode B → ℝ |
          weightedNodeNormSq B ν g = 1 ∧ 0 < weightedGradNormSq G B ω μ g}) ∧
    (weightedEigenvalue G B ω μ ν 0)⁻¹ =
      sSup ((fun g ↦ (weightedGradNormSq G B ω μ g)⁻¹) ''
        {g : InternalNode B → ℝ | weightedNodeNormSq B ν g = 1}) := by
  have hset : {g : InternalNode B → ℝ |
      weightedNodeNormSq B ν g = 1 ∧ 0 < weightedGradNormSq G B ω μ g} =
      {g : InternalNode B → ℝ | weightedNodeNormSq B ν g = 1} := by
    ext g; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro hg
    have hle := weightedEigenvalue_zero_le_weightedRayleigh G B hω hμ hν
      (by linarith : 0 < weightedNodeNormSq B ν g)
    rw [weightedRayleigh_def, hg, div_one] at hle; exact hpos.trans_le hle
  suffices hs : (weightedEigenvalue G B ω μ ν 0)⁻¹ =
      sSup ((fun g ↦ (weightedGradNormSq G B ω μ g)⁻¹) ''
        {g : InternalNode B → ℝ | weightedNodeNormSq B ν g = 1}) from ⟨hset ▸ hs, hs⟩
  obtain ⟨f₀, _, _, hf₀_norm, hf₀_ray⟩ :=
    exists_minimizer_weightedEigenvalue_zero G B hω hμ hν hν_ne
  rw [weightedRayleigh_def, hf₀_norm, div_one] at hf₀_ray
  have hub : ∀ y ∈ (fun g ↦ (weightedGradNormSq G B ω μ g)⁻¹) ''
      {g : InternalNode B → ℝ | weightedNodeNormSq B ν g = 1},
      y ≤ (weightedEigenvalue G B ω μ ν 0)⁻¹ := by
    rintro _ ⟨g, hg, rfl⟩
    have hg_eq : weightedNodeNormSq B ν g = 1 := hg
    have hle := weightedEigenvalue_zero_le_weightedRayleigh G B hω hμ hν
      (by linarith : 0 < weightedNodeNormSq B ν g)
    rw [weightedRayleigh_def, hg_eq, div_one] at hle; exact inv_anti₀ hpos hle
  exact le_antisymm
    (hf₀_ray ▸ le_csSup ⟨(weightedEigenvalue G B ω μ ν 0)⁻¹, hub⟩ ⟨f₀, hf₀_norm, rfl⟩)
    (csSup_le ⟨_, ⟨f₀, hf₀_norm, rfl⟩⟩ hub)

/-- Variational supremum formula for `lyapEdge` (`Main.tex:1028-1041`). -/
theorem lyapEdge_eq_sSup_add_edgeMass (p : ℝ) (hpos : 0 < weightedEigenvalue G B ω μ ν 0) :
    lyapEdge G B ω p ν μ =
      sSup ((fun g ↦ (weightedGradNormSq G B ω μ g)⁻¹) ''
        {g : InternalNode B → ℝ | weightedNodeNormSq B ν g = 1}) +
      ((p - 2) / p) * ∑ e : G.edgeSet, (μ e) ^ (p / (p - 2)) := by
  rw [lyapEdge_def, (inv_weightedEigenvalue_zero_eq_sSup G B hω hμ hν hν_ne hpos).2,
    edgeMass_of_isNonnegEdgeMeasure p hμ]

end SpectralZeroProperties
end EdgeEnergyFunctional

/-! ### 3. Convexity of the Positive-Eigenvalue Domain and Strict Convexity of `lyapEdge` -/

section ConvexityAndStrictConvexity
variable {V : Type*}

/-- Effective domain `{μ ∈ ℳ⁺(E) | 0 < λ_{(μ,ν),0}}` on which `lyapEdge` is finite and strictly
convex (`Main.tex:1022, 1073`). -/
def posFirstEigenEdgeDomain [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (ν : InternalNode B → ℝ) : Set (G.edgeSet → ℝ) :=
  {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ ∧ 0 < weightedEigenvalue G B ω μ ν 0}
lemma posFirstEigenEdgeDomain_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (ν : InternalNode B → ℝ) :
    posFirstEigenEdgeDomain G B ω ν =
      {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ ∧ 0 < weightedEigenvalue G B ω μ ν 0} := by rfl
@[simp, grind =] lemma mem_posFirstEigenEdgeDomain_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ)
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    μ ∈ posFirstEigenEdgeDomain G B ω ν ↔
      IsNonnegEdgeMeasure G μ ∧ 0 < weightedEigenvalue G B ω μ ν 0 := by rfl

/-- Any graph with a boundary edge (`HasBoundaryEdge G B`) has a nonempty edge set. -/
theorem HasBoundaryEdge.nonempty_edgeSet {G : SimpleGraph V} {B : Set V}
    (hbd : HasBoundaryEdge G B) : Nonempty G.edgeSet := by
  obtain ⟨u, _, b, _, hadj⟩ := (hasBoundaryEdge_iff G B).mp hbd
  exact ⟨⟨s(u, b), G.mem_edgeSet.mpr hadj⟩⟩

private lemma weightedGradNormSq_combo [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (a b : ℝ) (μ₁ μ₂ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) :
    weightedGradNormSq G B ω (a • μ₁ + b • μ₂) f =
      a * weightedGradNormSq G B ω μ₁ f + b * weightedGradNormSq G B ω μ₂ f := by
  simp only [weightedGradNormSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isNonnegEdgeMeasure_combo {G : SimpleGraph V} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {μ₁ μ₂ : G.edgeSet → ℝ} (hμ₁ : IsNonnegEdgeMeasure G μ₁) (hμ₂ : IsNonnegEdgeMeasure G μ₂) :
    IsNonnegEdgeMeasure G (a • μ₁ + b • μ₂) :=
  (isNonnegEdgeMeasure_iff G _).mpr fun e ↦
    add_nonneg (mul_nonneg ha ((isNonnegEdgeMeasure_iff G μ₁).mp hμ₁ e))
      (mul_nonneg hb ((isNonnegEdgeMeasure_iff G μ₂).mp hμ₂ e))
private lemma convex_nonnegEdgeMeasures (G : SimpleGraph V) :
    Convex ℝ {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ} :=
  fun _ hμ₁ _ hμ₂ _ _ ha hb _ ↦ isNonnegEdgeMeasure_combo ha hb hμ₁ hμ₂
private lemma inv_convex_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹ := by
  have hpos : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  rw [inv_le_iff_one_le_mul₀' hpos]
  have hid : ((a * x + b * y) * (a * x⁻¹ + b * y⁻¹) - (a + b) ^ 2) * (x * y) =
      a * b * (x - y) ^ 2 := by field_simp [hx.ne', hy.ne']; ring
  have hmul : 0 ≤ ((a * x + b * y) * (a * x⁻¹ + b * y⁻¹) - (a + b) ^ 2) * (x * y) :=
    hid ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
  have h1 := nonneg_of_mul_nonneg_left hmul (mul_pos hx hy)
  rw [hab, one_pow] at h1; linarith

/-- Strict convexity of `edgeMass G p` on `{μ | IsNonnegEdgeMeasure G μ}` for `2 < p`
(`Main.tex:1073`). -/
theorem strictConvexOn_edgeMass [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℝ} (hp : 2 < p) :
    StrictConvexOn ℝ {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ} (edgeMass G p) := by
  refine ⟨convex_nonnegEdgeMeasures G, fun μ₁ hμ₁ μ₂ hμ₂ hne a b ha hb hab ↦ ?_⟩
  have hp2 : 0 < p - 2 := by linarith
  have hp0 : 0 < p := by linarith
  have hsc := strictConvexOn_rpow ((one_lt_div hp2).mpr (by linarith) : 1 < p / (p - 2))
  have hμc := isNonnegEdgeMeasure_combo ha.le hb.le hμ₁ hμ₂
  rw [edgeMass_of_isNonnegEdgeMeasure p hμc, edgeMass_of_isNonnegEdgeMeasure p hμ₁,
    edgeMass_of_isNonnegEdgeMeasure p hμ₂]
  simp only [smul_eq_mul]
  rw [show a * ((p - 2) / p * ∑ e : G.edgeSet, (μ₁ e) ^ (p / (p - 2))) +
      b * ((p - 2) / p * ∑ e : G.edgeSet, (μ₂ e) ^ (p / (p - 2))) =
      (p - 2) / p * ∑ e : G.edgeSet, (a * (μ₁ e) ^ (p / (p - 2)) + b * (μ₂ e) ^ (p / (p - 2))) by
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun e _ ↦ ?_) ?_) (div_pos hp2 hp0)
  · exact hsc.convexOn.2 ((isNonnegEdgeMeasure_iff G μ₁).mp hμ₁ e)
      ((isNonnegEdgeMeasure_iff G μ₂).mp hμ₂ e) ha.le hb.le hab
  · obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hne
    exact ⟨e₀, Finset.mem_univ e₀, hsc.2 ((isNonnegEdgeMeasure_iff G μ₁).mp hμ₁ e₀)
      ((isNonnegEdgeMeasure_iff G μ₂).mp hμ₂ e₀) he₀ ha hb hab⟩

section DomainConvexity
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
  [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
  {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0)
include hω hν hν_ne

/-- Concavity of `μ ↦ weightedEigenvalue G B ω μ ν 0` on `{μ | IsNonnegEdgeMeasure G μ}`. -/
theorem concaveOn_weightedEigenvalue_zero :
    ConcaveOn ℝ {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ}
      (fun μ ↦ weightedEigenvalue G B ω μ ν 0) := by
  refine ⟨convex_nonnegEdgeMeasures G, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb _ ↦ ?_⟩
  have hμ := isNonnegEdgeMeasure_combo ha hb hμ₁ hμ₂
  obtain ⟨f₀, _, _, hf₀_norm, hf₀_ray⟩ :=
    exists_minimizer_weightedEigenvalue_zero G B hω hμ hν hν_ne
  have hpos_n : 0 < weightedNodeNormSq B ν f₀ := by linarith
  have hle1 := weightedEigenvalue_zero_le_weightedRayleigh G B hω hμ₁ hν hpos_n
  have hle2 := weightedEigenvalue_zero_le_weightedRayleigh G B hω hμ₂ hν hpos_n
  rw [weightedRayleigh_def, hf₀_norm, div_one] at hf₀_ray hle1 hle2
  dsimp only; rw [← hf₀_ray, weightedGradNormSq_combo]; simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hle1 ha) (mul_le_mul_of_nonneg_left hle2 hb)

/-- Convexity of `posFirstEigenEdgeDomain G B ω ν` (`Main.tex:1073`). -/
theorem convex_posFirstEigenEdgeDomain : Convex ℝ (posFirstEigenEdgeDomain G B ω ν) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  refine ⟨isNonnegEdgeMeasure_combo ha hb hμ₁.1 hμ₂.1, ?_⟩
  have hconc := (concaveOn_weightedEigenvalue_zero G B hω hν hν_ne).2 hμ₁.1 hμ₂.1 ha hb hab
  simp only [smul_eq_mul] at hconc
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; linarith [hμ₂.2]
  · exact (add_pos_of_pos_of_nonneg (mul_pos ha' hμ₁.2) (mul_nonneg hb hμ₂.2.le)).trans_le hconc

/-- Convexity of `μ ↦ (weightedEigenvalue G B ω μ ν 0)⁻¹` on `posFirstEigenEdgeDomain G B ω ν`
(`Main.tex:1073`). -/
theorem convexOn_inv_weightedEigenvalue_zero :
    ConvexOn ℝ (posFirstEigenEdgeDomain G B ω ν)
      (fun μ ↦ (weightedEigenvalue G B ω μ ν 0)⁻¹) := by
  refine ⟨convex_posFirstEigenEdgeDomain G B hω hν hν_ne, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
  have hμ := isNonnegEdgeMeasure_combo ha hb hμ₁.1 hμ₂.1
  obtain ⟨f₀, _, _, hf₀_norm, hf₀_ray⟩ :=
    exists_minimizer_weightedEigenvalue_zero G B hω hμ hν hν_ne
  have hpos_n : 0 < weightedNodeNormSq B ν f₀ := by linarith
  have hle1 := weightedEigenvalue_zero_le_weightedRayleigh G B hω hμ₁.1 hν hpos_n
  have hle2 := weightedEigenvalue_zero_le_weightedRayleigh G B hω hμ₂.1 hν hpos_n
  rw [weightedRayleigh_def, hf₀_norm, div_one] at hf₀_ray hle1 hle2
  dsimp only; rw [← hf₀_ray, weightedGradNormSq_combo]; simp only [smul_eq_mul]
  exact (inv_convex_comb_le ha hb hab (hμ₁.2.trans_le hle1) (hμ₂.2.trans_le hle2)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hμ₁.2 hle1) ha)
      (mul_le_mul_of_nonneg_left (inv_anti₀ hμ₂.2 hle2) hb))

/-- **Strict Convexity of `lyapEdge`** (`Main.tex:1073`): for `2 < p`, symmetric `ω`, and
`ν ∈ ℳ⁺(V \ B) \ {0}`, `lyapEdge G B ω p ν` is strictly convex on `posFirstEigenEdgeDomain G B ω ν`.
-/
theorem strictConvexOn_lyapEdge {p : ℝ} (hp : 2 < p) :
    StrictConvexOn ℝ (posFirstEigenEdgeDomain G B ω ν) (lyapEdge G B ω p ν) :=
  (convexOn_inv_weightedEigenvalue_zero G B hω hν hν_ne).add_strictConvexOn
    ((strictConvexOn_edgeMass G hp).subset (fun _ h ↦ h.1)
      (convex_posFirstEigenEdgeDomain G B hω hν hν_ne))

end DomainConvexity
end ConvexityAndStrictConvexity

/-! ### 4. Candidate Optimal Measure, Hölder–AM-GM Lower Bound, and Global Minimizer Theorem -/

section OptimalEdgeMeasureAndMinimizer
variable {V : Type*}

/-- Canonical optimal edge measure
`μ̄(e) = λ_{[p,2,ν],1}^{(2 - p)/(p - 1)} * |∇ f_{[p,2,ν],1}(e)|^{p - 2}` (`Main.tex:1166-1168`). -/
noncomputable def optP2EdgeMeasure [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) : G.edgeSet → ℝ :=
  fun e ↦ (firstP2Eigenvalue G B ω p ν) ^ ((2 - p) / (p - 1)) *
    (edgeGradAbs G B ω (firstP2Eigenfunction G B ω p ν) e) ^ (p - 2)
lemma optP2EdgeMeasure_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) : optP2EdgeMeasure G B ω p ν =
      fun e ↦ (firstP2Eigenvalue G B ω p ν) ^ ((2 - p) / (p - 1)) *
        (edgeGradAbs G B ω (firstP2Eigenfunction G B ω p ν) e) ^ (p - 2) := by rfl
@[simp, grind =] lemma optP2EdgeMeasure_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) (e : G.edgeSet) :
    optP2EdgeMeasure G B ω p ν e =
      (firstP2Eigenvalue G B ω p ν) ^ ((2 - p) / (p - 1)) *
        (edgeGradAbs G B ω (firstP2Eigenfunction G B ω p ν) e) ^ (p - 2) := by rfl

/-- Nonnegativity of `optP2EdgeMeasure G B ω p ν` for any `ν ∈ ℳ⁺(V \ B)`. -/
theorem isNonnegEdgeMeasure_optP2EdgeMeasure [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) :
    IsNonnegEdgeMeasure G (optP2EdgeMeasure G B ω p ν) := by
  have hlam_nn : 0 ≤ firstP2Eigenvalue G B ω p ν := by
    rw [firstP2Eigenvalue_def]
    exact Real.sInf_nonneg (by rintro _ ⟨g, _, rfl⟩; exact p2Rayleigh_nonneg G B ω p hν g)
  exact (isNonnegEdgeMeasure_iff G _).mpr fun e ↦
    mul_nonneg (Real.rpow_nonneg hlam_nn _) (Real.rpow_nonneg (edgeGradAbs_nonneg G B ω _ e) _)

section MainMinimizerTheorems
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
  {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
  (hconn : IsDirichletConnected G B) (hbd : HasBoundaryEdge G B)
  {p : ℝ} {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0)
include hω hconn hbd hν hν_ne

/-- At `optP2EdgeMeasure`, `firstP2Eigenfunction` solves the `(μ̄, ν)`-weighted Laplacian eigenvalue
equation with eigenvalue `λ_{[p,2,ν],1}^{1 / (p - 1)}` (`Main.tex:1170-1171`). -/
theorem isWeightedLaplacianEigenpair_optP2EdgeMeasure (hp : 2 ≤ p) :
    IsWeightedLaplacianEigenpair G B ω (optP2EdgeMeasure G B ω p ν) ν
      ((firstP2Eigenvalue G B ω p ν) ^ (1 / (p - 1))) (firstP2Eigenfunction G B ω p ν) := by
  obtain ⟨hf₁_eig, _, hf₁_norm, _, _⟩ := firstP2Eigenpair_spec G B hω hconn hp hν hν_ne
  have hlam₁ : 0 < firstP2Eigenvalue G B ω p ν := firstP2Eigenvalue_pos G B hω hconn hp hbd hν hν_ne
  have hp1 : p - 1 ≠ 0 := by linarith
  have hsmul : optP2EdgeMeasure G B ω p ν =
      ((firstP2Eigenvalue G B ω p ν) ^ ((2 - p) / (p - 1))) •
        inducedEdgeMeasure G B ω p (firstP2Eigenfunction G B ω p ν) := by
    ext e; simp [optP2EdgeMeasure_apply, inducedEdgeMeasure_def]
  refine (isWeightedLaplacianEigenpair_iff G B ω _ ν _ _).mpr ⟨hf₁_eig.ne_zero, fun u ↦ ?_⟩
  rw [hsmul, weightedLaplacian_smul_measure,
    ← pLaplacian_eq_weightedLaplacian_induced G B hω.symm p, hf₁_eig.eq u, hf₁_norm, Real.one_rpow,
    mul_one]
  have hexp : (firstP2Eigenvalue G B ω p ν) ^ ((2 - p) / (p - 1)) * firstP2Eigenvalue G B ω p ν =
      (firstP2Eigenvalue G B ω p ν) ^ (1 / (p - 1)) := by
    rw [← Real.rpow_add_one hlam₁.ne']; congr 1; field_simp [hp1]; ring
  linear_combination ν u * firstP2Eigenfunction G B ω p ν u * hexp

variable [Fintype (InternalNode B)]

/-- By `\label{Corollary_1st_eigenpair_laplacian}`, the first weighted eigenvalue at
`optP2EdgeMeasure` equals `λ_{[p,2,ν],1}^{1 / (p - 1)}` (`Main.tex:1170-1171`). -/
theorem weightedEigenvalue_zero_optP2EdgeMeasure (hp : 2 ≤ p) :
    weightedEigenvalue G B ω (optP2EdgeMeasure G B ω p ν) ν 0 =
      (firstP2Eigenvalue G B ω p ν) ^ (1 / (p - 1)) :=
  (weightedEigenvalue_zero_eq_of_pos_eigenpair G B hω.symm
    (isNonnegEdgeMeasure_optP2EdgeMeasure G B ω p hν) hν hν_ne
    (isWeightedLaplacianEigenpair_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp)
    (firstP2Eigenpair_spec G B hω hconn hp hν hν_ne).2.1).symm

/-- Membership of `optP2EdgeMeasure G B ω p ν` in `posFirstEigenEdgeDomain G B ω ν`. -/
theorem optP2EdgeMeasure_mem_posFirstEigenEdgeDomain (hp : 2 ≤ p) :
    optP2EdgeMeasure G B ω p ν ∈ posFirstEigenEdgeDomain G B ω ν :=
  ⟨isNonnegEdgeMeasure_optP2EdgeMeasure G B ω p hν, by
    rw [weightedEigenvalue_zero_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp]
    exact Real.rpow_pos_of_pos (firstP2Eigenvalue_pos G B hω hconn hp hbd hν hν_ne) _⟩

/-- Exact value of `lyapEdge` at `optP2EdgeMeasure` (`Main.tex:1175-1182`). -/
theorem lyapEdge_optP2EdgeMeasure (hp : 2 < p) :
    lyapEdge G B ω p ν (optP2EdgeMeasure G B ω p ν) =
      ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p ν) ^ (-1 / (p - 1)) := by
  have hp_le : 2 ≤ p := hp.le
  have hp2 : p - 2 ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  set lam₁ := firstP2Eigenvalue G B ω p ν; set f₁ := firstP2Eigenfunction G B ω p ν
  have hlam₁ : 0 < lam₁ := firstP2Eigenvalue_pos G B hω hconn hp_le hbd hν hν_ne
  obtain ⟨_, _, hf₁_norm, _, hf₁_ray⟩ := firstP2Eigenpair_spec G B hω hconn hp_le hν hν_ne
  have hgrad : gradLpNormPow G B ω p f₁ = lam₁ := by simpa [p2Rayleigh_def, hf₁_norm] using hf₁_ray
  have hsum : (∑ e : G.edgeSet, (optP2EdgeMeasure G B ω p ν e) ^ (p / (p - 2))) =
      lam₁ ^ (-1 / (p - 1)) := by
    have hterm : ∀ e : G.edgeSet, (optP2EdgeMeasure G B ω p ν e) ^ (p / (p - 2)) =
        lam₁ ^ (-p / (p - 1)) * (edgeGradAbs G B ω f₁ e) ^ p := fun e ↦ by
      rw [optP2EdgeMeasure_apply, Real.mul_rpow (Real.rpow_nonneg hlam₁.le _)
        (Real.rpow_nonneg (edgeGradAbs_nonneg G B ω f₁ e) _), ← Real.rpow_mul hlam₁.le,
        ← Real.rpow_mul (edgeGradAbs_nonneg G B ω f₁ e)]
      congr 1
      · congr 1; field_simp [hp1, hp2]; ring
      · congr 1; field_simp [hp2]
    simp_rw [hterm, ← Finset.mul_sum, ← gradLpNormPow_def, hgrad]
    rw [← Real.rpow_add_one hlam₁.ne']; congr 1; field_simp [hp1]; ring
  rw [lyapEdge_def, weightedEigenvalue_zero_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp_le,
    edgeMass_of_isNonnegEdgeMeasure p (isNonnegEdgeMeasure_optP2EdgeMeasure G B ω p hν), hsum,
    ← Real.rpow_neg hlam₁.le, show -(1 / (p - 1)) = -1 / (p - 1) by ring,
    show lam₁ ^ (-1 / (p - 1)) + (p - 2) / p * lam₁ ^ (-1 / (p - 1)) =
      (1 + (p - 2) / p) * lam₁ ^ (-1 / (p - 1)) by ring,
    show 1 + (p - 2) / p = (2 * p - 2) / p by field_simp [hp0]; ring]

/-- Global Hölder and weighted AM-GM lower bound on `posFirstEigenEdgeDomain G B ω ν`
(`Main.tex:1088-1159`): for every `μ ∈ posFirstEigenEdgeDomain G B ω ν`,
`((2 * p - 2) / p) * λ_{[p,2,ν],1}^{-1 / (p - 1)} ≤ lyapEdge G B ω p ν μ`. -/
theorem lyapEdge_ge_opt (hp : 2 < p) {μ : G.edgeSet → ℝ}
    (hμ : μ ∈ posFirstEigenEdgeDomain G B ω ν) :
    ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p ν) ^ (-1 / (p - 1)) ≤
      lyapEdge G B ω p ν μ := by
  have hp_le : 2 ≤ p := hp.le
  have hp2 : 0 < p - 2 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have h2p2 : 0 < 2 * p - 2 := by linarith
  set lam₁ := firstP2Eigenvalue G B ω p ν; set f₁ := firstP2Eigenfunction G B ω p ν
  have hlam₁ : 0 < lam₁ := firstP2Eigenvalue_pos G B hω hconn hp_le hbd hν hν_ne
  obtain ⟨_, _, hf₁_norm, _, hf₁_ray⟩ := firstP2Eigenpair_spec G B hω hconn hp_le hν hν_ne
  have hgrad : gradLpNormPow G B ω p f₁ = lam₁ := by simpa [p2Rayleigh_def, hf₁_norm] using hf₁_ray
  set S := weightedGradNormSq G B ω μ f₁
  have hlam_le_S : weightedEigenvalue G B ω μ ν 0 ≤ S := by
    have hle := weightedEigenvalue_zero_le_weightedRayleigh G B hω.symm hμ.1 hν
      (by linarith : 0 < weightedNodeNormSq B ν f₁)
    rwa [weightedRayleigh_def, hf₁_norm, div_one] at hle
  have hS_pos : 0 < S := hμ.2.trans_le hlam_le_S
  set M := ∑ e : G.edgeSet, (μ e) ^ (p / (p - 2))
  have hμ_nn : ∀ e, 0 ≤ μ e := (isNonnegEdgeMeasure_iff G μ).mp hμ.1
  have hM_pos : 0 < M := lt_of_le_of_ne
    (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (hμ_nn e) _) fun hM0 ↦ hS_pos.ne' <| by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
        Real.rpow_nonneg (hμ_nn e) _).mp hM0.symm
      rw [show S = ∑ e : G.edgeSet, μ e * (edgeGradAbs G B ω f₁ e) ^ 2 from
        weightedGradNormSq_def G B ω μ f₁]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [(Real.rpow_eq_zero (hμ_nn e) (div_pos hp0 hp2).ne').mp (hall e (Finset.mem_univ e)),
        zero_mul]
  have hconj : (p / (p - 2)).HolderConjugate (p / 2) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hp2).mpr (by linarith), by
      field_simp [hp0.ne', hp2.ne']; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := μ) (g := fun e : G.edgeSet ↦ (edgeGradAbs G B ω f₁ e) ^ 2) hconj
    (fun e _ ↦ hμ_nn e) (fun _ _ ↦ sq_nonneg _)
  have hg_sum : (∑ e : G.edgeSet, ((edgeGradAbs G B ω f₁ e) ^ 2) ^ (p / 2)) = lam₁ := by
    rw [← hgrad, gradLpNormPow_def]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (edgeGradAbs_nonneg G B ω f₁ e)]; congr 1; ring
  rw [← weightedGradNormSq_def G B ω μ f₁,
    show (1 / (p / (p - 2))) = (p - 2) / p by field_simp [hp0.ne', hp2.ne'],
    show (1 / (p / 2)) = 2 / p by field_simp [hp0.ne'], hg_sum] at hhold
  set X := M ^ (-((p - 2) / p)) * lam₁ ^ (-(2 / p))
  have hX_pos : 0 < X := mul_pos (Real.rpow_pos_of_pos hM_pos _) (Real.rpow_pos_of_pos hlam₁ _)
  have hX_le_invS : X ≤ S⁻¹ :=
    (by rw [mul_inv, ← Real.rpow_neg hM_pos.le, ← Real.rpow_neg hlam₁.le] :
      X = (M ^ ((p - 2) / p) * lam₁ ^ (2 / p))⁻¹).trans_le (inv_anti₀ hS_pos hhold)
  have hinvS_le : S⁻¹ ≤ (weightedEigenvalue G B ω μ ν 0)⁻¹ := inv_anti₀ hμ.2 hlam_le_S
  let w₁ : ℝ := p / (2 * p - 2); let w₂ : ℝ := (p - 2) / (2 * p - 2)
  have hw₁ : 0 ≤ w₁ := div_nonneg hp0.le h2p2.le; have hw₂ : 0 ≤ w₂ := div_nonneg hp2.le h2p2.le
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [h2p2.ne']; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hX_pos.le hM_pos.le hw_sum
  have hlhs : X ^ w₁ * M ^ w₂ = lam₁ ^ (-1 / (p - 1)) := by
    dsimp only [X]
    rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hlam₁.le _),
      ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hlam₁.le, mul_right_comm, ← Real.rpow_add hM_pos,
      show -((p - 2) / p) * w₁ + w₂ = 0 by dsimp [w₁, w₂]; field_simp [hp0.ne', h2p2.ne']; ring,
      Real.rpow_zero, one_mul,
      show -(2 / p) * w₁ = -1 / (p - 1) by dsimp [w₁]; field_simp [hp0.ne', hp1.ne', h2p2.ne']]
  rw [hlhs] at hamgm
  have hrhs_le : w₁ * X + w₂ * M ≤ w₁ * (weightedEigenvalue G B ω μ ν 0)⁻¹ + w₂ * M :=
    add_le_add_left (mul_le_mul_of_nonneg_left (hX_le_invS.trans hinvS_le) hw₁) _
  have hmul := mul_le_mul_of_nonneg_left (hamgm.trans hrhs_le) (div_nonneg h2p2.le hp0.le)
  rw [show (2 * p - 2) / p * (w₁ * (weightedEigenvalue G B ω μ ν 0)⁻¹ + w₂ * M) =
      (weightedEigenvalue G B ω μ ν 0)⁻¹ + ((p - 2) / p) * M by
    dsimp [w₁, w₂]; field_simp [hp0.ne', h2p2.ne']] at hmul
  rwa [lyapEdge_def, edgeMass_of_isNonnegEdgeMeasure p hμ.1]

/-- `optP2EdgeMeasure` is a global minimizer of `lyapEdge` on `posFirstEigenEdgeDomain G B ω ν`. -/
theorem isMinOn_lyapEdge_optP2EdgeMeasure (hp : 2 < p) :
    IsMinOn (lyapEdge G B ω p ν) (posFirstEigenEdgeDomain G B ω ν)
      (optP2EdgeMeasure G B ω p ν) :=
  isMinOn_iff.mpr fun _ hμ ↦
    (lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp).trans_le
      (lyapEdge_ge_opt G B hω hconn hbd hν hν_ne hp hμ)

/-- Strict global optimality of `optP2EdgeMeasure` for `lyapEdge` on
`posFirstEigenEdgeDomain G B ω ν`. -/
theorem lyapEdge_gt_opt_of_ne (hp : 2 < p) {μ : G.edgeSet → ℝ}
    (hμ : μ ∈ posFirstEigenEdgeDomain G B ω ν) (hne : μ ≠ optP2EdgeMeasure G B ω p ν) :
    lyapEdge G B ω p ν (optP2EdgeMeasure G B ω p ν) < lyapEdge G B ω p ν μ := by
  have hmin_opt := isMinOn_lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp
  refine lt_of_le_of_ne (isMinOn_iff.mp hmin_opt μ hμ) fun heq ↦ hne ?_
  have hmin_μ : IsMinOn (lyapEdge G B ω p ν) (posFirstEigenEdgeDomain G B ω ν) μ :=
    isMinOn_iff.mpr fun μ' hμ' ↦ heq ▸ isMinOn_iff.mp hmin_opt μ' hμ'
  exact (strictConvexOn_lyapEdge G B hω.symm hν hν_ne hp).eq_of_isMinOn hmin_μ hmin_opt hμ
    (optP2EdgeMeasure_mem_posFirstEigenEdgeDomain G B hω hconn hbd hν hν_ne hp.le)

/-- Characterization of minimizers of `lyapEdge` on `posFirstEigenEdgeDomain G B ω ν`. -/
theorem isMinOn_lyapEdge_iff (hp : 2 < p) {μ : G.edgeSet → ℝ}
    (hμ : μ ∈ posFirstEigenEdgeDomain G B ω ν) :
    IsMinOn (lyapEdge G B ω p ν) (posFirstEigenEdgeDomain G B ω ν) μ ↔
      μ = optP2EdgeMeasure G B ω p ν :=
  ⟨fun hmin ↦ (strictConvexOn_lyapEdge G B hω.symm hν hν_ne hp).eq_of_isMinOn hmin
    (isMinOn_lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp) hμ
    (optP2EdgeMeasure_mem_posFirstEigenEdgeDomain G B hω hconn hbd hν hν_ne hp.le),
    fun h ↦ h ▸ isMinOn_lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp⟩

/-- Extended-real evaluation of `lyapEdgeEReal` at `optP2EdgeMeasure`. -/
theorem lyapEdgeEReal_optP2EdgeMeasure (hp : 2 < p) :
    lyapEdgeEReal G B ω p ν (optP2EdgeMeasure G B ω p ν) =
      (((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p ν) ^ (-1 / (p - 1)) : ℝ) := by
  rw [lyapEdgeEReal_eq_coe p
      (optP2EdgeMeasure_mem_posFirstEigenEdgeDomain G B hω hconn hbd hν hν_ne hp.le).2,
    lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp]

/-- `optP2EdgeMeasure` is a global minimizer of `lyapEdgeEReal` over the full nonnegative cone
`{μ | IsNonnegEdgeMeasure G μ}` (`Main.tex:1050-1070`). -/
theorem isMinOn_lyapEdgeEReal_optP2EdgeMeasure (hp : 2 < p) :
    IsMinOn (lyapEdgeEReal G B ω p ν) {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ}
      (optP2EdgeMeasure G B ω p ν) := by
  rw [isMinOn_iff]; intro μ hμ
  rw [lyapEdgeEReal_eq_coe p
    (optP2EdgeMeasure_mem_posFirstEigenEdgeDomain G B hω hconn hbd hν hν_ne hp.le).2]
  rcases le_or_gt (weightedEigenvalue G B ω μ ν 0) 0 with hle | hgt
  · rw [lyapEdgeEReal_eq_top p hle]; exact le_top
  · rw [lyapEdgeEReal_eq_coe p hgt, EReal.coe_le_coe_iff]
    exact isMinOn_iff.mp (isMinOn_lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp)
      μ ⟨hμ, hgt⟩

/-- Strict global optimality of `optP2EdgeMeasure` for `lyapEdgeEReal` on the entire cone
`{μ | IsNonnegEdgeMeasure G μ}`. -/
theorem lyapEdgeEReal_gt_opt_of_ne (hp : 2 < p) {μ : G.edgeSet → ℝ}
    (hμ : IsNonnegEdgeMeasure G μ) (hne : μ ≠ optP2EdgeMeasure G B ω p ν) :
    lyapEdgeEReal G B ω p ν (optP2EdgeMeasure G B ω p ν) < lyapEdgeEReal G B ω p ν μ := by
  rw [lyapEdgeEReal_eq_coe p
    (optP2EdgeMeasure_mem_posFirstEigenEdgeDomain G B hω hconn hbd hν hν_ne hp.le).2]
  rcases le_or_gt (weightedEigenvalue G B ω μ ν 0) 0 with hle | hgt
  · rw [lyapEdgeEReal_eq_top p hle]; exact EReal.coe_lt_top _
  · rw [lyapEdgeEReal_eq_coe p hgt, EReal.coe_lt_coe_iff]
    exact lyapEdge_gt_opt_of_ne G B hω hconn hbd hν hν_ne hp ⟨hμ, hgt⟩ hne

/-- Characterization of minimizers of `lyapEdgeEReal` on `{μ | IsNonnegEdgeMeasure G μ}`. -/
theorem isMinOn_lyapEdgeEReal_iff (hp : 2 < p) {μ : G.edgeSet → ℝ}
    (hμ : IsNonnegEdgeMeasure G μ) :
    IsMinOn (lyapEdgeEReal G B ω p ν) {μ' : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ'} μ ↔
      μ = optP2EdgeMeasure G B ω p ν :=
  ⟨fun hmin ↦ by_contra fun hne ↦ (lyapEdgeEReal_gt_opt_of_ne G B hω hconn hbd hν hν_ne hp
    hμ hne).not_ge (isMinOn_iff.mp hmin _ (isNonnegEdgeMeasure_optP2EdgeMeasure G B ω p hν)),
    fun h ↦ h ▸ isMinOn_lyapEdgeEReal_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp⟩

/-- **`\label{Thm_p-2_Lyap_Minimizer}`** (`Main.tex:1050-1070`): for any `ν ∈ ℳ⁺(V \ B) \ {0}` and
any minimizer `μ` of `lyapEdgeEReal G B ω p ν` over `{μ' | IsNonnegEdgeMeasure G μ'}`, `μ` coincides
with `optP2EdgeMeasure G B ω p ν`, `(λ_{(μ,ν),0})^{p - 1}` equals `firstP2Eigenvalue G B ω p ν`,
`firstP2Eigenfunction G B ω p ν` is an associated `(μ, ν)`-weighted Laplacian eigenfunction of
`λ_{(μ,ν),0}`, and `lyapEdge G B ω p ν μ = ((2 * p - 2) / p) * λ_{[p,2,ν],1}^{-1 / (p - 1)}`. -/
theorem thm_p2_lyap_minimizer (hp : 2 < p) {μ : G.edgeSet → ℝ}
    (hμ : IsNonnegEdgeMeasure G μ)
    (hmin : IsMinOn (lyapEdgeEReal G B ω p ν) {μ' : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ'} μ) :
    μ = optP2EdgeMeasure G B ω p ν ∧
      0 < weightedEigenvalue G B ω μ ν 0 ∧
      (weightedEigenvalue G B ω μ ν 0) ^ (p - 1) = firstP2Eigenvalue G B ω p ν ∧
      IsWeightedLaplacianEigenpair G B ω μ ν (weightedEigenvalue G B ω μ ν 0)
        (firstP2Eigenfunction G B ω p ν) ∧
      IsP2LaplacianEigenpair G B ω p ν ((weightedEigenvalue G B ω μ ν 0) ^ (p - 1))
        (firstP2Eigenfunction G B ω p ν) ∧
      lyapEdge G B ω p ν μ =
        ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p ν) ^ (-1 / (p - 1)) := by
  obtain rfl : μ = optP2EdgeMeasure G B ω p ν :=
    (isMinOn_lyapEdgeEReal_iff G B hω hconn hbd hν hν_ne hp hμ).mp hmin
  have hp_le : 2 ≤ p := hp.le
  have hp1 : p - 1 ≠ 0 := by linarith
  have hlam₁ : 0 < firstP2Eigenvalue G B ω p ν :=
    firstP2Eigenvalue_pos G B hω hconn hp_le hbd hν hν_ne
  have hw_eq := weightedEigenvalue_zero_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp_le
  have hpow : (weightedEigenvalue G B ω (optP2EdgeMeasure G B ω p ν) ν 0) ^ (p - 1) =
      firstP2Eigenvalue G B ω p ν := by
    rw [hw_eq, ← Real.rpow_mul hlam₁.le, one_div_mul_cancel hp1, Real.rpow_one]
  exact ⟨rfl, (optP2EdgeMeasure_mem_posFirstEigenEdgeDomain G B hω hconn hbd hν hν_ne hp_le).2,
    hpow, hw_eq ▸ isWeightedLaplacianEigenpair_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp_le,
    hpow.symm ▸ (firstP2Eigenpair_spec G B hω hconn hp_le hν hν_ne).1,
    lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp⟩

/-- Finite-domain counterpart of `\label{Thm_p-2_Lyap_Minimizer}` for minimizers of `lyapEdge` on
`posFirstEigenEdgeDomain G B ω ν`. -/
theorem thm_p2_lyap_minimizer_on_posDomain (hp : 2 < p) {μ : G.edgeSet → ℝ}
    (hμ : μ ∈ posFirstEigenEdgeDomain G B ω ν)
    (hmin : IsMinOn (lyapEdge G B ω p ν) (posFirstEigenEdgeDomain G B ω ν) μ) :
    μ = optP2EdgeMeasure G B ω p ν ∧
      (weightedEigenvalue G B ω μ ν 0) ^ (p - 1) = firstP2Eigenvalue G B ω p ν ∧
      IsWeightedLaplacianEigenpair G B ω μ ν (weightedEigenvalue G B ω μ ν 0)
        (firstP2Eigenfunction G B ω p ν) ∧
      lyapEdge G B ω p ν μ =
        ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p ν) ^ (-1 / (p - 1)) := by
  have hmin_ereal : IsMinOn (lyapEdgeEReal G B ω p ν)
      {μ' : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ'} μ := by
    rw [(isMinOn_lyapEdge_iff G B hω hconn hbd hν hν_ne hp hμ).mp hmin]
    exact isMinOn_lyapEdgeEReal_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp
  obtain ⟨h1, _, h3, h4, _, h6⟩ :=
    thm_p2_lyap_minimizer G B hω hconn hbd hν hν_ne hp hμ.1 hmin_ereal
  exact ⟨h1, h3, h4, h6⟩

end MainMinimizerTheorems

/-! ### 5. Intended-Domain Non-Vacuity Check -/

/-- Concrete intended-domain inhabitation check on `K_3` (`Fin 3`, boundary `B = {0}`, `p = 3`)
verifying that all hypotheses of `thm_p2_lyap_minimizer` hold simultaneously and produce a strictly
positive optimal energy value. -/
theorem exists_fin_three_p2_lyap_minimizer_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (B : Set (Fin 3))
      (_ : Fintype (InternalNode B)) (ω : Fin 3 → Fin 3 → ℝ) (p : ℝ)
      (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ),
      G.IsPosEdgeWeight ω ∧ IsDirichletConnected G B ∧ HasBoundaryEdge G B ∧ 2 < p ∧
      IsNonnegNodeWeight B ν ∧ ν ≠ 0 ∧ IsNonnegEdgeMeasure G μ ∧
      IsMinOn (lyapEdgeEReal G B ω p ν) {μ' : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ'} μ ∧
      0 < lyapEdge G B ω p ν μ := by
  classical
  let G : SimpleGraph (Fin 3) := completeGraph (Fin 3); let B : Set (Fin 3) := {0}
  let ω : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1; let p : ℝ := 3
  let ν : InternalNode B → ℝ := fun _ ↦ 1
  have hω : G.IsPosEdgeWeight ω := G.isPosEdgeWeight_const one_pos
  have hconn : IsDirichletConnected G B := (isDirichletConnected_iff G B).mpr <|
    Connected.mk (G := G.induce Bᶜ) (nonempty := ⟨⟨1, by simp [B]⟩⟩) fun ⟨a, _⟩ ⟨b, _⟩ ↦
      if hab : a = b then hab ▸ Reachable.refl _ else Adj.reachable hab
  have hbd : HasBoundaryEdge G B :=
    (hasBoundaryEdge_iff G B).mpr ⟨1, by simp [B], 0, by simp [B], by decide⟩
  have hp : 2 < p := by norm_num [p]
  have hν : IsNonnegNodeWeight B ν := (isNonnegNodeWeight_iff B ν).mpr fun _ ↦ zero_le_one
  have hν_ne : ν ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨1, by simp [B]⟩)
  let μ := optP2EdgeMeasure G B ω p ν
  have hlam₁ : 0 < firstP2Eigenvalue G B ω p ν :=
    firstP2Eigenvalue_pos G B hω hconn hp.le hbd hν hν_ne
  refine ⟨G, inferInstance, B, inferInstance, ω, p, ν, μ, hω, hconn, hbd, hp, hν, hν_ne,
    isNonnegEdgeMeasure_optP2EdgeMeasure G B ω p hν,
    isMinOn_lyapEdgeEReal_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp, ?_⟩
  rw [lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν hν_ne hp]
  exact mul_pos (by norm_num [p]) (Real.rpow_pos_of_pos hlam₁ _)

end OptimalEdgeMeasureAndMinimizer

end Papers.arxiv_2405_07056
