module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Stevenson, "Periodic Gravity-Capillary
   Roll Wave Solutions to the Inclined Viscous Shallow Water Equations in Two Dimensions",
   arXiv:2407.03478, https://arxiv.org/abs/2407.03478, DOI: https://doi.org/10.1137/24m1674406.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.SupIndep

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Abstract Multiparameter Bifurcation Theorem

Formalizes the transversality set $A_\star$, its openness in $\ker D_2 f(\lambda_\star, 0)$,
and the multiparameter bifurcation theorem with full local solution classification (`2_draft.tex`,
`arXiv:2407.03478`, Subsection *Abstract bifurcation*), verified under standard Lean axioms. For
the real $\ell^2(\mathbb{N}, \mathbb{R})$ counterexample demonstrating necessity of closedness of
the complement $Z$, see `Papers.arxiv_2407_03478.BifurcationCounterexample`.

## Main declarations

- `Papers.arxiv_2407_03478.bifurcationTransverseSet`,
  `Papers.arxiv_2407_03478.bifurcationTransverseSet_def`,
  `Papers.arxiv_2407_03478.mem_bifurcationTransverseSet_iff`,
  `Papers.arxiv_2407_03478.mem_bifurcationTransverseSet_iff_isCompl_linearIndependent`,
  `Papers.arxiv_2407_03478.mem_bifurcationTransverseSet_iff_bijective`,
  `Papers.arxiv_2407_03478.isOpen_bifurcationTransverseSet`,
  `Papers.arxiv_2407_03478.multiparameterBifurcation`.

## Source correspondence & errata

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
`\eqref{the direct sum set}` (`bifurcationTransverseSet`) and
`\label{theorem on multiparameter bifurcation}` (`multiparameterBifurcation`). The draft omits
`IsClosed (Z : Set X)`; necessity of this hypothesis is proved in
`Papers.arxiv_2407_03478.BifurcationCounterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_03478

open Filter Topology MeasureTheory
open scoped ContDiff unitInterval

/-! ### Transversality set $A_\star$ -/

/-- The smooth-bifurcation transversality set $A_\star \subseteq E_\star \setminus \{0\}$
consisting of nonzero kernel vectors $v \in E_\star$ for which
$Y = F_\star \oplus \bigoplus_{j=1}^n \mathrm{span}\, D_{1,j} D_2 f(\lambda_\star, 0) v$, where
$F_\star = \mathrm{ran}\, D_2 f(\lambda_\star, 0)$. -/
def bifurcationTransverseSet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × X → Y) (lamStar : EuclideanSpace ℝ (Fin n)) : Set X :=
  let D₂ : X →L[ℝ] Y :=
    fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  let EStar : Submodule ℝ X := LinearMap.ker (D₂ : X →ₗ[ℝ] Y)
  let FStar : Submodule ℝ Y := LinearMap.range (D₂ : X →ₗ[ℝ] Y)
  let d12 : X → Fin n → Y := fun v j ↦
    fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar (EuclideanSpace.single j 1)
  {v : X | v ∈ (EStar : Set X) ∧ v ≠ 0 ∧
    IsCompl FStar (⨆ j : Fin n, Submodule.span ℝ {d12 v j}) ∧
    iSupIndep (fun j : Fin n ↦ Submodule.span ℝ {d12 v j})}

/-- Definitional unfolding of `bifurcationTransverseSet`. -/
theorem bifurcationTransverseSet_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × X → Y) (lamStar : EuclideanSpace ℝ (Fin n)) :
    bifurcationTransverseSet f lamStar =
      let D₂ : X →L[ℝ] Y :=
        fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
      let EStar : Submodule ℝ X := LinearMap.ker (D₂ : X →ₗ[ℝ] Y)
      let FStar : Submodule ℝ Y := LinearMap.range (D₂ : X →ₗ[ℝ] Y)
      let d12 : X → Fin n → Y := fun v j ↦
        fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar (EuclideanSpace.single j 1)
      {v : X | v ∈ (EStar : Set X) ∧ v ≠ 0 ∧
        IsCompl FStar (⨆ j : Fin n, Submodule.span ℝ {d12 v j}) ∧
        iSupIndep (fun j : Fin n ↦ Submodule.span ℝ {d12 v j})} := by
  rfl

/-- Membership characterization of `bifurcationTransverseSet`. -/
@[simp, grind =]
theorem mem_bifurcationTransverseSet_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × X → Y} {lamStar : EuclideanSpace ℝ (Fin n)} {v : X} :
    v ∈ bifurcationTransverseSet f lamStar ↔
      v ∈ (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
          X →ₗ[ℝ] Y) : Set X) ∧
      v ≠ 0 ∧
      IsCompl
        (LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y))
        (⨆ j : Fin n, Submodule.span ℝ
          {fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar
            (EuclideanSpace.single j 1)}) ∧
      iSupIndep (fun j : Fin n ↦ Submodule.span ℝ
        {fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar
          (EuclideanSpace.single j 1)}) := by
  rfl

/-- Under positive finite codimension $\mathrm{codim}\, F_\star = n$, membership in
`bifurcationTransverseSet` is equivalent to algebraic complementarity of the span together with
linear independence of the mixed partial derivatives. -/
theorem mem_bifurcationTransverseSet_iff_isCompl_linearIndependent {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) × X → Y}
    {lamStar : EuclideanSpace ℝ (Fin n)}
    (hF_codim : Module.finrank ℝ (Y ⧸ LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y)) = n)
    {v : X} :
    v ∈ bifurcationTransverseSet f lamStar ↔
      v ∈ (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
          X →ₗ[ℝ] Y) : Set X) ∧
      v ≠ 0 ∧
      IsCompl
        (LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y))
        (Submodule.span ℝ (Set.range fun j : Fin n ↦
          fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar
            (EuclideanSpace.single j 1))) ∧
      LinearIndependent ℝ (fun j : Fin n ↦
        fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar
          (EuclideanSpace.single j 1)) := by
  set D₂ := fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  set FStar : Submodule ℝ Y := LinearMap.range (D₂ : X →ₗ[ℝ] Y)
  set d12 : Fin n → Y := fun j ↦
    fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar (EuclideanSpace.single j 1)
  set S : Submodule ℝ Y := Submodule.span ℝ (Set.range d12)
  have hS_eq : (⨆ j : Fin n, Submodule.span ℝ {d12 j}) = S := Submodule.span_range_eq_iSup.symm
  rw [mem_bifurcationTransverseSet_iff, hS_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hc, _⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hli⟩ ↦ ⟨hc, hli.iSupIndep_span_singleton⟩⟩
  have hS_dim : Module.finrank ℝ S = n :=
    (FStar.quotientEquivOfIsCompl S hc).finrank_eq.symm.trans hF_codim
  have : FiniteDimensional ℝ S := FiniteDimensional.of_finrank_pos (hn.trans_eq hS_dim.symm)
  let L : (Fin n → ℝ) →ₗ[ℝ] S :=
    { toFun := fun c ↦ ⟨∑ j : Fin n, c j • d12 j,
        Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun r a ↦ Subtype.ext (by simp [Finset.smul_sum, mul_smul]) }
  have hL_surj : Function.Surjective L := fun ⟨y, hy⟩ ↦ by
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy with ⟨c, hc'⟩
    exact ⟨c, Subtype.ext hc'⟩
  have hL_inj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Module.finrank_fin_fun ℝ).trans hS_dim.symm)).mpr hL_surj
  exact Fintype.linearIndependent_iff.mpr fun c hc' j ↦
    congrFun (hL_inj (Subtype.ext (by simpa [L] using hc') : L c = L 0)) j

/-- Under positive finite codimension $\mathrm{codim}\, F_\star = n$, membership in
`bifurcationTransverseSet` is equivalent to bijectivity of the combined synthesis map
$F_\star \times \mathbb{R}^n \to Y$. -/
theorem mem_bifurcationTransverseSet_iff_bijective {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) × X → Y}
    {lamStar : EuclideanSpace ℝ (Fin n)}
    (hF_codim : Module.finrank ℝ (Y ⧸ LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y)) = n)
    {v : X} :
    v ∈ bifurcationTransverseSet f lamStar ↔
      v ∈ (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
          X →ₗ[ℝ] Y) : Set X) ∧
      v ≠ 0 ∧
      Function.Bijective
        (fun p : LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
            ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
            X →ₗ[ℝ] Y) × (Fin n → ℝ) ↦
          (p.1 : Y) + ∑ j : Fin n, p.2 j •
            fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar
              (EuclideanSpace.single j 1)) := by
  rw [mem_bifurcationTransverseSet_iff_isCompl_linearIndependent hn hF_codim]
  set D₂ := fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  set FStar : Submodule ℝ Y := LinearMap.range (D₂ : X →ₗ[ℝ] Y)
  set d12 : Fin n → Y := fun j ↦
    fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar (EuclideanSpace.single j 1)
  set M : FStar × (Fin n → ℝ) → Y := fun p ↦ (p.1 : Y) + ∑ j : Fin n, p.2 j • d12 j
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨hc, hli⟩ ↦ ?_, fun hb ↦ ⟨?_, ?_⟩⟩
  · refine ⟨fun p q hpq ↦ ?_, fun y ↦ ?_⟩
    · have hdiff : ((p.1 : Y) - (q.1 : Y)) + ∑ j : Fin n, (p.2 j - q.2 j) • d12 j = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        calc ((p.1 : Y) - (q.1 : Y)) + (∑ j, p.2 j • d12 j - ∑ j, q.2 j • d12 j)
            = M p - M q := by dsimp [M]; abel
          _ = 0 := sub_eq_zero.mpr hpq
      have h0 : (p.1 : Y) - (q.1 : Y) = 0 := Submodule.disjoint_def.mp hc.disjoint _
        (FStar.sub_mem p.1.2 q.1.2) (by
          rw [eq_neg_of_add_eq_zero_left hdiff]; exact Submodule.neg_mem _ (Submodule.sum_mem _
            fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
      rw [h0, zero_add] at hdiff
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0)) (funext fun j ↦ sub_eq_zero.mp
        (Fintype.linearIndependent_iff.mp hli (fun i ↦ p.2 i - q.2 i) hdiff j))
    · obtain ⟨y₁, hy₁, _, hy₂, hy_eq⟩ :=
        Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := y))
      rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy₂ with ⟨c, hc'⟩
      exact ⟨(⟨y₁, hy₁⟩, c), by change (y₁ : Y) + ∑ j : Fin n, c j • d12 j = y; rw [hc', hy_eq]⟩
  · rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
    refine ⟨fun y hyF hyS ↦ ?_, fun y _ ↦ ?_⟩
    · rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hyS with ⟨c, hc⟩
      exact congrArg (fun p : FStar × (Fin n → ℝ) ↦ (p.1 : Y))
        (hb.injective (by simp [M, hc] : M (⟨y, hyF⟩, -c) = M (0, 0)))
    · obtain ⟨⟨y₀, _⟩, hy⟩ := hb.surjective y; rw [← hy]
      exact Submodule.add_mem_sup y₀.2
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · rw [Fintype.linearIndependent_iff]; intro c hc j
    exact congrFun (congrArg Prod.snd (hb.injective (by simp [M, hc] : M (0, c) = M (0, 0)))) j

private lemma partialSlice_contDiffOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n) × X)}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) × X → Y} (hf : ContDiffOn ℝ (2 : ℕ) f U)
    {lamStar : EuclideanSpace ℝ (Fin n)} (hmem : (lamStar, (0 : X)) ∈ U) :
    ContDiffAt ℝ 1 (fun lam : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ f (lam, (0 : X)) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X)
      lamStar :=
  (ContinuousLinearMap.precomp Y
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X)).contDiff.contDiffAt.comp lamStar
    (((hf.fderiv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hmem)).comp lamStar
      (contDiffAt_id.prodMk contDiffAt_const))

private lemma d12_eq_fderiv_partialSlice {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n) × X)}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) × X → Y} (hf : ContDiffOn ℝ (2 : ℕ) f U)
    {lamStar : EuclideanSpace ℝ (Fin n)} (hmem : (lamStar, (0 : X)) ∈ U)
    (v : X) (mu : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, v)) lamStar mu =
      (fderiv ℝ (fun lam : EuclideanSpace ℝ (Fin n) ↦
          fderiv ℝ f (lam, (0 : X)) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X)
        lamStar mu) v := by
  have hev := (ContinuousLinearMap.apply ℝ Y v).hasFDerivAt.comp lamStar
    ((partialSlice_contDiffOn hU hf hmem).differentiableAt one_ne_zero).hasFDerivAt
  exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] Y ↦ T mu) hev.fderiv

/-- The transversality set $A_\star$ is open in the kernel $E_\star$ whenever $f$ is $C^2$ near
$(\lambda_\star, 0)$ and $F_\star = \mathrm{ran}\, D_2 f(\lambda_\star, 0)$ is closed of
codimension $n > 0$ in $Y$. -/
theorem isOpen_bifurcationTransverseSet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n) × X)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) × X → Y} (hf : ContDiffOn ℝ (2 : ℕ) f U)
    {lamStar : EuclideanSpace ℝ (Fin n)} (hmem : (lamStar, (0 : X)) ∈ U)
    (hF_closed : IsClosed (LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y) : Set Y))
    (hF_codim : Module.finrank ℝ (Y ⧸ LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y)) = n) :
    IsOpen ((LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
        X →ₗ[ℝ] Y)).subtype ⁻¹'
      bifurcationTransverseSet f lamStar) := by
  set D₂ := fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  set EStar : Submodule ℝ X := LinearMap.ker (D₂ : X →ₗ[ℝ] Y)
  set FStar : Submodule ℝ Y := LinearMap.range (D₂ : X →ₗ[ℝ] Y)
  have hFcomp : CompleteSpace FStar := hF_closed.completeSpace_coe
  set Φ : EuclideanSpace ℝ (Fin n) → X →L[ℝ] Y := fun lam ↦
    fderiv ℝ f (lam, (0 : X)) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  set D₁₂ : Fin n → (X →L[ℝ] Y) := fun j ↦ fderiv ℝ Φ lamStar (EuclideanSpace.single j 1)
  let Mmap : EStar → ((FStar × (Fin n → ℝ)) →L[ℝ] Y) := fun v ↦
    FStar.subtypeL.comp (ContinuousLinearMap.fst ℝ FStar (Fin n → ℝ)) + ∑ j : Fin n,
      ContinuousLinearMap.smulRightL ℝ (FStar × (Fin n → ℝ)) Y
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ FStar (Fin n → ℝ))) (D₁₂ j (v : X))
  have hMcont : Continuous Mmap := continuous_const.add (continuous_finsetSum _ fun j _ ↦
    (ContinuousLinearMap.smulRightL ℝ (FStar × (Fin n → ℝ)) Y _).continuous.comp
      ((D₁₂ j).continuous.comp continuous_subtype_val))
  have hEq : (EStar.subtype ⁻¹' bifurcationTransverseSet f lamStar) =
      (fun v : EStar ↦ (v : X)) ⁻¹' {x : X | x ≠ 0} ∩
        Mmap ⁻¹' {T : (FStar × (Fin n → ℝ)) →L[ℝ] Y | T.IsInvertible} := by
    ext v; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_bifurcationTransverseSet_iff_bijective hn hF_codim]
    have hMapp : (fun p : FStar × (Fin n → ℝ) ↦ (p.1 : Y) + ∑ j : Fin n, p.2 j •
        fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, (v : X))) lamStar
          (EuclideanSpace.single j 1)) = ⇑(Mmap v) := funext fun p ↦ by
      simp only [Mmap, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearMap.coe_fst', sum_apply,
        ContinuousLinearMap.smulRightL_apply_apply]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [d12_eq_fderiv_partialSlice hU hf hmem (v : X) (EuclideanSpace.single j 1)]; rfl
    have hinv_iff : Function.Bijective (fun p : FStar × (Fin n → ℝ) ↦ (p.1 : Y) + ∑ j : Fin n,
        p.2 j • fderiv ℝ (fun lam ↦ fderiv ℝ f (lam, 0) (0, (v : X))) lamStar
          (EuclideanSpace.single j 1)) ↔ (Mmap v).IsInvertible := by
      rw [hMapp]; exact ⟨fun hb ↦ ⟨(LinearEquiv.ofBijective (Mmap v : (FStar × (Fin n → ℝ)) →ₗ[ℝ]
        Y) hb).toContinuousLinearEquivOfContinuous (Mmap v).continuous, rfl⟩, fun h ↦ h.bijective⟩
    exact ⟨fun ⟨_, hne, hbij⟩ ↦ ⟨hne, hinv_iff.mp hbij⟩,
      fun ⟨hne, hinv⟩ ↦ ⟨v.2, hne, hinv_iff.mpr hinv⟩⟩
  rw [hEq]; exact (isOpen_ne.preimage continuous_subtype_val).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hMcont)

/-! ### Multiparameter bifurcation theorem -/

private lemma partialFDerivX_eq_fderiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n) × X)}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) × X → Y}
    (hf : ContDiffOn ℝ ∞ f U) {lam : EuclideanSpace ℝ (Fin n)} {x : X} (hx : (lam, x) ∈ U) :
    fderiv ℝ (fun w ↦ f (lam, w)) x =
      fderiv ℝ f (lam, x) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X :=
  (((hf.differentiableOn (by simp) _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.comp x
    ((hasFDerivAt_const lam x).prodMk (hasFDerivAt_id x))).fderiv

private lemma tOp_isInvertible {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {n : ℕ} (D₂ : X →L[ℝ] Y) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (hF_closed : IsClosed (LinearMap.range (D₂ : X →ₗ[ℝ] Y) : Set Y))
    {Z : Submodule ℝ X} (hZ_compl : IsCompl (LinearMap.ker (D₂ : X →ₗ[ℝ] Y)) Z)
    (hZ_comp : CompleteSpace Z)
    (hbij : Function.Bijective (fun p : LinearMap.range (D₂ : X →ₗ[ℝ] Y) × (Fin n → ℝ) ↦
      (p.1 : Y) + ∑ j : Fin n, p.2 j • L (EuclideanSpace.single j 1))) :
    ContinuousLinearMap.IsInvertible
      (L.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) Z) +
        D₂.comp (Z.subtypeL.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) Z))) := by
  set FStar : Submodule ℝ Y := LinearMap.range (D₂ : X →ₗ[ℝ] Y)
  have hFcomp : CompleteSpace FStar := hF_closed.completeSpace_coe
  have hDZ_bij : Function.Bijective (fun z : Z ↦ (⟨D₂ (z : X), ⟨z, rfl⟩⟩ : FStar)) := by
    refine ⟨fun z₁ z₂ hz ↦ Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp
      hZ_compl.disjoint _ (LinearMap.mem_ker.mpr (by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hz)) (Z.sub_mem z₁.2 z₂.2))), ?_⟩
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨e, he, z, hz, hex⟩ :=
      Submodule.mem_sup.mp (hZ_compl.sup_eq_top ▸ Submodule.mem_top (x := x))
    have he0 : D₂ e = 0 := LinearMap.mem_ker.mp he
    exact ⟨⟨z, hz⟩, Subtype.ext (by change D₂ z = D₂ x; rw [← hex, map_add, he0, zero_add])⟩
  let eZ : Z ≃ₗ[ℝ] FStar := LinearEquiv.ofBijective
    { toFun := fun z : Z ↦ ⟨D₂ (z : X), ⟨z, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add D₂ _ _)
      map_smul' := fun r a ↦ Subtype.ext (map_smul D₂ r _) } hDZ_bij
  let eM : (FStar × (Fin n → ℝ)) ≃ₗ[ℝ] Y := LinearEquiv.ofBijective
    { toFun := fun p ↦ (p.1 : Y) + ∑ j : Fin n, p.2 j • L (EuclideanSpace.single j 1)
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add,
        Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun r a ↦ by simp only [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, mul_smul]; rfl } hbij
  let eTotal := (((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.prodCongr eZ).trans
    (LinearEquiv.prodComm ℝ (Fin n → ℝ) FStar)).trans eM
  let T := L.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) Z) +
    D₂.comp (Z.subtypeL.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) Z))
  have heTotal_eq : ∀ q : EuclideanSpace ℝ (Fin n) × Z, eTotal q = T q := fun ⟨lam, z⟩ ↦ by
    have hbasis : ∑ j : Fin n, lam j • EuclideanSpace.single j (1 : ℝ) = lam := by
      simpa only [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, PiLp.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr lam
    change (D₂ (z : X) : Y) + ∑ j : Fin n, lam j • L (EuclideanSpace.single j 1) =
      L lam + D₂ (z : X)
    rw [show ∑ j : Fin n, lam j • L (EuclideanSpace.single j 1) = L lam by
      simp_rw [← map_smul, ← map_sum, hbasis], add_comm]
  exact ⟨eTotal.toContinuousLinearEquivOfContinuous
    (T.continuous.congr fun q ↦ (heTotal_eq q).symm), ContinuousLinearMap.ext heTotal_eq⟩

/-- **Multiparameter bifurcation theorem with full local solution classification**:
given a smooth map $f : U \subseteq \mathbb{R}^n \times X \to Y$ vanishing along the trivial
branch $(\lambda_\star + \lambda, 0)$ such that $D_2 f(\lambda_\star, 0)$ has closed range
$F_\star$ of codimension $n$ and kernel $E_\star$ of dimension $n$, for every closed complement
$Z$ of $E_\star$ in $X$ and nonempty compact $K \subseteq A_\star$, there exist
$\varepsilon, r > 0$, an open neighborhood $\Omega \subseteq \mathbb{R} \times X$ of
$[-\varepsilon, \varepsilon] \times K$, and smooth maps $\Lambda : \Omega \to \mathbb{R}^n$,
$W : \Omega \to X$ parameterizing all local nontrivial solutions near $(\lambda_\star, 0)$ when
$K$ covers the unit sphere of $E_\star$. -/
private noncomputable def bifTOp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × X → Y) (lamStar : EuclideanSpace ℝ (Fin n))
    (Z : Submodule ℝ X)
    (v : LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y)) :
    EuclideanSpace ℝ (Fin n) × Z →L[ℝ] Y :=
  let D₂ := fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  (fderiv ℝ (fun lam' ↦ fderiv ℝ f (lam', 0) (0, (v : X))) lamStar).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) Z) +
    D₂.comp (Z.subtypeL.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) Z))

private lemma uniform_T_op_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n) × X)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) × X → Y} (hf2 : ContDiffOn ℝ (2 : ℕ) f U)
    {lamStar : EuclideanSpace ℝ (Fin n)} (hmem : (lamStar, (0 : X)) ∈ U)
    {Z : Submodule ℝ X}
    {K : Set X}
    (hK_E_compact : IsCompact ((LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y)).subtype ⁻¹' K))
    (hK_E_ne : ((LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y)).subtype ⁻¹' K).Nonempty)
    (hK_E_mem : ∀ {v : X}, v ∈ K → v ∈ LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y))
    (hT_inv : ∀ v : LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y),
      (v : X) ∈ K → (bifTOp f lamStar Z v).IsInvertible) :
    ∃ C > (0 : ℝ), ∀ (v : X) (hv : v ∈ K) (lam : EuclideanSpace ℝ (Fin n)) (z : Z),
      ‖lam‖ + ‖(z : X)‖ ≤ C * ‖bifTOp f lamStar Z ⟨v, hK_E_mem hv⟩ (lam, z)‖ := by
  set D₂ := fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  set EStar : Submodule ℝ X := LinearMap.ker (D₂ : X →ₗ[ℝ] Y)
  set K_E : Set EStar := EStar.subtype ⁻¹' K
  set Φ : EuclideanSpace ℝ (Fin n) → X →L[ℝ] Y := fun lam' ↦
    fderiv ℝ f (lam', 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  have hT_cont : Continuous (bifTOp f lamStar Z) := by
    have hTeq : bifTOp f lamStar Z = fun v : EStar ↦
        (ContinuousLinearMap.precomp Y
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) Z))
          ((fderiv ℝ Φ lamStar).flip (v : X)) +
        D₂.comp (Z.subtypeL.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) Z)) := by
      refine funext fun v ↦ ContinuousLinearMap.ext fun ⟨lam, z⟩ ↦ ?_
      simp only [bifTOp, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.precomp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.coe_fst']
      rw [show (fderiv ℝ (fun lam' ↦ fderiv ℝ f (lam', 0) (0, (v : X))) lamStar) lam =
          (fderiv ℝ Φ lamStar lam) (v : X) from
        d12_eq_fderiv_partialSlice hU hf2 hmem (v : X) lam]
      rfl
    rw [hTeq]
    exact ((ContinuousLinearMap.precomp Y
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) Z)).continuous.comp
        ((fderiv ℝ Φ lamStar).flip.continuous.comp continuous_subtype_val)).add continuous_const
  have hlocC : ∀ v ∈ K_E, ∃ (C_v δ_v : ℝ), 0 < C_v ∧ 0 < δ_v ∧
      ∀ w ∈ Metric.ball v δ_v, ∀ q : EuclideanSpace ℝ (Fin n) × Z,
        ‖q‖ ≤ C_v * ‖bifTOp f lamStar Z w q‖ := fun v hv ↦ by
    obtain ⟨e_v, he_v⟩ := hT_inv v hv
    let C₀ : ℝ := max ‖(e_v.symm : Y →L[ℝ] EuclideanSpace ℝ (Fin n) × Z)‖ 1
    have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have he_le : ∀ q : EuclideanSpace ℝ (Fin n) × Z, ‖q‖ ≤ C₀ * ‖bifTOp f lamStar Z v q‖ :=
      fun q ↦ by
        calc ‖q‖ = ‖(e_v.symm : Y →L[ℝ] EuclideanSpace ℝ (Fin n) × Z)
                (bifTOp f lamStar Z v q)‖ := by rw [← he_v]; simp
          _ ≤ ‖(e_v.symm : Y →L[ℝ] EuclideanSpace ℝ (Fin n) × Z)‖ *
                ‖bifTOp f lamStar Z v q‖ :=
              (e_v.symm : Y →L[ℝ] EuclideanSpace ℝ (Fin n) × Z).le_opNorm _
          _ ≤ C₀ * ‖bifTOp f lamStar Z v q‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    obtain ⟨δ_v, hδ_v, hball⟩ :=
      Metric.continuousAt_iff.mp hT_cont.continuousAt ((2 * C₀)⁻¹) (by positivity)
    refine ⟨2 * C₀, δ_v, by positivity, hδ_v, fun w hw q ↦ ?_⟩
    have hTw : ‖bifTOp f lamStar Z w - bifTOp f lamStar Z v‖ < (2 * C₀)⁻¹ := by
      simpa only [dist_eq_norm] using hball hw
    have h1 : ‖bifTOp f lamStar Z v q‖ ≤
        ‖bifTOp f lamStar Z w q‖ + (2 * C₀)⁻¹ * ‖q‖ := by
      rw [show bifTOp f lamStar Z v q =
        bifTOp f lamStar Z w q - (bifTOp f lamStar Z w - bifTOp f lamStar Z v) q by simp]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl
        (((bifTOp f lamStar Z w - bifTOp f lamStar Z v).le_opNorm q).trans
          (mul_le_mul_of_nonneg_right hTw.le (norm_nonneg _))))
    have h2 : ‖q‖ ≤ C₀ * ‖bifTOp f lamStar Z w q‖ + (1 / 2 : ℝ) * ‖q‖ :=
      (he_le q).trans ((mul_le_mul_of_nonneg_left h1 hC₀.le).trans_eq (by
        have := hC₀.ne'; field_simp))
    linarith only [h2]
  choose C_v δ_v hC_v hδ_v hball_v using hlocC
  obtain ⟨sK, hsK⟩ := hK_E_compact.elim_finite_subcover
    (fun v : K_E ↦ Metric.ball v.1 (δ_v v.1 v.2)) (fun _ ↦ Metric.isOpen_ball)
    (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hδ_v v hv)⟩)
  have hsK_ne : sK.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hK_E_ne; have hv0 := hsK hv₀; rw [Set.mem_iUnion₂] at hv0
    exact ⟨hv0.choose, hv0.choose_spec.1⟩
  let C₀ : ℝ := sK.sup' hsK_ne (fun i ↦ C_v i.1 i.2)
  have hC₀ : 0 < C₀ := by
    obtain ⟨i₀, hi₀⟩ := hsK_ne
    exact lt_of_lt_of_le (hC_v i₀.1 i₀.2) (Finset.le_sup' (fun i ↦ C_v i.1 i.2) hi₀)
  refine ⟨2 * C₀, by positivity, fun v hv lam z ↦ ?_⟩
  have hm := hsK (show (⟨v, hK_E_mem hv⟩ : EStar) ∈ K_E from hv)
  rw [Set.mem_iUnion₂] at hm; rcases hm with ⟨i, his, hvi⟩
  have hq := hball_v i.1 i.2 ⟨v, hK_E_mem hv⟩ hvi (lam, z)
  have hCi : C_v i.1 i.2 ≤ C₀ := Finset.le_sup' (fun j ↦ C_v j.1 j.2) his
  calc ‖lam‖ + ‖(z : X)‖ ≤ 2 * ‖(lam, z)‖ := by
        rw [Prod.norm_def]; change ‖lam‖ + ‖z‖ ≤ 2 * max ‖lam‖ ‖z‖
        linarith only [le_max_left ‖lam‖ ‖z‖, le_max_right ‖lam‖ ‖z‖]
    _ ≤ 2 * (C_v i.1 i.2 * ‖bifTOp f lamStar Z ⟨v, hK_E_mem hv⟩ (lam, z)‖) :=
        mul_le_mul_of_nonneg_left hq zero_le_two
    _ ≤ (2 * C₀) * ‖bifTOp f lamStar Z ⟨v, hK_E_mem hv⟩ (lam, z)‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hCi (norm_nonneg _)) zero_le_two

private lemma quadratic_remainder_bounds {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × X)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) × X → Y} (hf : ContDiffOn ℝ ∞ f U)
    {lamStar : EuclideanSpace ℝ (Fin n)} (hmem : (lamStar, (0 : X)) ∈ U) :
    let f₂ : EuclideanSpace ℝ (Fin n) × X → X →L[ℝ] Y := fun p ↦
      fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
    let Φ : EuclideanSpace ℝ (Fin n) → X →L[ℝ] Y := fun lam' ↦ f₂ (lam', 0)
    ∃ (δ M₁ M₂ : ℝ), 0 < δ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      Metric.ball (lamStar, (0 : X)) δ ⊆ U ∧
      (∀ p q, p ∈ Metric.ball (lamStar, (0 : X)) δ → q ∈ Metric.ball (lamStar, (0 : X)) δ →
        ‖f₂ p - f₂ q‖ ≤ M₁ * ‖p - q‖) ∧
      (∀ lam : EuclideanSpace ℝ (Fin n), ‖lam‖ < δ →
        ‖Φ (lamStar + lam) - Φ lamStar - fderiv ℝ Φ lamStar lam‖ ≤ M₂ * ‖lam‖ ^ 2) ∧
      (∀ (lam : EuclideanSpace ℝ (Fin n)) (a b : X), ‖lam‖ < δ → ‖a‖ < δ → ‖a + b‖ < δ →
        ‖f (lamStar + lam, a + b) - f (lamStar + lam, a) - f₂ (lamStar + lam, a) b‖ ≤
          M₁ * ‖b‖ ^ 2) := by
  intro f₂ Φ
  have hf₂_cd : ContDiffOn ℝ ∞ f₂ U :=
    (ContinuousLinearMap.precomp Y
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X)).contDiff.contDiffOn.comp
      (hf.fderiv_of_isOpen hU (by simp)) fun _ _ ↦ Set.mem_univ _
  have hDf₂_cont := (hf₂_cd.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
    (hU.mem_nhds hmem)
  have hΦ_cd : ContDiffAt ℝ 2 Φ lamStar :=
    ((hf₂_cd.of_le (by simp)).contDiffAt (hU.mem_nhds hmem)).comp lamStar
      (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨UΦ', hUΦ'_mem, hΦ_cd_on'⟩ := hΦ_cd.contDiffOn le_rfl (by simp)
  obtain ⟨UΦ, hUΦ_sub, hUΦ_open, hlam_UΦ⟩ := mem_nhds_iff.mp hUΦ'_mem
  have hΦ_cd_on : ContDiffOn ℝ 2 Φ UΦ := hΦ_cd_on'.mono hUΦ_sub
  have hD2Φ_cont := ((hΦ_cd_on.fderiv_of_isOpen hUΦ_open
    (by norm_num)).continuousOn_fderiv_of_isOpen hUΦ_open le_rfl).continuousAt
    (hUΦ_open.mem_nhds hlam_UΦ)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hmem)
    (hDf₂_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ f₂ (lamStar, (0 : X))‖))))
  obtain ⟨δ₂', hδ₂', hball₂⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hUΦ_open.mem_nhds hlam_UΦ)
    (hD2Φ_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ (fderiv ℝ Φ) lamStar‖))))
  let δ : ℝ := min δ₁ δ₂'; have hδ : 0 < δ := lt_min hδ₁ hδ₂'
  let M₁ : ℝ := ‖fderiv ℝ f₂ (lamStar, (0 : X))‖ + 1
  let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ Φ) lamStar‖ + 1
  have hM₁ : 0 ≤ M₁ := by positivity
  have hM₂ : 0 ≤ M₂ := by positivity
  have hf₂_lip : ∀ p q, p ∈ Metric.ball (lamStar, (0 : X)) δ →
      q ∈ Metric.ball (lamStar, (0 : X)) δ → ‖f₂ p - f₂ q‖ ≤ M₁ * ‖p - q‖ := fun p q hp hq ↦ by
    simpa only [dist_eq_norm] using
      (convex_ball (lamStar, (0 : X)) δ).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hf₂_cd.differentiableOn (by simp)) z
          (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).1).differentiableAt
          (hU.mem_nhds (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).1))
        (fun z hz ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).2.le) hq hp
  have hΦ_quad : ∀ lam : EuclideanSpace ℝ (Fin n), ‖lam‖ < δ →
      ‖Φ (lamStar + lam) - Φ lamStar - fderiv ℝ Φ lamStar lam‖ ≤ M₂ * ‖lam‖ ^ 2 := by
    intro lam hl
    have hcb : Metric.closedBall lamStar ‖lam‖ ⊆ Metric.ball lamStar δ₂' := fun y hy ↦
      lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (lt_of_lt_of_le hl (min_le_right _ _))
    have hdΦ : ∀ y ∈ Metric.closedBall lamStar ‖lam‖, DifferentiableAt ℝ (fderiv ℝ Φ) y :=
      fun y hy ↦ (((hΦ_cd_on.fderiv_of_isOpen hUΦ_open (by norm_num)).differentiableOn
        one_ne_zero y (hball₂ (hcb hy)).1).differentiableAt
        (hUΦ_open.mem_nhds (hball₂ (hcb hy)).1))
    have hlipΦ : ∀ y ∈ Metric.closedBall lamStar ‖lam‖,
        ‖fderiv ℝ Φ y - fderiv ℝ Φ lamStar‖ ≤ M₂ * ‖lam‖ := fun y hy ↦
      ((convex_closedBall lamStar ‖lam‖).norm_image_sub_le_of_norm_fderiv_le hdΦ
        (fun z hz ↦ (hball₂ (hcb hz)).2.le) (Metric.mem_closedBall_self (norm_nonneg lam))
        hy).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy) hM₂)
    have hy_mem : lamStar + lam ∈ Metric.closedBall lamStar ‖lam‖ := by simp
    have hmv := (convex_closedBall lamStar ‖lam‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy ↦ (hΦ_cd_on.differentiableOn (by norm_num) y
        (hball₂ (hcb hy)).1).differentiableAt (hUΦ_open.mem_nhds (hball₂ (hcb hy)).1))
      hlipΦ (Metric.mem_closedBall_self (norm_nonneg lam)) hy_mem
    simpa only [add_sub_cancel_left, mul_assoc, sq] using hmv
  have hrem_f : ∀ (lam : EuclideanSpace ℝ (Fin n)) (a b : X), ‖lam‖ < δ → ‖a‖ < δ →
      ‖a + b‖ < δ → ‖f (lamStar + lam, a + b) - f (lamStar + lam, a) - f₂ (lamStar + lam, a) b‖
        ≤ M₁ * ‖b‖ ^ 2 := fun lam a b hlam ha hab ↦ by
    have hseg : ∀ w ∈ segment ℝ a (a + b),
        (lamStar + lam, w) ∈ Metric.ball (lamStar, (0 : X)) δ := by
      rintro w hw; rw [segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩
      have hw_eq : (1 - t) • a + t • (a + b) = a + t • b := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      have hnorm_w : ‖a + t • b‖ < δ := by
        simpa only [hw_eq, mem_ball_zero_iff] using (convex_ball (0 : X) δ)
          (mem_ball_zero_iff.mpr ha) (mem_ball_zero_iff.mpr hab)
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      change dist (lamStar + lam, (1 - t) • a + t • (a + b)) (lamStar, (0 : X)) < δ
      rw [hw_eq, dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left, sub_zero, Prod.norm_def,
        max_lt_iff]; exact ⟨hlam, hnorm_w⟩
    have hg_bd : ∀ w ∈ segment ℝ a (a + b),
        ‖fderiv ℝ (fun w' ↦ f (lamStar + lam, w')) w - f₂ (lamStar + lam, a)‖ ≤ M₁ * ‖b‖ := by
      intro w hw; rw [partialFDerivX_eq_fderiv hU hf
        (hball₁ (Metric.ball_subset_ball (min_le_left _ _) (hseg w hw))).1]
      have hwb : ‖w - a‖ ≤ ‖b‖ := by
        rw [segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩
        rw [show (1 - t) • a + t • (a + b) - a = t • b by
          rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel_left],
          norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg b) ht.2
      have hlip := hf₂_lip _ _ (hseg w hw) (hseg a (left_mem_segment ℝ a (a + b)))
      rw [show ‖(lamStar + lam, w) - (lamStar + lam, a)‖ = ‖w - a‖ by simp [Prod.norm_def]]
        at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hwb hM₁)
    have hmv := (convex_segment a (a + b)).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw ↦ ((hf.differentiableOn (by simp) _ (hball₁ (Metric.ball_subset_ball
        (min_le_left _ _) (hseg w hw))).1).differentiableAt (hU.mem_nhds (hball₁
        (Metric.ball_subset_ball (min_le_left _ _) (hseg w hw))).1)).comp w
        ((differentiableAt_const _).prodMk differentiableAt_id))
      hg_bd (left_mem_segment ℝ a (a + b)) (right_mem_segment ℝ a (a + b))
    simpa only [Function.comp_apply, add_sub_cancel_left, mul_assoc, sq] using hmv
  exact ⟨δ, M₁, M₂, hδ, hM₁, hM₂,
    fun p hp ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hp)).1, hf₂_lip, hΦ_quad, hrem_f⟩

private lemma multiparameterBifurcation_totality {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n) × X)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) × X → Y} (hf : ContDiffOn ℝ ∞ f U)
    {lamStar : EuclideanSpace ℝ (Fin n)} (hmem : (lamStar, (0 : X)) ∈ U)
    (hf_triv : ∀ lam, (lamStar + lam, (0 : X)) ∈ U → f (lamStar + lam, 0) = 0)
    {Z : Submodule ℝ X}
    (hTop : Submodule.IsTopCompl (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y)) Z)
    {K : Set X} (hK_ne : K.Nonempty)
    (hK_E_mem : ∀ {v : X}, v ∈ K → v ∈ LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y))
    (hKsphere : {v ∈ (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y) :
      Set X) | ‖v‖ = 1} ⊆ K)
    (hC_unif : ∃ C > (0 : ℝ), ∀ (v : X) (hv : v ∈ K) (lam : EuclideanSpace ℝ (Fin n)) (z : Z),
      ‖lam‖ + ‖(z : X)‖ ≤ C * ‖bifTOp f lamStar Z ⟨v, hK_E_mem hv⟩ (lam, z)‖)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {Λ : ℝ × X → EuclideanSpace ℝ (Fin n)} {W : ℝ × X → X}
    (hpart1 : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
      Λ (α, v) ∈ Metric.ball 0 r ∧ W (α, v) ∈ (Z : Set X) ∩ Metric.ball 0 r ∧
      (lamStar + Λ (α, v), α • (v + W (α, v))) ∈ U ∧
      f (lamStar + Λ (α, v), α • (v + W (α, v))) = 0)
    (hpart2 : ∀ α ∈ Set.Icc (-ε) ε, α ≠ 0 → ∀ v ∈ K,
      ∀ lam ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ z ∈ (Z : Set X) ∩ Metric.ball 0 r,
      (lamStar + lam, α • (v + z)) ∈ U → f (lamStar + lam, α • (v + z)) = 0 →
      lam = Λ (α, v) ∧ z = W (α, v)) :
    ∃ U₁, IsOpen U₁ ∧ (lamStar, (0 : X)) ∈ U₁ ∧ U₁ ⊆ U ∧
      ∀ p ∈ U₁, f p = 0 ↔ p.2 = 0 ∨
        ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ K, p = (lamStar + Λ (α, v), α • (v + W (α, v))) := by
  set D₂ := fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  set EStar : Submodule ℝ X := LinearMap.ker (D₂ : X →ₗ[ℝ] Y)
  let projE := EStar.projectionOntoL Z hTop
  let projZ := Z.projectionOntoL EStar hTop.symm
  have hproj_sum : ∀ x : X, (projE x : X) + (projZ x : X) = x :=
    Submodule.projectionL_add_projectionL_eq_self hTop
  obtain ⟨C, hC, hC_unif⟩ := hC_unif
  obtain ⟨δ, M₁, M₂, hδ, hM₁, hM₂, hδU, hf₂_lip, hΦ_quad, hrem_f⟩ :=
    quadratic_remainder_bounds hU hf hmem
  let f₂ : EuclideanSpace ℝ (Fin n) × X → X →L[ℝ] Y := fun p ↦
    fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  let Φ : EuclideanSpace ℝ (Fin n) → X →L[ℝ] Y := fun lam' ↦ f₂ (lam', 0)
  have hf2 : ContDiffOn ℝ (2 : ℕ) f U := hf.of_le (by simp)
  let κ : ℝ :=
    min (δ / 2) (min ε (min (1 / (2 * C * (3 * M₁ + M₂) + 1)) (r / (2 * C * M₁ + 1))))
  have hκ : 0 < κ := lt_min (half_pos hδ) (lt_min hε (lt_min (by positivity) (by positivity)))
  have hκ_δ : 2 * κ ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans_eq (by ring)
  have hκ_ε : κ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_abs : C * (3 * M₁ + M₂) * κ ≤ 1 / 2 := by
    have hle : κ ≤ 1 / (2 * C * (3 * M₁ + M₂) + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : 0 < 2 * C * (3 * M₁ + M₂) + 1 := by positivity
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
      (by rw [mul_one_div, div_le_div_iff₀ hden two_pos]; linarith only [hden])
  have hκ_r : (2 * C * M₁ + 1) * κ ≤ r := by
    have hle : κ ≤ r / (2 * C * M₁ + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 2 * C * M₁ + 1 := by positivity
    exact (mul_le_mul_of_nonneg_left hle hpos.le).trans_eq (mul_div_cancel₀ r hpos.ne')
  let U₁ : Set (EuclideanSpace ℝ (Fin n) × X) :=
    {p | ‖p.1 - lamStar‖ < κ ∧ ‖(projE p.2 : X)‖ < κ ∧ ‖(projZ p.2 : X)‖ < κ}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_Iio.preimage (continuous_fst.sub continuous_const).norm).inter
      ((isOpen_Iio.preimage (continuous_subtype_val.comp (projE.continuous.comp
        continuous_snd)).norm).inter (isOpen_Iio.preimage (continuous_subtype_val.comp
          (projZ.continuous.comp continuous_snd)).norm))
  have hU₁_sub : U₁ ⊆ U := fun ⟨lam', x⟩ ⟨h1, h2, h3⟩ ↦ by
    have hxnorm : ‖x‖ < δ :=
      (hproj_sum x ▸ norm_add_le _ _).trans_lt (by linarith only [h2, h3, hκ_δ])
    have hball : (lam', x) ∈ Metric.ball (lamStar, (0 : X)) δ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, Prod.norm_def, max_lt_iff]
      exact ⟨lt_of_lt_of_le h1 (by linarith only [hκ, hκ_δ]), hxnorm⟩
    exact hδU hball
  refine ⟨U₁, hU₁_open, ⟨by simpa using hκ, by simpa using hκ, by simpa using hκ⟩, hU₁_sub,
    fun p hpU₁ ↦ ⟨fun hfp ↦ ?_, ?_⟩⟩
  · rcases p with ⟨lam', x⟩; set lam := lam' - lamStar
    have hlam'_eq : lam' = lamStar + lam := by simp [lam]
    set w := projE x; set z := projZ x
    have hx_eq : x = (w : X) + (z : X) := (hproj_sum x).symm
    have hlam_norm : ‖lam‖ < κ := hpU₁.1; have hw_norm : ‖(w : X)‖ < κ := hpU₁.2.1
    have hz_norm : ‖(z : X)‖ < κ := hpU₁.2.2
    have hlam_δ : ‖lam‖ < δ := lt_of_lt_of_le hlam_norm (by linarith only [hκ, hκ_δ])
    have hw_δ : ‖(w : X)‖ < δ := lt_of_lt_of_le hw_norm (by linarith only [hκ, hκ_δ])
    have hz_δ : ‖(z : X)‖ < δ := lt_of_lt_of_le hz_norm (by linarith only [hκ, hκ_δ])
    have h0ball : (lamStar + lam, (0 : X)) ∈ Metric.ball (lamStar, (0 : X)) δ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left, sub_zero,
        Prod.norm_def, norm_zero, max_lt_iff]; exact ⟨hlam_δ, hδ⟩
    have hf0 : f (lamStar + lam, 0) = 0 := hf_triv lam (hδU h0ball)
    by_cases hw0 : (w : X) = 0
    · left; obtain ⟨v₀, hv₀⟩ := hK_ne
      have hfp' : f (lamStar + lam, (z : X)) = 0 := by
        simpa only [hlam'_eq, hx_eq, hw0, zero_add] using hfp
      have hrem1 : ‖f (lamStar + lam, (z : X)) - f (lamStar + lam, 0) -
          f₂ (lamStar + lam, 0) (z : X)‖ ≤ M₁ * ‖(z : X)‖ ^ 2 := by
        simpa only [zero_add] using
          hrem_f lam 0 (z : X) hlam_δ (by simpa using hδ) (by simpa using hz_δ)
      have hrem2 : ‖(f₂ (lamStar + lam, 0) - f₂ (lamStar, 0)) (z : X)‖ ≤
          M₁ * ‖lam‖ * ‖(z : X)‖ := by
        have hlip := hf₂_lip _ _ h0ball (Metric.mem_ball_self hδ)
        rw [show ‖(lamStar + lam, (0 : X)) - (lamStar, (0 : X))‖ = ‖lam‖ by
          simp [Prod.norm_def]] at hlip
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
      have hDz_eq : D₂ (z : X) = -((f (lamStar + lam, (z : X)) - f (lamStar + lam, 0) -
          f₂ (lamStar + lam, 0) (z : X)) +
          (f₂ (lamStar + lam, 0) - f₂ (lamStar, 0)) (z : X)) := by
        rw [hfp', hf0, sub_zero, zero_sub, sub_apply,
          show f₂ (lamStar, 0) (z : X) = D₂ (z : X) from rfl]; abel
      have hz_le : ‖(z : X)‖ ≤ C * ‖D₂ (z : X)‖ := by
        have hz0 := hC_unif v₀ hv₀ 0 z
        change ‖(0 : EuclideanSpace ℝ (Fin n))‖ + ‖(z : X)‖ ≤ C *
          ‖(fderiv ℝ (fun lam' ↦ fderiv ℝ f (lam', 0) (0, v₀)) lamStar) 0 + D₂ (z : X)‖ at hz0
        simpa using hz0
      have hDz_le : ‖D₂ (z : X)‖ ≤ M₁ * ‖(z : X)‖ ^ 2 + M₁ * ‖lam‖ * ‖(z : X)‖ :=
        (hDz_eq ▸ norm_neg _).trans_le ((norm_add_le _ _).trans (add_le_add hrem1 hrem2))
      have hprod : C * (M₁ * ‖(z : X)‖ ^ 2 + M₁ * ‖lam‖ * ‖(z : X)‖) ≤
          C * (3 * M₁ + M₂) * κ * ‖(z : X)‖ := by
        have hlin : M₁ * (‖(z : X)‖ + ‖lam‖) ≤ (3 * M₁ + M₂) * κ := by
          nlinarith only [hz_norm, hlam_norm, hM₁, hM₂, hκ]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlin hC.le) (norm_nonneg (z : X))
        linarith only [hmul, show C * (M₁ * (‖(z : X)‖ + ‖lam‖)) * ‖(z : X)‖ =
          C * (M₁ * ‖(z : X)‖ ^ 2 + M₁ * ‖lam‖ * ‖(z : X)‖) by ring,
          show C * ((3 * M₁ + M₂) * κ) * ‖(z : X)‖ = C * (3 * M₁ + M₂) * κ * ‖(z : X)‖ by ring]
      have hz_half : ‖(z : X)‖ ≤ (1 / 2 : ℝ) * ‖(z : X)‖ :=
        (hz_le.trans (mul_le_mul_of_nonneg_left hDz_le hC.le)).trans
          (hprod.trans (mul_le_mul_of_nonneg_right hκ_abs (norm_nonneg _)))
      simp [hx_eq, hw0, norm_eq_zero.mp (by linarith only [hz_half, norm_nonneg (z : X)])]
    · right
      set α : ℝ := ‖(w : X)‖
      have hα_pos : 0 < α := norm_pos_iff.mpr hw0
      have hα_ne : α ≠ 0 := hα_pos.ne'
      set v : X := α⁻¹ • (w : X)
      have hvE : v ∈ EStar := EStar.smul_mem α⁻¹ w.2
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hα_pos.le, inv_mul_cancel₀ hα_ne]
      have hvK : v ∈ K := hKsphere ⟨hvE, hv_norm⟩
      have hαv_eq : α • v = (w : X) := smul_inv_smul₀ hα_ne _
      have hα_Icc : α ∈ Set.Icc (-ε) ε :=
        ⟨by linarith only [hα_pos, hε], le_trans hw_norm.le hκ_ε⟩
      let I₁ := f (lamStar + lam, α • v + (z : X)) - f (lamStar + lam, α • v) -
        f₂ (lamStar + lam, α • v) (z : X)
      let I₂ := (f₂ (lamStar + lam, α • v) - f₂ (lamStar, 0)) (z : X)
      let II₁ := f (lamStar + lam, α • v) - f (lamStar + lam, 0) - f₂ (lamStar + lam, 0) (α • v)
      let II₂ := (Φ (lamStar + lam) - Φ lamStar - fderiv ℝ Φ lamStar lam) (α • v)
      have hΦ0 : Φ lamStar (α • v) = 0 := by
        change D₂ (α • v) = 0
        rw [hαv_eq]
        exact LinearMap.mem_ker.mp w.2
      have hfderiv_mix : (fderiv ℝ Φ lamStar lam) (α • v) =
          fderiv ℝ (fun lam'' ↦ fderiv ℝ f (lam'', 0) (0, v)) lamStar (α • lam) := by
        rw [map_smul, ← d12_eq_fderiv_partialSlice hU hf2 hmem v lam, map_smul]
      have hdecomp : bifTOp f lamStar Z ⟨v, hvE⟩ (α • lam, z) + (I₁ + I₂ + II₁ + II₂) = 0 := by
        have hfp'' : f (lamStar + lam, α • v + (z : X)) = 0 := by
          simpa only [hlam'_eq, hx_eq, hαv_eq] using hfp
        have hΦav : Φ lamStar (α • v) = 0 := hΦ0
        have hf20 : f₂ (lamStar + lam, 0) (α • v) = Φ (lamStar + lam) (α • v) := rfl
        simp only [bifTOp, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          Submodule.coe_subtypeL, Submodule.coe_subtype, ← hfderiv_mix, I₁, I₂, II₁, II₂,
          sub_apply, hΦav, hf20, sub_zero,
          show f₂ (lamStar, 0) (z : X) = fderiv ℝ f (lamStar, 0)
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X (z : X)) from rfl, hfp'', hf0]
        abel
      have hI₁ : ‖I₁‖ ≤ M₁ * ‖(z : X)‖ ^ 2 := by
        simpa only [I₁, hαv_eq] using hrem_f lam (w : X) (z : X) hlam_δ hw_δ
          (lt_of_le_of_lt (norm_add_le _ _) (by linarith only [hw_norm, hz_norm, hκ_δ]))
      have hI₂ : ‖I₂‖ ≤ M₁ * (‖lam‖ + α) * ‖(z : X)‖ := by
        have hball_lv : (lamStar + lam, α • v) ∈ Metric.ball (lamStar, (0 : X)) δ := by
          rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left, sub_zero,
            Prod.norm_def, hαv_eq, max_lt_iff]; exact ⟨hlam_δ, hw_δ⟩
        have hdist : ‖(lamStar + lam, α • v) - (lamStar, (0 : X))‖ ≤ ‖lam‖ + α := by
          simp only [Prod.mk_sub_mk, add_sub_cancel_left, sub_zero, Prod.norm_def, hαv_eq]
          exact max_le (by linarith only [hα_pos]) (by linarith only [norm_nonneg lam])
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((hf₂_lip _ _ hball_lv (Metric.mem_ball_self hδ)).trans
            (mul_le_mul_of_nonneg_left hdist hM₁)) (norm_nonneg _))
      have hII₁ : ‖II₁‖ ≤ M₁ * α ^ 2 := by
        simpa only [II₁, zero_add, hαv_eq] using
          hrem_f lam 0 (α • v) hlam_δ (by simpa using hδ) (by simpa [hαv_eq] using hw_δ)
      have hII₂ : ‖II₂‖ ≤ M₂ * ‖lam‖ * ‖α • lam‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
          (hΦ_quad lam hlam_δ) (norm_nonneg (α • v))).trans_eq (by
            rw [hαv_eq, norm_smul, Real.norm_of_nonneg hα_pos.le]; ring))
      have hTop_norm : ‖bifTOp f lamStar Z ⟨v, hvE⟩ (α • lam, z)‖ ≤
          (3 * M₁ + M₂) * κ * (‖α • lam‖ + ‖(z : X)‖) + M₁ * α ^ 2 := by
        rw [eq_neg_of_add_eq_zero_left hdecomp, norm_neg]
        have hsum4 : ‖I₁ + I₂ + II₁ + II₂‖ ≤ ‖I₁‖ + ‖I₂‖ + ‖II₁‖ + ‖II₂‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le]
        have h1κ : ‖I₁‖ ≤ M₁ * κ * ‖(z : X)‖ := by
          have hz_le_κ : ‖(z : X)‖ ^ 2 ≤ κ * ‖(z : X)‖ := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hz_norm.le (norm_nonneg _)
          exact hI₁.trans ((mul_le_mul_of_nonneg_left hz_le_κ hM₁).trans_eq (mul_assoc _ _ _).symm)
        have h2κ : ‖I₂‖ ≤ 2 * M₁ * κ * ‖(z : X)‖ := by
          have hsum_le : ‖lam‖ + α ≤ 2 * κ := by
            change ‖lam‖ + ‖(w : X)‖ ≤ 2 * κ; linarith only [hlam_norm, hw_norm]
          exact hI₂.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hM₁)
            (norm_nonneg (z : X))).trans_eq (by ring))
        have h3κ : ‖II₂‖ ≤ M₂ * κ * ‖α • lam‖ :=
          hII₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_norm.le hM₂)
            (norm_nonneg (α • lam)))
        have hnz1 : 0 ≤ 3 * M₁ * κ * ‖α • lam‖ :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₁) hκ.le) (norm_nonneg _)
        have hnz2 : 0 ≤ M₂ * κ * ‖(z : X)‖ :=
          mul_nonneg (mul_nonneg hM₂ hκ.le) (norm_nonneg _)
        have hsplit : (3 * M₁ + M₂) * κ * (‖α • lam‖ + ‖(z : X)‖) =
            M₁ * κ * ‖(z : X)‖ + 2 * M₁ * κ * ‖(z : X)‖ + M₂ * κ * ‖α • lam‖ +
              3 * M₁ * κ * ‖α • lam‖ + M₂ * κ * ‖(z : X)‖ := by ring
        linarith only [hsum4, h1κ, h2κ, hII₁, h3κ, hnz1, hnz2, hsplit]
      have hmain_le : ‖α • lam‖ + ‖(z : X)‖ ≤ 2 * C * M₁ * α ^ 2 := by
        have h12 := (hC_unif v hvK (α • lam) z).trans
          (mul_le_mul_of_nonneg_left hTop_norm hC.le)
        have h3 := mul_le_mul_of_nonneg_right hκ_abs
          (add_nonneg (norm_nonneg (α • lam)) (norm_nonneg (z : X)))
        have hfac : C * ((3 * M₁ + M₂) * κ * (‖α • lam‖ + ‖(z : X)‖) + M₁ * α ^ 2) =
            C * (3 * M₁ + M₂) * κ * (‖α • lam‖ + ‖(z : X)‖) + C * M₁ * α ^ 2 := by ring
        linarith only [h12, h3, hfac]
      let z' : Z := α⁻¹ • z
      have hz'_norm : α * ‖(z' : X)‖ = ‖(z : X)‖ := by
        rw [← Real.norm_of_nonneg hα_pos.le, ← norm_smul]
        exact congrArg norm (smul_inv_smul₀ hα_ne _)
      have hdiv : α * (‖lam‖ + ‖(z' : X)‖) ≤ α * (2 * C * M₁ * α) :=
        calc α * (‖lam‖ + ‖(z' : X)‖)
            = ‖α • lam‖ + ‖(z : X)‖ := by
              rw [mul_add, hz'_norm, norm_smul, Real.norm_of_nonneg hα_pos.le]
          _ ≤ 2 * C * M₁ * α ^ 2 := hmain_le
          _ = α * (2 * C * M₁ * α) := by ring
      have hsum_r : ‖lam‖ + ‖(z' : X)‖ < r := by
        have hle := (le_of_mul_le_mul_left hdiv hα_pos).trans
          (by linarith only [hα_pos] : 2 * C * M₁ * α ≤ (2 * C * M₁ + 1) * α)
        have hα_lt : α < κ := hw_norm
        have hmul_lt : (2 * C * M₁ + 1) * α < (2 * C * M₁ + 1) * κ :=
          mul_lt_mul_of_pos_left hα_lt (by positivity)
        exact hle.trans_lt (hmul_lt.trans_le hκ_r)
      have hlam_ball : lam ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r :=
        mem_ball_zero_iff.mpr (by linarith only [hsum_r, norm_nonneg (z' : X)])
      have hz'_ball : (z' : X) ∈ (Z : Set X) ∩ Metric.ball (0 : X) r :=
        ⟨z'.2, mem_ball_zero_iff.mpr (by linarith only [hsum_r, norm_nonneg lam])⟩
      have hp_eq : (lamStar + lam, α • (v + (z' : X))) = (lam', x) := by
        refine Prod.ext hlam'_eq.symm ?_
        change α • (v + (α⁻¹ • (z : X))) = x
        rw [smul_add, hαv_eq, smul_inv_smul₀ hα_ne, ← hx_eq]
      obtain ⟨hlam_eq, hz'_eq⟩ := hpart2 α hα_Icc hα_ne v hvK lam hlam_ball (z' : X) hz'_ball
        (by rw [hp_eq]; exact hU₁_sub hpU₁) (by rw [hp_eq]; exact hfp)
      refine ⟨α, hα_Icc, v, hvK, ?_⟩
      rw [hlam_eq, hz'_eq] at hp_eq
      exact hp_eq.symm
  · rintro (hp2 | ⟨α, hα, v, hv, hp_eq⟩)
    · have hp_triv : (lamStar + (p.1 - lamStar), (0 : X)) = p := by ext <;> simp [hp2]
      rw [← hp_triv]; exact hf_triv (p.1 - lamStar) (by rw [hp_triv]; exact hU₁_sub hpU₁)
    · rw [hp_eq]; exact (hpart1 α hα v hv).2.2.2

/-- **Multiparameter bifurcation theorem with full local solution classification**:
given a smooth map $f : U \subseteq \mathbb{R}^n \times X \to Y$ vanishing along the trivial
branch $(\lambda_\star + \lambda, 0)$ such that $D_2 f(\lambda_\star, 0)$ has closed range
$F_\star$ of codimension $n$ and kernel $E_\star$ of dimension $n$, for every closed complement
$Z$ of $E_\star$ in $X$ and nonempty compact $K \subseteq A_\star$, there exist
$\varepsilon, r > 0$, an open neighborhood $\Omega \subseteq \mathbb{R} \times X$ of
$[-\varepsilon, \varepsilon] \times K$, and smooth maps $\Lambda : \Omega \to \mathbb{R}^n$,
$W : \Omega \to X$ parameterizing all local nontrivial solutions near $(\lambda_\star, 0)$ when
$K$ covers the unit sphere of $E_\star$. -/
theorem multiparameterBifurcation {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n) × X)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) × X → Y} (hf : ContDiffOn ℝ ∞ f U)
    {lamStar : EuclideanSpace ℝ (Fin n)} (hmem : (lamStar, (0 : X)) ∈ U)
    (hf_triv : ∀ lam, (lamStar + lam, (0 : X)) ∈ U → f (lamStar + lam, 0) = 0)
    (hF_closed : IsClosed (LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y) : Set Y))
    (hE_dim : Module.finrank ℝ (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y)) = n)
    (hF_codim : Module.finrank ℝ (Y ⧸ LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y)) = n)
    {Z : Submodule ℝ X}
    (hZ_compl : IsCompl (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
      X →ₗ[ℝ] Y)) Z)
    (hZ_closed : IsClosed (Z : Set X))
    {K : Set X} (hK_sub : K ⊆ bifurcationTransverseSet f lamStar)
    (hK_compact : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ Ω : Set (ℝ × X),
      IsOpen Ω ∧ Set.Icc (-ε) ε ×ˢ K ⊆ Ω ∧
      ∃ Λ : ℝ × X → EuclideanSpace ℝ (Fin n), ∃ W : ℝ × X → X,
        ContDiffOn ℝ ∞ Λ Ω ∧ ContDiffOn ℝ ∞ W Ω ∧
        (∀ v ∈ K, Λ (0, v) = 0 ∧ W (0, v) = 0) ∧
        (∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
          Λ (α, v) ∈ Metric.ball 0 r ∧ W (α, v) ∈ (Z : Set X) ∩ Metric.ball 0 r ∧
          (lamStar + Λ (α, v), α • (v + W (α, v))) ∈ U ∧
          f (lamStar + Λ (α, v), α • (v + W (α, v))) = 0) ∧
        (∀ α ∈ Set.Icc (-ε) ε, α ≠ 0 → ∀ v ∈ K,
          ∀ lam ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          ∀ z ∈ (Z : Set X) ∩ Metric.ball 0 r,
          (lamStar + lam, α • (v + z)) ∈ U → f (lamStar + lam, α • (v + z)) = 0 →
          lam = Λ (α, v) ∧ z = W (α, v)) ∧
        ({v ∈ (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
            ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
            X →ₗ[ℝ] Y) : Set X) | ‖v‖ = 1} ⊆ K →
          ∃ U₁, IsOpen U₁ ∧ (lamStar, (0 : X)) ∈ U₁ ∧ U₁ ⊆ U ∧
            ∀ p ∈ U₁, f p = 0 ↔ p.2 = 0 ∨
              ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ K,
                p = (lamStar + Λ (α, v), α • (v + W (α, v)))) := by
  classical
  set D₂ := fderiv ℝ f (lamStar, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
  set EStar : Submodule ℝ X := LinearMap.ker (D₂ : X →ₗ[ℝ] Y)
  have hE_fin : FiniteDimensional ℝ EStar :=
    FiniteDimensional.of_finrank_pos (hn.trans_eq hE_dim.symm)
  have hE_closed : IsClosed (EStar : Set X) := Submodule.isClosed_of_finiteDimensional EStar
  have hTop : Submodule.IsTopCompl EStar Z :=
    Submodule.IsCompl.isTopCompl_of_isClosed hZ_compl hE_closed hZ_closed
  have hE_comp : CompleteSpace EStar := hE_closed.completeSpace_coe
  have hZ_comp : CompleteSpace Z := hZ_closed.completeSpace_coe
  let projE := EStar.projectionOntoL Z hTop
  let φ : ((ℝ × EStar) × (EuclideanSpace ℝ (Fin n) × Z)) × ℝ → EuclideanSpace ℝ (Fin n) × X :=
    fun q ↦ (lamStar + q.1.2.1, (q.2 * q.1.1.1) • ((q.1.1.2 : X) + (q.1.2.2 : X)))
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_const.add (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
      ((contDiff_snd.mul (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))).smul
        ((EStar.subtypeL.contDiff.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).add
          (Z.subtypeL.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
  let Wset := φ ⁻¹' U; have hWset : IsOpen Wset := hU.preimage hφ_cd.continuous
  let V : Set ((ℝ × EStar) × (EuclideanSpace ℝ (Fin n) × Z)) :=
    {p | ∀ τ ∈ Set.Icc (0 : ℝ) 1, (p, τ) ∈ Wset}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]; intro p₀ hp₀
    have hsub : ({p₀} : Set ((ℝ × EStar) × (EuclideanSpace ℝ (Fin n) × Z))) ×ˢ
        Set.Icc (0 : ℝ) 1 ⊆ Wset := by
      rintro ⟨p, τ⟩ ⟨hp, hτ⟩; rw [Set.mem_singleton_iff] at hp; subst hp; exact hp₀ τ hτ
    obtain ⟨u₀, _, hu₀, _, hp₀u, hv₀, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hWset hsub
    exact ⟨u₀, fun p hp τ hτ ↦ huv ⟨hp, hv₀ hτ⟩, hu₀, hp₀u (Set.mem_singleton p₀)⟩
  let G : (ℝ × EStar) × (EuclideanSpace ℝ (Fin n) × Z) → Y := fun p ↦ ∫ τ in (0 : ℝ)..1,
    fderiv ℝ f (lamStar + p.2.1, (τ * p.1.1) • ((p.1.2 : X) + (p.2.2 : X)))
      (0, (p.1.2 : X) + (p.2.2 : X))
  have hG_cd : ContDiffOn ℝ ∞ G V := by
    let Fint : ((ℝ × EStar) × (EuclideanSpace ℝ (Fin n) × Z)) × ℝ → Y :=
      fun q ↦ fderiv ℝ f (φ q) (0, (q.1.1.2 : X) + (q.1.2.2 : X))
    have hFint_cd : ContDiffOn ℝ ∞ Fint Wset :=
      ((hf.fderiv_of_isOpen hU (by simp)).comp hφ_cd.contDiffOn fun _ hq ↦ hq).clm_apply
        ((contDiff_const.prodMk ((EStar.subtypeL.contDiff.comp
          (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).add
          (Z.subtypeL.contDiff.comp
            (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).contDiffOn)
    rw [show G = fun p ↦ ∫ τ : I, (1 : ℝ) • Fint (p, (τ : ℝ)) from funext fun p ↦ by
      simp only [G, TauCeti.intervalIntegral_eq_integral_unitInterval, one_smul, Fint, φ]]
    exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
      (g := fun _ : I ↦ (1 : ℝ)) (ι := ((↑) : I → ℝ)) (n := (⊤ : ℕ∞))
      (integrable_const 1) continuous_subtype_val hWset hFint_cd (fun p hp τ ↦ hp (τ : ℝ) τ.2)
  have hG_factor : ∀ p ∈ V,
      f (lamStar + p.2.1, p.1.1 • ((p.1.2 : X) + (p.2.2 : X))) = p.1.1 • G p := by
    rintro ⟨⟨α, v⟩, ⟨lam, z⟩⟩ hpV; set u : X := (v : X) + (z : X)
    let path : ℝ → EuclideanSpace ℝ (Fin n) × X := fun τ ↦ (lamStar + lam, (τ * α) • u)
    have hpath : Continuous path :=
      continuous_const.prodMk ((continuous_id.mul continuous_const).smul continuous_const)
    have hcurve : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ f (lamStar + lam, (t * α) • u))
        (fderiv ℝ f (path τ) (0, α • u)) τ := fun τ hτ ↦
      (((hf.differentiableOn (by simp) _ (hpV τ hτ)).differentiableAt
        (hU.mem_nhds (hpV τ hτ))).hasFDerivAt).comp_hasDerivAt τ ((hasDerivAt_const τ _).prodMk
          (by simpa only [id_eq, one_mul] using ((hasDerivAt_id τ).mul_const α).smul_const u))
    have hcont_deriv : ContinuousOn (fun τ : ℝ ↦ fderiv ℝ f (path τ) (0, α • u)) (Set.Icc 0 1) :=
      ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).comp hpath.continuousOn
        fun τ hτ ↦ hpV τ hτ).clm_apply continuousOn_const
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hcurve τ (by simpa using hτ))
      (hcont_deriv.intervalIntegrable_of_Icc zero_le_one)
    have htriv : f (lamStar + lam, 0) = 0 := hf_triv lam (by
      have hp0 : (((α, v), (lam, z)), (0 : ℝ)) ∈ Wset := hpV 0 ⟨le_rfl, zero_le_one⟩
      simpa only [Wset, Set.mem_preimage, φ, zero_mul, zero_smul] using hp0)
    have hsmul_int : (∫ τ in (0 : ℝ)..1, fderiv ℝ f (path τ) (0, α • u)) =
        α • G ((α, v), (lam, z)) := by
      have hpt : ∀ τ : ℝ, fderiv ℝ f (path τ) (0, α • u) = α • fderiv ℝ f (path τ) (0, u) :=
        fun τ ↦ by rw [← map_smul, show α • ((0 : EuclideanSpace ℝ (Fin n)), u) = (0, α • u) by
          simp [Prod.smul_mk]]
      simp only [hpt, G, path, intervalIntegral.integral_smul]; rfl
    rw [← hsmul_int, hint]; simp [htriv]
  have hG_zero : ∀ v : EStar, (((0 : ℝ), v), ((0 : EuclideanSpace ℝ (Fin n)), (0 : Z))) ∈ V ∧
      G ((0, v), (0, 0)) = 0 := fun v ↦
    ⟨fun τ _ ↦ by simpa [Wset, φ] using hmem, by
      simp only [G, add_zero, mul_zero, zero_smul, ZeroMemClass.coe_zero,
        intervalIntegral.integral_const, sub_zero, one_smul]; exact LinearMap.mem_ker.mp v.2⟩
  have hf2 : ContDiffOn ℝ (2 : ℕ) f U := hf.of_le (by simp)
  have hG_fderiv : ∀ v : EStar,
      fderiv ℝ G ((0, v), (0, 0)) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × EStar) (EuclideanSpace ℝ (Fin n) × Z) =
        bifTOp f lamStar Z v := fun v ↦ by
    have hvV := (hG_zero v).1
    have hslice := (((hG_cd.differentiableOn (by simp) _ hvV).differentiableAt
      (hV_open.mem_nhds hvV)).hasFDerivAt).comp (0, 0)
        ((hasFDerivAt_const (0, v) (0, 0)).prodMk (hasFDerivAt_id (0, 0)))
    let g_lin : EuclideanSpace ℝ (Fin n) × Z → Y :=
      fun q ↦ fderiv ℝ f (lamStar + q.1, 0) (0, (v : X) + (q.2 : X))
    have heq_nhds : (fun q ↦ G ((0, v), q)) =ᶠ[𝓝 (0, 0)] g_lin := by
      filter_upwards [(hV_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hvV]
        with q _; simp [G, g_lin]
    have hg_split : g_lin = fun q ↦ fderiv ℝ f (lamStar + q.1, 0) (0, (v : X)) +
        (fderiv ℝ f (lamStar + q.1, 0) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X) (q.2 : X) := funext fun q ↦ by
      simp only [g_lin, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.inr_apply]
      rw [show ((0 : EuclideanSpace ℝ (Fin n)), (v : X) + (q.2 : X)) =
        (0, (v : X)) + (0, (q.2 : X)) by simp, map_add]
    set Φ : EuclideanSpace ℝ (Fin n) → X →L[ℝ] Y := fun lam' ↦
      fderiv ℝ f (lam', 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X
    have hPhi_diff := (partialSlice_contDiffOn hU hf2 hmem).differentiableAt one_ne_zero
    have hq1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) × Z ↦ lamStar + q.1)
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) Z) (0, 0) :=
      (hasFDerivAt_fst (p := ((0 : EuclideanSpace ℝ (Fin n)), (0 : Z)))).const_add lamStar
    have h1 : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × Z ↦ fderiv ℝ f (lamStar + q.1, 0) (0, (v : X)))
        ((fderiv ℝ (fun lam' ↦ fderiv ℝ f (lam', 0) (0, (v : X))) lamStar).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) Z)) (0, 0) := by
      have hdv : DifferentiableAt ℝ (fun lam' ↦ fderiv ℝ f (lam', 0) (0, (v : X))) lamStar :=
        ((ContinuousLinearMap.apply ℝ Y (v : X)).hasFDerivAt.comp lamStar
          hPhi_diff.hasFDerivAt).differentiableAt
      have hdv' : HasFDerivAt (fun lam' ↦ fderiv ℝ f (lam', 0) (0, (v : X)))
          (fderiv ℝ (fun lam' ↦ fderiv ℝ f (lam', 0) (0, (v : X))) lamStar)
          (lamStar + ((0 : EuclideanSpace ℝ (Fin n) × Z).1)) := by
        rw [Prod.fst_zero, add_zero]; exact hdv.hasFDerivAt
      exact hdv'.comp (0, 0) hq1
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) × Z ↦ Φ (lamStar + q.1) (q.2 : X))
        (D₂.comp (Z.subtypeL.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) Z)))
        (0, 0) := by
      have hPhi' : HasFDerivAt Φ (fderiv ℝ Φ lamStar)
          (lamStar + ((0 : EuclideanSpace ℝ (Fin n) × Z).1)) := by
        rw [Prod.fst_zero, add_zero]; exact hPhi_diff.hasFDerivAt
      refine ((hPhi'.comp (0, 0) hq1).clm_apply (Z.subtypeL.hasFDerivAt.comp (0, 0)
        (hasFDerivAt_snd (p := ((0 : EuclideanSpace ℝ (Fin n)), (0 : Z)))))).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨lam, z⟩; simp [Φ, D₂]
    exact (hslice.congr_of_eventuallyEq heq_nhds.symm).unique (hg_split ▸ h1.add h2)
  have hT_inv : ∀ v : EStar, (v : X) ∈ bifurcationTransverseSet f lamStar →
      (bifTOp f lamStar Z v).IsInvertible := fun v hvA ↦
    tOp_isInvertible D₂ _ hF_closed hZ_compl hZ_comp
      ((mem_bifurcationTransverseSet_iff_bijective hn hF_codim).mp hvA).2.2
  let K_E : Set EStar := EStar.subtype ⁻¹' K
  have hK_E_compact : IsCompact K_E :=
    hE_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK_compact
  have hK_E_ne : K_E.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hK_ne
    exact ⟨⟨v₀, (mem_bifurcationTransverseSet_iff.mp (hK_sub hv₀)).1⟩, hv₀⟩
  have hloc : ∀ v ∈ K_E, ∃ (U_v : Set (ℝ × EStar)) (r_v : ℝ)
      (ψ_v : ℝ × EStar → EuclideanSpace ℝ (Fin n) × Z),
      IsOpen U_v ∧ ((0 : ℝ), v) ∈ U_v ∧ 0 < r_v ∧
      U_v ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × Z) r_v ⊆ V ∧
      ContDiffOn ℝ ∞ ψ_v U_v ∧
      (∀ p ∈ U_v, ψ_v p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × Z) r_v) ∧
      (∀ p ∈ U_v, ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × Z) r_v,
        G (p, q) = 0 ↔ ψ_v p = q) := fun v hvK ↦ by
    have hvV := (hG_zero v).1
    have hinv : (fderiv ℝ G ((0, v), (0, 0)) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × EStar) (EuclideanSpace ℝ (Fin n) × Z)).IsInvertible := by
      rw [hG_fderiv v]; exact hT_inv v (hK_sub hvK)
    obtain ⟨U₀, hU₀_open, hvU₀, hψ_cd⟩ :=
      ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG_cd hV_open hvV (by simp) hinv
    set hG_at := hG_cd.contDiffAt (hV_open.mem_nhds hvV)
    set ψ := hG_at.implicitFunction (by simp) hinv
    have hψ0 : ψ (0, v) = 0 := hG_at.implicitFunction_apply_self (by simp) hinv
    have hev : ∀ᶠ w in 𝓝 ((0, v), ((0 : EuclideanSpace ℝ (Fin n)), (0 : Z))),
        G w = 0 ↔ ψ w.1 = w.2 := by simpa only [(hG_zero v).2] using
      hG_at.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ⟩ := hev
    obtain ⟨r_v, hr_v, hballQ⟩ := Metric.mem_nhds_iff.mp hQ₁
    have hnh := hV_open.mem_nhds hvV; rw [nhds_prod_eq, Filter.mem_prod_iff] at hnh
    obtain ⟨A, hA, B, hB, hAB⟩ := hnh
    obtain ⟨r₁, hr₁, hBr₁⟩ := Metric.mem_nhds_iff.mp hB
    let r' := min r_v r₁; have hr' := lt_min hr_v hr₁
    have hN : U₀ ∩ {x | P₁ x} ∩ (ψ ⁻¹' Metric.ball 0 r') ∩ A ∈ 𝓝 ((0 : ℝ), v) :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hU₀_open.mem_nhds hvU₀) hP₁)
        ((hψ_cd.contDiffAt (hU₀_open.mem_nhds hvU₀)).continuousAt.preimage_mem_nhds
          (by simpa only [hψ0] using Metric.ball_mem_nhds 0 hr'))) hA
    obtain ⟨U_v, hU_v_sub, hU_v_open, hvU_v⟩ := mem_nhds_iff.mp hN
    exact ⟨U_v, r', ψ, hU_v_open, hvU_v, hr', fun ⟨p, q⟩ ⟨hp, hq⟩ ↦ hAB ⟨(hU_v_sub hp).2,
        hBr₁ (Metric.ball_subset_ball (min_le_right _ _) hq)⟩,
      hψ_cd.mono fun _ hp ↦ (hU_v_sub hp).1.1.1, fun p hp ↦ (hU_v_sub hp).1.2, fun p hp q hq ↦
        hPQ (hU_v_sub hp).1.1.2 (hballQ (Metric.ball_subset_ball (min_le_left _ _) hq))⟩
  choose U_v r_v ψ_v hU_open hv_mem hr_pos hUV hψ_cd _ hψ_iff using hloc
  obtain ⟨s, hs⟩ := (isCompact_singleton (x := (0 : ℝ)).prod hK_E_compact).elim_finite_subcover
    (fun v : K_E ↦ U_v v.1 v.2) (fun v ↦ hU_open v.1 v.2) (by
      rintro ⟨α, v⟩ ⟨hα, hv⟩; rw [Set.mem_singleton_iff] at hα; subst hα
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hv_mem v hv⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hK_E_ne; have hm := hs (Set.mk_mem_prod (Set.mem_singleton (0 : ℝ)) hv₀)
    rw [Set.mem_iUnion₂] at hm; exact ⟨hm.choose, hm.choose_spec.1⟩
  let r : ℝ := s.inf' hs_ne (fun i ↦ r_v i.1 i.2)
  have hr : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ hr_pos i.1 i.2
  let O_set : K_E → Set (ℝ × EStar) :=
    fun i ↦ U_v i.1 i.2 ∩ ψ_v i.1 i.2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n) × Z) r
  have hO_open : ∀ i : K_E, IsOpen (O_set i) := fun i ↦
    (hψ_cd i.1 i.2).continuousOn.isOpen_inter_preimage (hU_open i.1 i.2) Metric.isOpen_ball
  let Ω₀ : Set (ℝ × EStar) := ⋃ i ∈ s, O_set i
  have hΩ₀_open : IsOpen Ω₀ := isOpen_biUnion fun i _ ↦ hO_open i
  have hK_E_Ω₀ : ({0} : Set ℝ) ×ˢ K_E ⊆ Ω₀ := by
    rintro ⟨α, v⟩ ⟨hα, hv⟩; rw [Set.mem_singleton_iff] at hα; subst hα
    have hm := hs (Set.mk_mem_prod (Set.mem_singleton (0 : ℝ)) hv); rw [Set.mem_iUnion₂] at hm
    rcases hm with ⟨i, his, hiU⟩
    have hψ0 : ψ_v i.1 i.2 (0, v) = 0 :=
      (hψ_iff i.1 i.2 (0, v) hiU 0 (Metric.mem_ball_self (hr_pos i.1 i.2))).mp (hG_zero v).2
    exact Set.mem_iUnion₂.mpr ⟨i, his, hiU, by simp [Set.mem_preimage, hψ0, hr]⟩
  let ι₀ : ℝ × EStar → EuclideanSpace ℝ (Fin n) × Z :=
    fun p ↦ if h : ∃ i ∈ s, p ∈ O_set i then ψ_v h.choose.1 h.choose.2 p else 0
  have hι₀_agree : ∀ i ∈ s, ∀ p ∈ O_set i, ι₀ p = ψ_v i.1 i.2 p := fun i his p hpO ↦ by
    have hex : ∃ j ∈ s, p ∈ O_set j := ⟨i, his, hpO⟩
    dsimp only [ι₀]; rw [dite_eq_left_of_eq_true (eq_true hex)]; have hjp := hex.choose_spec.2
    have hGeq : G (p, ψ_v hex.choose.1 hex.choose.2 p) = 0 :=
      (hψ_iff hex.choose.1 hex.choose.2 p hjp.1 _
        (Metric.ball_subset_ball (Finset.inf'_le _ hex.choose_spec.1) hjp.2)).mpr rfl
    exact ((hψ_iff i.1 i.2 p hpO.1 _
      (Metric.ball_subset_ball (Finset.inf'_le _ his) hjp.2)).mp hGeq).symm
  have hι₀_cd : ContDiffOn ℝ ∞ ι₀ Ω₀ := fun p hp ↦ by
    rw [Set.mem_iUnion₂] at hp; rcases hp with ⟨i, his, hpO⟩
    exact ((((hψ_cd i.1 i.2 p hpO.1).mono Set.inter_subset_left).contDiffAt
      ((hO_open i).mem_nhds hpO)).congr_of_eventuallyEq (by
        filter_upwards [(hO_open i).mem_nhds hpO] with q hq; exact hι₀_agree i his q hq)
      ).contDiffWithinAt
  have hι₀_ball : ∀ p ∈ Ω₀, ι₀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × Z) r :=
    fun p hp ↦ by
      rw [Set.mem_iUnion₂] at hp; rcases hp with ⟨i, his, hpO⟩
      rw [hι₀_agree i his p hpO]; exact hpO.2
  have hι₀_iff : ∀ p ∈ Ω₀, ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × Z) r,
      G (p, q) = 0 ↔ ι₀ p = q := fun p hp q hq ↦ by
    rw [Set.mem_iUnion₂] at hp; rcases hp with ⟨i, his, hpO⟩; rw [hι₀_agree i his p hpO]
    exact hψ_iff i.1 i.2 p hpO.1 q (Metric.ball_subset_ball (Finset.inf'_le _ his) hq)
  have hι₀_V : ∀ p ∈ Ω₀, ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × Z) r, (p, q) ∈ V :=
    fun p hp q hq ↦ by
      rw [Set.mem_iUnion₂] at hp; rcases hp with ⟨i, his, hpO⟩
      exact hUV i.1 i.2 ⟨hpO.1, Metric.ball_subset_ball (Finset.inf'_le _ his) hq⟩
  obtain ⟨U_eps, V_K, hU_eps, _, h0_eps, hK_V, htube⟩ :=
    generalized_tube_lemma isCompact_singleton hK_E_compact hΩ₀_open hK_E_Ω₀
  obtain ⟨δ_eps, hδ_eps, hball_eps⟩ := Metric.mem_nhds_iff.mp (hU_eps.mem_nhds (h0_eps rfl))
  let ε : ℝ := δ_eps / 2; have hε : 0 < ε := half_pos hδ_eps
  have hIcc_tube : Set.Icc (-ε) ε ×ˢ K_E ⊆ Ω₀ := fun ⟨α, v⟩ ⟨hα, hv⟩ ↦ htube ⟨hball_eps (by
    dsimp [ε] at hα; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [hα.1, hδ_eps], by linarith only [hα.2, hδ_eps]⟩), hK_V hv⟩
  let Ω : Set (ℝ × X) := Prod.map id projE ⁻¹' Ω₀
  let Λ : ℝ × X → EuclideanSpace ℝ (Fin n) := fun p ↦ (ι₀ (p.1, projE p.2)).1
  let W : ℝ × X → X := fun p ↦ ((ι₀ (p.1, projE p.2)).2 : X)
  have hproj_sub : ∀ (v : X) (hv : v ∈ EStar), projE v = ⟨v, hv⟩ := fun v hv ↦
    Submodule.projectionOntoL_apply_left hTop ⟨v, hv⟩
  have hK_E_mem : ∀ {v : X}, v ∈ K → v ∈ EStar := fun hv ↦
    (mem_bifurcationTransverseSet_iff.mp (hK_sub hv)).1
  have hmap : ContDiff ℝ ∞ (Prod.map (id : ℝ → ℝ) projE) := contDiff_id.prodMap projE.contDiff
  have hpart1 : ∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
      Λ (α, v) ∈ Metric.ball 0 r ∧ W (α, v) ∈ (Z : Set X) ∩ Metric.ball 0 r ∧
      (lamStar + Λ (α, v), α • (v + W (α, v))) ∈ U ∧
      f (lamStar + Λ (α, v), α • (v + W (α, v))) = 0 := by
    intro α hα v hv; have hvE := hK_E_mem hv
    have hΩp : (α, ⟨v, hvE⟩) ∈ Ω₀ := hIcc_tube ⟨hα, hv⟩
    have hball := hι₀_ball _ hΩp; rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      at hball
    have hVmem := hι₀_V _ hΩp _ (hι₀_ball _ hΩp)
    have hUmem : (lamStar + Λ (α, v), α • (v + W (α, v))) ∈ U := by
      have h1 := hVmem 1 ⟨zero_le_one, le_rfl⟩; dsimp [Wset, Set.preimage, φ] at h1
      simpa only [one_mul, Λ, W, hproj_sub v hvE] using h1
    have hfeq : f (lamStar + Λ (α, v), α • (v + W (α, v))) = 0 := by
      have hfac := hG_factor _ hVmem; have hG0 := (hι₀_iff _ hΩp _ (hι₀_ball _ hΩp)).mpr rfl
      simp only [Λ, W, hproj_sub v hvE] at hfac ⊢; rw [hfac, hG0, smul_zero]
    exact ⟨by simp [Λ, hproj_sub v hvE, hball.1],
      ⟨by simp [W, hproj_sub v hvE], by simpa [W, hproj_sub v hvE] using hball.2⟩, hUmem, hfeq⟩
  have hpart2 : ∀ α ∈ Set.Icc (-ε) ε, α ≠ 0 → ∀ v ∈ K,
      ∀ lam ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ z ∈ (Z : Set X) ∩ Metric.ball 0 r,
      (lamStar + lam, α • (v + z)) ∈ U → f (lamStar + lam, α • (v + z)) = 0 →
      lam = Λ (α, v) ∧ z = W (α, v) := by
    intro α hα hα0 v hv lam hlam z ⟨hzZ, hzball⟩ _ hf0
    have hvE := hK_E_mem hv; have hΩp : (α, ⟨v, hvE⟩) ∈ Ω₀ := hIcc_tube ⟨hα, hv⟩
    have hqball : (lam, (⟨z, hzZ⟩ : Z)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × Z) r := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨mem_ball_zero_iff.mp hlam, mem_ball_zero_iff.mp hzball⟩
    have hG0 : G ((α, ⟨v, hvE⟩), (lam, (⟨z, hzZ⟩ : Z))) = 0 := by
      have hfac := hG_factor _ (hι₀_V _ hΩp _ hqball); simp only at hfac; rw [hf0] at hfac
      exact (smul_eq_zero.mp hfac.symm).resolve_left hα0
    have heq := (hι₀_iff _ hΩp _ hqball).mp hG0
    exact ⟨by simpa only [Λ, hproj_sub v hvE] using (congrArg Prod.fst heq).symm,
      by simpa only [W, hproj_sub v hvE] using
        (congrArg (fun p : EuclideanSpace ℝ (Fin n) × Z ↦ (p.2 : X)) heq).symm⟩
  have hC_unif := uniform_T_op_bound hU hf2 hmem hK_E_compact hK_E_ne hK_E_mem
    (fun v hv ↦ hT_inv v (hK_sub hv))
  refine ⟨ε, hε, r, hr, Ω, hΩ₀_open.preimage (continuous_id.prodMap projE.continuous), ?_, Λ, W,
    contDiff_fst.contDiffOn.comp (hι₀_cd.comp hmap.contDiffOn fun _ h ↦ h)
      fun _ _ ↦ Set.mem_univ _,
    Z.subtypeL.contDiff.contDiffOn.comp (contDiff_snd.contDiffOn.comp
      (hι₀_cd.comp hmap.contDiffOn fun _ h ↦ h) fun _ _ ↦ Set.mem_univ _)
      fun _ _ ↦ Set.mem_univ _, ?_, hpart1, hpart2, fun hKsphere ↦
        multiparameterBifurcation_totality hU hf hmem hf_triv hTop hK_ne hK_E_mem hKsphere hC_unif
          hε hr hpart1 hpart2⟩
  · rintro ⟨α, v⟩ ⟨hα, hv⟩; change (α, projE v) ∈ Ω₀; rw [hproj_sub v (hK_E_mem hv)]
    exact hIcc_tube ⟨hα, hv⟩
  · intro v hv; have hvE := hK_E_mem hv
    have h0v : ((0 : ℝ), (⟨v, hvE⟩ : EStar)) ∈ Ω₀ :=
      hIcc_tube ⟨⟨by linarith only [hε], by linarith only [hε]⟩, hv⟩
    have hι0 : ι₀ ((0 : ℝ), ⟨v, hvE⟩) = 0 :=
      (hι₀_iff _ h0v 0 (Metric.mem_ball_self hr)).mp (hG_zero ⟨v, hvE⟩).2
    simp only [Λ, W, hproj_sub v hvE, hι0, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
      and_self]

end Papers.arxiv_2407_03478

end
