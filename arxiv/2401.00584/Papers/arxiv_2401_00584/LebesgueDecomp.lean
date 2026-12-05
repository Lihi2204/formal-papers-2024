/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.FormClosures
public import PaperLib.Analysis.UnboundedOperator.RelationLebesgue
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Lebesgue Decomposition of Semibounded Forms

Lebesgue decomposition of a representing map (`regRepMap`, `singRepMap`), the canonical Lebesgue
decomposition `t = formRegPart t + formSingPart t` of a semibounded sesquilinear form
(`Theorem tleb`), independence of the chosen lower bound and representing map, monotonicity and
repaired maximality (`Theorem tleb1`), a genuine counterexample on `ℓ²(ℕ, ℂ)` to the un-repaired
statement, and bounded symmetric perturbations.

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.regRepMap`, `singRepMap`: regular and singular parts of a
  representing map.
* `Papers.arxiv_2401_00584.formRegPart`, `formSingPart`: canonical regular and singular parts of
  a semibounded form (`Theorem tleb`).
* `Papers.arxiv_2401_00584.formRegPart_eq_formOfRep`, `formSingPart_eq_formOfRep`:
  representation-independent formulas.
* `Papers.arxiv_2401_00584.formRegPart_mono`, `formLe_formRegPart_of_isClosableForm`:
  monotonicity and repaired maximality (`Theorem tleb1`).
* `Papers.arxiv_2401_00584.not_tleb1_literal`: counterexample to literal `Theorem tleb1` on
  `ℓ²(ℕ, ℂ)`.
* `Papers.arxiv_2401_00584.formRegPart_add_of_bounded_diag`,
  `formSingPart_add_of_bounded_diag`: bounded symmetric perturbations.

## Source correspondence

Corresponds to Section 3 of `arXiv:2401.00584` (`main.tex:807-999`).

## Formalization Notes

In `Theorem tleb1` (`main.tex:905-908`), the paper omits the closability hypothesis on `u` in the
statement "if `u ∈ F(H)` is semibounded and `u ≤ t`, then `u ≤ t_reg`". This module formalizes
both the repaired statement (`formLe_formRegPart_of_isClosableForm`, adding `hu : IsClosableForm u`)
and the genuine counterexample `not_tleb1_literal` on `lp (fun _ : ℕ ↦ ℂ) 2`.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section LebesgueDecomp

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma diag_eq_of_eq {u v : SesquilinearForm H} (h : u = v) {x : H}
    (hu : x ∈ u.domain) (hv : x ∈ v.domain) :
    u.diag ⟨x, hu⟩ = v.diag ⟨x, hv⟩ := by
  subst h
  rfl

/-! ### Lebesgue decomposition of representing maps -/

/-- The regular part `Q_reg = (1 - P₀) Q` of a representing map `Q : H →ₗ.[ℂ] K`, where `P₀` is
the orthogonal projection onto `mul Q^{**}` (`main.tex:826-835`). -/
@[expose]
def regRepMap {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) : H →ₗ.[ℂ] K :=
  (1 - Q.graph.relSingProj).toLinearMap.compPMap Q

/-- The singular part `Q_sing = P₀ Q` of a representing map `Q : H →ₗ.[ℂ] K`, where `P₀` is the
orthogonal projection onto `mul Q^{**}` (`main.tex:826-835`). -/
@[expose]
def singRepMap {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) : H →ₗ.[ℂ] K :=
  Q.graph.relSingProj.toLinearMap.compPMap Q

@[simp]
theorem regRepMap_domain {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) : (regRepMap Q).domain = Q.domain := rfl

@[simp]
theorem singRepMap_domain {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) : (singRepMap Q).domain = Q.domain := rfl

theorem regRepMap_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) (φ : (regRepMap Q).domain) :
    regRepMap Q φ = (1 - Q.graph.relSingProj) (Q ⟨φ.1, φ.2⟩) := rfl

theorem singRepMap_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) (φ : (singRepMap Q).domain) :
    singRepMap Q φ = Q.graph.relSingProj (Q ⟨φ.1, φ.2⟩) := rfl

theorem graph_regRepMap {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) : (regRepMap Q).graph = Q.graph.relRegPart := by
  ext ⟨x, y⟩
  rw [LinearPMap.mem_graph_iff, Submodule.mem_relRegPart]
  constructor
  · rintro ⟨z, hz1, hz2⟩
    refine ⟨Q ⟨z.1, z.2⟩, (LinearPMap.mem_graph_iff Q).mpr ⟨⟨z.1, z.2⟩, hz1, rfl⟩, ?_⟩
    dsimp only at hz2 ⊢
    rw [← hz2, regRepMap_apply, sub_apply, one_apply_eq_self]
  · rintro ⟨w, hwQ, hwy⟩
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hwQ
    dsimp only at hz1 hz2 hwy ⊢
    refine ⟨⟨z.1, z.2⟩, hz1, ?_⟩
    change Q z - Q.graph.relSingProj (Q z) = y
    rw [hz2]
    exact hwy

theorem graph_singRepMap {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) : (singRepMap Q).graph = Q.graph.relSingPart := by
  ext ⟨x, y⟩
  rw [LinearPMap.mem_graph_iff, Submodule.mem_relSingPart]
  constructor
  · rintro ⟨z, hz1, hz2⟩
    refine ⟨Q ⟨z.1, z.2⟩, (LinearPMap.mem_graph_iff Q).mpr ⟨⟨z.1, z.2⟩, hz1, rfl⟩, ?_⟩
    dsimp only at hz2 ⊢
    rw [← hz2, singRepMap_apply]
  · rintro ⟨w, hwQ, hwy⟩
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hwQ
    dsimp only at hz1 hz2 hwy ⊢
    refine ⟨⟨z.1, z.2⟩, hz1, ?_⟩
    change Q.graph.relSingProj (Q z) = y
    rw [hz2]
    exact hwy

theorem isClosable_regRepMap [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) : (regRepMap Q).IsClosable := by
  rw [LinearPMap.isClosable_iff_isRelClosable_graph, graph_regRepMap]
  exact Submodule.isRelClosable_relRegPart Q.graph

theorem isRelSingular_singRepMap [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) :
    Submodule.IsRelSingular (singRepMap Q).graph := by
  rw [graph_singRepMap]
  exact Submodule.isRelSingular_relSingPart Q.graph

theorem graph_closure_regRepMap [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) :
    (regRepMap Q).closure.graph = Q.graph.topologicalClosure.relRegPart := by
  rw [← (isClosable_regRepMap Q).graph_closure_eq_closure_graph, graph_regRepMap,
    Submodule.topologicalClosure_relRegPart_eq]

theorem domain_closure_regRepMap [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) :
    (regRepMap Q).closure.domain = Q.graph.topologicalClosure.relDom := by
  have hrel := (Submodule.relDom_topologicalClosure_relRegPart_eq Q.graph).2
  have h1 : (regRepMap Q).closure.domain = (regRepMap Q).closure.graph.relDom := by
    ext x
    rw [Submodule.mem_relDom]
    constructor
    · intro hx
      exact ⟨(regRepMap Q).closure ⟨x, hx⟩, (regRepMap Q).closure.mem_graph ⟨x, hx⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz1, _⟩ := (LinearPMap.mem_graph_iff (regRepMap Q).closure).mp hy
      have hz1' : (z : H) = x := hz1
      rw [← hz1']
      exact z.2
  rw [h1, ← (isClosable_regRepMap Q).graph_closure_eq_closure_graph, graph_regRepMap, ← hrel]

/-- If `Q` has dense range in `K`, then `clos (ran Q_reg) = ran (1 - P₀)` and
`clos (ran Q_sing) = ran P₀` (`main.tex:996-999`). -/
theorem closure_range_regRepMap_of_denseRange [CompleteSpace H] {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hd : Dense (LinearMap.range Q.toFun : Set K)) :
    (LinearMap.range (regRepMap Q).toFun).topologicalClosure =
      LinearMap.range (1 - Q.graph.relSingProj).toLinearMap := by
  let P := Q.graph.relSingProj
  have hcl_ran : IsClosed (LinearMap.range (1 - P).toLinearMap : Set K) := by
    rw [Submodule.range_one_sub_relSingProj]
    exact Submodule.isClosed_topologicalClosure _
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ hcl_ran
    rintro _ ⟨φ, rfl⟩
    exact ⟨Q ⟨φ.1, φ.2⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
      (hd.closure_eq.symm ▸ Set.mem_univ y : y ∈ closure (LinearMap.range Q.toFun : Set K))
    choose φ hφ using fun n ↦ hu n
    have hlim' : Tendsto (fun n ↦ (1 - P) (u n)) atTop (𝓝 ((1 - P) y)) :=
      (1 - P).continuous.continuousAt.tendsto.comp hlim
    refine (LinearMap.range (regRepMap Q).toFun).isClosed_topologicalClosure.mem_of_tendsto hlim'
      (Filter.Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _ ?_)
    refine ⟨⟨(φ n).1, (φ n).2⟩, ?_⟩
    change (1 - P) (Q.toFun (φ n)) = (1 - P) (u n)
    rw [hφ n]

theorem closure_range_singRepMap_of_denseRange {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hd : Dense (LinearMap.range Q.toFun : Set K)) :
    (LinearMap.range (singRepMap Q).toFun).topologicalClosure =
      LinearMap.range Q.graph.relSingProj.toLinearMap := by
  let P := Q.graph.relSingProj
  have hcl_ran : IsClosed (LinearMap.range P.toLinearMap : Set K) := by
    rw [Submodule.range_relSingProj]
    exact Submodule.isClosed_relIndet_topologicalClosure Q.graph
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ hcl_ran
    rintro _ ⟨φ, rfl⟩
    exact ⟨Q ⟨φ.1, φ.2⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
      (hd.closure_eq.symm ▸ Set.mem_univ y : y ∈ closure (LinearMap.range Q.toFun : Set K))
    choose φ hφ using fun n ↦ hu n
    have hlim' : Tendsto (fun n ↦ P (u n)) atTop (𝓝 (P y)) :=
      P.continuous.continuousAt.tendsto.comp hlim
    refine (LinearMap.range (singRepMap Q).toFun).isClosed_topologicalClosure.mem_of_tendsto hlim'
      (Filter.Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _ ?_)
    refine ⟨⟨(φ n).1, (φ n).2⟩, ?_⟩
    change P (Q.toFun (φ n)) = P (u n)
    rw [hφ n]

/-! ### Contractive domination bridge -/

private lemma relIndet_graph_eq_bot {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) : Q.graph.relIndet = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_relIndet, LinearPMap.mem_graph_iff] at hy
  obtain ⟨z, hz1, hz2⟩ := hy
  dsimp only at hz1 hz2
  have hz0 : z = 0 := Subtype.ext hz1
  rw [hz0, Q.map_zero] at hz2
  change y ∈ (⊥ : Submodule ℂ K)
  rw [← hz2]
  exact zero_mem _

/-- Equivalence between `IsContractivelyDominated R Q` and
`R.graph.RelContractiveDominated Q.graph` for maps into a common Hilbert space `K`. -/
theorem isContractivelyDominated_iff_relContractiveDominated {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (R Q : H →ₗ.[ℂ] K) :
    IsContractivelyDominated R Q ↔ R.graph.RelContractiveDominated Q.graph := by
  rw [isContractivelyDominated_def,
    Submodule.relContractiveDominated_iff_norm_le_of_relIndet_eq_bot (relIndet_graph_eq_bot R)]
  have hrel1 : R.graph.relDom = R.domain := by
    ext x
    rw [Submodule.mem_relDom]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨R ⟨x, hx⟩, R.mem_graph ⟨x, hx⟩⟩⟩
    obtain ⟨z, hz1, _⟩ := (LinearPMap.mem_graph_iff R).mp hy
    have hz1' : (z : H) = x := hz1
    exact hz1' ▸ z.2
  have hrel2 : Q.graph.relDom = Q.domain := by
    ext x
    rw [Submodule.mem_relDom]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨Q ⟨x, hx⟩, Q.mem_graph ⟨x, hx⟩⟩⟩
    obtain ⟨z, hz1, _⟩ := (LinearPMap.mem_graph_iff Q).mp hy
    have hz1' : (z : H) = x := hz1
    exact hz1' ▸ z.2
  rw [hrel1, hrel2]
  constructor
  · rintro ⟨hdom, hnorm⟩
    refine ⟨hdom, fun x g₁ g₂ h1 h2 ↦ ?_⟩
    obtain ⟨z₁, hz11, hz12⟩ := (LinearPMap.mem_graph_iff R).mp h1
    obtain ⟨z₂, hz21, hz22⟩ := (LinearPMap.mem_graph_iff Q).mp h2
    have hzx : (z₁ : H) = (z₂ : H) := (hz11 : (z₁ : H) = x).trans (hz21 : (z₂ : H) = x).symm
    have hle := hnorm z₂
    dsimp only at hz12 hz22
    rw [← hz12, ← hz22]
    convert hle using 2
    exact congrArg R (Subtype.ext hzx)
  · rintro ⟨hdom, hnorm⟩
    refine ⟨hdom, fun x ↦ ?_⟩
    exact hnorm x.1 _ _ (R.mem_graph ⟨x.1, hdom x.2⟩) (Q.mem_graph x)

/-- Preservation of contractive domination under regular part (`\label{presreg}`,
`main.tex:955-958`). -/
theorem isContractivelyDominated_regRepMap {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {R : H →ₗ.[ℂ] K₁} {Q : H →ₗ.[ℂ] K₂} (hcd : IsContractivelyDominated R Q) :
    IsContractivelyDominated (regRepMap R) (regRepMap Q) := by
  obtain ⟨V, hVnorm, hVQ, _⟩ := exists_contraction_of_isContractivelyDominated hcd
  have hdom : Q.domain ≤ R.domain := ((isContractivelyDominated_def R Q).mp hcd).1
  rw [isContractivelyDominated_def]
  refine ⟨hdom, fun φ ↦ ?_⟩
  let φQ : Q.domain := ⟨φ.1, φ.2⟩
  have hω : Q.graph.relSingProj (Q φQ) ∈ Q.graph.topologicalClosure.relIndet :=
    Submodule.relSingProj_apply_mem Q.graph (Q φQ)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (Submodule.mem_relIndet.mp hω : ((0 : H), _) ∈ closure (Q.graph : Set (H × K₂)))
  choose η hη1 hη2 using fun n ↦ (LinearPMap.mem_graph_iff Q).mp (hu n)
  have hη_lim : Tendsto (fun n ↦ ((η n : Q.domain) : H)) atTop (𝓝 0) :=
    (continuous_fst.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη1 n).symm
  have hQ_lim : Tendsto (fun n ↦ Q (η n)) atTop (𝓝 (Q.graph.relSingProj (Q φQ))) :=
    (continuous_snd.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη2 n).symm
  have hR_lim : Tendsto (fun n ↦ R ⟨(η n).1, hdom (η n).2⟩) atTop
      (𝓝 (V (Q.graph.relSingProj (Q φQ)))) :=
    (V.continuous.continuousAt.tendsto.comp hQ_lim).congr fun n ↦ hVQ (η n)
  have hV_ind : V (Q.graph.relSingProj (Q φQ)) ∈ R.graph.topologicalClosure.relIndet :=
    Submodule.mem_relIndet.mpr (R.graph.isClosed_topologicalClosure.mem_of_tendsto
      (hη_lim.prodMk_nhds hR_lim) (Filter.Eventually.of_forall fun n ↦
        Submodule.le_topologicalClosure _ (R.mem_graph ⟨(η n).1, hdom (η n).2⟩)))
  have hker : (1 - R.graph.relSingProj) (V (Q.graph.relSingProj (Q φQ))) = 0 := by
    change (1 - R.graph.relSingProj).toLinearMap (V (Q.graph.relSingProj (Q φQ))) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_one_sub_relSingProj]
    exact hV_ind
  have heq : regRepMap R ⟨φ.1, hdom φ.2⟩ = (1 - R.graph.relSingProj) (V (regRepMap Q φ)) := by
    rw [regRepMap_apply, ← hVQ φQ]
    have hsplit : (1 - Q.graph.relSingProj) (Q φQ) + Q.graph.relSingProj (Q φQ) = Q φQ := by
      rw [sub_apply, one_apply_eq_self, sub_add_cancel]
    conv_lhs => rw [← hsplit]
    rw [map_add, map_add, hker, add_zero]
    rfl
  rw [heq]
  have h1P_norm : ‖(1 - R.graph.relSingProj) (V (regRepMap Q φ))‖ ≤ ‖V (regRepMap Q φ)‖ := by
    rw [Submodule.relSingProj_def, ← Submodule.starProjection_orthogonal']
    exact R.graph.topologicalClosure.relIndetᗮ.norm_starProjection_apply_le _
  exact h1P_norm.trans ((V.le_opNorm (regRepMap Q φ)).trans
    ((mul_le_mul_of_nonneg_right hVnorm (norm_nonneg _)).trans_eq (one_mul _)))

/-! ### Lower bound preservation and representation independence -/

/-- `formOfRep c (regRepMap Q)` preserves EVERY lower bound `c₀` of `t` (even when `c₀ > c`). -/
theorem hasLowerBound_formOfRep_regRepMap {t : SesquilinearForm H} {c c₀ : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (hc₀ : t.HasLowerBound c₀) :
    (formOfRep c (regRepMap Q)).HasLowerBound c₀ := by
  rw [SesquilinearForm.hasLowerBound_def]
  intro φ
  refine ⟨by rw [formOfRep_diag, Complex.ofReal_im], ?_⟩
  rw [formOfRep_diag, Complex.ofReal_re]
  have hω : Q.graph.relSingProj (Q ⟨φ.1, φ.2⟩) ∈ Q.graph.topologicalClosure.relIndet :=
    Submodule.relSingProj_apply_mem Q.graph (Q ⟨φ.1, φ.2⟩)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (Submodule.mem_relIndet.mp hω : ((0 : H), _) ∈ closure (Q.graph : Set (H × K)))
  choose η hη1 hη2 using fun n ↦ (LinearPMap.mem_graph_iff Q).mp (hu n)
  have hη_lim : Tendsto (fun n ↦ ((η n : Q.domain) : H)) atTop (𝓝 0) :=
    (continuous_fst.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη1 n).symm
  have hQ_lim : Tendsto (fun n ↦ Q (η n)) atTop (𝓝 (Q.graph.relSingProj (Q ⟨φ.1, φ.2⟩))) :=
    (continuous_snd.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη2 n).symm
  let φQ : Q.domain := ⟨φ.1, φ.2⟩
  have hseq : ∀ n, c₀ * ‖((φQ - η n : Q.domain) : H)‖ ^ 2 ≤
      c * ‖((φQ - η n : Q.domain) : H)‖ ^ 2 + ‖Q (φQ - η n)‖ ^ 2 := fun n ↦ by
    let ψt : t.domain := ⟨(φQ - η n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (φQ - η n).2⟩
    have hlb := ((SesquilinearForm.hasLowerBound_def t c₀).mp hc₀ ψt).2
    have hd := congrArg Complex.re (hQ.diag_eq (φQ - η n))
    rw [Complex.ofReal_re] at hd
    have hd' : (t.diag ψt).re = c * ‖((φQ - η n : Q.domain) : H)‖ ^ 2 + ‖Q (φQ - η n)‖ ^ 2 := by
      convert hd
    linarith
  have hlhs : Tendsto (fun n ↦ c₀ * ‖((φQ - η n : Q.domain) : H)‖ ^ 2) atTop
      (𝓝 (c₀ * ‖(φ : H)‖ ^ 2)) := by
    have hdiff : Tendsto (fun n ↦ ((φQ - η n : Q.domain) : H)) atTop (𝓝 (φ : H)) := by
      simpa only [sub_zero, Submodule.coe_sub] using tendsto_const_nhds.sub hη_lim
    exact tendsto_const_nhds.mul ((continuous_norm.continuousAt.tendsto.comp hdiff).pow 2)
  have hrhs : Tendsto (fun n ↦ c * ‖((φQ - η n : Q.domain) : H)‖ ^ 2 + ‖Q (φQ - η n)‖ ^ 2) atTop
      (𝓝 (c * ‖(φ : H)‖ ^ 2 + ‖regRepMap Q φ‖ ^ 2)) := by
    have hdiff : Tendsto (fun n ↦ ((φQ - η n : Q.domain) : H)) atTop (𝓝 (φ : H)) := by
      simpa only [sub_zero, Submodule.coe_sub] using tendsto_const_nhds.sub hη_lim
    have hQdiff : Tendsto (fun n ↦ Q (φQ - η n)) atTop (𝓝 (regRepMap Q φ)) := by
      have hsub : Q φQ - Q.graph.relSingProj (Q φQ) = regRepMap Q φ := rfl
      rw [← hsub]
      refine (tendsto_const_nhds.sub hQ_lim).congr fun n ↦ ?_
      rw [Q.map_sub]
    exact (tendsto_const_nhds.mul ((continuous_norm.continuousAt.tendsto.comp hdiff).pow 2)).add
      ((continuous_norm.continuousAt.tendsto.comp hQdiff).pow 2)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hseq)

private theorem formOfRep_regRepMap_le_self {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) :
    FormLe (formOfRep c (regRepMap Q)) t := by
  rw [eq_formOfRep_of_isRepresentingMap hQ]
  refine (formLe_iff_isContractivelyDominated
    (isRepresentingMap_formOfRep c (regRepMap Q)) (isRepresentingMap_formOfRep c Q)).mpr ?_
  rw [isContractivelyDominated_def]
  refine ⟨le_rfl, fun φ ↦ ?_⟩
  rw [regRepMap_apply, Submodule.relSingProj_def, ← Submodule.starProjection_orthogonal']
  exact Q.graph.topologicalClosure.relIndetᗮ.norm_starProjection_apply_le _

private theorem formOfRep_regRepMap_le_of_formLe_same_lb {u t : SesquilinearForm H} {c : ℝ}
    {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {R : H →ₗ.[ℂ] K₁} {Q : H →ₗ.[ℂ] K₂}
    (hR : IsRepresentingMap u c R) (hQ : IsRepresentingMap t c Q) (hle : FormLe u t) :
    FormLe (formOfRep c (regRepMap R)) (formOfRep c (regRepMap Q)) := by
  have hcd := (formLe_iff_isContractivelyDominated hR hQ).mp hle
  exact (formLe_iff_isContractivelyDominated (isRepresentingMap_formOfRep c (regRepMap R))
    (isRepresentingMap_formOfRep c (regRepMap Q))).mpr (isContractivelyDominated_regRepMap hcd)

private theorem formOfRep_regRepMap_le_any [CompleteSpace H] {t : SesquilinearForm H}
    {c₁ c₂ : ℝ} {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂}
    (hQ₁ : IsRepresentingMap t c₁ Q₁) (hQ₂ : IsRepresentingMap t c₂ Q₂) :
    FormLe (formOfRep c₁ (regRepMap Q₁)) (formOfRep c₂ (regRepMap Q₂)) := by
  let u := formOfRep c₁ (regRepMap Q₁)
  have hu_le : FormLe u t := formOfRep_regRepMap_le_self hQ₁
  have hu_lb : u.HasLowerBound c₂ := hasLowerBound_formOfRep_regRepMap hQ₁ hQ₂.hasLowerBound
  have hu_clos : IsClosableForm u :=
    (isClosableForm_iff_isClosable (isRepresentingMap_formOfRep c₁ (regRepMap Q₁))).mpr
      (isClosable_regRepMap Q₁)
  obtain ⟨K', _, _, _, R, hR⟩ := exists_minimalRepresentingMap u hu_lb
  have hR_clos : R.IsClosable := (isClosableForm_iff_isClosable hR.isRepresentingMap).mp hu_clos
  have hreg_eq : formOfRep c₂ (regRepMap R) = u := by
    have hgr : (regRepMap R).graph = R.graph := by
      rw [graph_regRepMap, Submodule.relRegPart_eq_self_of_isRelClosable
        ((LinearPMap.isClosable_iff_isRelClosable_graph R).mp hR_clos)]
    have hRR : regRepMap R = R := LinearPMap.eq_of_eq_graph hgr
    rw [hRR, ← eq_formOfRep_of_isRepresentingMap hR.isRepresentingMap]
  change FormLe u (formOfRep c₂ (regRepMap Q₂))
  rw [← hreg_eq]
  exact formOfRep_regRepMap_le_of_formLe_same_lb hR.isRepresentingMap hQ₂ hu_le

/-- Representation independence: `formOfRep c (regRepMap Q)` does not depend on `c ≤ m(t)` or on
the choice of representing map `Q` (`main.tex:892-894`). -/
theorem formOfRep_regRepMap_eq_of_isRepresentingMap [CompleteSpace H] {t : SesquilinearForm H}
    {c₁ c₂ : ℝ} {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂}
    (hQ₁ : IsRepresentingMap t c₁ Q₁) (hQ₂ : IsRepresentingMap t c₂ Q₂) :
    formOfRep c₁ (regRepMap Q₁) = formOfRep c₂ (regRepMap Q₂) :=
  formLe_antisymm_of_isSymmetric
    (isRepresentingMap_formOfRep c₁ (regRepMap Q₁)).isSymmetric
    (isRepresentingMap_formOfRep c₂ (regRepMap Q₂)).isSymmetric
    (formOfRep_regRepMap_le_any hQ₁ hQ₂) (formOfRep_regRepMap_le_any hQ₂ hQ₁)

/-! ### Canonical `formRegPart`, `formSingPart`, and `Theorem tleb` (`main.tex:851-895`) -/

/-- The canonical regular part `t_reg` of a semibounded sesquilinear form `t` (`Theorem tleb`,
`main.tex:851-877`). -/
def formRegPart (t : SesquilinearForm H) (hsem : t.IsSemibounded) : SesquilinearForm H :=
  let hc := (SesquilinearForm.isSemibounded_def t).mp hsem
  let hK := exists_minimalRepresentingMap t hc.choose_spec
  let _inst1 := hK.choose_spec.choose
  let _inst2 := hK.choose_spec.choose_spec.choose
  let _inst3 := hK.choose_spec.choose_spec.choose_spec.choose
  formOfRep hc.choose (regRepMap hK.choose_spec.choose_spec.choose_spec.choose_spec.choose)

/-- The canonical singular part `t_sing = t - t_reg` of a semibounded form `t` (`Theorem tleb`).
-/
def formSingPart (t : SesquilinearForm H) (hsem : t.IsSemibounded) : SesquilinearForm H :=
  t - formRegPart t hsem

private theorem formRegPart_exists_rep (t : SesquilinearForm H) (hsem : t.IsSemibounded) :
    ∃ (c₀ : ℝ) (K₀ : Type u) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (Q₀ : H →ₗ.[ℂ] K₀),
      t.HasLowerBound c₀ ∧ IsMinimalRepresentingMap t c₀ Q₀ ∧
        formRegPart t hsem = formOfRep c₀ (regRepMap Q₀) := by
  let hc := (SesquilinearForm.isSemibounded_def t).mp hsem
  let hK := exists_minimalRepresentingMap t hc.choose_spec
  let _inst1 := hK.choose_spec.choose
  let _inst2 := hK.choose_spec.choose_spec.choose
  let _inst3 := hK.choose_spec.choose_spec.choose_spec.choose
  let Q₀ := hK.choose_spec.choose_spec.choose_spec.choose_spec.choose
  exact ⟨hc.choose, hK.choose, _inst1, _inst2, _inst3, Q₀, hc.choose_spec,
    hK.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec, rfl⟩

@[simp]
theorem formRegPart_domain (t : SesquilinearForm H) (hsem : t.IsSemibounded) :
    (formRegPart t hsem).domain = t.domain := by
  obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, hreg⟩ := formRegPart_exists_rep t hsem
  rw [hreg, formOfRep_domain, regRepMap_domain, hQ₀.isRepresentingMap.domain_eq]

@[simp]
theorem formSingPart_domain (t : SesquilinearForm H) (hsem : t.IsSemibounded) :
    (formSingPart t hsem).domain = t.domain := by
  change (t - formRegPart t hsem).domain = t.domain
  rw [SesquilinearForm.sub_domain, formRegPart_domain, inf_idem]

/-- Representation formula `\label{lebtyp+3}` for `t_reg` (`main.tex:863-869`). -/
theorem formRegPart_eq_formOfRep [CompleteSpace H] {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) {c : ℝ}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q) :
    formRegPart t hsem = formOfRep c (regRepMap Q) := by
  obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, hreg⟩ := formRegPart_exists_rep t hsem
  rw [hreg]
  exact formOfRep_regRepMap_eq_of_isRepresentingMap hQ₀.isRepresentingMap hQ

/-- Representation formula `\label{lebtyp+3}` for `t_sing` (`main.tex:866-869`). -/
theorem formSingPart_eq_formOfRep [CompleteSpace H] {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) {c : ℝ}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q) :
    formSingPart t hsem = formOfRep 0 (singRepMap Q) := by
  have hsing_sym : (formSingPart t hsem).IsSymmetric := by
    change (t - formRegPart t hsem).IsSymmetric
    refine hsem.isSymmetric.sub ?_
    obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, hreg⟩ := formRegPart_exists_rep t hsem
    rw [hreg]
    exact (isRepresentingMap_formOfRep c₀ (regRepMap Q₀)).isSymmetric
  have hrep_sym : (formOfRep 0 (singRepMap Q)).IsSymmetric :=
    (isRepresentingMap_formOfRep 0 (singRepMap Q)).isSymmetric
  have hdom : (formSingPart t hsem).domain = (formOfRep 0 (singRepMap Q)).domain := by
    rw [formSingPart_domain, formOfRep_domain, singRepMap_domain, hQ.domain_eq]
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq hsing_sym hrep_sym hdom fun φ ↦ ?_
  let φs : (formSingPart t hsem).domain := ⟨φ.1, (SetLike.ext_iff.mp hdom _).mpr φ.2⟩
  let φt : t.domain := ⟨φ.1, (SetLike.ext_iff.mp (formSingPart_domain t hsem) _).mp φs.2⟩
  let φr : (formRegPart t hsem).domain :=
    ⟨φ.1, (SetLike.ext_iff.mp (formRegPart_domain t hsem) _).mpr φt.2⟩
  let φQ : Q.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr φt.2⟩
  let φrQ : (regRepMap Q).domain := ⟨φ.1, φQ.2⟩
  have hsub : (formSingPart t hsem).diag φs = t.diag φt - (formRegPart t hsem).diag φr := by
    dsimp [formSingPart]
    exact SesquilinearForm.sub_diag t (formRegPart t hsem) _
  have hreg_diag : (formRegPart t hsem).diag φr = (formOfRep c (regRepMap Q)).diag φrQ :=
    diag_eq_of_eq (formRegPart_eq_formOfRep hsem hQ) φr.2 φrQ.2
  rw [hsub, hreg_diag]
  have hd_t : t.diag φt = ((c * ‖(φ : H)‖ ^ 2 + ‖Q φQ‖ ^ 2 : ℝ) : ℂ) := by
    convert hQ.diag_eq φQ
  have hd_r : (formOfRep c (regRepMap Q)).diag φrQ =
      ((c * ‖(φ : H)‖ ^ 2 + ‖regRepMap Q φrQ‖ ^ 2 : ℝ) : ℂ) :=
    formOfRep_diag c (regRepMap Q) φrQ
  have hd_s : (formOfRep 0 (singRepMap Q)).diag φ =
      ((0 * ‖(φ : H)‖ ^ 2 + ‖singRepMap Q φ‖ ^ 2 : ℝ) : ℂ) :=
    formOfRep_diag 0 (singRepMap Q) φ
  rw [hd_t, hd_r, hd_s]
  have hP := Submodule.isStarProjection_relSingProj Q.graph
  have horth : ‖Q φQ‖ ^ 2 = ‖regRepMap Q φrQ‖ ^ 2 + ‖singRepMap Q φ‖ ^ 2 := by
    have hsplit : (1 - Q.graph.relSingProj) (Q φQ) + Q.graph.relSingProj (Q φQ) = Q φQ := by
      rw [sub_apply, one_apply_eq_self, sub_add_cancel]
    have hinner : ⟪(1 - Q.graph.relSingProj) (Q φQ), Q.graph.relSingProj (Q φQ)⟫_ℂ = 0 := by
      have h2 : ⟪Q.graph.relSingProj (Q φQ), Q.graph.relSingProj (Q φQ)⟫_ℂ =
          ⟪Q φQ, Q.graph.relSingProj (Q φQ)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]
        exact congrArg (⟪Q φQ, ·⟫_ℂ) (congrArg (· (Q φQ)) hP.isIdempotentElem)
      rw [sub_apply, one_apply_eq_self, inner_sub_left, h2, sub_self]
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
    rw [hsplit] at hnorm
    change ‖Q φQ‖ ^ 2 =
      ‖(1 - Q.graph.relSingProj) (Q φQ)‖ ^ 2 + ‖Q.graph.relSingProj (Q φQ)‖ ^ 2
    simpa only [sq] using hnorm
  rw [← Complex.ofReal_sub]
  congr 1
  linarith

/-- `Theorem tleb`: `t_reg + t_sing = t` (`main.tex:853-857`). -/
theorem formRegPart_add_formSingPart [CompleteSpace H] (t : SesquilinearForm H)
    (hsem : t.IsSemibounded) :
    formRegPart t hsem + formSingPart t hsem = t := by
  obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, _⟩ := formRegPart_exists_rep t hsem
  have hreg := formRegPart_eq_formOfRep hsem hQ₀.isRepresentingMap
  have hsing := formSingPart_eq_formOfRep hsem hQ₀.isRepresentingMap
  have hdom : (formRegPart t hsem + formSingPart t hsem).domain = t.domain := by
    rw [SesquilinearForm.add_domain, formRegPart_domain, formSingPart_domain, inf_idem]
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
    ((hreg ▸ isRepresentingMap_formOfRep c₀ (regRepMap Q₀)).isSymmetric.add
      (hsing ▸ isRepresentingMap_formOfRep 0 (singRepMap Q₀)).isSymmetric)
    hsem.isSymmetric hdom fun φ ↦ ?_
  have hmem_add : (φ : H) ∈ (formRegPart t hsem + formSingPart t hsem).domain :=
    (SetLike.ext_iff.mp hdom _).mpr φ.2
  have hmem_reg : (φ : H) ∈ (formRegPart t hsem).domain :=
    (SetLike.ext_iff.mp (formRegPart_domain t hsem) _).mpr φ.2
  have hmem_sing : (φ : H) ∈ (formSingPart t hsem).domain :=
    (SetLike.ext_iff.mp (formSingPart_domain t hsem) _).mpr φ.2
  have hsub : (formRegPart t hsem + formSingPart t hsem).diag ⟨φ.1, hmem_add⟩ =
      (formRegPart t hsem).diag ⟨φ.1, hmem_reg⟩ +
      (formSingPart t hsem).diag ⟨φ.1, hmem_sing⟩ := rfl
  change _ = t.diag φ
  rw [hsub]
  have hdef : (formSingPart t hsem).diag ⟨φ.1, hmem_sing⟩ =
      t.diag φ - (formRegPart t hsem).diag ⟨φ.1, hmem_reg⟩ := by
    dsimp [formSingPart]
    exact SesquilinearForm.sub_diag t (formRegPart t hsem) _
  rw [hdef, add_sub_cancel]

theorem hasLowerBound_formRegPart_of_hasLowerBound {t : SesquilinearForm H} {c₀ : ℝ}
    (hc₀ : t.HasLowerBound c₀) :
    (formRegPart t ((SesquilinearForm.isSemibounded_def t).mpr ⟨c₀, hc₀⟩)).HasLowerBound c₀ := by
  obtain ⟨c, K, _, _, _, Q, _, hQ, hreg⟩ :=
    formRegPart_exists_rep t ((SesquilinearForm.isSemibounded_def t).mpr ⟨c₀, hc₀⟩)
  rw [hreg]
  exact hasLowerBound_formOfRep_regRepMap hQ.isRepresentingMap hc₀

theorem isSemibounded_formRegPart (t : SesquilinearForm H) (hsem : t.IsSemibounded) :
    (formRegPart t hsem).IsSemibounded := by
  obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp hsem
  exact (SesquilinearForm.isSemibounded_def _).mpr
    ⟨c, hasLowerBound_formRegPart_of_hasLowerBound hc⟩

theorem isClosableForm_formRegPart [CompleteSpace H] (t : SesquilinearForm H)
    (hsem : t.IsSemibounded) :
    IsClosableForm (formRegPart t hsem) := by
  obtain ⟨c₀, K₀, _, _, _, Q₀, _, _, hreg⟩ := formRegPart_exists_rep t hsem
  rw [hreg]
  exact (isClosableForm_iff_isClosable (isRepresentingMap_formOfRep c₀ (regRepMap Q₀))).mpr
    (isClosable_regRepMap Q₀)

theorem isNonnegative_formSingPart [CompleteSpace H] (t : SesquilinearForm H)
    (hsem : t.IsSemibounded) :
    (formSingPart t hsem).IsNonnegative := by
  obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, _⟩ := formRegPart_exists_rep t hsem
  rw [formSingPart_eq_formOfRep hsem hQ₀.isRepresentingMap]
  exact (SesquilinearForm.isNonnegative_def _).mpr
    (isRepresentingMap_formOfRep 0 (singRepMap Q₀)).hasLowerBound

theorem isSingularForm_formSingPart [CompleteSpace H] (t : SesquilinearForm H)
    (hsem : t.IsSemibounded) :
    IsSingularForm (formSingPart t hsem) := by
  obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, _⟩ := formRegPart_exists_rep t hsem
  rw [formSingPart_eq_formOfRep hsem hQ₀.isRepresentingMap]
  rw [isSingularForm_iff_isRelSingular
    ((SesquilinearForm.isNonnegative_def _).mpr
      (isRepresentingMap_formOfRep 0 (singRepMap Q₀)).hasLowerBound)
    (isRepresentingMap_formOfRep 0 (singRepMap Q₀))]
  exact isRelSingular_singRepMap Q₀

/-- Closure representation `\label{lebtyp+4}` (`main.tex:870-876`): the closure of `t_reg` is
represented at `c` by `(regRepMap Q).closure`, with domain `dom Q^{**}`. -/
theorem isRepresentingMap_formClosure_formRegPart [CompleteSpace H] {t : SesquilinearForm H}
    (hsem : t.IsSemibounded)
    {c : ℝ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q) :
    IsRepresentingMap
      (formClosure (formRegPart t hsem) (isSemibounded_formRegPart t hsem)
        (isClosableForm_formRegPart t hsem))
      c (regRepMap Q).closure ∧
      (formClosure (formRegPart t hsem) (isSemibounded_formRegPart t hsem)
        (isClosableForm_formRegPart t hsem)).domain = Q.graph.topologicalClosure.relDom := by
  have hrep : IsRepresentingMap (formRegPart t hsem) c (regRepMap Q) := by
    rw [formRegPart_eq_formOfRep hsem hQ]
    exact isRepresentingMap_formOfRep c (regRepMap Q)
  have hcl := (isRepresentingMap_formClosure_closure (isSemibounded_formRegPart t hsem)
    (isClosableForm_formRegPart t hsem) hrep).2
  exact ⟨hcl, hcl.domain_eq.symm.trans (domain_closure_regRepMap Q)⟩

theorem formRegPart_eq_self_of_isClosableForm [CompleteSpace H] {t : SesquilinearForm H}
    (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) : formRegPart t hsem = t := by
  obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, _⟩ := formRegPart_exists_rep t hsem
  have hQ₀_clos : Q₀.IsClosable := (isClosableForm_iff_isClosable hQ₀.isRepresentingMap).mp ht
  have hreg_Q : regRepMap Q₀ = Q₀ := LinearPMap.eq_of_eq_graph <| by
    rw [graph_regRepMap, Submodule.relRegPart_eq_self_of_isRelClosable
      ((LinearPMap.isClosable_iff_isRelClosable_graph Q₀).mp hQ₀_clos)]
  rw [formRegPart_eq_formOfRep hsem hQ₀.isRepresentingMap, hreg_Q]
  exact (eq_formOfRep_of_isRepresentingMap hQ₀.isRepresentingMap).symm

theorem formSingPart_eq_zero_of_isClosableForm [CompleteSpace H] {t : SesquilinearForm H}
    (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) (φ ψ : (formSingPart t hsem).domain) :
    (formSingPart t hsem).form φ ψ = 0 := by
  have hsum := formRegPart_add_formSingPart t hsem
  rw [formRegPart_eq_self_of_isClosableForm hsem ht] at hsum
  have hdiag0 : ∀ x : (formSingPart t hsem).domain, (formSingPart t hsem).diag x = 0 := fun x ↦ by
    have hx_t : (x : H) ∈ t.domain :=
      (SetLike.ext_iff.mp (formSingPart_domain t hsem) _).mp x.2
    have hx' : t.diag ⟨x.1, hx_t⟩ + (formSingPart t hsem).diag x = t.diag ⟨x.1, hx_t⟩ := by
      simpa only [SesquilinearForm.add_diag] using
        diag_eq_of_eq hsum ⟨hx_t, x.2⟩ hx_t
    exact add_eq_left.mp hx'
  have hpol := SesquilinearForm.four_mul_form_eq_polarization (formSingPart t hsem) φ ψ
  rw [hdiag0, hdiag0, hdiag0, hdiag0] at hpol
  simp only [sub_zero, add_zero, mul_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hpol
  exact hpol

theorem formRegPart_eq_zero_of_isSingularForm [CompleteSpace H] {t : SesquilinearForm H}
    (hs : IsSingularForm t)
    (φ ψ : (formRegPart t hs.isNonnegative.isSemibounded).domain) :
    (formRegPart t hs.isNonnegative.isSemibounded).form φ ψ = 0 := by
  have hsem := hs.isNonnegative.isSemibounded
  have hreg_le : FormLe (formRegPart t hsem) t := by
    obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, _⟩ := formRegPart_exists_rep t hsem
    rw [formRegPart_eq_formOfRep hsem hQ₀.isRepresentingMap]
    exact formOfRep_regRepMap_le_self hQ₀.isRepresentingMap
  have hreg_lb0 : (formRegPart t hsem).HasLowerBound 0 := by
    obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, hreg⟩ := formRegPart_exists_rep t hsem
    rw [hreg]
    exact hasLowerBound_formOfRep_regRepMap hQ₀.isRepresentingMap
      ((SesquilinearForm.isNonnegative_def t).mp hs.isNonnegative)
  have hreg_nn : (formRegPart t hsem).IsNonnegative :=
    (SesquilinearForm.isNonnegative_def _).mpr hreg_lb0
  have hreg_sing : IsSingularForm (formRegPart t hsem) := by
    rw [isSingularForm_def]
    refine ⟨hreg_nn, fun x ↦ ?_⟩
    obtain ⟨ξ, hξ_lim, hξ_diag⟩ := ((isSingularForm_def t).mp hs).2
      ⟨x.1, (SetLike.ext_iff.mp (formRegPart_domain t hsem) _).mp x.2⟩
    refine ⟨fun n ↦ ⟨(ξ n).1,
      (SetLike.ext_iff.mp (formRegPart_domain t hsem) _).mpr (ξ n).2⟩, hξ_lim, ?_⟩
    have hbd : ∀ n, ((formRegPart t hsem).diag
        ⟨(ξ n).1, (SetLike.ext_iff.mp (formRegPart_domain t hsem) _).mpr (ξ n).2⟩).re ≤
        (t.diag (ξ n)).re := fun n ↦
      ((formLe_def (formRegPart t hsem) t).mp hreg_le).2 (ξ n) |>.2.2
    have hnn : ∀ n, 0 ≤ ((formRegPart t hsem).diag
        ⟨(ξ n).1, (SetLike.ext_iff.mp (formRegPart_domain t hsem) _).mpr (ξ n).2⟩).re :=
      fun n ↦ ((SesquilinearForm.isNonnegative_iff _).mp hreg_nn _).2
    have hre_lim : Tendsto (fun n ↦ (t.diag (ξ n)).re) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.zero_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hξ_diag
    have hre_r : Tendsto (fun n ↦ ((formRegPart t hsem).diag
        ⟨(ξ n).1,
          (SetLike.ext_iff.mp (formRegPart_domain t hsem) _).mpr (ξ n).2⟩).re) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hre_lim hnn hbd
    have hlim_c : Tendsto (fun n ↦ ((((formRegPart t hsem).diag
        ⟨(ξ n).1,
          (SetLike.ext_iff.mp (formRegPart_domain t hsem) _).mpr (ξ n).2⟩).re : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hre_r
    refine hlim_c.congr fun n ↦ ?_
    exact Complex.ext rfl (((SesquilinearForm.isNonnegative_iff _).mp hreg_nn _).1.symm)
  have hdiag0 : ∀ x : (formRegPart t hsem).domain, (formRegPart t hsem).diag x = 0 :=
    (isSingularForm_and_isClosableForm_iff hreg_nn).mp
      ⟨hreg_sing, isClosableForm_formRegPart t hsem⟩
  have hpol := SesquilinearForm.four_mul_form_eq_polarization (formRegPart t hsem) φ ψ
  rw [hdiag0, hdiag0, hdiag0, hdiag0] at hpol
  simp only [sub_zero, add_zero, mul_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hpol
  exact hpol

/-! ### `Theorem tleb1` (repaired) and counterexample (`main.tex:896-963`) -/

/-- `Theorem tleb1` part 1 (`main.tex:899`): `t_reg ≤ t`. -/
theorem formLe_formRegPart_self (t : SesquilinearForm H) (hsem : t.IsSemibounded) :
    FormLe (formRegPart t hsem) t := by
  obtain ⟨c₀, K₀, _, _, _, Q₀, _, hQ₀, hreg⟩ := formRegPart_exists_rep t hsem
  rw [hreg]
  exact formOfRep_regRepMap_le_self hQ₀.isRepresentingMap

/-- `Theorem tleb1` part 2 (`\label{lebtyp++}`, `main.tex:900-904`): `u ≤ t` implies
`u_reg ≤ t_reg`. -/
theorem formRegPart_mono [CompleteSpace H] {u t : SesquilinearForm H}
    (hsem_u : u.IsSemibounded) (hsem_t : t.IsSemibounded) (hle : FormLe u t) :
    FormLe (formRegPart u hsem_u) (formRegPart t hsem_t) := by
  obtain ⟨c, hc_u⟩ := (SesquilinearForm.isSemibounded_def u).mp hsem_u
  have hc_t : t.HasLowerBound c := hc_u.of_formLe hle
  obtain ⟨K₁, _, _, _, R, hR⟩ := exists_minimalRepresentingMap u hc_u
  obtain ⟨K₂, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc_t
  rw [formRegPart_eq_formOfRep hsem_u hR.isRepresentingMap,
    formRegPart_eq_formOfRep hsem_t hQ.isRepresentingMap]
  exact formOfRep_regRepMap_le_of_formLe_same_lb hR.isRepresentingMap hQ.isRepresentingMap hle

/-- Repaired `Theorem tleb1` part 3 (`main.tex:905-912`): if `u` is **closable** and semibounded
and `u ≤ t`, then `u ≤ t_reg`. Hence `t_reg` is the largest closable semibounded form below `t`.
-/
theorem formLe_formRegPart_of_isClosableForm [CompleteSpace H] {u t : SesquilinearForm H}
    (hsem_u : u.IsSemibounded) (hu : IsClosableForm u) (hsem_t : t.IsSemibounded)
    (hle : FormLe u t) : FormLe u (formRegPart t hsem_t) := by
  have heq : formRegPart u hsem_u = u := formRegPart_eq_self_of_isClosableForm hsem_u hu
  rw [← heq]
  exact formRegPart_mono hsem_u hsem_t hle

theorem eq_formRegPart_of_maximal [CompleteSpace H] {w t : SesquilinearForm H}
    (hsem_w : w.IsSemibounded)
    (hw : IsClosableForm w) (hsem_t : t.IsSemibounded) (hw_le : FormLe w t)
    (hw_max : ∀ u : SesquilinearForm H,
      u.IsSemibounded → IsClosableForm u → FormLe u t → FormLe u w) :
    w = formRegPart t hsem_t :=
  formLe_antisymm_of_isSymmetric hsem_w.isSymmetric (isSemibounded_formRegPart t hsem_t).isSymmetric
    (formLe_formRegPart_of_isClosableForm hsem_w hw hsem_t hw_le)
    (hw_max (formRegPart t hsem_t) (isSemibounded_formRegPart t hsem_t)
      (isClosableForm_formRegPart t hsem_t) (formLe_formRegPart_self t hsem_t))

/-- Finite-support domain in `ℓ²(ℕ, ℂ)` for the counterexample to literal `Theorem tleb1`. -/
private def finSuppL2Domain : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {φ | ∃ N : ℕ, ∀ n ≥ N, φ n = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' {φ ψ} hφ hψ := by
    obtain ⟨N₁, hN₁⟩ := hφ
    obtain ⟨N₂, hN₂⟩ := hψ
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]⟩
  smul_mem' c {φ} hφ := by
    obtain ⟨N, hN⟩ := hφ
    exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

private def weightedSumL2 : finSuppL2Domain →ₗ[ℂ] ℂ where
  toFun φ := ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n
  map_add' φ ψ := by
    obtain ⟨N₁, hN₁⟩ := φ.2
    obtain ⟨N₂, hN₂⟩ := ψ.2
    let N := max N₁ N₂
    have hsum : ∀ (χ : lp (fun _ : ℕ ↦ ℂ) 2), (∀ n ≥ N, χ n = 0) →
        (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * χ n) =
          ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * χ n := fun χ hχ ↦
      tsum_eq_sum fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        rw [hχ n hn, mul_zero]
    rw [hsum _ (fun n hn ↦ by
        simp [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]),
      hsum _ (fun n hn ↦ hN₁ n (le_trans (le_max_left _ _) hn)),
      hsum _ (fun n hn ↦ hN₂ n (le_trans (le_max_right _ _) hn)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mul_add]
  map_smul' c φ := by
    obtain ⟨N, hN⟩ := φ.2
    have hsum : ∀ (χ : lp (fun _ : ℕ ↦ ℂ) 2), (∀ n ≥ N, χ n = 0) →
        (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * χ n) =
          ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * χ n := fun χ hχ ↦
      tsum_eq_sum fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        rw [hχ n hn, mul_zero]
    rw [RingHom.id_apply, hsum _ (fun n hn ↦ by simp [hN n hn]), hsum _ hN, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsm : ((c • φ : finSuppL2Domain) : lp (fun _ : ℕ ↦ ℂ) 2) n =
        c * ((φ : finSuppL2Domain) : lp (fun _ : ℕ ↦ ℂ) 2) n := rfl
    rw [hsm]
    ring

private def weightedSumPMap : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] ℂ where
  domain := finSuppL2Domain
  toFun := weightedSumL2

/-- Genuine nonzero singular rank-1 form on `ℓ²(ℕ, ℂ)` refuting the un-repaired `u ≤ t → u ≤ t_reg`
claim in `Theorem tleb1` (`main.tex:905-908`). -/
def counterexampleForm_tleb1 : SesquilinearForm (lp (fun _ : ℕ ↦ ℂ) 2) :=
  formOfRep 0 weightedSumPMap

/-- Counterexample to the literal un-repaired `Theorem tleb1` (`main.tex:905-908`) on
`H = lp (fun _ : ℕ ↦ ℂ) 2`: without `IsClosableForm u`, `u ≤ t` does not imply `u ≤ t_reg`. -/
theorem not_tleb1_literal :
    ∃ (t u : SesquilinearForm (lp (fun _ : ℕ ↦ ℂ) 2)) (ht : t.IsSemibounded),
      u.IsSemibounded ∧ FormLe u t ∧ ¬ FormLe u (formRegPart t ht) := by
  have hrep : IsRepresentingMap counterexampleForm_tleb1 0 weightedSumPMap :=
    isRepresentingMap_formOfRep 0 weightedSumPMap
  have hnn : counterexampleForm_tleb1.IsNonnegative :=
    (SesquilinearForm.isNonnegative_def _).mpr hrep.hasLowerBound
  have hsem : counterexampleForm_tleb1.IsSemibounded := hnn.isSemibounded
  have hsing : IsSingularForm counterexampleForm_tleb1 := by
    refine (isSingularForm_iff_tendsto_zero hnn).mpr fun φ ↦ ?_
    let e : ℕ → finSuppL2Domain := fun n ↦
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, ⟨n + 1, fun k hk ↦ by
        simp [lp.single_apply, Pi.single_apply]; omega⟩⟩
    have he_val : ∀ n, weightedSumL2 (e n) = ((n + 1 : ℕ) : ℂ) := fun n ↦ by
      change (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 k) = _
      rw [tsum_eq_single n fun k hk ↦ by simp [lp.single_apply, hk]]
      simp [lp.single_apply]
    let χ : ℕ → counterexampleForm_tleb1.domain :=
      fun n ↦ (weightedSumL2 ⟨φ.1, φ.2⟩ / ((n + 1 : ℕ) : ℂ)) • ⟨(e n).1, (e n).2⟩
    refine ⟨χ, ?_, ?_⟩
    · have hnorm_e : ∀ n, ‖((e n : finSuppL2Domain) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := fun n ↦ by
        change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)‖ = 1
        rw [lp.norm_single (by norm_num), norm_one]
      have hnorm : ∀ n, ‖(χ n : lp (fun _ : ℕ ↦ ℂ) 2)‖ =
          ‖weightedSumL2 ⟨φ.1, φ.2⟩‖ / (n + 1 : ℝ) := fun n ↦ by
        change ‖(weightedSumL2 ⟨φ.1, φ.2⟩ / ((n + 1 : ℕ) : ℂ)) •
          ((e n : finSuppL2Domain) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = _
        rw [norm_smul, hnorm_e n, mul_one, norm_div, Complex.norm_natCast]
        norm_cast
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [hnorm]
      refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_)
      exact ⟨Nat.ceil b, fun n hn ↦ by
        have hle : (Nat.ceil b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.le_ceil b]⟩
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have hd := hrep.shiftSub_diag_eq ⟨(χ n - φ).1, (SetLike.ext_iff.mp hrep.domain_eq _).mpr
        (χ n - φ).2⟩
      have hval : weightedSumPMap ⟨(χ n - φ).1, (SetLike.ext_iff.mp hrep.domain_eq _).mpr
          (χ n - φ).2⟩ = 0 := by
        change weightedSumL2 (⟨(χ n).1, (χ n).2⟩ - ⟨φ.1, φ.2⟩) = 0
        rw [map_sub, show weightedSumL2 ⟨(χ n).1, (χ n).2⟩ =
          (weightedSumL2 ⟨φ.1, φ.2⟩ / ((n + 1 : ℕ) : ℂ)) * weightedSumL2 (e n) from
          weightedSumL2.map_smul _ (e n), he_val n,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), sub_self]
      have hd' : counterexampleForm_tleb1.diag (χ n - φ) = 0 := by
        have hs : (counterexampleForm_tleb1.shiftSub 0).diag
            ⟨(χ n - φ).1, (SetLike.ext_iff.mp hrep.domain_eq _).mpr (χ n - φ).2⟩ =
            counterexampleForm_tleb1.diag (χ n - φ) :=
          diag_eq_of_eq (SesquilinearForm.shiftSub_zero _) _ _
        rw [← hs, hd, hval, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
      exact hd'.symm
  refine ⟨counterexampleForm_tleb1, counterexampleForm_tleb1, hsem, hsem,
    formLe_refl_of_isSymmetric hsem.isSymmetric, fun hle ↦ ?_⟩
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  have he₀_dom : e₀ ∈ finSuppL2Domain := ⟨1, fun k hk ↦ by
    simp [e₀, lp.single_apply, Pi.single_apply]; omega⟩
  have he₀_t : e₀ ∈ counterexampleForm_tleb1.domain :=
    (SetLike.ext_iff.mp hrep.domain_eq _).mp he₀_dom
  have he₀_reg : e₀ ∈ (formRegPart counterexampleForm_tleb1 hsem).domain := by
    rw [formRegPart_domain]
    exact he₀_t
  have h1 := ((formLe_def counterexampleForm_tleb1 (formRegPart counterexampleForm_tleb1 hsem)).mp
    hle).2 ⟨e₀, he₀_reg⟩
  have hreg0 : (formRegPart counterexampleForm_tleb1 hsem).diag ⟨e₀, he₀_reg⟩ = 0 :=
    formRegPart_eq_zero_of_isSingularForm hsing ⟨e₀, he₀_reg⟩ ⟨e₀, he₀_reg⟩
  have hval0 : weightedSumL2 ⟨e₀, he₀_dom⟩ = 1 := by
    change (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 k) = 1
    rw [tsum_eq_single 0 fun k hk ↦ by simp [lp.single_apply, hk]]
    simp [lp.single_apply]
  have ht1 : (counterexampleForm_tleb1.diag ⟨e₀, he₀_t⟩).re = 1 := by
    have hd := hrep.shiftSub_diag_eq ⟨e₀, he₀_dom⟩
    have hs : (counterexampleForm_tleb1.shiftSub 0).diag ⟨e₀, he₀_dom⟩ =
        counterexampleForm_tleb1.diag ⟨e₀, he₀_t⟩ :=
      diag_eq_of_eq (SesquilinearForm.shiftSub_zero _) _ _
    have hw : weightedSumPMap ⟨e₀, he₀_dom⟩ = 1 := hval0
    rw [← hs, hd, hw, norm_one, one_pow, Complex.ofReal_one, Complex.one_re]
  have h1' : (counterexampleForm_tleb1.diag ⟨e₀, he₀_t⟩).re ≤
      ((formRegPart counterexampleForm_tleb1 hsem).diag ⟨e₀, he₀_reg⟩).re := h1.2.2
  rw [hreg0, Complex.zero_re, ht1] at h1'
  linarith

/-! ### Bounded symmetric perturbations (`\label{regsingpert}`, `main.tex:965-993`) -/

private lemma ext_form_eq_domain {t₁ t₂ : SesquilinearForm H} (hdom : t₁.domain = t₂.domain)
    (hform : ∀ (x y : H) (hx₁ : x ∈ t₁.domain) (hy₁ : y ∈ t₁.domain)
      (hx₂ : x ∈ t₂.domain) (hy₂ : y ∈ t₂.domain),
      t₁.form ⟨x, hx₁⟩ ⟨y, hy₁⟩ = t₂.form ⟨x, hx₂⟩ ⟨y, hy₂⟩) : t₁ = t₂ := by
  rcases t₁ with ⟨d₁, f₁⟩
  rcases t₂ with ⟨d₂, f₂⟩
  dsimp only at hdom
  subst hdom
  congr 1
  ext φ ψ
  exact hform φ.1 ψ.1 φ.2 ψ.2 φ.2 ψ.2

private theorem hasLowerBound_neg_of_diag_norm_le {t b : SesquilinearForm H}
    (hb_sym : b.IsSymmetric) (hdom : t.domain ≤ b.domain) {α : ℝ} (_hα : 0 ≤ α)
    (hbd : ∀ φ : t.domain, ‖b.diag ⟨φ.1, hdom φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2) :
    (t + b).domain = t.domain ∧
      (∀ φ : t.domain,
        ((b.diag ⟨φ.1, hdom φ.2⟩).re ≤ α * ‖(φ : H)‖ ^ 2 ∧
         -(α * ‖(φ : H)‖ ^ 2) ≤ (b.diag ⟨φ.1, hdom φ.2⟩).re)) := by
  refine ⟨inf_of_le_left hdom, fun φ ↦ ?_⟩
  have him := (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero b).mp hb_sym ⟨φ.1, hdom φ.2⟩
  have hnorm : ‖b.diag ⟨φ.1, hdom φ.2⟩‖ = |(b.diag ⟨φ.1, hdom φ.2⟩).re| := by
    have hre : b.diag ⟨φ.1, hdom φ.2⟩ = ((b.diag ⟨φ.1, hdom φ.2⟩).re : ℂ) :=
      Complex.ext rfl him
    conv_lhs => rw [hre]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have habs := hbd φ
  rw [hnorm] at habs
  exact ⟨(abs_le.mp habs).2, (abs_le.mp habs).1⟩

theorem isSemibounded_add_of_bounded_diag {t b : SesquilinearForm H}
    (ht : t.IsSemibounded) (hb_sym : b.IsSymmetric) (hdom : t.domain ≤ b.domain)
    {α : ℝ} (hα : 0 ≤ α)
    (hbd : ∀ φ : t.domain, ‖b.diag ⟨φ.1, hdom φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2) :
    (t + b).IsSemibounded := by
  obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp ht
  have ⟨_, hbre⟩ := hasLowerBound_neg_of_diag_norm_le hb_sym hdom hα hbd
  rw [SesquilinearForm.isSemibounded_def]
  refine ⟨c - α, ?_⟩
  rw [SesquilinearForm.hasLowerBound_def]
  intro φ
  have hcφ := (SesquilinearForm.hasLowerBound_def t c).mp hc ⟨φ.1, φ.2.1⟩
  have him_t := hcφ.1
  have him_b := (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero b).mp hb_sym ⟨φ.1, φ.2.2⟩
  have hre_t := hcφ.2
  have hre_b := (hbre ⟨φ.1, φ.2.1⟩).2
  refine ⟨by rw [SesquilinearForm.add_diag, Complex.add_im, him_t, him_b, add_zero], ?_⟩
  rw [SesquilinearForm.add_diag, Complex.add_re]
  have hre_b' : -(α * ‖(φ : H)‖ ^ 2) ≤ (b.diag ⟨φ.1, φ.2.2⟩).re := by convert hre_b
  linarith [sub_mul c α (‖(φ : H)‖ ^ 2)]

private theorem isClosableForm_add_of_bounded_diag {t b : SesquilinearForm H}
    (ht : IsClosableForm t) (_hb_sym : b.IsSymmetric) (hdom : t.domain ≤ b.domain)
    {α : ℝ} (_hα : 0 ≤ α)
    (hbd : ∀ φ : t.domain, ‖b.diag ⟨φ.1, hdom φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2) :
    IsClosableForm (t + b) := by
  rw [isClosableForm_def] at ht ⊢
  intro φ hφ
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨(N, N), fun _ hp ↦ hp.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨(N, N), fun _ hp ↦ hp.2⟩
  have htf : TendstoInForm t (fun n ↦ ⟨(φ n).1, (φ n).2.1⟩) 0 := by
    rw [tendstoInForm_def]
    refine ⟨hφ.tendsto, ?_⟩
    have hdiag_tb : Tendsto (fun p : ℕ × ℕ ↦
        (t + b).diag (φ p.1 - φ p.2)) atTop (𝓝 0) := hφ.tendsto_diag_sub
    have hdiag_b : Tendsto (fun p : ℕ × ℕ ↦
        b.diag ⟨(φ p.1 - φ p.2).1, (φ p.1 - φ p.2).2.2⟩) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdiff : Tendsto (fun p : ℕ × ℕ ↦ ‖((φ p.1 - φ p.2 : (t + b).domain) : H)‖ ^ 2)
          atTop (𝓝 0) := by
        have hx : Tendsto (fun p : ℕ × ℕ ↦ ((φ p.1 - φ p.2 : (t + b).domain) : H))
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, sub_self, Submodule.coe_sub] using
            (hφ.tendsto.comp hfst).sub (hφ.tendsto.comp hsnd)
        simpa only [Function.comp_def, norm_zero, zero_pow two_ne_zero] using
          (continuous_norm.continuousAt.tendsto.comp hx).pow 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := α)).mul hdiff)
        (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      convert hbd ⟨(φ p.1 - φ p.2).1, (φ p.1 - φ p.2).2.1⟩
    simpa only [sub_zero] using (hdiag_tb.sub hdiag_b).congr fun p ↦ by
      rw [SesquilinearForm.add_diag, add_sub_cancel_right]
      exact congrArg t.diag (Subtype.ext rfl)
  have ht0 := ht (fun n ↦ ⟨(φ n).1, (φ n).2.1⟩) htf
  have hb0 : Tendsto (fun n ↦ b.diag ⟨(φ n).1, (φ n).2.2⟩) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hx2 : Tendsto (fun n ↦ ‖((φ n : (t + b).domain) : H)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero, zero_pow two_ne_zero] using
        (continuous_norm.continuousAt.tendsto.comp hφ.tendsto).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := α)).mul hx2)
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    convert hbd ⟨(φ n).1, (φ n).2.1⟩
  simpa only [add_zero] using (ht0.add hb0).congr fun n ↦
    (SesquilinearForm.add_diag t b (φ n)).symm

theorem isClosableForm_add_iff_of_bounded_diag {t b : SesquilinearForm H}
    (hb_sym : b.IsSymmetric) (hdom : t.domain ≤ b.domain)
    {α : ℝ} (hα : 0 ≤ α)
    (hbd : ∀ φ : t.domain, ‖b.diag ⟨φ.1, hdom φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2) :
    IsClosableForm (t + b) ↔ IsClosableForm t := by
  constructor
  · intro htb
    have hdom_tb : (t + b).domain ≤ (b.smulReal (-1)).domain := by
      rw [SesquilinearForm.add_domain, SesquilinearForm.smulReal_domain, inf_of_le_left hdom]
      exact hdom
    have hbd' : ∀ φ : (t + b).domain,
        ‖(b.smulReal (-1)).diag ⟨φ.1, hdom_tb φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2 := fun φ ↦ by
      rw [SesquilinearForm.smulReal_diag]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, norm_neg]
      exact hbd ⟨φ.1, φ.2.1⟩
    have hcl := isClosableForm_add_of_bounded_diag htb (hb_sym.smulReal (-1)) hdom_tb hα hbd'
    have hdom_eq : (t + b + b.smulReal (-1)).domain = t.domain := by
      rw [SesquilinearForm.add_domain, SesquilinearForm.add_domain,
        SesquilinearForm.smulReal_domain, inf_of_le_left hdom, inf_of_le_left hdom]
    have heq : (t + b) + b.smulReal (-1) = t :=
      ext_form_eq_domain hdom_eq fun x y hx1 hy1 hx2 hy2 ↦ by
        rw [SesquilinearForm.add_form, SesquilinearForm.add_form, SesquilinearForm.smulReal_form]
        change t.form ⟨x, hx2⟩ ⟨y, hy2⟩ + b.form ⟨x, hx1.2⟩ ⟨y, hy1.2⟩ +
          ((-1 : ℝ) : ℂ) * b.form ⟨x, hx1.2⟩ ⟨y, hy1.2⟩ = t.form ⟨x, hx2⟩ ⟨y, hy2⟩
        push_cast
        ring
    rwa [heq] at hcl
  · exact fun ht ↦ isClosableForm_add_of_bounded_diag ht hb_sym hdom hα hbd

/-- `Remark regsingpert` (`\label{regsingpert}`, `main.tex:965-993`): bounded symmetric
perturbations preserve `formRegPart` up to `+ b` and leave `formSingPart` unchanged. -/
theorem formRegPart_add_of_bounded_diag [CompleteSpace H] {t b : SesquilinearForm H}
    (ht : t.IsSemibounded) (hb_sym : b.IsSymmetric) (hdom : t.domain ≤ b.domain)
    {α : ℝ} (hα : 0 ≤ α)
    (hbd : ∀ φ : t.domain, ‖b.diag ⟨φ.1, hdom φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2)
    (htb : (t + b).IsSemibounded :=
      isSemibounded_add_of_bounded_diag ht hb_sym hdom hα hbd) :
    formRegPart (t + b) htb = formRegPart t ht + b := by
  have hdom_rb : (formRegPart t ht).domain ≤ b.domain := by
    rw [formRegPart_domain]
    exact hdom
  have hbd_r : ∀ φ : (formRegPart t ht).domain,
      ‖b.diag ⟨φ.1, hdom_rb φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2 := fun φ ↦
    hbd ⟨φ.1, (SetLike.ext_iff.mp (formRegPart_domain t ht) _).mp φ.2⟩
  have hsem1 : (formRegPart t ht + b).IsSemibounded :=
    isSemibounded_add_of_bounded_diag (isSemibounded_formRegPart t ht) hb_sym hdom_rb hα hbd_r
  have hclos1 : IsClosableForm (formRegPart t ht + b) :=
    isClosableForm_add_of_bounded_diag (isClosableForm_formRegPart t ht) hb_sym hdom_rb hα hbd_r
  have hle1 : FormLe (formRegPart t ht + b) (t + b) :=
    FormLe.add (formLe_formRegPart_self t ht) (formLe_refl_of_isSymmetric hb_sym)
  have hdir1 : FormLe (formRegPart t ht + b) (formRegPart (t + b) htb) :=
    formLe_formRegPart_of_isClosableForm hsem1 hclos1 htb hle1
  have hdom_sub : (formRegPart (t + b) htb).domain ≤ (b.smulReal (-1)).domain := by
    rw [formRegPart_domain, SesquilinearForm.add_domain, SesquilinearForm.smulReal_domain,
      inf_of_le_left hdom]
    exact hdom
  have hbd' : ∀ φ : (formRegPart (t + b) htb).domain,
      ‖(b.smulReal (-1)).diag ⟨φ.1, hdom_sub φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2 := fun φ ↦ by
    rw [SesquilinearForm.smulReal_diag]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, norm_neg]
    exact hbd ⟨φ.1, ((SetLike.ext_iff.mp (formRegPart_domain (t + b) htb) _).mp φ.2).1⟩
  have hsem2 : (formRegPart (t + b) htb - b).IsSemibounded :=
    isSemibounded_add_of_bounded_diag (isSemibounded_formRegPart (t + b) htb)
      (hb_sym.smulReal (-1)) hdom_sub hα hbd'
  have hclos2 : IsClosableForm (formRegPart (t + b) htb - b) :=
    isClosableForm_add_of_bounded_diag (isClosableForm_formRegPart (t + b) htb)
      (hb_sym.smulReal (-1)) hdom_sub hα hbd'
  have hle2 : FormLe (formRegPart (t + b) htb - b) t := by
    rw [formLe_def]
    refine ⟨?_, fun φ ↦ ?_⟩
    · rw [SesquilinearForm.sub_domain, formRegPart_domain, SesquilinearForm.add_domain,
        inf_of_le_left hdom, inf_of_le_left hdom]
    · have hmem_tb : (φ : H) ∈ (t + b).domain := ⟨φ.2, hdom φ.2⟩
      have hmem_reg : (φ : H) ∈ (formRegPart (t + b) htb).domain :=
        (SetLike.ext_iff.mp (formRegPart_domain (t + b) htb) _).mpr hmem_tb
      have hle_tb := ((formLe_def (formRegPart (t + b) htb) (t + b)).mp
        (formLe_formRegPart_self (t + b) htb)).2 ⟨φ.1, hmem_tb⟩
      have hsub_re : ((formRegPart (t + b) htb - b).diag ⟨φ.1, ⟨hmem_reg, hdom φ.2⟩⟩).re =
          ((formRegPart (t + b) htb).diag ⟨φ.1, hmem_reg⟩).re -
            (b.diag ⟨φ.1, hdom φ.2⟩).re := by
        rw [SesquilinearForm.sub_diag, Complex.sub_re]
      have htb_re : ((t + b).diag ⟨φ.1, hmem_tb⟩).re =
          (t.diag φ).re + (b.diag ⟨φ.1, hdom φ.2⟩).re := by
        rw [SesquilinearForm.add_diag, Complex.add_re]
      have hle_tb' : ((formRegPart (t + b) htb).diag ⟨φ.1, hmem_reg⟩).re ≤
          ((t + b).diag ⟨φ.1, hmem_tb⟩).re := hle_tb.2.2
      refine ⟨(SesquilinearForm.isSymmetric_iff_forall_im_eq_zero _).mp hsem2.isSymmetric _,
        (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero _).mp ht.isSymmetric _, ?_⟩
      rw [hsub_re, sub_le_iff_le_add]
      exact hle_tb'.trans_eq htb_re
  have hdir2_sub : FormLe (formRegPart (t + b) htb - b) (formRegPart t ht) :=
    formLe_formRegPart_of_isClosableForm hsem2 hclos2 ht hle2
  have hdir2 : FormLe (formRegPart (t + b) htb) (formRegPart t ht + b) := by
    rw [formLe_def]
    refine ⟨?_, fun φ ↦ ?_⟩
    · rw [formRegPart_domain, SesquilinearForm.add_domain, SesquilinearForm.add_domain,
        formRegPart_domain]
    · have hmem_rt : (φ : H) ∈ (formRegPart t ht).domain := φ.2.1
      have hmem_t : (φ : H) ∈ t.domain :=
        (SetLike.ext_iff.mp (formRegPart_domain t ht) _).mp hmem_rt
      have hmem_tb : (φ : H) ∈ (t + b).domain := ⟨hmem_t, φ.2.2⟩
      have hmem_reg_tb : (φ : H) ∈ (formRegPart (t + b) htb).domain :=
        (SetLike.ext_iff.mp (formRegPart_domain (t + b) htb) _).mpr hmem_tb
      have h1 := ((formLe_def (formRegPart (t + b) htb - b) (formRegPart t ht)).mp
        hdir2_sub).2 ⟨φ.1, hmem_rt⟩
      have hsub_re : ((formRegPart (t + b) htb - b).diag ⟨φ.1, ⟨hmem_reg_tb, φ.2.2⟩⟩).re =
          ((formRegPart (t + b) htb).diag ⟨φ.1, hmem_reg_tb⟩).re -
            (b.diag ⟨φ.1, φ.2.2⟩).re := by
        rw [SesquilinearForm.sub_diag, Complex.sub_re]
      have hrb_re : ((formRegPart t ht + b).diag φ).re =
          ((formRegPart t ht).diag ⟨φ.1, hmem_rt⟩).re + (b.diag ⟨φ.1, φ.2.2⟩).re := by
        rw [SesquilinearForm.add_diag, Complex.add_re]
      have h1' : ((formRegPart (t + b) htb - b).diag ⟨φ.1, ⟨hmem_reg_tb, φ.2.2⟩⟩).re ≤
          ((formRegPart t ht).diag ⟨φ.1, hmem_rt⟩).re := h1.2.2
      refine ⟨(SesquilinearForm.isSymmetric_iff_forall_im_eq_zero _).mp
          (isSemibounded_formRegPart (t + b) htb).isSymmetric _,
        (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero _).mp hsem1.isSymmetric _, ?_⟩
      rw [hrb_re]
      rw [hsub_re] at h1'
      exact sub_le_iff_le_add.mp h1'
  exact formLe_antisymm_of_isSymmetric
    (isSemibounded_formRegPart (t + b) htb).isSymmetric hsem1.isSymmetric hdir2 hdir1

theorem formSingPart_add_of_bounded_diag [CompleteSpace H] {t b : SesquilinearForm H}
    (ht : t.IsSemibounded) (hb_sym : b.IsSymmetric) (hdom : t.domain ≤ b.domain)
    {α : ℝ} (hα : 0 ≤ α)
    (hbd : ∀ φ : t.domain, ‖b.diag ⟨φ.1, hdom φ.2⟩‖ ≤ α * ‖(φ : H)‖ ^ 2)
    (htb : (t + b).IsSemibounded :=
      isSemibounded_add_of_bounded_diag ht hb_sym hdom hα hbd) :
    formSingPart (t + b) htb = formSingPart t ht := by
  have hreg := formRegPart_add_of_bounded_diag ht hb_sym hdom hα hbd htb
  have hdom_eq : (formSingPart (t + b) htb).domain = (formSingPart t ht).domain := by
    rw [formSingPart_domain, formSingPart_domain, SesquilinearForm.add_domain, inf_of_le_left hdom]
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
    (isNonnegative_formSingPart (t + b) htb).isSymmetric
    (isNonnegative_formSingPart t ht).isSymmetric hdom_eq fun φ ↦ ?_
  have hmem_t : (φ : H) ∈ t.domain := (SetLike.ext_iff.mp (formSingPart_domain t ht) _).mp φ.2
  have hmem_tb : (φ : H) ∈ (t + b).domain := ⟨hmem_t, hdom hmem_t⟩
  have hmem_reg_tb : (φ : H) ∈ (formRegPart (t + b) htb).domain :=
    (SetLike.ext_iff.mp (formRegPart_domain (t + b) htb) _).mpr hmem_tb
  have hmem_reg_t : (φ : H) ∈ (formRegPart t ht).domain :=
    (SetLike.ext_iff.mp (formRegPart_domain t ht) _).mpr hmem_t
  have hs1 : (formSingPart (t + b) htb).diag ⟨φ.1, (SetLike.ext_iff.mp hdom_eq _).mpr φ.2⟩ =
      (t + b).diag ⟨φ.1, hmem_tb⟩ -
      (formRegPart (t + b) htb).diag ⟨φ.1, hmem_reg_tb⟩ := by
    dsimp [formSingPart]
    exact SesquilinearForm.sub_diag (t + b) (formRegPart (t + b) htb) _
  have hs2 : (formSingPart t ht).diag φ =
      t.diag ⟨φ.1, hmem_t⟩ - (formRegPart t ht).diag ⟨φ.1, hmem_reg_t⟩ := by
    dsimp [formSingPart]
    exact SesquilinearForm.sub_diag t (formRegPart t ht) _
  have hr_eq : (formRegPart (t + b) htb).diag ⟨φ.1, hmem_reg_tb⟩ =
      (formRegPart t ht).diag ⟨φ.1, hmem_reg_t⟩ + b.diag ⟨φ.1, hdom hmem_t⟩ := by
    rw [diag_eq_of_eq hreg hmem_reg_tb ⟨hmem_reg_t, hdom hmem_t⟩, SesquilinearForm.add_diag]
  rw [hs1, hs2, hr_eq, SesquilinearForm.add_diag]
  ring

end LebesgueDecomp

end Papers.arxiv_2401_00584
