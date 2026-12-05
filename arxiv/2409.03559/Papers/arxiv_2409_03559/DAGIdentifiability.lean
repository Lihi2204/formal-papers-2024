module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Nonlinear identifiability of directed acyclic graphs with partial excitation and
   measurement", arXiv:2409.03559, https://arxiv.org/abs/2409.03559. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03559.FullMeasurement
public import Papers.arxiv_2409_03559.NetworkMatrix

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.FinCases

/-!
# Sufficient Vertex-Disjoint Path Condition for Nonlinear DAG Identifiability

This module formalizes Section 5.3 of `arXiv:2409.03559` (Renato Vizuete and Julien M. Hendrickx,
"Nonlinear identifiability of directed acyclic graphs with partial excitation and measurement"),
establishing the sufficient vertex-disjoint path theorem for identifiability of directed acyclic
graphs in the pure nonlinear class `\mathcal{F}_{Z,NL}` under a generic nonlinear network matrix:

1. **Vertex-disjoint paths from excited nodes (`HasDisjointPathsFromExcited`)**: each node `i`
   admits pairwise vertex-disjoint directed walks from excited nodes in `P.excited` to the
   in-neighbors `inNeighbors G i`, which automatically guarantees excitation of every non-sink
   source (`HasDisjointPathsFromExcited.source_mem_excited_of_not_isSink`) and holds whenever every
   node with an outgoing arc is excited (`hasDisjointPathsFromExcited_of_inNeighbors_excited`).
2. **Mapping theorem and analytic surjective-range lemma (`lemma_mapping`,
   `range_mem_nhds_of_analyticOnNhd_surjective`)**: any `C¹` map at an interior point with
   surjective Fréchet derivative covers a neighborhood of the image point, and in particular a
   globally real-analytic map between Banach spaces with surjective derivative at `a` covers a
   neighborhood of `Φ a` in its range.
3. **Sufficient DAG identifiability theorem (`thm_DAG`, `thm_DAG_of_numActions_eq_card`)**:
   combining full-measurement equivalence (`networkIdentifiableAt_iff_withFullMeasurement`),
   topological induction along `wellFounded_transGen_adj`, the Jacobian submatrix surjectivity from
   `GenericNetworkMatrix` (`exists_fderiv_steadyStateExc_submatrix_surjective_of_generic`), the
   open-range neighborhood property (`range_mem_nhds_of_analyticOnNhd_surjective`), and the
   identity principle for real-analytic maps (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`),
   every finite DAG satisfying `GenericNetworkMatrix`, sink measurement, vertex coverage, and
   `HasDisjointPathsFromExcited` is identifiable at `f` in `PureNonlinear`.
4. **Non-vacuity benchmark witness (`finThree_chain_thm_DAG_witness`)**: instantiates
   `thm_DAG_of_numActions_eq_card` on the connected 3-vertex chain `0 → 1 → 2` with minimal
   `3`-action pattern `({0}, {1, 2})` and cubic edge functions `x ↦ x ^ 3`.

## Main declarations

* `HasDisjointPathsFromExcited`, `hasDisjointPathsFromExcited_def`,
  `hasDisjointPathsFromExcited_iff`,
  `HasDisjointPathsFromExcited.source_mem_excited_of_not_isSink`,
  `hasDisjointPathsFromExcited_of_inNeighbors_excited`.
* `lemma_mapping`, `range_mem_nhds_of_analyticOnNhd_surjective`.
* `thm_DAG`, `thm_DAG_of_numActions_eq_card`.
* `finThree_chain_thm_DAG_witness`.

## Source correspondence

* `arXiv.tex` (`arXiv:2409.03559v1`, Section 5.3):
  - Definition 7 (`Vertex-Disjoint Paths`, `arXiv.tex:777-779`):
    `HasDisjointPathsFromExcited`, `hasDisjointPathsFromExcited_def`,
    `hasDisjointPathsFromExcited_iff`,
    `HasDisjointPathsFromExcited.source_mem_excited_of_not_isSink`,
    `hasDisjointPathsFromExcited_of_inNeighbors_excited`.
  - Lemma (`lemma:mapping`, `arXiv.tex:793-795`, `[Laczkovich-Sos 2017, Thm. 2.35]`):
    `lemma_mapping`, `range_mem_nhds_of_analyticOnNhd_surjective`.
  - Theorem (`thm:DAG`, `arXiv.tex:783-846`):
    `thm_DAG`, `thm_DAG_of_numActions_eq_card`.
-/

@[expose] public section

open Finset Function Relation Set
open scoped Topology

namespace Papers.arxiv_2409_03559

/-! ### 1. Vertex-Disjoint Paths from Excited Nodes -/

section VertexDisjointPaths

/-- A digraph `G` and identification pattern `P` have vertex-disjoint paths from excited nodes to
the in-neighbors of every node if for every `i : V`, there exist excited source nodes
`src : ↥(inNeighbors G i) → ↥P.excited` and pairwise vertex-disjoint directed walks from
`(src j).1` to `j.1`. -/
def HasDisjointPathsFromExcited {V : Type*} [Fintype V] (G : Digraph V)
    (P : IdentificationPattern V) : Prop :=
  ∀ i : V, ∃ (src : ↥(inNeighbors G i) → ↥P.excited)
    (walk : ∀ j : ↥(inNeighbors G i), TauCeti.ArrowWalk G.AdjHom (src j).1 j.1),
    Pairwise fun j₁ j₂ ↦ TauCeti.AreVertexDisjoint (walk j₁) (walk j₂)

/-- Definitional unfolding of `HasDisjointPathsFromExcited`. -/
lemma hasDisjointPathsFromExcited_def {V : Type*} [Fintype V] (G : Digraph V)
    (P : IdentificationPattern V) :
    HasDisjointPathsFromExcited G P =
      (∀ i : V, ∃ (src : ↥(inNeighbors G i) → ↥P.excited)
        (walk : ∀ j : ↥(inNeighbors G i), TauCeti.ArrowWalk G.AdjHom (src j).1 j.1),
        Pairwise fun j₁ j₂ ↦ TauCeti.AreVertexDisjoint (walk j₁) (walk j₂)) :=
  rfl

/-- Characterization of `HasDisjointPathsFromExcited`. -/
@[grind =] theorem hasDisjointPathsFromExcited_iff {V : Type*} [Fintype V] {G : Digraph V}
    {P : IdentificationPattern V} :
    HasDisjointPathsFromExcited G P ↔
      ∀ i : V, ∃ (src : ↥(inNeighbors G i) → ↥P.excited)
        (walk : ∀ j : ↥(inNeighbors G i), TauCeti.ArrowWalk G.AdjHom (src j).1 j.1),
        Pairwise fun j₁ j₂ ↦ TauCeti.AreVertexDisjoint (walk j₁) (walk j₂) :=
  .rfl

/-- Under `HasDisjointPathsFromExcited`, every non-sink source vertex belongs to `P.excited`. -/
theorem HasDisjointPathsFromExcited.source_mem_excited_of_not_isSink {V : Type*} [Fintype V]
    {G : Digraph V} {P : IdentificationPattern V} (h : HasDisjointPathsFromExcited G P)
    {v : V} (hv : G.IsSource v) (hnot : ¬ G.IsSink v) : v ∈ P.excited := by
  rw [Digraph.isSink_iff] at hnot
  push Not at hnot
  obtain ⟨i, hvi⟩ := hnot
  obtain ⟨src, walk, -⟩ := h i
  let j : ↥(inNeighbors G i) := ⟨v, mem_inNeighbors_iff.mpr hvi⟩
  have hreach : Relation.ReflTransGen G.Adj (src j).1 v :=
    G.nonempty_arrowWalk_iff_reflTransGen.mp ⟨walk j⟩
  have heq : (src j).1 = v := hv.eq_of_reflTransGen hreach
  exact heq ▸ (src j).2

/-- If every vertex with an outgoing edge is excited, then trivial zero-length walks provide
pairwise vertex-disjoint paths from excited nodes to the in-neighbors of every node. -/
theorem hasDisjointPathsFromExcited_of_inNeighbors_excited {V : Type*} [Fintype V] {G : Digraph V}
    {P : IdentificationPattern V} (hin : ∀ j : V, (∃ i : V, G.Adj j i) → j ∈ P.excited) :
    HasDisjointPathsFromExcited G P := by
  intro i
  refine ⟨fun j ↦ ⟨j.1, hin j.1 ⟨i, mem_inNeighbors_iff.mp j.2⟩⟩,
    fun j ↦ TauCeti.ArrowWalk.nil j.1, fun j₁ j₂ hne ↦ ?_⟩
  dsimp only
  rw [TauCeti.areVertexDisjoint_iff]
  intro v hv₁ hv₂
  rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv₁ hv₂
  exact hne (Subtype.ext (hv₁.symm.trans hv₂))

end VertexDisjointPaths

/-! ### 2. Surjective-Differential Open-Range Mapping Lemmas -/

section MappingLemma

/-- Mapping theorem: if `f : (Fin p → ℝ) → (Fin q → ℝ)` is `C¹` within `H` at an interior point
`a ∈ interior H` with surjective Fréchet derivative `fderiv ℝ f a`, then `f '' H` is a
neighborhood of `f a`. -/
theorem lemma_mapping {p q : ℕ} {H : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → (Fin q → ℝ)}
    {a : Fin p → ℝ} (ha : a ∈ interior H) (hf : ContDiffWithinAt ℝ 1 f H a)
    (hsurj : Function.Surjective (fderiv ℝ f a)) :
    f '' H ∈ 𝓝 (f a) := by
  have hH : H ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp ha
  have hca : ContDiffAt ℝ 1 f a := hf.contDiffAt hH
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f a) a := hca.hasStrictFDerivAt_fderiv one_ne_zero
  have hmap : Filter.map f (𝓝 a) = 𝓝 (f a) :=
    hstrict.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  rw [← hmap]
  exact Filter.image_mem_map hH

/-- Global real-analytic range-neighborhood lemma: if `Φ : E → F` between Banach spaces is
real-analytic on `Set.univ` and `fderiv ℝ Φ a` is surjective at `a`, then `Set.range Φ` is a
neighborhood of `Φ a`. -/
theorem range_mem_nhds_of_analyticOnNhd_surjective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Φ : E → F} {a : E} (hΦ : AnalyticOnNhd ℝ Φ Set.univ)
    (hsurj : Function.Surjective (fderiv ℝ Φ a)) :
    Set.range Φ ∈ 𝓝 (Φ a) := by
  have hstrict : HasStrictFDerivAt Φ (fderiv ℝ Φ a) a :=
    (hΦ a (Set.mem_univ a)).hasStrictFDerivAt
  have hmap : Filter.map Φ (𝓝 a) = 𝓝 (Φ a) :=
    hstrict.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  rw [← Set.image_univ, ← hmap]
  exact Filter.image_mem_map Filter.univ_mem

end MappingLemma

/-! ### 3. Sufficient DAG Identifiability Theorem -/

section DAGIdentifiabilityTheorem

/-- Sufficient condition for nonlinear DAG identifiability in `PureNonlinear`: if `G` is acyclic,
the nonlinear network matrix at `f` is generic (`GenericNetworkMatrix`), all sinks are measured,
every vertex is either excited or measured, and there exist pairwise vertex-disjoint paths from
excited nodes to the in-neighbors of every node (`HasDisjointPathsFromExcited`, which in particular
forces every non-sink source to be excited), then `G` is identifiable at `f` in `PureNonlinear`. -/
theorem thm_DAG {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {P : IdentificationPattern V} {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G PureNonlinear f) (hgen : GenericNetworkMatrix hG f P.excited)
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured)
    (hdisj : HasDisjointPathsFromExcited G P) :
    NetworkIdentifiableAt hG m P PureNonlinear f := by
  rw [networkIdentifiableAt_iff_withFullMeasurement hG m hsink hcover hf,
    networkIdentifiableAt_iff]
  intro f' hf' hm i
  induction i using (wellFounded_transGen_adj hG).induction with
  | h i ih =>
    let Φ : (↥P.excited → ℝ) → (↥(inNeighbors G i) → ℝ) :=
      fun w j ↦ steadyStateExc hG f P.excited w j.1
    have hΦ_eq : ∀ (w : ↥P.excited → ℝ) (j : ↥(inNeighbors G i)),
        steadyStateExc hG f' P.excited w j.1 = Φ w j := by
      intro w j
      have hji : G.Adj j.1 i := mem_inNeighbors_iff.mp j.2
      refine (evalOutput_congr_reach hG (fun _ _ ↦ 1) _ j.1 (fun a b haj hab ↦ ?_) 0).symm
      exact ih a (Relation.TransGen.tail' haj hji) hab
    let F_i : (↥(inNeighbors G i) → ℝ) → ℝ :=
      fun z ↦ ∑ j : ↥(inNeighbors G i), f i j.1 (z j)
    let F'_i : (↥(inNeighbors G i) → ℝ) → ℝ :=
      fun z ↦ ∑ j : ↥(inNeighbors G i), f' i j.1 (z j)
    have hF_comp : ∀ w : ↥P.excited → ℝ, F_i (Φ w) = F'_i (Φ w) := by
      intro w
      have hmi := congrFun (hm i (Finset.mem_univ i)) (fun r _ ↦ extendExc P.excited w r)
      simp only [IdentificationPattern.withFullMeasurement_excited,
        ioMap_const_extendExc_eq] at hmi
      have hsum_f :
          ∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f P.excited w j) = F_i (Φ w) := by
        dsimp only [F_i, Φ]
        rw [Finset.univ_eq_attach, Finset.sum_attach (inNeighbors G i)
          fun j ↦ f i j (steadyStateExc hG f P.excited w j)]
      have hsum_f' :
          ∑ j ∈ inNeighbors G i, f' i j (steadyStateExc hG f' P.excited w j) = F'_i (Φ w) := by
        dsimp only [F'_i]
        rw [Finset.univ_eq_attach]
        symm
        calc
          ∑ j ∈ (inNeighbors G i).attach, f' i j.1 (Φ w j)
              = ∑ j ∈ (inNeighbors G i).attach,
                  f' i j.1 (steadyStateExc hG f' P.excited w j.1) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [hΦ_eq w j]
          _ = ∑ j ∈ inNeighbors G i, f' i j (steadyStateExc hG f' P.excited w j) :=
                Finset.sum_attach (inNeighbors G i)
                  fun j ↦ f' i j (steadyStateExc hG f' P.excited w j)
      rwa [hsum_f, hsum_f'] at hmi
    obtain ⟨src, walk, hwalk⟩ := hdisj i
    let e : ↥(inNeighbors G i) ≃ Fin (inNeighbors G i).card := (inNeighbors G i).equivFin
    let A : Fin (inNeighbors G i).card → V := fun k ↦ (e.symm k).1
    let B : Fin (inNeighbors G i).card → ↥P.excited := fun k ↦ src (e.symm k)
    let P_walk : ∀ k : Fin (inNeighbors G i).card, TauCeti.ArrowWalk G.AdjHom (B k).1 (A k) :=
      fun k ↦ walk (e.symm k)
    have hP_walk : Pairwise fun k₁ k₂ ↦ TauCeti.AreVertexDisjoint (P_walk k₁) (P_walk k₂) :=
      fun _ _ hne ↦ hwalk (e.symm.injective.ne hne)
    have hf_diff : EdgeInClass G (Differentiable ℝ) f := fun _ _ hij ↦ (hf hij).differentiable
    obtain ⟨wStar, hwStar⟩ :=
      exists_fderiv_steadyStateExc_submatrix_surjective_of_generic hG hf_diff hgen A B P_walk
        hP_walk
    let Φ_sub : (↥P.excited → ℝ) → (Fin (inNeighbors G i).card → ℝ) :=
      fun u k ↦ steadyStateExc hG f P.excited u (A k)
    let L_inv : (Fin (inNeighbors G i).card → ℝ) →L[ℝ] (↥(inNeighbors G i) → ℝ) :=
      { toFun := fun y j ↦ y (e j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun j ↦ continuous_apply (e j) }
    have hL_inv_surj : Function.Surjective L_inv := by
      intro z
      refine ⟨fun k ↦ z (e.symm k), ?_⟩
      ext j
      exact congrArg z (e.symm_apply_apply j)
    have hΦ_comp : Φ = L_inv ∘ Φ_sub := by
      ext u j
      change steadyStateExc hG f P.excited u j.1 =
        steadyStateExc hG f P.excited u (e.symm (e j)).1
      rw [e.symm_apply_apply]
    have hΦ_sub_diff : DifferentiableAt ℝ Φ_sub wStar :=
      (hasFDerivAt_steadyStateExc_submatrix hG hf_diff P.excited A wStar).differentiableAt
    have hderiv_Φ : fderiv ℝ Φ wStar = L_inv.comp (fderiv ℝ Φ_sub wStar) := by
      rw [hΦ_comp]
      exact (L_inv.hasFDerivAt.comp wStar hΦ_sub_diff.hasFDerivAt).fderiv
    have hsurj_Φ : Function.Surjective (fderiv ℝ Φ wStar) := by
      rw [hderiv_Φ]
      exact hL_inv_surj.comp hwStar
    have hf_an : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f :=
      hf.analyticOnNhd_of_pureNonlinear
    have hΦ_an : AnalyticOnNhd ℝ Φ Set.univ :=
      AnalyticOnNhd.pi fun j ↦ analyticOnNhd_steadyStateExc_apply hG hf_an P.excited j.1
    have hrange : Set.range Φ ∈ 𝓝 (Φ wStar) :=
      range_mem_nhds_of_analyticOnNhd_surjective hΦ_an hsurj_Φ
    have hev : F_i =ᶠ[𝓝 (Φ wStar)] F'_i := by
      filter_upwards [hrange] with z hz
      obtain ⟨w, rfl⟩ := hz
      exact hF_comp w
    have hFi_an : AnalyticOnNhd ℝ F_i Set.univ := by
      refine Finset.analyticOnNhd_fun_sum Finset.univ fun j _ ↦ ?_
      have hji : G.Adj j.1 i := mem_inNeighbors_iff.mp j.2
      exact (hf hji).analyticOnNhd.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(inNeighbors G i) ↦ ℝ) j).analyticOnNhd
          Set.univ)
        (Set.mapsTo_univ _ _)
    have hFi'_an : AnalyticOnNhd ℝ F'_i Set.univ := by
      refine Finset.analyticOnNhd_fun_sum Finset.univ fun j _ ↦ ?_
      have hji : G.Adj j.1 i := mem_inNeighbors_iff.mp j.2
      exact (hf' hji).analyticOnNhd.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(inNeighbors G i) ↦ ℝ) j).analyticOnNhd
          Set.univ)
        (Set.mapsTo_univ _ _)
    have hF_eqOn : Set.EqOn F_i F'_i Set.univ :=
      hFi_an.eqOn_of_preconnected_of_eventuallyEq hFi'_an convex_univ.isPreconnected
        (Set.mem_univ (Φ wStar)) hev
    intro j hji
    ext x
    let j₀ : ↥(inNeighbors G i) := ⟨j, mem_inNeighbors_iff.mpr hji⟩
    let z : ↥(inNeighbors G i) → ℝ := Pi.single j₀ x
    have hEval (g : V → V → ℝ → ℝ) (hg0 : ∀ ⦃a b : V⦄, G.Adj b a → g a b 0 = 0) :
        ∑ k : ↥(inNeighbors G i), g i k.1 (z k) = g i j x := by
      rw [Finset.sum_eq_single j₀]
      · simp [z, j₀]
      · intro k _ hkj
        have hzk : z k = 0 := by simp [z, hkj]
        rw [hzk, hg0 (mem_inNeighbors_iff.mp k.2)]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j₀))
    have hz := hF_eqOn (Set.mem_univ z)
    dsimp only [F_i, F'_i] at hz
    rwa [hEval f (fun _ _ hab ↦ (hf hab).map_zero),
      hEval f' (fun _ _ hab ↦ (hf' hab).map_zero)] at hz

/-- Minimal-action (`N^{m,e} = n`) variant of `thm_DAG`: in addition to identifiability at `f`
in `PureNonlinear`, the excitation and measurement sets `P.excited` and `P.measured` are disjoint
and partition `V`. -/
theorem thm_DAG_of_numActions_eq_card {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {P : IdentificationPattern V} {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G PureNonlinear f) (hgen : GenericNetworkMatrix hG f P.excited)
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured)
    (hdisj : HasDisjointPathsFromExcited G P) (hnum : P.numActions = Fintype.card V) :
    NetworkIdentifiableAt hG m P PureNonlinear f ∧ Disjoint P.excited P.measured :=
  ⟨thm_DAG hG m hf hgen hsink hcover hdisj,
    (P.numActions_eq_card_iff_disjoint hcover).mp hnum⟩

end DAGIdentifiabilityTheorem

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness applying `thm_DAG_of_numActions_eq_card` to the connected `Fin 3` directed
chain `0 → 1 → 2` with minimal `3`-action pattern `({0}, {1, 2})` and cubic edge functions
`f i j x = x ^ 3`. -/
theorem finThree_chain_thm_DAG_witness (m : Fin 3 → Fin 3 → ℕ+) :
    let G : Digraph (Fin 3) := ⟨fun u v ↦ u.1 + 1 = v.1⟩
    let P : IdentificationPattern (Fin 3) := ⟨{0}, {1, 2}⟩
    let f : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ x ↦ x ^ 3
    ∃ hG : G.IsAcyclic,
      G.toSimpleGraphInclusive.Connected ∧
      EdgeInClass G PureNonlinear f ∧
      GenericNetworkMatrix hG f P.excited ∧
      HasDisjointPathsFromExcited G P ∧
      P.numActions = Fintype.card (Fin 3) ∧
      NetworkIdentifiableAt hG m P PureNonlinear f ∧
      Disjoint P.excited P.measured := by
  intro G P f
  obtain ⟨hG, hf, hgen⟩ := finThree_chain_genericNetworkMatrix_witness
  have hf' : EdgeInClass G PureNonlinear f := hf
  have hgen' : GenericNetworkMatrix hG f P.excited := hgen
  have h01 : G.Adj 0 1 := rfl
  have h12 : G.Adj 1 2 := rfl
  have hconn : G.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h01s : G.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, Or.inl h01⟩
    have h12s : G.toSimpleGraphInclusive.Adj 1 2 := ⟨by decide, Or.inl h12⟩
    have h0 : ∀ w : Fin 3, G.toSimpleGraphInclusive.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact h01s.reachable
      · exact h01s.reachable.trans h12s.reachable
    exact (h0 u).symm.trans (h0 v)
  have hsink : ∀ v : Fin 3, G.IsSink v → v ∈ P.measured := by
    intro v hv
    fin_cases v
    · exact absurd h01 (hv 1)
    · exact absurd h12 (hv 2)
    · simp [P]
  have hcover : ∀ v : Fin 3, v ∈ P.excited ∨ v ∈ P.measured := by
    intro v
    fin_cases v <;> simp [P]
  have hdisj : HasDisjointPathsFromExcited G P := by
    intro i
    fin_cases i
    · refine ⟨fun j ↦ False.elim (by
        have hj := mem_inNeighbors_iff.mp j.2
        dsimp only [G] at hj
        omega), fun j ↦ False.elim (by
        have hj := mem_inNeighbors_iff.mp j.2
        dsimp only [G] at hj
        omega), fun j₁ j₂ _ ↦ False.elim (by
        have hj := mem_inNeighbors_iff.mp j₁.2
        dsimp only [G] at hj
        omega)⟩
    · have hval : ∀ j : ↥(inNeighbors G 1), (0 : Fin 3) = j.1 := fun j ↦ by
        have hj := mem_inNeighbors_iff.mp j.2
        dsimp only [G] at hj
        exact Fin.ext (by omega)
      refine ⟨fun _ ↦ ⟨0, by simp [P]⟩,
        fun j ↦ TauCeti.ArrowWalk.castTarget (hval j) (TauCeti.ArrowWalk.nil 0),
        fun j₁ j₂ hne ↦ absurd (Subtype.ext ((hval j₁).symm.trans (hval j₂))) hne⟩
    · have hval : ∀ j : ↥(inNeighbors G 2), (1 : Fin 3) = j.1 := fun j ↦ by
        have hj := mem_inNeighbors_iff.mp j.2
        dsimp only [G] at hj
        exact Fin.ext (by omega)
      refine ⟨fun _ ↦ ⟨0, by simp [P]⟩,
        fun j ↦ TauCeti.ArrowWalk.castTarget (hval j)
          ((TauCeti.ArrowWalk.nil (0 : Fin 3)).cons ⟨h01⟩),
        fun j₁ j₂ hne ↦ absurd (Subtype.ext ((hval j₁).symm.trans (hval j₂))) hne⟩
  have hnum : P.numActions = Fintype.card (Fin 3) := by
    simp [IdentificationPattern.numActions_def, P]
  obtain ⟨hident, hpart⟩ :=
    thm_DAG_of_numActions_eq_card hG m hf' hgen' hsink hcover hdisj hnum
  exact ⟨hG, hconn, hf', hgen', hdisj, hnum, hident, hpart⟩

end Witnesses

end Papers.arxiv_2409_03559
