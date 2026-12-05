module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matin Macktoobian, Zhan Shu, Qing Zhao,
   "Traffic Divergence Theory: An Analysis Formalism for Dynamic Networks", arXiv:2404.03066 (v1),
   https://arxiv.org/abs/2404.03066 (DOI: 10.1109/ACCESS.2024.3383436). Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Traffic Divergence Theory: Network Model and Node, Link, and Route Divergences

This module formalizes the foundational network model and the static Traffic Divergence (TD)
formalism (node, link, and route traffic divergences and their factorization correspondences) for
undirected dynamic networks modeled on `SimpleGraph V`.

## Main declarations

- `Papers.arxiv_2404_03066.IsLinkFlow`, `Papers.arxiv_2404_03066.IsPosLinkFlow`,
  `Papers.arxiv_2404_03066.IsUniformlyBoundedFlow`: link-supported, strictly positive, and
  uniformly bounded network flow predicates.
- `Papers.arxiv_2404_03066.neighborFinset_eq_filter_adjMatrix`: characterization of
  `G.neighborFinset u` in terms of nonzero off-diagonal entries of `G.adjMatrix ℝ`.
- `Papers.arxiv_2404_03066.avgLinkFlow`: interval-averaged link flow rate over `[t, t + Δ]`.
- `Papers.arxiv_2404_03066.nodeTD`, `Papers.arxiv_2404_03066.linkTD`,
  `Papers.arxiv_2404_03066.routeTD`: node, link, and route traffic divergences together with
  linearity and algebraic API lemmas.
- `Papers.arxiv_2404_03066.linkTD_eq_nodeTD_add`: factorization of the link TD of an adjacent
  pair `{u, v}` into `nodeTD G f u + nodeTD G f v`.
- `Papers.arxiv_2404_03066.routeTD_eq_sum_nodeTD`,
  `Papers.arxiv_2404_03066.isPath_routeTD_eq_sum_map`: factorization of the route TD of a
  vertex subset or simple path into the sum of its node TDs.
- `Papers.arxiv_2404_03066.routeTD_triple_eq`: recursive node-link-route TD correspondence on a
  three-vertex route `{u, w, v}`.
- `Papers.arxiv_2404_03066.nodeTD_exampleOne`, `Papers.arxiv_2404_03066.linkTD_exampleTwo`,
  `Papers.arxiv_2404_03066.routeTD_exampleThree`,
  `Papers.arxiv_2404_03066.routeTD_exampleThreeBalanced`: concrete graph and flow witnesses
  verifying the worked calculations on `Fin 3`, `Fin 5`, and `Fin 6`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2404.03066v1`):
- Section 2.1, Eq. (1): `IsLinkFlow`, `IsPosLinkFlow`,
  `IsUniformlyBoundedFlow`, `neighborFinset_eq_filter_adjMatrix`, `avgLinkFlow`.
- Section 2.2, Definition 1: `nodeTD`.
- Section 2.2, Example 1: `exampleOneGraph`, `exampleOneFlow`,
  `nodeTD_exampleOne`.
- Section 2.2, Definition 2: `linkTD`.
- Section 2.2, Example 2: `exampleTwoGraph`, `exampleTwoFlow`,
  `linkTD_exampleTwo`.
- Section 2.2, Proposition 1, Eq. (4) & Appendix A:
  `linkTD_eq_nodeTD_add`.
- Section 2.2, Definition 3, Eq. (5): `routeTD`.
- Section 2.2, Example 3: `exampleThreeGraph`, `exampleThreeFlow`,
  `routeTD_exampleThree`, `exampleThreeBalancedFlow`, `routeTD_exampleThreeBalanced`.
- Section 2.2, Proposition 2 & Appendix B:
  `routeTD_eq_sum_nodeTD`, `isPath_routeTD_eq_sum_map`.
- Section 2.2, Proposition 3 & Appendix C:
  `routeTD_triple_eq`.
-/

public section

namespace Papers.arxiv_2404_03066

open SimpleGraph

section NetworkModel

variable {V : Type*}

/-- A flow `f : V → V → ℝ` is a valid *link flow* on `G` if `f u v = 0` whenever `u` and `v` are
not adjacent in `G`. -/
def IsLinkFlow (G : SimpleGraph V) (f : V → V → ℝ) : Prop :=
  ∀ u v, ¬ G.Adj u v → f u v = 0

/-- Definitional expansion of `IsLinkFlow`. -/
theorem isLinkFlow_def (G : SimpleGraph V) (f : V → V → ℝ) :
    IsLinkFlow G f = ∀ u v, ¬ G.Adj u v → f u v = 0 := by
  rfl

@[simp, grind =]
theorem isLinkFlow_iff {G : SimpleGraph V} {f : V → V → ℝ} :
    IsLinkFlow G f ↔ ∀ u v, ¬ G.Adj u v → f u v = 0 := by
  exact Iff.rfl

/-- A link flow vanishes on any non-adjacent pair of vertices. -/
theorem IsLinkFlow.eq_zero_of_not_adj {G : SimpleGraph V} {f : V → V → ℝ}
    (hf : IsLinkFlow G f) {u v : V} (h : ¬ G.Adj u v) : f u v = 0 := by
  exact hf u v h

/-- The zero flow is a link flow on any graph `G`. -/
theorem isLinkFlow_zero (G : SimpleGraph V) : IsLinkFlow G (0 : V → V → ℝ) := by
  intro _ _ _
  rfl

/-- Pointwise sum of two link flows is a link flow. -/
theorem IsLinkFlow.add {G : SimpleGraph V} {f g : V → V → ℝ}
    (hf : IsLinkFlow G f) (hg : IsLinkFlow G g) : IsLinkFlow G (f + g) := by
  intro u v huv
  simp [hf u v huv, hg u v huv]

/-- Pointwise negation of a link flow is a link flow. -/
theorem IsLinkFlow.neg {G : SimpleGraph V} {f : V → V → ℝ}
    (hf : IsLinkFlow G f) : IsLinkFlow G (-f) := by
  intro u v huv
  simp [hf u v huv]

/-- Pointwise difference of two link flows is a link flow. -/
theorem IsLinkFlow.sub {G : SimpleGraph V} {f g : V → V → ℝ}
    (hf : IsLinkFlow G f) (hg : IsLinkFlow G g) : IsLinkFlow G (f - g) := by
  intro u v huv
  simp [hf u v huv, hg u v huv]

/-- Pointwise scalar multiple of a link flow is a link flow. -/
theorem IsLinkFlow.smul {G : SimpleGraph V} {f : V → V → ℝ}
    (c : ℝ) (hf : IsLinkFlow G f) : IsLinkFlow G (c • f) := by
  intro u v huv
  simp [hf u v huv]

/-- A flow `f : V → V → ℝ` is a *positive link flow* on `G` if it is a link flow on `G` and is
strictly positive along every edge of `G`. -/
def IsPosLinkFlow (G : SimpleGraph V) (f : V → V → ℝ) : Prop :=
  IsLinkFlow G f ∧ ∀ u v, G.Adj u v → 0 < f u v

/-- Definitional expansion of `IsPosLinkFlow`. -/
theorem isPosLinkFlow_def (G : SimpleGraph V) (f : V → V → ℝ) :
    IsPosLinkFlow G f = (IsLinkFlow G f ∧ ∀ u v, G.Adj u v → 0 < f u v) := by
  rfl

@[simp, grind =]
theorem isPosLinkFlow_iff {G : SimpleGraph V} {f : V → V → ℝ} :
    IsPosLinkFlow G f ↔ IsLinkFlow G f ∧ ∀ u v, G.Adj u v → 0 < f u v := by
  exact Iff.rfl

/-- Every positive link flow is in particular a link flow. -/
theorem IsPosLinkFlow.isLinkFlow {G : SimpleGraph V} {f : V → V → ℝ}
    (hf : IsPosLinkFlow G f) : IsLinkFlow G f := by
  exact hf.1

/-- A positive link flow is strictly positive on every adjacent pair of vertices. -/
theorem IsPosLinkFlow.pos_of_adj {G : SimpleGraph V} {f : V → V → ℝ}
    (hf : IsPosLinkFlow G f) {u v : V} (h : G.Adj u v) : 0 < f u v := by
  exact hf.2 u v h

/-- A time-dependent flow `f : ℝ → V → V → ℝ` is *uniformly bounded* on `G` if `f t` is a link
flow for every `t` and there is a uniform bound `M` with `|f t u v| ≤ M` for all `t`, `u`, `v`. -/
def IsUniformlyBoundedFlow (G : SimpleGraph V) (f : ℝ → V → V → ℝ) : Prop :=
  (∀ t, IsLinkFlow G (f t)) ∧ ∃ M : ℝ, ∀ t u v, |f t u v| ≤ M

/-- Definitional expansion of `IsUniformlyBoundedFlow`. -/
theorem isUniformlyBoundedFlow_def (G : SimpleGraph V) (f : ℝ → V → V → ℝ) :
    IsUniformlyBoundedFlow G f =
      ((∀ t, IsLinkFlow G (f t)) ∧ ∃ M : ℝ, ∀ t u v, |f t u v| ≤ M) := by
  rfl

@[simp, grind =]
theorem isUniformlyBoundedFlow_iff {G : SimpleGraph V} {f : ℝ → V → V → ℝ} :
    IsUniformlyBoundedFlow G f ↔
      (∀ t, IsLinkFlow G (f t)) ∧ ∃ M : ℝ, ∀ t u v, |f t u v| ≤ M := by
  exact Iff.rfl

/-- Every uniformly bounded flow restricts to a link flow at every time `t`. -/
theorem IsUniformlyBoundedFlow.isLinkFlow {G : SimpleGraph V} {f : ℝ → V → V → ℝ}
    (hf : IsUniformlyBoundedFlow G f) (t : ℝ) : IsLinkFlow G (f t) := by
  exact hf.1 t

/-- Characterization of the neighbor finset of `u` in `G` via nonzero entries of `G.adjMatrix ℝ`
away from `u`. -/
theorem neighborFinset_eq_filter_adjMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u : V) :
    G.neighborFinset u = Finset.univ.filter (fun z ↦ z ≠ u ∧ G.adjMatrix ℝ u z ≠ 0) := by
  ext z
  rw [mem_neighborFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, adjMatrix_apply]
  split_ifs with hadj
  · exact ⟨fun _ ↦ ⟨hadj.ne', one_ne_zero⟩, fun _ ↦ hadj⟩
  · exact ⟨fun h ↦ (hadj h).elim, fun ⟨_, hne⟩ ↦ (hne rfl).elim⟩

/-- The *average link flow rate* from `u` to `v` over `[t, t + Δ]`. -/
noncomputable def avgLinkFlow (f : ℝ → V → V → ℝ) (t Δ : ℝ) (u v : V) : ℝ :=
  (∫ s in t..(t + Δ), f s u v) / Δ

/-- Definitional expansion of `avgLinkFlow`. -/
theorem avgLinkFlow_def (f : ℝ → V → V → ℝ) (t Δ : ℝ) (u v : V) :
    avgLinkFlow f t Δ u v = (∫ s in t..(t + Δ), f s u v) / Δ := by
  rfl

/-- If `f s` is a link flow on `G` for every `s`, then so is `avgLinkFlow f t Δ`. -/
theorem IsLinkFlow.avgLinkFlow {G : SimpleGraph V} {f : ℝ → V → V → ℝ}
    (hf : ∀ s, IsLinkFlow G (f s)) (t Δ : ℝ) :
    IsLinkFlow G (avgLinkFlow f t Δ) := by
  intro u v huv
  rw [avgLinkFlow_def]
  have hfun : (fun s ↦ f s u v) = fun _ ↦ 0 :=
    funext fun s ↦ (hf s).eq_zero_of_not_adj huv
  rw [hfun]
  simp

end NetworkModel

section NodeTD

variable {V : Type*} [Fintype V]

/-- The *node traffic divergence* (node TD) of `u` in `G` with respect to `f`, defined as the
difference between incoming flows `f z u` and outgoing flows `f u z` summed over neighbors `z`. -/
def nodeTD (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) (u : V) : ℝ :=
  ∑ z ∈ G.neighborFinset u, (f z u - f u z)

/-- Definitional expansion of `nodeTD`. -/
theorem nodeTD_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) (u : V) :
    nodeTD G f u = ∑ z ∈ G.neighborFinset u, (f z u - f u z) := by
  rfl

@[simp, grind =]
theorem nodeTD_zero (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    nodeTD G (0 : V → V → ℝ) u = 0 := by
  simp [nodeTD]

/-- Additivity of `nodeTD` in the flow argument. -/
theorem nodeTD_add (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → V → ℝ) (u : V) :
    nodeTD G (f + g) u = nodeTD G f u + nodeTD G g u := by
  simp only [nodeTD, Pi.add_apply, ← sub_add_sub_comm, Finset.sum_add_distrib]

/-- Negation of `nodeTD` in the flow argument. -/
theorem nodeTD_neg (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) (u : V) :
    nodeTD G (-f) u = -nodeTD G f u := by
  rw [nodeTD, nodeTD, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Subtraction of `nodeTD` in the flow argument. -/
theorem nodeTD_sub (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → V → ℝ) (u : V) :
    nodeTD G (f - g) u = nodeTD G f u - nodeTD G g u := by
  simp only [nodeTD, Pi.sub_apply, sub_sub_sub_comm, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `nodeTD` in the flow argument. -/
theorem nodeTD_smul (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (f : V → V → ℝ) (u : V) :
    nodeTD G (c • f) u = c * nodeTD G f u := by
  simp only [nodeTD, Pi.smul_apply, smul_eq_mul, ← mul_sub, Finset.mul_sum]

/-- For a link flow `f` on `G`, `nodeTD G f u` equals the sum of `f z u - f u z` over all
vertices `z : V`. -/
theorem IsLinkFlow.nodeTD_eq_univ_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → ℝ} (hf : IsLinkFlow G f) (u : V) :
    nodeTD G f u = ∑ z : V, (f z u - f u z) := by
  rw [nodeTD, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
  intro z _ hz
  rw [mem_neighborFinset] at hz
  rw [hf.eq_zero_of_not_adj (fun h ↦ hz h.symm), hf.eq_zero_of_not_adj hz, sub_zero]

end NodeTD

section LinkTD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *link traffic divergence* (link TD) of `{u, v}` with respect to `f`, defined as the
net flow entering `{u, v}` from `Finset.univ \ {u, v}` minus the net flow leaving `{u, v}`. -/
def linkTD (f : V → V → ℝ) (u v : V) : ℝ :=
  ∑ w ∈ ({u, v} : Finset V), ∑ z ∈ Finset.univ \ ({u, v} : Finset V), (f z w - f w z)

/-- Definitional expansion of `linkTD`. -/
theorem linkTD_def (f : V → V → ℝ) (u v : V) :
    linkTD f u v =
      ∑ w ∈ ({u, v} : Finset V), ∑ z ∈ Finset.univ \ ({u, v} : Finset V), (f z w - f w z) := by
  rfl

/-- Symmetry of `linkTD` in its vertex arguments. -/
theorem linkTD_symm (f : V → V → ℝ) (u v : V) : linkTD f u v = linkTD f v u := by
  simp only [linkTD, Finset.pair_comm]

@[simp, grind =]
theorem linkTD_zero (u v : V) : linkTD (0 : V → V → ℝ) u v = 0 := by
  simp [linkTD]

/-- Additivity of `linkTD` in the flow argument. -/
theorem linkTD_add (f g : V → V → ℝ) (u v : V) :
    linkTD (f + g) u v = linkTD f u v + linkTD g u v := by
  simp only [linkTD, Pi.add_apply, ← sub_add_sub_comm, Finset.sum_add_distrib]

/-- Negation of `linkTD` in the flow argument. -/
theorem linkTD_neg (f : V → V → ℝ) (u v : V) :
    linkTD (-f) u v = -linkTD f u v := by
  rw [linkTD, linkTD, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Subtraction of `linkTD` in the flow argument. -/
theorem linkTD_sub (f g : V → V → ℝ) (u v : V) :
    linkTD (f - g) u v = linkTD f u v - linkTD g u v := by
  simp only [linkTD, Pi.sub_apply, sub_sub_sub_comm, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `linkTD` in the flow argument. -/
theorem linkTD_smul (c : ℝ) (f : V → V → ℝ) (u v : V) :
    linkTD (c • f) u v = c * linkTD f u v := by
  simp only [linkTD, Pi.smul_apply, smul_eq_mul, ← mul_sub, Finset.mul_sum]

end LinkTD

section RouteTD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *route traffic divergence* (route TD) of a vertex subset `R : Finset V` with respect to
`f`, defined as the net flow entering `R` from `Finset.univ \ R` minus the net flow leaving `R`. -/
def routeTD (f : V → V → ℝ) (R : Finset V) : ℝ :=
  ∑ u ∈ R, ∑ z ∈ Finset.univ \ R, (f z u - f u z)

/-- Definitional expansion of `routeTD`. -/
theorem routeTD_def (f : V → V → ℝ) (R : Finset V) :
    routeTD f R = ∑ u ∈ R, ∑ z ∈ Finset.univ \ R, (f z u - f u z) := by
  rfl

@[simp, grind =]
theorem routeTD_empty (f : V → V → ℝ) : routeTD f ∅ = 0 := by
  simp [routeTD]

/-- The route TD of a pair `{u, v}` coincides with the link TD of `u` and `v`. -/
theorem routeTD_pair_eq_linkTD (f : V → V → ℝ) (u v : V) :
    routeTD f {u, v} = linkTD f u v := by
  rfl

@[simp, grind =]
theorem routeTD_zero (R : Finset V) : routeTD (0 : V → V → ℝ) R = 0 := by
  simp [routeTD]

/-- Additivity of `routeTD` in the flow argument. -/
theorem routeTD_add (f g : V → V → ℝ) (R : Finset V) :
    routeTD (f + g) R = routeTD f R + routeTD g R := by
  simp only [routeTD, Pi.add_apply, ← sub_add_sub_comm, Finset.sum_add_distrib]

/-- Negation of `routeTD` in the flow argument. -/
theorem routeTD_neg (f : V → V → ℝ) (R : Finset V) :
    routeTD (-f) R = -routeTD f R := by
  rw [routeTD, routeTD, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Subtraction of `routeTD` in the flow argument. -/
theorem routeTD_sub (f g : V → V → ℝ) (R : Finset V) :
    routeTD (f - g) R = routeTD f R - routeTD g R := by
  simp only [routeTD, Pi.sub_apply, sub_sub_sub_comm, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `routeTD` in the flow argument. -/
theorem routeTD_smul (c : ℝ) (f : V → V → ℝ) (R : Finset V) :
    routeTD (c • f) R = c * routeTD f R := by
  simp only [routeTD, Pi.smul_apply, smul_eq_mul, ← mul_sub, Finset.mul_sum]

private lemma routeTD_eq_sum_univ_sum (f : V → V → ℝ) (R : Finset V) :
    routeTD f R = ∑ u ∈ R, ∑ z : V, (f z u - f u z) := by
  have hsplit : ∀ u ∈ R,
      (∑ z : V, (f z u - f u z)) =
        (∑ z ∈ Finset.univ \ R, (f z u - f u z)) + ∑ z ∈ R, (f z u - f u z) := by
    intro u _
    rw [← Finset.sum_sdiff (Finset.subset_univ R)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← routeTD_def]
  have hcancel : (∑ u ∈ R, ∑ z ∈ R, (f z u - f u z)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := R) (t := R) (f := fun u z ↦ f z u), sub_self]
  rw [hcancel, add_zero]

/-- For a link flow `f` on `G`, the route TD of any vertex finset `R` equals the sum of the node
TDs of vertices in `R`. -/
theorem routeTD_eq_sum_nodeTD {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → ℝ} (hf : IsLinkFlow G f) (R : Finset V) :
    routeTD f R = ∑ u ∈ R, nodeTD G f u := by
  rw [routeTD_eq_sum_univ_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (hf.nodeTD_eq_univ_sum u).symm

/-- For a link flow `f` on `G`, the route TD of a singleton `{u}` equals `nodeTD G f u`. -/
theorem IsLinkFlow.routeTD_singleton {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → ℝ} (hf : IsLinkFlow G f) (u : V) :
    routeTD f {u} = nodeTD G f u := by
  rw [routeTD_eq_sum_nodeTD hf, Finset.sum_singleton]

/-- For a link flow `f` on `G` and an adjacent pair of vertices `u` and `v`, the link TD
`linkTD f u v` equals `nodeTD G f u + nodeTD G f v`. -/
theorem linkTD_eq_nodeTD_add {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → ℝ} (hf : IsLinkFlow G f) {u v : V} (huv : G.Adj u v) :
    linkTD f u v = nodeTD G f u + nodeTD G f v := by
  rw [← routeTD_pair_eq_linkTD, routeTD_eq_sum_nodeTD hf, Finset.sum_pair huv.ne]

/-- For a simple path `p` in `G` and a link flow `f` on `G`, the route TD of `p.support.toFinset`
equals the sum of `nodeTD G f` along `p.support`. -/
theorem isPath_routeTD_eq_sum_map {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {f : V → V → ℝ} (hf : IsLinkFlow G f) :
    routeTD f p.support.toFinset = (p.support.map (nodeTD G f)).sum := by
  rw [routeTD_eq_sum_nodeTD hf, List.sum_toFinset _ hp.support_nodup]

/-- For a three-vertex route `{u, w, v}` with `G.Adj u w`, `G.Adj w v`, and `u ≠ v`, and a link
flow `f` on `G`, `routeTD f {u, w, v}` decomposes recursively as `linkTD f u w + nodeTD G f v` and
as `linkTD f w v + nodeTD G f u`. -/
theorem routeTD_triple_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v : V} (huw : G.Adj u w) (hwv : G.Adj w v) (huv : u ≠ v)
    {f : V → V → ℝ} (hf : IsLinkFlow G f) :
    routeTD f ({u, w, v} : Finset V) = linkTD f u w + nodeTD G f v ∧
      routeTD f ({u, w, v} : Finset V) = linkTD f w v + nodeTD G f u := by
  have hu_notMem : u ∉ ({w, v} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨huw.ne, huv⟩
  have hsum : routeTD f ({u, w, v} : Finset V) =
      nodeTD G f u + nodeTD G f w + nodeTD G f v := by
    rw [routeTD_eq_sum_nodeTD hf, Finset.sum_insert hu_notMem, Finset.sum_pair hwv.ne, add_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsum, linkTD_eq_nodeTD_add hf huw]
  · rw [hsum, linkTD_eq_nodeTD_add hf hwv]
    ring

end RouteTD

section Examples

/-- Three-vertex star graph on `Fin 3` centered at `0` (`u = 0`, `z₁ = 1`, `z₂ = 2`). -/
def exampleOneGraph : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by tauto⟩

/-- Adjacency characterization for `exampleOneGraph`. -/
theorem exampleOneGraph_adj (a b : Fin 3) :
    exampleOneGraph.Adj a b ↔ (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) := by
  exact Iff.rfl

/-- Decidable adjacency instance for `exampleOneGraph`. -/
scoped instance instDecidableRelExampleOneGraphAdj : DecidableRel exampleOneGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (exampleOneGraph_adj a b).symm

/-- Time-dependent flow on `Fin 3` with `f 0 1 = 4`, `f 0 2 = sin t`, `f 1 0 = cos t`, and
`f 2 0 = 1`. -/
noncomputable def exampleOneFlow (t : ℝ) (a b : Fin 3) : ℝ :=
  match a.val, b.val with
  | 0, 1 => 4
  | 0, 2 => Real.sin t
  | 1, 0 => Real.cos t
  | 2, 0 => 1
  | _, _ => 0

/-- `exampleOneFlow t` is a link flow on `exampleOneGraph` for every `t : ℝ`. -/
theorem isLinkFlow_exampleOneFlow (t : ℝ) :
    IsLinkFlow exampleOneGraph (exampleOneFlow t) := by
  intro a b hab
  rw [exampleOneGraph_adj] at hab
  fin_cases a <;> fin_cases b <;> simp_all [exampleOneFlow]

/-- Node TD evaluation at `0` for `exampleOneFlow t` on `exampleOneGraph`. -/
theorem nodeTD_exampleOne (t : ℝ) :
    nodeTD exampleOneGraph (exampleOneFlow t) 0 = Real.cos t - Real.sin t - 3 := by
  rw [(isLinkFlow_exampleOneFlow t).nodeTD_eq_univ_sum, Fin.sum_univ_three]
  simp only [exampleOneFlow, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Five-vertex network on `Fin 5` (`u = 0`, `v = 1`, `z₁ = 2`, `z₂ = 3`, `z₃ = 4`) with edges
`{0, 1}`, `{0, 2}`, `{0, 3}`, and `{1, 4}`. -/
def exampleTwoGraph : SimpleGraph (Fin 5) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
    (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 1 ∧ b = 4) ∨
    (b = 1 ∧ a = 4)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Adjacency characterization for `exampleTwoGraph`. -/
theorem exampleTwoGraph_adj (a b : Fin 5) :
    exampleTwoGraph.Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
      (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ b = 4) ∨
      (b = 1 ∧ a = 4) := by
  exact Iff.rfl

/-- Decidable adjacency instance for `exampleTwoGraph`. -/
scoped instance instDecidableRelExampleTwoGraphAdj : DecidableRel exampleTwoGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (exampleTwoGraph_adj a b).symm

/-- Time-dependent flow on `Fin 5` with `f 0 2 = 1`, `f 0 3 = t ^ 2 / exp t`, `f 2 0 = 2`, and
`f 4 1 = sin t`. -/
noncomputable def exampleTwoFlow (t : ℝ) (a b : Fin 5) : ℝ :=
  match a.val, b.val with
  | 0, 2 => 1
  | 0, 3 => t ^ 2 / Real.exp t
  | 2, 0 => 2
  | 4, 1 => Real.sin t
  | _, _ => 0

/-- `exampleTwoFlow t` is a link flow on `exampleTwoGraph` for every `t : ℝ`. -/
theorem isLinkFlow_exampleTwoFlow (t : ℝ) :
    IsLinkFlow exampleTwoGraph (exampleTwoFlow t) := by
  intro a b hab
  rw [exampleTwoGraph_adj] at hab
  fin_cases a <;> fin_cases b <;> simp_all [exampleTwoFlow]

/-- Link TD evaluation on `{0, 1}` for `exampleTwoFlow t`. -/
theorem linkTD_exampleTwo (t : ℝ) :
    linkTD (exampleTwoFlow t) 0 1 = 1 + Real.sin t - t ^ 2 / Real.exp t := by
  have hadj : exampleTwoGraph.Adj 0 1 := by simp [exampleTwoGraph_adj]
  rw [linkTD_eq_nodeTD_add (isLinkFlow_exampleTwoFlow t) hadj,
    (isLinkFlow_exampleTwoFlow t).nodeTD_eq_univ_sum 0,
    (isLinkFlow_exampleTwoFlow t).nodeTD_eq_univ_sum 1,
    Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [exampleTwoFlow, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Six-vertex network on `Fin 6` (`u = 0`, `v = 1`, `w = 2`, `z₁ = 3`, `z₂ = 4`, `z₃ = 5`) with
route `{0, 1, 2}` and external edges `{0, 3}`, `{1, 4}`, `{2, 5}`. -/
def exampleThreeGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) ∨
    (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) ∨
    (a = 0 ∧ b = 3) ∨ (b = 0 ∧ a = 3) ∨
    (a = 1 ∧ b = 4) ∨ (b = 1 ∧ a = 4) ∨
    (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Adjacency characterization for `exampleThreeGraph`. -/
theorem exampleThreeGraph_adj (a b : Fin 6) :
    exampleThreeGraph.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) ∨
      (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) ∨
      (a = 0 ∧ b = 3) ∨ (b = 0 ∧ a = 3) ∨
      (a = 1 ∧ b = 4) ∨ (b = 1 ∧ a = 4) ∨
      (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) := by
  exact Iff.rfl

/-- Decidable adjacency instance for `exampleThreeGraph`. -/
scoped instance instDecidableRelExampleThreeGraphAdj : DecidableRel exampleThreeGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (exampleThreeGraph_adj a b).symm

/-- Parameterized flow on `Fin 6` with `f 0 3 = 1`, `f 4 1 = 2`, and `f 2 5 = c`. -/
def exampleThreeParamFlow (c : ℝ) (a b : Fin 6) : ℝ :=
  match a.val, b.val with
  | 0, 3 => 1
  | 4, 1 => 2
  | 2, 5 => c
  | _, _ => 0

/-- Literal flow on `Fin 6` with `f 0 3 = 1`, `f 4 1 = 2`, and `f 2 5 = 3`. -/
def exampleThreeFlow : Fin 6 → Fin 6 → ℝ :=
  exampleThreeParamFlow 3

/-- Balanced flow on `Fin 6` with `f 0 3 = 1`, `f 4 1 = 2`, and `f 2 5 = 1`. -/
def exampleThreeBalancedFlow : Fin 6 → Fin 6 → ℝ :=
  exampleThreeParamFlow 1

private lemma isLinkFlow_exampleThreeParamFlow (c : ℝ) :
    IsLinkFlow exampleThreeGraph (exampleThreeParamFlow c) := by
  intro a b hab
  rw [exampleThreeGraph_adj] at hab
  fin_cases a <;> fin_cases b <;> simp_all [exampleThreeParamFlow]

private lemma routeTD_exampleThreeParamFlow (c : ℝ) :
    routeTD (exampleThreeParamFlow c) ({0, 1, 2} : Finset (Fin 6)) = 2 - (1 + c) := by
  have h01 : exampleThreeGraph.Adj 0 1 := by simp [exampleThreeGraph_adj]
  have h12 : exampleThreeGraph.Adj 1 2 := by simp [exampleThreeGraph_adj]
  have h02 : (0 : Fin 6) ≠ 2 := by decide
  have hf := isLinkFlow_exampleThreeParamFlow c
  rw [(routeTD_triple_eq h01 h12 h02 hf).1, linkTD_eq_nodeTD_add hf h01,
    hf.nodeTD_eq_univ_sum 0, hf.nodeTD_eq_univ_sum 1, hf.nodeTD_eq_univ_sum 2,
    Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [exampleThreeParamFlow, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- `exampleThreeFlow` is a link flow on `exampleThreeGraph`. -/
theorem isLinkFlow_exampleThreeFlow :
    IsLinkFlow exampleThreeGraph exampleThreeFlow :=
  isLinkFlow_exampleThreeParamFlow 3

/-- Route TD evaluation on `{0, 1, 2}` for `exampleThreeFlow` (`f 2 5 = 3`), yielding `-2`. -/
theorem routeTD_exampleThree :
    routeTD exampleThreeFlow ({0, 1, 2} : Finset (Fin 6)) = -2 := by
  rw [exampleThreeFlow, routeTD_exampleThreeParamFlow]
  norm_num

/-- `exampleThreeBalancedFlow` is a link flow on `exampleThreeGraph`. -/
theorem isLinkFlow_exampleThreeBalancedFlow :
    IsLinkFlow exampleThreeGraph exampleThreeBalancedFlow :=
  isLinkFlow_exampleThreeParamFlow 1

/-- Route TD evaluation on `{0, 1, 2}` for `exampleThreeBalancedFlow`, yielding `0`. -/
theorem routeTD_exampleThreeBalanced :
    routeTD exampleThreeBalancedFlow ({0, 1, 2} : Finset (Fin 6)) = 0 := by
  rw [exampleThreeBalancedFlow, routeTD_exampleThreeParamFlow]
  norm_num

/-- Simple path `0 → 1 → 2` in `exampleThreeGraph` with vertex support `{0, 1, 2}`. -/
def exampleThreePath : exampleThreeGraph.Walk 0 2 :=
  Walk.cons (by simp [exampleThreeGraph_adj] : exampleThreeGraph.Adj 0 1)
    (Walk.cons (by simp [exampleThreeGraph_adj] : exampleThreeGraph.Adj 1 2) Walk.nil)

/-- `exampleThreePath` is a simple path whose support finset is `{0, 1, 2}`. -/
theorem isPath_exampleThreePath :
    exampleThreePath.IsPath ∧ exampleThreePath.support.toFinset = {0, 1, 2} :=
  ⟨Walk.IsPath.mk' (by decide), by decide⟩

end Examples

end Papers.arxiv_2404_03066
