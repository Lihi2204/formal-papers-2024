module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyang Li, "Critical site percolation
   and cutsets", arXiv:2410.22152, https://arxiv.org/abs/2410.22152, DOI:
   https://doi.org/10.1214/25-ecp679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22152.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Edge-Cut Critical Probabilities and the Planar Diamond-Chain Counterexample

Under standard Lean axioms, this module formalizes edge cutsets separating a root vertex from
infinity, first-hit open edge-arm events, the Lyons–Peres edge-cut critical probability
$p_{\mathrm{cut}, E}'(G)$, its root-vertex independence and general comparison bound
$p_{\mathrm{cut}, E}'(G) \le p_c^{\mathrm{site}}(G)$, and the planar bipartite diamond-chain
graph demonstrating that $p_{\mathrm{cut}, E}'(G) < p_c^{\mathrm{site}}(G)$ can hold on locally
finite, connected, infinite graphs (`arXiv:2410.22152`, Section 3).

## Main declarations

- `Papers.arxiv_2410_22152.IsEdgeCutsetSeparatingInfinity`,
  `Papers.arxiv_2410_22152.edgeCutArmEvent`, `Papers.arxiv_2410_22152.edgeCutSum`,
  `Papers.arxiv_2410_22152.edgeCutCritProb`, `Papers.arxiv_2410_22152.edgeCutCritProb_eq`,
  `Papers.arxiv_2410_22152.siteTheta_le_edgeCutSum`,
  `Papers.arxiv_2410_22152.edgeCutCritProb_le_siteCritProbInf`: edge cutsets separating $x$ from
  $\infty$, open edge-arm events, vertex-independence, and $p_{\mathrm{cut}, E}'(G) \le
  p_c^{\mathrm{site}}(G)$.
- `Papers.arxiv_2410_22152.diamondChainVertSet`, `Papers.arxiv_2410_22152.DiamondChainVert`,
  `Papers.arxiv_2410_22152.diamondChainVertEquiv`, `Papers.arxiv_2410_22152.diamondChainGraph`,
  `Papers.arxiv_2410_22152.siteCritProbInf_diamondChainGraph`,
  `Papers.arxiv_2410_22152.diamondCutIndex`,
  `Papers.arxiv_2410_22152.two_pow_mul_pow_le_edgeCutSum_diamondChainGraph`,
  `Papers.arxiv_2410_22152.edgeCutCritProb_diamondChainGraph_le`: the planar bipartite
  diamond-chain graph $G$ with $p_c^{\mathrm{site}}(G) = 1$ and $p_{\mathrm{cut}, E}'(G) \le
  \sqrt{2}/2$.
- `Papers.arxiv_2410_22152.edgeCutSum_diamondChainGraph_singleton_origin_half`,
  `Papers.arxiv_2410_22152.edgeCutCritProb_diamondChainGraph_lt_siteCritProbInf`,
  `Papers.arxiv_2410_22152.exists_edgeCutCritProb_lt_siteCritProbInf`: singleton cutset evaluation
  at $p = 1/2$ and existence of a locally finite, connected, infinite graph with
  $p_{\mathrm{cut}, E}'(G) < p_c^{\mathrm{site}}(G)$.

## Source correspondence

- `percLP.tex`, Section 3 (lines 485–575) & `ecc.pdf`:
  Definition 3.1, vertex-independence remark (line 500), Lemma 3.3,
  and Theorem 3.4 (`\label{t34}`, Figure 3.1).

## Formalization Notes

- `arXiv:2410.22152`, Section 3, proof of Theorem 3.4 (lines 560 and 567): the displays write
  $p^{2N - 1}$ and $2^{N - 1} p^{2N - 1}$, whereas a path of length $m \in \{2N - 2, 2N - 1\}$ plus
  both open endpoints of $e = (z_m, z_{m + 1})$ requires up to $2N + 1$ open vertices. For
  $\Pi_E = \{((0, 0), (1, y_{0, 1}))\}$ ($N = 1$) at $p = 1/2$, the sum is $1/4 < 1/2 =
  2^{1 - 1}(1/2)^{2 \cdot 1 - 1}$ (`edgeCutSum_diamondChainGraph_singleton_origin_half`). The sharp
  bound $2^{N - 1} p^{2N + 1}$ (`two_pow_mul_pow_le_edgeCutSum_diamondChainGraph`) yields the same
  threshold $\sqrt{2}/2$ and leaves Theorem 3.4 unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2410_22152

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {V : Type*}

/-! ### 1. Edge Cutsets, First-Hit Edge-Arm Events, and Edge-Cut Critical Probability -/

private lemma exists_eq_concat_of_not_nil' {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b), ¬ w.Nil →
      ∃ (u : V) (q : G.Walk a u) (hadj : G.Adj u b), w = q.concat hadj
  | _, _, .nil, h => absurd Walk.Nil.nil h
  | _, _, .cons hadj .nil, _ => ⟨_, .nil, hadj, rfl⟩
  | _, _, .cons hadj (.cons h₂ r₂), _ => by
    obtain ⟨u, q, hadj', hq⟩ := exists_eq_concat_of_not_nil' (.cons h₂ r₂) (by simp)
    exact ⟨u, .cons hadj q, hadj', by rw [hq]; rfl⟩

private lemma pow_length_succ_le_siteMeasure_real' {G : SimpleGraph V} (p : unitInterval)
    {u v : V} {w : G.Walk u v} (hw : w.IsPath) {E : Set (V → Bool)}
    (hsub : ∀ ω : V → Bool, (∀ z ∈ w.support, ω z = true) → ω ∈ E) :
    (p : ℝ) ^ (w.length + 1) ≤ (G.siteMeasure p).real E := by
  have hinj : Function.Injective (fun j : Fin w.support.length ↦ w.support[j]) := fun _ _ hij ↦
    Fin.ext (hw.support_nodup.getElem_inj_iff.mp hij)
  have hle := precomp_bernoulliHomMeasure_real_le hinj p (B := E)
    (measurableSet_singleton (fun _ : Fin w.support.length ↦ true)) fun ω hω ↦ hsub ω fun z hz ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz; exact congrFun hω ⟨j, hj⟩
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton] at hle
  simpa [Walk.length_support, ← G.siteMeasure_def] using hle

private lemma siteMeasure_real_forall_fin_eq_pow {G : SimpleGraph V} (p : unitInterval)
    {n : ℕ} {f : Fin n → V} (hf : Function.Injective f) :
    (G.siteMeasure p).real {ω : V → Bool | ∀ i : Fin n, ω (f i) = true} = (p : ℝ) ^ n := by
  have hmap := map_precomp_bernoulliHomMeasure hf p
  have hpre : {ω : V → Bool | ∀ i : Fin n, ω (f i) = true} =
      (fun ω : V → Bool ↦ fun i : Fin n ↦ ω (f i)) ⁻¹' {fun _ ↦ true} := by ext; simp [funext_iff]
  rw [G.siteMeasure_def, hpre,
    ← map_measureReal_apply (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (f i))
      (measurableSet_singleton _), hmap, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_singleton]
  simp

private lemma siteMeasure_real_mono_of_finite_support' (G : SimpleGraph V) {p q : unitInterval}
    (hpq : p ≤ q) {F : Set V} (hF : F.Finite) {E : Set (V → Bool)} (hupper : IsUpperSet E)
    (hcongr : ∀ ω₁ ω₂ : V → Bool, (∀ z ∈ F, ω₁ z = ω₂ z) → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    (G.siteMeasure p).real E ≤ (G.siteMeasure q).real E := by
  classical
  have : Finite ↥F := hF.to_subtype
  let EF : Set (↥F → Bool) := F.domRestrict '' E
  have hpre : E = F.domRestrict ⁻¹' EF := Set.ext fun ω ↦ ⟨fun hω ↦ ⟨ω, hω, rfl⟩,
    fun ⟨ω', hω', heq⟩ ↦ (hcongr ω' ω fun z hz ↦ congrFun heq ⟨z, hz⟩).mp hω'⟩
  have hEF_upper : IsUpperSet EF := by
    rintro x y hxy ⟨ω₁, hω₁, rfl⟩
    let extF : (↥F → Bool) → (V → Bool) := fun g z ↦ if hz : z ∈ F then g ⟨z, hz⟩ else false
    have h1 : extF (F.domRestrict ω₁) ∈ E := (hcongr ω₁ _ fun z hz ↦ by simp [extF, hz]).mp hω₁
    have hle : extF (F.domRestrict ω₁) ≤ extF y := fun z ↦ by
      by_cases hz : z ∈ F <;> [simpa [extF, hz] using hxy ⟨z, hz⟩; simp [extF, hz]]
    exact ⟨extF y, hupper hle h1, funext fun ⟨z, hz⟩ ↦ by simp [extF, hz]⟩
  have hEF_meas : MeasurableSet EF := Set.Countable.measurableSet (Set.to_countable EF)
  have hdom_meas : Measurable (F.domRestrict : (V → Bool) → (↥F → Bool)) :=
    Measurable.of_eval fun x : ↥F ↦ measurable_pi_apply x.1
  have hmap_eq : ∀ r : unitInterval,
      (G.siteMeasure r).real E = (bernoulliHomMeasure ↥F r).real EF := fun r ↦ by
    have hmr : (G.siteMeasure r).map F.domRestrict = bernoulliHomMeasure ↥F r := by
      rw [G.siteMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
        bernoulliHomMeasure_def]
    rw [← hmr, map_measureReal_apply hdom_meas hEF_meas, ← hpre]
  rw [hmap_eq p, hmap_eq q]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq hEF_upper hEF_meas

/-- A subset $L \subseteq E(G)$ is an edge cutset separating $x$ from $\infty$ in $G$ if every
element of $L$ is an edge of $G$ and every ray in $G$ starting at $x$ traverses an edge in $L$. -/
def IsEdgeCutsetSeparatingInfinity (G : SimpleGraph V) (x : V) (L : Set (Sym2 V)) : Prop :=
  L ⊆ G.edgeSet ∧ ∀ r : ℕ → V, G.IsRay r → r 0 = x → ∃ n : ℕ, s(r n, r (n + 1)) ∈ L

/-- Definitional expansion of `IsEdgeCutsetSeparatingInfinity`. -/
theorem isEdgeCutsetSeparatingInfinity_def (G : SimpleGraph V) (x : V) (L : Set (Sym2 V)) :
    IsEdgeCutsetSeparatingInfinity G x L =
      (L ⊆ G.edgeSet ∧ ∀ r : ℕ → V, G.IsRay r → r 0 = x → ∃ n : ℕ, s(r n, r (n + 1)) ∈ L) := rfl

/-- Unfolding equivalence for `IsEdgeCutsetSeparatingInfinity`. -/
@[simp, grind =] theorem isEdgeCutsetSeparatingInfinity_iff {G : SimpleGraph V} {x : V}
    {L : Set (Sym2 V)} :
    IsEdgeCutsetSeparatingInfinity G x L ↔
      L ⊆ G.edgeSet ∧ ∀ r : ℕ → V, G.IsRay r → r 0 = x → ∃ n : ℕ, s(r n, r (n + 1)) ∈ L := Iff.rfl

/-- The full edge set `G.edgeSet` separates every vertex $x$ from $\infty$. -/
theorem isEdgeCutsetSeparatingInfinity_edgeSet (G : SimpleGraph V) (x : V) :
    IsEdgeCutsetSeparatingInfinity G x G.edgeSet :=
  ⟨Set.Subset.rfl, fun _ hr _ ↦ ⟨0, G.mem_edgeSet.mpr (hr.2 0)⟩⟩

/-- Open edge-arm event $A(x, e, L)$ that both endpoints of $e$ are open and $x$ is connected to
an endpoint of $e$ by a simple open path in $G$ avoiding $L \setminus \{e\}$. -/
def edgeCutArmEvent (G : SimpleGraph V) (x : V) (L : Set (Sym2 V)) (e : Sym2 V) :
    Set (V → Bool) :=
  {ω | (∀ z ∈ e, ω z = true) ∧ ∃ u ∈ e, ∃ w : G.Walk x u,
    w.IsPath ∧ (∀ z ∈ w.support, ω z = true) ∧ ∀ e' ∈ w.edges, e' ∈ L → e' = e}

/-- Definitional expansion of `edgeCutArmEvent`. -/
theorem edgeCutArmEvent_def (G : SimpleGraph V) (x : V) (L : Set (Sym2 V)) (e : Sym2 V) :
    edgeCutArmEvent G x L e = {ω | (∀ z ∈ e, ω z = true) ∧ ∃ u ∈ e, ∃ w : G.Walk x u,
      w.IsPath ∧ (∀ z ∈ w.support, ω z = true) ∧ ∀ e' ∈ w.edges, e' ∈ L → e' = e} := rfl

/-- Membership characterization for `edgeCutArmEvent`. -/
@[simp, grind =] theorem mem_edgeCutArmEvent {G : SimpleGraph V} {x : V} {L : Set (Sym2 V)}
    {e : Sym2 V} {ω : V → Bool} :
    ω ∈ edgeCutArmEvent G x L e ↔ (∀ z ∈ e, ω z = true) ∧ ∃ u ∈ e, ∃ w : G.Walk x u,
      w.IsPath ∧ (∀ z ∈ w.support, ω z = true) ∧ ∀ e' ∈ w.edges, e' ∈ L → e' = e := Iff.rfl

/-- Unrestricted-walk characterization of `edgeCutArmEvent` via loop-erasure `Walk.toPath`. -/
theorem mem_edgeCutArmEvent_iff_exists_walk {G : SimpleGraph V} {x : V} {L : Set (Sym2 V)}
    {e : Sym2 V} {ω : V → Bool} :
    ω ∈ edgeCutArmEvent G x L e ↔ (∀ z ∈ e, ω z = true) ∧ ∃ u ∈ e, ∃ w : G.Walk x u,
      (∀ z ∈ w.support, ω z = true) ∧ ∀ e' ∈ w.edges, e' ∈ L → e' = e := by
  classical
  refine and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
    ⟨fun ⟨w, _, hwo, hwe⟩ ↦ ⟨w, hwo, hwe⟩, fun ⟨w, hwo, hwe⟩ ↦
      ⟨(w.toPath : G.Walk x u), w.toPath.isPath,
        fun z hz ↦ hwo z (w.support_toPath_subset_support hz),
        fun e' he' ↦ hwe e' (w.edges_toPath_subset_edges he')⟩⟩

/-- `edgeCutArmEvent` is an increasing event. -/
theorem isUpperSet_edgeCutArmEvent (G : SimpleGraph V) (x : V) (L : Set (Sym2 V)) (e : Sym2 V) :
    IsUpperSet (edgeCutArmEvent G x L e) :=
  fun _ _ hle ⟨he, u, hu, w, hwp, hwo, hwe⟩ ↦
    ⟨fun z hz ↦ Bool.eq_true_of_true_le (he z hz ▸ hle z), u, hu, w, hwp,
      fun z hz ↦ Bool.eq_true_of_true_le (hwo z hz ▸ hle z), hwe⟩

private lemma measurableSet_forall_mem_list_true :
    ∀ l : List V, MeasurableSet {ω : V → Bool | ∀ z ∈ l, ω z = true}
  | [] => by simp
  | a :: tl => by
    rw [show {ω : V → Bool | ∀ z ∈ a :: tl, ω z = true} =
      {ω : V → Bool | ω a = true} ∩ {ω : V → Bool | ∀ z ∈ tl, ω z = true} by ext; simp]
    exact ((measurableSet_singleton true).preimage (measurable_pi_apply a)).inter
      (measurableSet_forall_mem_list_true tl)

private lemma measurableSet_forall_mem_sym2_true (e : Sym2 V) :
    MeasurableSet {ω : V → Bool | ∀ z ∈ e, ω z = true} := by
  induction e using Sym2.ind with | _ a b => ?_
  rw [show {ω : V → Bool | ∀ z ∈ s(a, b), ω z = true} =
    {ω : V → Bool | ω a = true} ∩ {ω : V → Bool | ω b = true} by ext; simp]
  exact ((measurableSet_singleton true).preimage (measurable_pi_apply a)).inter
    ((measurableSet_singleton true).preimage (measurable_pi_apply b))

private lemma finite_walkOfLen (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    ∀ k : ℕ, Finite {p : Σ u : V, G.Walk x u // p.2.length = k}
  | 0 => by
    have : Subsingleton {p : Σ u : V, G.Walk x u // p.2.length = 0} :=
      ⟨fun ⟨⟨_, w₁⟩, h₁⟩ ⟨⟨_, w₂⟩, h₂⟩ ↦ by
        cases w₁ with
        | nil => cases w₂ with | nil => rfl | cons _ _ => simp at h₂
        | cons _ _ => simp at h₁⟩
    infer_instance
  | k + 1 => by
    have : Finite {p : Σ u : V, G.Walk x u // p.2.length = k} := finite_walkOfLen G x k
    have : ∀ q : {p : Σ u : V, G.Walk x u // p.2.length = k}, Finite (G.neighborSet q.1.1) :=
      fun q ↦ Finite.of_fintype (G.neighborSet q.1.1)
    let step : (Σ (q : {p : Σ u : V, G.Walk x u // p.2.length = k}), G.neighborSet q.1.1) →
        {p : Σ u : V, G.Walk x u // p.2.length = k + 1} :=
      fun ⟨⟨⟨_, q⟩, hq⟩, ⟨u, hadj⟩⟩ ↦ ⟨⟨u, q.concat ((G.mem_neighborSet _ _).mp hadj)⟩, by
        dsimp only; rw [Walk.length_concat]; exact congrArg (· + 1) hq⟩
    refine Finite.of_surjective step fun ⟨⟨u, w⟩, hw⟩ ↦ ?_
    obtain ⟨v, q, hadj, rfl⟩ := exists_eq_concat_of_not_nil' w (fun hn ↦ by cases hn; simp at hw)
    exact ⟨⟨⟨⟨v, q⟩, by simp at hw; omega⟩, ⟨u, (G.mem_neighborSet _ _).mpr hadj⟩⟩, rfl⟩

private lemma countable_sigma_walk (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    Countable (Σ u : V, G.Walk x u) := by
  have : ∀ k : ℕ, Countable {p : Σ u : V, G.Walk x u // p.2.length = k} :=
    fun k ↦ @Finite.to_countable _ (finite_walkOfLen G x k)
  exact Function.Surjective.countable (f := fun (s : Σ k : ℕ,
      {p : Σ u : V, G.Walk x u // p.2.length = k}) ↦ s.2.1)
    fun p ↦ ⟨⟨p.2.length, p, rfl⟩, rfl⟩

/-- On any locally finite graph $G$, `edgeCutArmEvent G x L e` is measurable. -/
theorem measurableSet_edgeCutArmEvent {G : SimpleGraph V} [G.LocallyFinite] (x : V)
    (L : Set (Sym2 V)) (e : Sym2 V) : MeasurableSet (edgeCutArmEvent G x L e) := by
  classical
  have : Countable (Σ u : V, G.Walk x u) := countable_sigma_walk G x
  have heq : edgeCutArmEvent G x L e = {ω | ∀ z ∈ e, ω z = true} ∩
      ⋃ p : Σ u : V, G.Walk x u,
        if p.1 ∈ e ∧ p.2.IsPath ∧ ∀ e' ∈ p.2.edges, e' ∈ L → e' = e then
          {ω | ∀ z ∈ p.2.support, ω z = true} else ∅ := by
    ext ω; simp only [mem_edgeCutArmEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine and_congr_right fun _ ↦ ⟨fun ⟨u, hu, w, hwp, hwo, hwe⟩ ↦ ⟨⟨u, w⟩, ?_⟩,
      fun ⟨⟨u, w⟩, h⟩ ↦ ?_⟩
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hu, hwp, hwe⟩ hnot]; exact hwo
    · split_ifs at h with hc <;> [exact ⟨u, hc.1, w, hc.2.1, h, hc.2.2⟩; exact False.elim h]
  rw [heq]
  refine (measurableSet_forall_mem_sym2_true e).inter (.iUnion fun p ↦ ?_)
  split_ifs <;> [exact measurableSet_forall_mem_list_true p.2.support; exact MeasurableSet.empty]

private def walkClosedSubgraph' {G G' : SimpleGraph V} (hle : G' ≤ G) (C : Set V) : G.Subgraph where
  verts := C
  Adj u v := u ∈ C ∧ v ∈ C ∧ G'.Adj u v
  adj_sub h := hle h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩

private lemma connected_walkClosedSubgraph' {G G' : SimpleGraph V} (hle : G' ≤ G) {C : Set V}
    {x : V} (hxC : x ∈ C) (hreach : ∀ u ∈ C, ∃ p : G'.Walk x u, ∀ z ∈ p.support, z ∈ C) :
    (walkClosedSubgraph' hle C).Connected := by
  let H := walkClosedSubgraph' hle C
  have hrec : ∀ {a b : V} (p : G'.Walk a b) (ha : a ∈ C) (hb : b ∈ C),
      (∀ z ∈ p.support, z ∈ C) → H.coe.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p; induction p with
    | nil => intro _ _ _; exact .refl _
    | @cons _ d _ hadj rest ih =>
      intro ha hb hp
      have hd : d ∈ C :=
        hp d (Walk.support_cons hadj rest ▸ List.mem_cons_of_mem _ rest.start_mem_support)
      exact (show H.coe.Adj ⟨_, ha⟩ ⟨d, hd⟩ from ⟨ha, hd, hadj⟩).reachable.trans
        (ih hd hb fun z hz ↦ hp z (Walk.support_cons hadj rest ▸ List.mem_cons_of_mem _ hz))
  refine Subgraph.connected_iff'.mpr ((connected_iff H.coe).mpr ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_,
    ⟨⟨x, hxC⟩⟩⟩)
  obtain ⟨p₁, hp₁⟩ := hreach u₁ hu₁; obtain ⟨p₂, hp₂⟩ := hreach u₂ hu₂
  exact (hrec p₁ hxC hu₁ hp₁).symm.trans (hrec p₂ hxC hu₂ hp₂)

private lemma finite_deleteEdges_component_of_cutset {G : SimpleGraph V} [G.LocallyFinite] {x : V}
    {L : Set (Sym2 V)} (hL : IsEdgeCutsetSeparatingInfinity G x L) :
    {u : V | (G.deleteEdges L).Reachable x u}.Finite := by
  classical
  let C : Set V := {u : V | (G.deleteEdges L).Reachable x u}
  have hxC : x ∈ C := Reachable.refl x
  have hH_conn := connected_walkClosedSubgraph' (G.deleteEdges_le L) hxC fun u ⟨p⟩ ↦
    ⟨p, fun z hz ↦ ⟨p.takeUntil z hz⟩⟩
  by_contra hinf
  obtain ⟨r, hr, hr0, _, hr_adj⟩ := exists_subgraph_isRay_zero_eq hH_conn hinf hxC
  obtain ⟨n, hrn⟩ := hL.2 r hr hr0
  exact (G.deleteEdges_adj.mp (hr_adj n).2.2).2 hrn

private lemma reachable_deleteEdges_of_forall_edges_notMem {G : SimpleGraph V} {L : Set (Sym2 V)} :
    ∀ {a b : V} (q : G.Walk a b), (∀ e' ∈ q.edges, e' ∉ L) → (G.deleteEdges L).Reachable a b
  | _, _, .nil, _ => .refl _
  | _, _, .cons hadj rest, hq =>
    (G.deleteEdges_adj.mpr ⟨hadj, hq _ List.mem_cons_self⟩).reachable.trans
      (reachable_deleteEdges_of_forall_edges_notMem rest
        fun e' he' ↦ hq e' (List.mem_cons_of_mem _ he'))

private lemma exists_reachable_deleteEdges_mem_sym2 {G : SimpleGraph V} {L : Set (Sym2 V)}
    {e : Sym2 V} :
    ∀ {a b : V} (q : G.Walk a b), (b ∈ e ∨ e ∈ q.edges) →
      (∀ e' ∈ q.edges, e' ∈ L → e' = e) → ∃ z : V, (G.deleteEdges L).Reachable a z ∧ z ∈ e
  | a, _, .nil, hb, _ => ⟨a, .refl a, hb.resolve_right List.not_mem_nil⟩
  | a, _, .cons (v := d) hadj rest, hb, hq => by
    by_cases h_eq : s(a, d) = e
    · exact ⟨a, .refl a, h_eq ▸ Sym2.mem_mk_left a d⟩
    · have hadj' : (G.deleteEdges L).Adj a d :=
        G.deleteEdges_adj.mpr ⟨hadj, fun hL ↦ h_eq (hq _ List.mem_cons_self hL)⟩
      have hb' := hb.imp_right fun hm ↦ (List.mem_cons.mp hm).resolve_left (Ne.symm h_eq)
      obtain ⟨z, hdz, hze⟩ := exists_reachable_deleteEdges_mem_sym2 rest hb'
        fun e' he' ↦ hq e' (List.mem_cons_of_mem _ he')
      exact ⟨z, hadj'.reachable.trans hdz, hze⟩

private lemma mem_support_of_mem_edges_of_mem {G : SimpleGraph V} :
    ∀ {a b u : V} {e : Sym2 V} (q : G.Walk a b), e ∈ q.edges → u ∈ e → u ∈ q.support
  | _, _, _, _, .nil, he, _ => absurd he List.not_mem_nil
  | a, _, u, _, .cons _ rest, he, hue => by
    rcases List.mem_cons.mp he with rfl | he'
    · rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact Walk.start_mem_support _
      · rw [Walk.support_cons]; exact List.mem_cons_of_mem a rest.start_mem_support
    · rw [Walk.support_cons]; exact List.mem_cons_of_mem a
        (mem_support_of_mem_edges_of_mem rest he' hue)

/-- For any edge cutset $L$ separating $x$ from $\infty$ in a locally finite graph $G$, only
finitely many $e \in L$ have a nonempty open edge-arm event $A(x, e, L)$. -/
theorem finite_support_edgeCutArmEvent {G : SimpleGraph V} [G.LocallyFinite] {x : V}
    {L : Set (Sym2 V)} (hL : IsEdgeCutsetSeparatingInfinity G x L) :
    {e : L | (edgeCutArmEvent G x L e.1).Nonempty}.Finite := by
  let C : Set V := {u : V | (G.deleteEdges L).Reachable x u}
  have hinc_fin : (⋃ z ∈ C, (fun w : V ↦ s(z, w)) '' G.neighborSet z).Finite :=
    (finite_deleteEdges_component_of_cutset hL).biUnion fun z _ ↦
      (Set.toFinite (G.neighborSet z)).image _
  refine (hinc_fin.subset ?_).of_finite_image Subtype.val_injective.injOn
  rintro _ ⟨⟨e, heL⟩, ⟨_, _, u, hue, w, _, _, hw_edges⟩, rfl⟩
  obtain ⟨z, hzC, hze⟩ := exists_reachable_deleteEdges_mem_sym2 w (Or.inl hue) hw_edges
  induction e using Sym2.ind with | _ a b => ?_
  have hadj : G.Adj a b := G.mem_edgeSet.mp (hL.1 heL)
  rcases Sym2.mem_iff.mp hze with rfl | rfl
  · exact Set.mem_biUnion hzC ⟨b, hadj, rfl⟩
  · exact Set.mem_biUnion hzC ⟨a, hadj.symm, Sym2.eq_swap⟩

/-- For any edge cutset $L$ separating $x$ from $\infty$ in a locally finite graph $G$,
$e \mapsto \mathbb{P}_p(A(x, e, L))$ ($e \in L$) is summable. -/
theorem summable_edgeCutArmEvent {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval)
    {x : V} {L : Set (Sym2 V)} (hL : IsEdgeCutsetSeparatingInfinity G x L) :
    Summable (fun e : L ↦ (G.siteMeasure p).real (edgeCutArmEvent G x L e.1)) := by
  classical
  refine summable_of_ne_finset_zero (s := (finite_support_edgeCutArmEvent hL).toFinset)
    fun e heF ↦ ?_
  rw [Set.Finite.mem_toFinset] at heF; simp [Set.not_nonempty_iff_eq_empty.mp heF]

/-- Expected number of active open cutset edges $\sum_{e \in L} \mathbb{P}_p(A(x, e, L))$. -/
noncomputable def edgeCutSum (G : SimpleGraph V) (p : unitInterval) (x : V) (L : Set (Sym2 V)) :
    ℝ :=
  ∑' e : L, (G.siteMeasure p).real (edgeCutArmEvent G x L e.1)

/-- Definitional expansion of `edgeCutSum`. -/
theorem edgeCutSum_def (G : SimpleGraph V) (p : unitInterval) (x : V) (L : Set (Sym2 V)) :
    edgeCutSum G p x L = ∑' e : L, (G.siteMeasure p).real (edgeCutArmEvent G x L e.1) := rfl

/-- `edgeCutSum` is nonnegative. -/
theorem edgeCutSum_nonneg (G : SimpleGraph V) (p : unitInterval) (x : V) (L : Set (Sym2 V)) :
    0 ≤ edgeCutSum G p x L := tsum_nonneg fun _ ↦ measureReal_nonneg

/-- At $p = 0$, `edgeCutSum G 0 x L = 0` for every edge set $L$. -/
@[simp] theorem edgeCutSum_zero (G : SimpleGraph V) (x : V) (L : Set (Sym2 V)) :
    edgeCutSum G 0 x L = 0 := by
  rw [edgeCutSum_def]
  have h0x : (G.siteMeasure 0).real {ω : V → Bool | ω x = true} = 0 := by
    rw [G.siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]; simp
  have h0 : ∀ e : L, (G.siteMeasure 0).real (edgeCutArmEvent G x L e.1) = 0 := fun e ↦ by
    have hsub : edgeCutArmEvent G x L e.1 ⊆ {ω : V → Bool | ω x = true} :=
      fun _ ⟨_, _, _, w, _, hw, _⟩ ↦ hw x w.start_mem_support
    exact le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans h0x.le) measureReal_nonneg
  simp [h0]

/-- When $L$ is coerced from a `Finset (Sym2 V)`, `edgeCutSum` equals the finite sum over $F$. -/
theorem edgeCutSum_coe_finset (G : SimpleGraph V) (p : unitInterval) (x : V)
    (F : Finset (Sym2 V)) :
    edgeCutSum G p x (F : Set (Sym2 V)) =
      ∑ e ∈ F, (G.siteMeasure p).real (edgeCutArmEvent G x (F : Set (Sym2 V)) e) :=
  Finset.tsum_subtype F fun e ↦ (G.siteMeasure p).real (edgeCutArmEvent G x (F : Set (Sym2 V)) e)

/-- Monotonicity of `edgeCutSum` in $p \in [0, 1]$ for any edge cutset $L$ separating $x$ from
$\infty$ in a locally finite graph. -/
theorem edgeCutSum_mono {G : SimpleGraph V} [G.LocallyFinite] {p q : unitInterval} (hpq : p ≤ q)
    {x : V} {L : Set (Sym2 V)} (hL : IsEdgeCutsetSeparatingInfinity G x L) :
    edgeCutSum G p x L ≤ edgeCutSum G q x L := by
  rw [edgeCutSum_def, edgeCutSum_def]
  refine (summable_edgeCutArmEvent p hL).tsum_le_tsum (fun e ↦ ?_)
    (summable_edgeCutArmEvent q hL)
  let C : Set V := {v : V | (G.deleteEdges L).Reachable x v}
  have hE_fin : {v : V | v ∈ e.1}.Finite := by
    rcases e with ⟨e₁, _⟩; induction e₁ using Sym2.ind with | _ a b => ?_
    exact ((Set.finite_singleton b).insert a).subset fun v hv ↦ by simpa using hv
  refine siteMeasure_real_mono_of_finite_support' G hpq
    ((finite_deleteEdges_component_of_cutset hL).union hE_fin)
    (isUpperSet_edgeCutArmEvent G x L e.1) fun ω₁ ω₂ hEq ↦ ?_
  have hsupp : ∀ {u : V} (hu : u ∈ e.1) {w : G.Walk x u}, w.IsPath →
      (∀ e' ∈ w.edges, e' ∈ L → e' = e.1) → ∀ z ∈ w.support, z ∈ C ∪ {v : V | v ∈ e.1} := by
    classical
    intro u hu w hwp hwe z hz
    by_cases hzu : z = u
    · exact Or.inr (hzu ▸ hu)
    · refine Or.inl (reachable_deleteEdges_of_forall_edges_notMem (w.takeUntil z hz)
        fun e' he' he'L ↦ ?_)
      have he_eq : e' = e.1 := hwe e' (w.edges_takeUntil_subset_edges hz he') he'L
      exact w.endpoint_notMem_support_takeUntil hwp hz (Ne.symm hzu)
        (mem_support_of_mem_edges_of_mem (w.takeUntil z hz) (he_eq ▸ he') hu)
  exact ⟨fun ⟨he, u, hu, w, hwp, hwo, hwe⟩ ↦
      ⟨fun z hz ↦ (hEq z (Or.inr hz)).symm.trans (he z hz), u, hu, w, hwp,
        fun z hz ↦ (hEq z (hsupp hu hwp hwe z hz)).symm.trans (hwo z hz), hwe⟩,
    fun ⟨he, u, hu, w, hwp, hwo, hwe⟩ ↦
      ⟨fun z hz ↦ (hEq z (Or.inr hz)).trans (he z hz), u, hu, w, hwp,
        fun z hz ↦ (hEq z (hsupp hu hwp hwe z hz)).trans (hwo z hz), hwe⟩⟩

/-- Edge-cut critical probability
$p_{\mathrm{cut}, E}'(G, x) := \sup\bigl\{p \in [0, 1] \;\big|\; \inf_L \sum_{e \in L}
\mathbb{P}_p(A(x, e, L)) = 0\bigr\}$. -/
noncomputable def edgeCutCritProb (G : SimpleGraph V) (x : V) : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval |
      sInf (edgeCutSum G p x '' {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}) = 0})

/-- Definitional expansion of `edgeCutCritProb`. -/
theorem edgeCutCritProb_def (G : SimpleGraph V) (x : V) :
    edgeCutCritProb G x = sSup ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval |
        sInf (edgeCutSum G p x ''
          {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}) = 0}) := rfl

/-- The family of edge cutsets separating $x$ from $\infty$ is nonempty. -/
theorem nonempty_isEdgeCutsetSeparatingInfinity (G : SimpleGraph V) (x : V) :
    {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}.Nonempty :=
  ⟨G.edgeSet, isEdgeCutsetSeparatingInfinity_edgeSet G x⟩

/-- The image of `edgeCutSum G p x` over edge cutsets is bounded below by $0$. -/
theorem bddBelow_image_edgeCutSum (G : SimpleGraph V) (p : unitInterval) (x : V) :
    BddBelow (edgeCutSum G p x '' {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact edgeCutSum_nonneg G p x _⟩

/-- The infimum of `edgeCutSum G p x` over edge cutsets separating $x$ from $\infty$ is
nonnegative. -/
theorem sInf_edgeCutSum_nonneg (G : SimpleGraph V) (p : unitInterval) (x : V) :
    0 ≤ sInf (edgeCutSum G p x '' {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}) :=
  le_csInf ((nonempty_isEdgeCutsetSeparatingInfinity G x).image _)
    (by rintro _ ⟨_, _, rfl⟩; exact edgeCutSum_nonneg G p x _)

/-- The parameter set in `edgeCutCritProb G x` is nonempty (containing $0$). -/
theorem nonempty_edgeCutSum_eq_zero (G : SimpleGraph V) (x : V) :
    {p : unitInterval | sInf (edgeCutSum G p x ''
      {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}) = 0}.Nonempty :=
  ⟨0, le_antisymm ((csInf_le (bddBelow_image_edgeCutSum G 0 x)
      ⟨G.edgeSet, isEdgeCutsetSeparatingInfinity_edgeSet G x, rfl⟩).trans
      (edgeCutSum_zero G x G.edgeSet).le) (sInf_edgeCutSum_nonneg G 0 x)⟩

/-- The parameter set in `edgeCutCritProb G x` is bounded above by $1$. -/
theorem bddAbove_image_edgeCutSum_eq_zero (G : SimpleGraph V) (x : V) :
    BddAbove ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | sInf (edgeCutSum G p x ''
      {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}) = 0}) :=
  bddAbove_Icc.mono (Subtype.coe_image_subset _ _)

/-- For every graph $G$ and vertex $x$, `edgeCutCritProb G x ∈ [0, 1]`. -/
theorem edgeCutCritProb_mem_Icc (G : SimpleGraph V) (x : V) :
    edgeCutCritProb G x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [edgeCutCritProb_def]; obtain ⟨p₀, hp₀⟩ := nonempty_edgeCutSum_eq_zero G x
  exact ⟨p₀.2.1.trans (le_csSup (bddAbove_image_edgeCutSum_eq_zero G x) ⟨p₀, hp₀, rfl⟩),
    csSup_le ⟨(p₀ : ℝ), p₀, hp₀, rfl⟩ (by rintro _ ⟨q, _, rfl⟩; exact q.2.2)⟩

/-! ### 2. Root-Vertex Independence and Comparison with $p_c^{\mathrm{site}}(G)$ -/

private lemma isRay_prepend_path' {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) {n₀ : ℕ}
    {y : V} {Q : G.Walk y (r n₀)} (hQ : Q.IsPath)
    (hdisj : ∀ i < Q.length, ∀ k : ℕ, Q.getVert i ≠ r (n₀ + k)) :
    G.IsRay (fun j ↦ if j < Q.length then Q.getVert j else r (n₀ + (j - Q.length))) ∧
      (if (0 : ℕ) < Q.length then Q.getVert 0 else r (n₀ + (0 - Q.length))) = y := by
  let r' : ℕ → V := fun j ↦ if j < Q.length then Q.getVert j else r (n₀ + (j - Q.length))
  have hr'0 : r' 0 = y := by
    dsimp only [r']; split_ifs with h0
    · exact Q.getVert_zero
    · rw [show n₀ + (0 - Q.length) = n₀ by omega, ← Q.getVert_length,
        Nat.eq_zero_of_not_pos h0, Q.getVert_zero]
  have hadj : ∀ j : ℕ, G.Adj (r' j) (r' (j + 1)) := fun j ↦ by
    dsimp only [r']; rcases lt_trichotomy (j + 1) Q.length with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; exact Q.adj_getVert_succ (by omega)
    · have hj : j < Q.length := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        show n₀ + (j + 1 - Q.length) = n₀ by omega]
      have h1 := Q.adj_getVert_succ hj; rwa [heq, Q.getVert_length] at h1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        show n₀ + (j + 1 - Q.length) = n₀ + (j - Q.length) + 1 by omega]; exact hr.2 _
  have hinj : Function.Injective r' := fun a b hab ↦ by
    dsimp only [r'] at hab; split_ifs at hab with ha hb hb
    · exact hQ.getVert_injOn ha.le hb.le hab
    · exact absurd hab (hdisj a ha (b - Q.length))
    · exact absurd hab.symm (hdisj b hb (a - Q.length))
    · have := hr.1 hab; omega
  exact ⟨⟨hinj, hadj⟩, hr'0⟩

private lemma exists_first_edge_mem_of_mem_edges {G : SimpleGraph V} {L : Set (Sym2 V)} :
    ∀ {a b : V} (q : G.Walk a b), q.IsPath → (∃ e₀ ∈ q.edges, e₀ ∈ L) →
      ∃ (u v : V) (w₀ : G.Walk a u) (hadj : G.Adj u v),
        (w₀.concat hadj).IsPath ∧ (w₀.concat hadj).length ≤ q.length ∧
          (w₀.concat hadj).support ⊆ q.support ∧ s(u, v) ∈ L ∧ ∀ e' ∈ w₀.edges, e' ∉ L
  | _, _, .nil, _, ⟨_, hm, _⟩ => absurd hm List.not_mem_nil
  | a, _, .cons (v := d) hadj rest, hpath, hex => by
    by_cases hL : s(a, d) ∈ L
    · refine ⟨a, d, .nil, hadj, hadj.isPath_toWalk, by simp, fun z hz ↦ ?_, hL,
        fun _ hm ↦ absurd hm List.not_mem_nil⟩
      rcases (by simpa using hz : z = a ∨ z = d) with rfl | rfl
      · exact Walk.start_mem_support _
      · rw [Walk.support_cons]; exact List.mem_cons_of_mem a rest.start_mem_support
    · have hex' : ∃ e₀ ∈ rest.edges, e₀ ∈ L := by
        obtain ⟨e₀, hm, heL⟩ := hex; rw [Walk.edges_cons, List.mem_cons] at hm
        exact ⟨e₀, hm.resolve_left fun hEq ↦ hL (hEq ▸ heL), heL⟩
      obtain ⟨u, v, w₀, hadj', hwp', hlen', hsub', huvL, hw₀_not⟩ :=
        exists_first_edge_mem_of_mem_edges rest hpath.of_cons hex'
      have hcons_eq : Walk.cons hadj (w₀.concat hadj') = (Walk.cons hadj w₀).concat hadj' := rfl
      have ha_not : a ∉ rest.support := ((Walk.cons_isPath_iff hadj rest).mp hpath).2
      refine ⟨u, v, .cons hadj w₀, hadj', hcons_eq ▸ hwp'.cons fun h ↦ ha_not (hsub' h),
        ?_, ?_, huvL, fun e' he' ↦ ?_⟩
      · rw [← hcons_eq, Walk.length_cons, Walk.length_cons]; exact Nat.succ_le_succ hlen'
      · rw [← hcons_eq, Walk.support_cons, Walk.support_cons]; exact List.cons_subset_cons a hsub'
      · rw [Walk.edges_cons, List.mem_cons] at he'
        exact he'.elim (fun hEq ↦ hEq ▸ hL) (hw₀_not e')

private lemma mk_getVert_succ_mem_edges {G : SimpleGraph V} :
    ∀ {a b : V} (q : G.Walk a b) {j : ℕ}, j < q.length →
      s(q.getVert j, q.getVert (j + 1)) ∈ q.edges
  | _, _, .nil, _, hj => absurd hj (Nat.not_lt_zero _)
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ rest, j + 1, hj => by
    rw [Walk.edges_cons]; simp only [Walk.getVert_cons_succ]
    exact List.mem_cons_of_mem _ (mk_getVert_succ_mem_edges rest (by simp at hj; omega))

private lemma sInf_edgeCutSum_eq_zero_imp {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (p : unitInterval) (x y : V)
    (hy0 : sInf (edgeCutSum G p y ''
      {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G y L}) = 0) :
    sInf (edgeCutSum G p x '' {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}) = 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    exact le_antisymm ((csInf_le (bddBelow_image_edgeCutSum G 0 x)
      ⟨G.edgeSet, isEdgeCutsetSeparatingInfinity_edgeSet G x, rfl⟩).trans
      (edgeCutSum_zero G x G.edgeSet).le) (sInf_edgeCutSum_nonneg G 0 x)
  · classical
    have : Countable V :=
      hG.countable_of_forall_countable_neighborSet fun _ ↦ (Set.toFinite _).countable
    have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 fun h0 ↦ hp0 (Subtype.ext h0.symm)
    let P : G.Walk x y := (hG x y).some.bypass
    have hP : P.IsPath := Walk.bypass_isPath _
    have hPM_pos : 0 < (p : ℝ) ^ (P.length + 1) := pow_pos hp_pos (P.length + 1)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (sInf_edgeCutSum_nonneg G p x)
    rw [zero_add]
    obtain ⟨_, ⟨L, hLy, rfl⟩, hsum_lt⟩ :=
      exists_lt_of_csInf_lt ((nonempty_isEdgeCutsetSeparatingInfinity G y).image _)
        (hy0.symm ▸ lt_min hPM_pos (mul_pos hPM_pos hε))
    have hP_avoid : ∀ e₀ ∈ P.edges, e₀ ∉ L := fun e₀ he₀P he₀L ↦ by
      obtain ⟨u, v, w₀, hadj, hwc_path, hwc_len, _, huvL, hw₀_not⟩ :=
        exists_first_edge_mem_of_mem_edges P.reverse hP.reverse
          ⟨e₀, Walk.edges_reverse P ▸ List.mem_reverse.mpr he₀P, he₀L⟩
      have hprob_ge : (p : ℝ) ^ ((w₀.concat hadj).length + 1) ≤
          (G.siteMeasure p).real (edgeCutArmEvent G y L s(u, v)) :=
        pow_length_succ_le_siteMeasure_real' p hwc_path fun ω hω ↦
          ⟨fun z hz ↦ (Sym2.mem_iff.mp hz).elim
              (fun hzu ↦ hzu ▸ hω u (Walk.support_concat w₀ hadj ▸
                List.mem_append_left _ w₀.end_mem_support))
              (fun hzv ↦ hzv ▸ hω v (Walk.support_concat w₀ hadj ▸
                List.mem_append_right _ (List.mem_singleton_self v))),
            u, Sym2.mem_mk_left u v, w₀, ((Walk.isPath_concat hadj).mp hwc_path).1,
            fun z hz ↦ hω z (Walk.support_concat w₀ hadj ▸ List.mem_append_left _ hz),
            fun e' he' he'L ↦ absurd he'L (hw₀_not e' he')⟩
      have hpow_le := pow_le_pow_of_le_one p.2.1 p.2.2
        (Nat.add_le_add_right (by simpa using hwc_len : (w₀.concat hadj).length ≤ P.length) 1)
      have hterm_le :=
        (summable_edgeCutArmEvent p hLy).le_tsum (⟨s(u, v), huvL⟩ : L) fun _ _ ↦ measureReal_nonneg
      rw [← edgeCutSum_def] at hterm_le; dsimp only at hterm_le
      linarith [min_le_left ((p : ℝ) ^ (P.length + 1)) ((p : ℝ) ^ (P.length + 1) * ε)]
    have hLx : IsEdgeCutsetSeparatingInfinity G x L := by
      refine ⟨hLy.1, fun r hr hr0 ↦ ?_⟩
      have hpre_fin := P.support.toFinset.finite_toSet.preimage hr.1.injOn
      let S_idx : Finset ℕ := hpre_fin.toFinset
      have h0_mem : 0 ∈ S_idx := by simp [S_idx, hr0, P.start_mem_support]
      let n₀ : ℕ := S_idx.max' ⟨0, h0_mem⟩
      have hn₀_mem : r n₀ ∈ P.reverse.support := by
        have hm := (Set.Finite.mem_toFinset hpre_fin).mp (Finset.max'_mem S_idx ⟨0, h0_mem⟩)
        rw [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset] at hm; simpa using hm
      let Q : G.Walk y (r n₀) := P.reverse.takeUntil (r n₀) hn₀_mem
      have hQ_path : Q.IsPath := hP.reverse.takeUntil hn₀_mem
      have hQ_avoid : ∀ e' ∈ Q.edges, e' ∉ L := fun e' he' ↦ hP_avoid e'
        (List.mem_reverse.mp (Walk.edges_reverse P ▸ P.reverse.edges_takeUntil_subset_edges hn₀_mem
          he'))
      obtain ⟨hr', hr'0⟩ := isRay_prepend_path' hr hQ_path fun i hi k hik ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [Nat.add_zero] at hik
          exact P.reverse.getVert_lt_length_takeUntil_ne hn₀_mem hi
            ((P.reverse.getVert_takeUntil hn₀_mem hi.le).symm.trans hik)
        · have h1 := P.reverse.support_takeUntil_subset_support hn₀_mem (Q.getVert_mem_support i)
          have hmemS : n₀ + k ∈ S_idx := by
            rw [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe, List.mem_toFinset]
            rw [← hik]; simpa using h1
          have := Finset.le_max' S_idx (n₀ + k) hmemS; omega
      let r' : ℕ → V := fun j ↦ if j < Q.length then Q.getVert j else r (n₀ + (j - Q.length))
      obtain ⟨j, hjL⟩ := hLy.2 r' hr' hr'0
      rcases lt_trichotomy (j + 1) Q.length with hlt | heq | hgt
      · have h1 : r' j = Q.getVert j := ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
        have h2 : r' (j + 1) = Q.getVert (j + 1) := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        rw [h1, h2] at hjL; exact absurd hjL (hQ_avoid _ (mk_getVert_succ_mem_edges Q (by omega)))
      · have hj : j < Q.length := by omega
        have h1 : r' j = Q.getVert j := ite_eq_left_iff.mpr fun h ↦ absurd hj h
        have h2 : r' (j + 1) = Q.getVert (j + 1) := by
          dsimp only [r']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            show n₀ + (j + 1 - Q.length) = n₀ by omega, heq, Q.getVert_length]
        rw [h1, h2] at hjL; exact absurd hjL (hQ_avoid _ (mk_getVert_succ_mem_edges Q hj))
      · have h1 : r' j = r (n₀ + (j - Q.length)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
        have h2 : r' (j + 1) = r (n₀ + (j - Q.length) + 1) := by
          dsimp only [r']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            show n₀ + (j + 1 - Q.length) = n₀ + (j - Q.length) + 1 by omega]
        rw [h1, h2] at hjL; exact ⟨n₀ + (j - Q.length), hjL⟩
    let EP : Set (V → Bool) := {ω | ∀ z ∈ P.support, ω z = true}
    have hEP_upper : IsUpperSet EP :=
      fun _ _ hle hω z hz ↦ Bool.eq_true_of_true_le (hω z hz ▸ hle z)
    have hterm_fkg : ∀ e : L,
        (p : ℝ) ^ (P.length + 1) * (G.siteMeasure p).real (edgeCutArmEvent G x L e.1) ≤
          (G.siteMeasure p).real (edgeCutArmEvent G y L e.1) := fun e ↦ by
      have hfkg := bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet (fun _ : V ↦ p)
        hEP_upper (isUpperSet_edgeCutArmEvent G x L e.1)
        (measurableSet_forall_mem_list_true P.support) (measurableSet_edgeCutArmEvent x L e.1)
      rw [← bernoulliHomMeasure_def, ← G.siteMeasure_def] at hfkg
      have hsub : EP ∩ edgeCutArmEvent G x L e.1 ⊆ edgeCutArmEvent G y L e.1 := by
        rintro ω ⟨hEPω, he_open, u, hu, w, _, hw_open, hw_edges⟩
        refine mem_edgeCutArmEvent_iff_exists_walk.mpr
          ⟨he_open, u, hu, P.reverse.append w, fun z hz ↦ ?_, fun e' he' he'L ↦ ?_⟩
        · rcases List.mem_append.mp (Walk.support_append P.reverse w ▸ hz) with hzP | hzw
          · exact hEPω z (by simpa using hzP)
          · exact hw_open z (List.tail_subset _ hzw)
        · rcases List.mem_append.mp (Walk.edges_append P.reverse w ▸ he') with heP | hew
          · exact absurd he'L (hP_avoid e' (List.mem_reverse.mp (Walk.edges_reverse P ▸ heP)))
          · exact hw_edges e' hew he'L
      exact (mul_le_mul_of_nonneg_right
        (pow_length_succ_le_siteMeasure_real' p hP fun _ hω ↦ hω) measureReal_nonneg).trans
        (hfkg.trans (measureReal_mono hsub (measure_ne_top _ _)))
    have hsum_fkg : (p : ℝ) ^ (P.length + 1) * edgeCutSum G p x L ≤ edgeCutSum G p y L := by
      rw [edgeCutSum_def, edgeCutSum_def, ← tsum_mul_left]
      exact ((summable_edgeCutArmEvent p hLx).mul_left _).tsum_le_tsum hterm_fkg
        (summable_edgeCutArmEvent p hLy)
    have hlt_mul : (p : ℝ) ^ (P.length + 1) * edgeCutSum G p x L <
        (p : ℝ) ^ (P.length + 1) * ε := hsum_fkg.trans_lt (hsum_lt.trans_le (min_le_right _ _))
    exact (csInf_le (bddBelow_image_edgeCutSum G p x) ⟨L, hLx, rfl⟩).trans
      (lt_of_mul_lt_mul_left hlt_mul hPM_pos.le).le

/-- **Vertex-independence of `edgeCutCritProb`**: on any locally finite connected graph $G$,
$p_{\mathrm{cut}, E}'(G, x)$ does not depend on the choice of root vertex $x \in V$. -/
theorem edgeCutCritProb_eq {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) (x y : V) :
    edgeCutCritProb G x = edgeCutCritProb G y := by
  rw [edgeCutCritProb_def, edgeCutCritProb_def]; congr 2; ext p
  exact ⟨sInf_edgeCutSum_eq_zero_imp hG p y x, sInf_edgeCutSum_eq_zero_imp hG p x y⟩

private noncomputable def rayPrefixWalk' {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) :
    ∀ n : ℕ, G.Walk (r 0) (r n)
  | 0 => Walk.nil
  | n + 1 => (rayPrefixWalk' hr n).concat (hr.2 n)

private lemma support_rayPrefixWalk' {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) (n : ℕ) :
    (rayPrefixWalk' hr n).support = (List.range (n + 1)).map r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rayPrefixWalk', Walk.support_concat, ih, List.range_succ (n := n + 1),
      List.map_append, List.map_singleton]

private lemma edges_rayPrefixWalk' {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) (n : ℕ) :
    (rayPrefixWalk' hr n).edges = (List.range n).map fun k ↦ s(r k, r (k + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rayPrefixWalk', Walk.edges_concat, List.concat_eq_append, ih, List.range_succ,
      List.map_append, List.map_singleton]

/-- For any edge cutset $L$ separating $x$ from $\infty$ in a locally finite graph $G$,
$\mathbb{P}_p(x \leftrightarrow \infty) \le \sum_{e \in L} \mathbb{P}_p(A(x, e, L))$. -/
theorem siteTheta_le_edgeCutSum {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval)
    {x : V} {L : Set (Sym2 V)} (hL : IsEdgeCutsetSeparatingInfinity G x L) :
    G.siteTheta p x ≤ edgeCutSum G p x L := by
  classical
  let F : Finset L := (finite_support_edgeCutArmEvent hL).toFinset
  have hsub : G.siteInfClusterEvent x ⊆ ⋃ e ∈ F, edgeCutArmEvent G x L e.1 := fun ω hω ↦ by
    have hinf : (G.siteCluster ω x).Infinite := hω
    have hωx : ω x = true := by
      cases h : ω x <;>
        [exact absurd (G.siteCluster_of_false h ▸ hinf) Set.finite_empty.not_infinite; rfl]
    have hx_cl : x ∈ G.siteCluster ω x := (G.mem_siteCluster ω x x).mpr ⟨hωx, Reachable.refl x⟩
    have hH_conn := connected_walkClosedSubgraph'
      (fun a b h ↦ ((G.siteOpenGraph_adj ω a b).mp h).1) hx_cl fun u hu ↦ by
        obtain ⟨_, ⟨q⟩⟩ := (G.mem_siteCluster ω x u).mp hu
        exact ⟨q, fun z hz ↦ (G.mem_siteCluster ω x z).mpr ⟨hωx, ⟨q.takeUntil z hz⟩⟩⟩
    obtain ⟨r, hr, hr0, hr_cl, _⟩ := exists_subgraph_isRay_zero_eq hH_conn hinf hx_cl
    have hex := hL.2 r hr hr0
    let n₀ : ℕ := Nat.find hex
    let e₀ : Sym2 V := s(r n₀, r (n₀ + 1))
    let w : G.Walk x (r n₀) := (rayPrefixWalk' hr n₀).copy hr0 rfl
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, Walk.support_copy, support_rayPrefixWalk']
      exact List.nodup_range.map hr.1
    have hω_arm : ω ∈ edgeCutArmEvent G x L e₀ := by
      refine ⟨fun z hz ↦ ?_, r n₀, Sym2.mem_mk_left _ _, w, hw_path, fun z hz ↦ ?_,
        fun e' he' he'L ↦ ?_⟩
      · rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact G.true_of_mem_siteCluster (hr_cl n₀)
        · exact G.true_of_mem_siteCluster (hr_cl (n₀ + 1))
      · rw [Walk.support_copy, support_rayPrefixWalk', List.mem_map] at hz
        obtain ⟨k, _, rfl⟩ := hz; exact G.true_of_mem_siteCluster (hr_cl k)
      · rw [Walk.edges_copy, edges_rayPrefixWalk', List.mem_map] at he'
        obtain ⟨k, hk_mem, rfl⟩ := he'
        exact absurd he'L (Nat.find_min hex (List.mem_range.mp hk_mem))
    let eSub : L := ⟨e₀, Nat.find_spec hex⟩
    exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).mpr ⟨ω, hω_arm⟩ : eSub ∈ F) hω_arm
  have hsum_eq : edgeCutSum G p x L =
      ∑ e ∈ F, (G.siteMeasure p).real (edgeCutArmEvent G x L e.1) := by
    rw [edgeCutSum_def]; refine tsum_eq_sum fun e heF ↦ ?_
    rw [Set.Finite.mem_toFinset] at heF; simp [Set.not_nonempty_iff_eq_empty.mp heF]
  rw [G.siteTheta_def, hsum_eq]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le F _)

/-- On any locally finite graph $G$,
$\mathbb{P}_p(x \leftrightarrow \infty) \le \inf_L \sum_{e \in L} \mathbb{P}_p(A(x, e, L))$. -/
theorem siteTheta_le_sInf_edgeCutSum (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval)
    (x : V) :
    G.siteTheta p x ≤
      sInf (edgeCutSum G p x '' {L : Set (Sym2 V) | IsEdgeCutsetSeparatingInfinity G x L}) :=
  le_csInf ((nonempty_isEdgeCutsetSeparatingInfinity G x).image _)
    (by rintro _ ⟨_, hL, rfl⟩; exact siteTheta_le_edgeCutSum p hL)

/-- **Edge-cut critical probability lower bound**: on every locally finite infinite connected
graph $G$, $p_{\mathrm{cut}, E}'(G, x) \le p_c^{\mathrm{site}}(G)$. -/
theorem edgeCutCritProb_le_siteCritProbInf {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (x : V) : edgeCutCritProb G x ≤ siteCritProbInf G := by
  rw [siteCritProbInf_eq_siteCritProb hG x, edgeCutCritProb_def, G.siteCritProb_def]
  refine csSup_le ((nonempty_edgeCutSum_eq_zero G x).image _) ?_
  rintro _ ⟨p, hp0, rfl⟩
  have hθ0 : G.siteTheta p x = 0 :=
    le_antisymm ((siteTheta_le_sInf_edgeCutSum G p x).trans hp0.le) measureReal_nonneg
  exact le_csSup (G.bddAbove_image_siteTheta_eq_zero x) ⟨p, hθ0, rfl⟩

/-! ### 3. The Planar Bipartite Diamond-Chain Graph and Strict Threshold Gap -/

/-- Planar coordinates $(2n, 0) \in \mathbb{R}^2$ of the $n$-th black vertex in the diamond-chain
graph. -/
def diamondBlackPoint (n : ℕ) : ℝ × ℝ := (2 * (n : ℝ), 0)

/-- Planar coordinates $(2n + 1, i + 1) \in \mathbb{R}^2$ ($0 \le i < 2^n$) of the $i$-th white
vertex in column $2n + 1$ of the diamond-chain graph. -/
def diamondWhitePoint (n : ℕ) (i : Fin (2 ^ n)) : ℝ × ℝ := (2 * (n : ℝ) + 1, (i.1 : ℝ) + 1)

/-- The vertical coordinates $y_{n, i}$ of the white vertices in column $2n + 1$ are strictly
increasing in $i$. -/
theorem diamondWhitePoint_snd_strictMono (n : ℕ) :
    StrictMono fun i : Fin (2 ^ n) ↦ (diamondWhitePoint n i).2 :=
  fun _ _ hij ↦ by simp [diamondWhitePoint, hij]

private lemma diamondBlackPoint_injective : Function.Injective diamondBlackPoint := fun m n h ↦ by
  have h1 := congrArg Prod.fst h; dsimp only [diamondBlackPoint] at h1
  exact Nat.cast_injective (R := ℝ) (by linarith)

private lemma diamondWhitePoint_sigma_injective :
    Function.Injective (fun p : Σ n : ℕ, Fin (2 ^ n) ↦ diamondWhitePoint p.1 p.2) := by
  rintro ⟨m, i⟩ ⟨n, j⟩ h
  have h1 := congrArg Prod.fst h; dsimp only [diamondWhitePoint] at h1
  have hmn : m = n := Nat.cast_injective (R := ℝ) (by linarith)
  subst hmn
  have h2 := congrArg Prod.snd h; dsimp only [diamondWhitePoint] at h2
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))))

private lemma diamondBlackPoint_ne_diamondWhitePoint (m n : ℕ) (i : Fin (2 ^ n)) :
    diamondBlackPoint m ≠ diamondWhitePoint n i := fun h ↦ by
  have h1 : ((2 * m : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by
    simpa [diamondBlackPoint, diamondWhitePoint] using congrArg Prod.fst h
  exact absurd (Nat.cast_injective h1) (by omega)

/-- Planar vertex set $\{(2n, 0) \mid n \in \mathbb{N}\} \cup \bigcup_{n \in \mathbb{N}}
\{(2n + 1, y_{n, i}) \mid 0 \le i < 2^n\} \subseteq \mathbb{R}^2$ of the diamond-chain graph. -/
def diamondChainVertSet : Set (ℝ × ℝ) :=
  Set.range diamondBlackPoint ∪ ⋃ n : ℕ, Set.range (diamondWhitePoint n)

/-- Vertex type of the planar diamond-chain graph as a subtype of $\mathbb{R} \times \mathbb{R}$. -/
abbrev DiamondChainVert : Type := ↥diamondChainVertSet

/-- The $n$-th black vertex $(2n, 0)$ of `diamondChainGraph`. -/
def diamondBlack (n : ℕ) : DiamondChainVert := ⟨diamondBlackPoint n, Or.inl ⟨n, rfl⟩⟩

/-- The $i$-th white vertex $(2n + 1, i + 1)$ ($i \in \mathrm{Fin}(2^n)$) of
`diamondChainGraph`. -/
def diamondWhite (n : ℕ) (i : Fin (2 ^ n)) : DiamondChainVert :=
  ⟨diamondWhitePoint n i, Or.inr (Set.mem_iUnion.mpr ⟨n, i, rfl⟩)⟩

/-- The origin vertex $(0, 0)$ of `diamondChainGraph`. -/
def diamondOrigin : DiamondChainVert := diamondBlack 0

/-- The planar coordinates of `diamondOrigin` are $(0, 0)$. -/
@[simp] theorem diamondOrigin_coe : (diamondOrigin : ℝ × ℝ) = (0, 0) := by
  simp [diamondOrigin, diamondBlack, diamondBlackPoint]

/-- `diamondBlack` is injective. -/
theorem diamondBlack_injective : Function.Injective diamondBlack :=
  fun _ _ h ↦ diamondBlackPoint_injective (congrArg Subtype.val h)

/-- `diamondWhite` is jointly injective in $(n, i)$. -/
theorem diamondWhite_sigma_injective :
    Function.Injective (fun p : Σ n : ℕ, Fin (2 ^ n) ↦ diamondWhite p.1 p.2) :=
  fun _ _ h ↦ diamondWhitePoint_sigma_injective (congrArg Subtype.val h)

/-- For each fixed $n$, `diamondWhite n` is injective. -/
theorem diamondWhite_injective (n : ℕ) : Function.Injective (diamondWhite n) :=
  fun i j h ↦ eq_of_heq (Sigma.ext_iff.mp (@diamondWhite_sigma_injective ⟨n, i⟩ ⟨n, j⟩ h)).2

/-- Every black vertex $(2m, 0)$ is distinct from every white vertex $(2n + 1, y_{n, i})$ (their
horizontal coordinates $2m$ and $2n + 1$ have opposite parity). -/
theorem diamondBlack_ne_diamondWhite (m n : ℕ) (i : Fin (2 ^ n)) :
    diamondBlack m ≠ diamondWhite n i :=
  fun h ↦ diamondBlackPoint_ne_diamondWhitePoint m n i (congrArg Subtype.val h)

/-- Canonical decomposition equivalence $(\mathbb{N} \oplus \Sigma_{n : \mathbb{N}}
\mathrm{Fin}(2^n)) \simeq \mathrm{DiamondChainVert}$ separating even-abscissa black vertices
$(2n, 0)$ from odd-abscissa white vertices $(2n + 1, y_{n, i})$. -/
noncomputable def diamondChainVertEquiv : (ℕ ⊕ Σ n : ℕ, Fin (2 ^ n)) ≃ DiamondChainVert :=
  Equiv.ofBijective (Sum.elim diamondBlack fun p ↦ diamondWhite p.1 p.2)
    ⟨fun a b h ↦ by
      rcases a with m | p <;> rcases b with n | q
      · exact congrArg Sum.inl (diamondBlack_injective h)
      · exact absurd h (diamondBlack_ne_diamondWhite m q.1 q.2)
      · exact absurd h.symm (diamondBlack_ne_diamondWhite n p.1 p.2)
      · exact congrArg Sum.inr (diamondWhite_sigma_injective h),
     fun ⟨_, hv⟩ ↦ by
      rcases hv with ⟨n, rfl⟩ | hU
      · exact ⟨Sum.inl n, rfl⟩
      · obtain ⟨n, i, rfl⟩ := Set.mem_iUnion.mp hU; exact ⟨Sum.inr ⟨n, i⟩, rfl⟩⟩

/-- `diamondChainVertEquiv` maps `Sum.inl n` to `diamondBlack n`. -/
@[simp] theorem diamondChainVertEquiv_inl (n : ℕ) :
    diamondChainVertEquiv (Sum.inl n) = diamondBlack n := rfl

/-- `diamondChainVertEquiv` maps `Sum.inr ⟨n, i⟩` to `diamondWhite n i`. -/
@[simp] theorem diamondChainVertEquiv_inr (n : ℕ) (i : Fin (2 ^ n)) :
    diamondChainVertEquiv (Sum.inr ⟨n, i⟩) = diamondWhite n i := rfl

/-- Inverse evaluation of `diamondChainVertEquiv` on `diamondBlack n`. -/
@[simp] theorem diamondChainVertEquiv_symm_diamondBlack (n : ℕ) :
    diamondChainVertEquiv.symm (diamondBlack n) = Sum.inl n :=
  diamondChainVertEquiv.symm_apply_apply (Sum.inl n)

/-- Inverse evaluation of `diamondChainVertEquiv` on `diamondWhite n i`. -/
@[simp] theorem diamondChainVertEquiv_symm_diamondWhite (n : ℕ) (i : Fin (2 ^ n)) :
    diamondChainVertEquiv.symm (diamondWhite n i) = Sum.inr ⟨n, i⟩ :=
  diamondChainVertEquiv.symm_apply_apply (Sum.inr ⟨n, i⟩)

private lemma diamondChainVert_cases (v : DiamondChainVert) :
    (∃ n : ℕ, v = diamondBlack n) ∨ ∃ (n : ℕ) (i : Fin (2 ^ n)), v = diamondWhite n i := by
  obtain ⟨s, rfl⟩ := diamondChainVertEquiv.surjective v
  rcases s with n | ⟨n, i⟩ <;> [exact Or.inl ⟨n, rfl⟩; exact Or.inr ⟨n, i, rfl⟩]

/-- The planar bipartite diamond-chain graph joining each white vertex $(2n + 1, y_{n, i})$
($0 \le i < 2^n$) to both $(2n, 0)$ and $(2n + 2, 0)$. -/
def diamondChainGraph : SimpleGraph DiamondChainVert where
  Adj u v :=
    (∃ (n : ℕ) (i : Fin (2 ^ n)),
      (u = diamondBlack n ∨ u = diamondBlack (n + 1)) ∧ v = diamondWhite n i) ∨
    (∃ (n : ℕ) (i : Fin (2 ^ n)),
      (v = diamondBlack n ∨ v = diamondBlack (n + 1)) ∧ u = diamondWhite n i)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨n, i, rfl | rfl, hv⟩ | ⟨n, i, rfl | rfl, hv⟩ <;>
      exact diamondBlack_ne_diamondWhite _ _ _ hv⟩

/-- `(2n, 0)` is adjacent to `(2n + 1, y_{n, i})` in `diamondChainGraph`. -/
theorem diamondChainGraph_adj_black_white (n : ℕ) (i : Fin (2 ^ n)) :
    diamondChainGraph.Adj (diamondBlack n) (diamondWhite n i) :=
  Or.inl ⟨n, i, Or.inl rfl, rfl⟩

/-- `(2n + 2, 0)` is adjacent to `(2n + 1, y_{n, i})` in `diamondChainGraph`. -/
theorem diamondChainGraph_adj_succ_black_white (n : ℕ) (i : Fin (2 ^ n)) :
    diamondChainGraph.Adj (diamondBlack (n + 1)) (diamondWhite n i) :=
  Or.inl ⟨n, i, Or.inr rfl, rfl⟩

private lemma diamondChainGraph_adj_white_iff (n : ℕ) (i : Fin (2 ^ n)) (v : DiamondChainVert) :
    diamondChainGraph.Adj (diamondWhite n i) v ↔ v = diamondBlack n ∨ v = diamondBlack (n + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨m, _, hwh | hwh, _⟩ | ⟨m, j, hblk, hwh⟩
    · exact absurd hwh.symm (diamondBlack_ne_diamondWhite m n i)
    · exact absurd hwh.symm (diamondBlack_ne_diamondWhite (m + 1) n i)
    · have hmn : m = n :=
        (Sigma.ext_iff.mp (@diamondWhite_sigma_injective ⟨n, i⟩ ⟨m, j⟩ hwh)).1.symm
      exact hmn ▸ hblk
  · rcases h with rfl | rfl
    · exact (diamondChainGraph_adj_black_white n i).symm
    · exact (diamondChainGraph_adj_succ_black_white n i).symm

private lemma diamondChainGraph_adj_origin_iff (v : DiamondChainVert) :
    diamondChainGraph.Adj diamondOrigin v ↔ v = diamondWhite 0 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ diamondChainGraph_adj_black_white 0 0⟩
  rcases h with ⟨n, i, h0 | h1, rfl⟩ | ⟨n, i, _, hwh⟩
  · have hn0 : n = 0 := (diamondBlack_injective h0).symm
    subst hn0; exact congrArg (diamondWhite 0) (Fin.ext (by omega))
  · exact absurd (diamondBlack_injective h1) (Nat.succ_ne_zero n).symm
  · exact absurd hwh (diamondBlack_ne_diamondWhite 0 n i)

/-- `diamondChainGraph` is locally finite. -/
noncomputable instance instLocallyFiniteDiamondChainGraph : diamondChainGraph.LocallyFinite :=
  fun u ↦ @Fintype.ofFinite _ <| by
    rcases diamondChainVert_cases u with ⟨m, rfl⟩ | ⟨n, i, rfl⟩
    · refine ((Set.finite_range (diamondWhite m)).union
        (Set.finite_range (diamondWhite (m - 1)))).subset fun v hv ↦ ?_
      rcases hv with ⟨n, j, h0 | h1, rfl⟩ | ⟨n, j, _, hwh⟩
      · have hmn : m = n := diamondBlack_injective h0; subst hmn; exact Or.inl ⟨j, rfl⟩
      · have hmn : m = n + 1 := diamondBlack_injective h1; subst hmn; exact Or.inr ⟨j, rfl⟩
      · exact absurd hwh (diamondBlack_ne_diamondWhite m n j)
    · refine ((Set.finite_singleton (diamondBlack (n + 1))).insert (diamondBlack n)).subset
        fun v hv ↦ by simpa using (diamondChainGraph_adj_white_iff n i v).mp hv

/-- `DiamondChainVert` is infinite. -/
instance instInfiniteDiamondChainVert : Infinite DiamondChainVert :=
  Infinite.of_injective diamondBlack diamondBlack_injective

/-- `diamondChainGraph` is connected. -/
theorem diamondChainGraph_connected : diamondChainGraph.Connected := by
  have hblk : ∀ n : ℕ, diamondChainGraph.Reachable diamondOrigin (diamondBlack n) := fun n ↦ by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      let i₀ : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
      exact ih.trans ((diamondChainGraph_adj_black_white n i₀).reachable.trans
        (diamondChainGraph_adj_succ_black_white n i₀).symm.reachable)
  have hreach : ∀ v : DiamondChainVert, diamondChainGraph.Reachable diamondOrigin v := fun v ↦ by
    rcases diamondChainVert_cases v with ⟨n, rfl⟩ | ⟨n, i, rfl⟩
    · exact hblk n
    · exact (hblk n).trans (diamondChainGraph_adj_black_white n i).reachable
  exact (connected_iff diamondChainGraph).mpr
    ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨diamondOrigin⟩⟩

/-- `diamondChainGraph` is bipartite (with black and white vertex parts). -/
theorem diamondChainGraph_isBipartite : diamondChainGraph.IsBipartite :=
  IsBipartiteWith.isBipartite (s := Set.range diamondBlack)
    (t := ⋃ n : ℕ, Set.range (diamondWhite n))
    { disjoint := Set.disjoint_left.mpr fun _ ⟨m, hm⟩ hU ↦ by
        simp only [Set.mem_iUnion, Set.mem_range] at hU
        obtain ⟨n, i, hw⟩ := hU
        exact diamondBlack_ne_diamondWhite m n i (hm.trans hw.symm)
      mem_of_adj := fun _ _ hadj ↦ by
        rcases hadj with ⟨n, i, rfl | rfl, rfl⟩ | ⟨n, i, rfl | rfl, rfl⟩
        · exact Or.inl ⟨⟨n, rfl⟩, Set.mem_iUnion.mpr ⟨n, i, rfl⟩⟩
        · exact Or.inl ⟨⟨n + 1, rfl⟩, Set.mem_iUnion.mpr ⟨n, i, rfl⟩⟩
        · exact Or.inr ⟨Set.mem_iUnion.mpr ⟨n, i, rfl⟩, ⟨n, rfl⟩⟩
        · exact Or.inr ⟨Set.mem_iUnion.mpr ⟨n, i, rfl⟩, ⟨n + 1, rfl⟩⟩ }

/-- `diamondChainGraph` has unbounded vertex degrees. -/
theorem diamondChainGraph_unbounded_degree :
    ∀ Δ : ℕ, ∃ v : DiamondChainVert, Δ < diamondChainGraph.degree v := fun Δ ↦ by
  classical
  refine ⟨diamondBlack Δ, lt_of_lt_of_le Δ.lt_two_pow_self ?_⟩
  let emb : Fin (2 ^ Δ) ↪ DiamondChainVert := ⟨diamondWhite Δ, diamondWhite_injective Δ⟩
  have hsub : Finset.univ.map emb ⊆ diamondChainGraph.neighborFinset (diamondBlack Δ) := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    exact (mem_neighborFinset _ _ _).mpr (diamondChainGraph_adj_black_white Δ i)
  simpa [emb, ← card_neighborFinset_eq_degree] using Finset.card_le_card hsub

private noncomputable def diamondLayer (v : DiamondChainVert) : ℕ :=
  match diamondChainVertEquiv.symm v with
  | Sum.inl n => 2 * n
  | Sum.inr p => 2 * p.1 + 1

@[simp] private lemma diamondLayer_black (n : ℕ) : diamondLayer (diamondBlack n) = 2 * n := by
  simp [diamondLayer]

@[simp] private lemma diamondLayer_white (n : ℕ) (i : Fin (2 ^ n)) :
    diamondLayer (diamondWhite n i) = 2 * n + 1 := by simp [diamondLayer]

@[simp] private lemma diamondLayer_origin : diamondLayer diamondOrigin = 0 := by
  simp [diamondOrigin]

private lemma eq_diamondBlack_of_diamondLayer_eq_two_mul {v : DiamondChainVert} {k : ℕ}
    (h : diamondLayer v = 2 * k) : v = diamondBlack k := by
  rcases diamondChainVert_cases v with ⟨n, rfl⟩ | ⟨n, i, rfl⟩
  · rw [diamondLayer_black] at h; exact congrArg diamondBlack (by omega)
  · rw [diamondLayer_white] at h; omega

private lemma diamondLayer_adj_diff {u v : DiamondChainVert} (h : diamondChainGraph.Adj u v) :
    diamondLayer v = diamondLayer u + 1 ∨ diamondLayer u = diamondLayer v + 1 := by
  rcases h with ⟨n, i, rfl | rfl, rfl⟩ | ⟨n, i, rfl | rfl, rfl⟩ <;> simp <;> omega

private lemma exists_mem_support_diamondLayer_eq :
    ∀ {u v : DiamondChainVert} (w : diamondChainGraph.Walk u v) {m : ℕ},
      diamondLayer u ≤ m → m ≤ diamondLayer v → ∃ z ∈ w.support, diamondLayer z = m
  | u, _, .nil, _, hle, hge => ⟨u, Walk.start_mem_support _, le_antisymm hle hge⟩
  | a, _, .cons hadj rest, m, hle, hge => by
    by_cases ham : diamondLayer a = m
    · exact ⟨a, Walk.start_mem_support _, ham⟩
    · have _ := diamondLayer_adj_diff hadj
      obtain ⟨z, hz, hzm⟩ := exists_mem_support_diamondLayer_eq rest (by omega) hge
      exact ⟨z, Walk.support_cons hadj rest ▸ List.mem_cons_of_mem a hz, hzm⟩

private lemma finite_diamondLayer_lt (N : ℕ) :
    {v : DiamondChainVert | diamondLayer v < 2 * N}.Finite := by
  let f : (Fin N ⊕ Σ n : Fin N, Fin (2 ^ n.1)) → DiamondChainVert :=
    Sum.elim (fun n ↦ diamondBlack n.1) (fun p ↦ diamondWhite p.1.1 p.2)
  refine (Set.finite_range f).subset fun v hv ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hv
  rcases diamondChainVert_cases v with ⟨n, rfl⟩ | ⟨n, i, rfl⟩
  · rw [diamondLayer_black] at hv; exact ⟨Sum.inl ⟨n, by omega⟩, rfl⟩
  · rw [diamondLayer_white] at hv; exact ⟨Sum.inr ⟨⟨n, by omega⟩, i⟩, rfl⟩

/-- On `diamondChainGraph`, $\theta_p((0, 0)) \le p^{N + 1}$ for every $N \in \mathbb{N}$. -/
theorem diamondChainGraph_siteTheta_origin_le_pow (p : unitInterval) (N : ℕ) :
    diamondChainGraph.siteTheta p diamondOrigin ≤ (p : ℝ) ^ (N + 1) := by
  let f : Fin (N + 1) → DiamondChainVert := fun k ↦ diamondBlack k.1
  have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (diamondBlack_injective h)
  have hsub : diamondChainGraph.siteInfClusterEvent diamondOrigin ⊆
      {ω | ∀ k : Fin (N + 1), ω (f k) = true} := fun ω hω k ↦ by
    obtain ⟨v, hv_cl, hv_not⟩ := (hω.sdiff (finite_diamondLayer_lt N)).nonempty
    obtain ⟨w, hw⟩ := (diamondChainGraph.mem_siteCluster_iff_exists_walk ω diamondOrigin v).mp hv_cl
    have hv_ge : 2 * N ≤ diamondLayer v := not_lt.mp hv_not
    obtain ⟨z, hz, hzl⟩ := exists_mem_support_diamondLayer_eq w (m := 2 * k.1) (by simp) (by omega)
    change ω (diamondBlack k.1) = true
    exact eq_diamondBlack_of_diamondLayer_eq_two_mul hzl ▸ hw z hz
  rw [diamondChainGraph.siteTheta_def, ← siteMeasure_real_forall_fin_eq_pow p hf]
  exact measureReal_mono hsub (measure_ne_top _ _)

/-- The global site percolation critical probability of `diamondChainGraph` equals $1$. -/
theorem siteCritProbInf_diamondChainGraph : siteCritProbInf diamondChainGraph = 1 := by
  refine le_antisymm (siteCritProbInf_mem_Icc diamondChainGraph).2
    (le_of_forall_lt fun c hc ↦ ?_)
  let p : unitInterval := ⟨max 0 ((c + 1) / 2), ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩⟩
  have hp_lt1 : (p : ℝ) < 1 := max_lt zero_lt_one (by linarith)
  have hθ0 : diamondChainGraph.siteTheta p diamondOrigin = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
    rw [zero_add]; obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hp_lt1
    exact (diamondChainGraph_siteTheta_origin_le_pow p N).trans
      ((pow_le_pow_of_le_one p.2.1 p.2.2 (Nat.le_succ N)).trans hN.le)
  rw [siteCritProbInf_eq_siteCritProb diamondChainGraph_connected diamondOrigin,
    diamondChainGraph.siteCritProb_def]
  exact (lt_of_lt_of_le (by linarith) (le_max_right 0 ((c + 1) / 2))).trans_le
    (le_csSup (diamondChainGraph.bddAbove_image_siteTheta_eq_zero diamondOrigin) ⟨p, hθ0, rfl⟩)

/-- Every edge cutset $L$ separating `diamondOrigin` from $\infty$ in `diamondChainGraph` separates
`diamondOrigin` from `(2n, 0)` for some $n \ge 1$. -/
theorem exists_not_reachable_deleteEdges_diamondBlack {L : Set (Sym2 DiamondChainVert)}
    (hL : IsEdgeCutsetSeparatingInfinity diamondChainGraph diamondOrigin L) :
    ∃ n : ℕ, 1 ≤ n ∧ ¬ (diamondChainGraph.deleteEdges L).Reachable diamondOrigin (diamondBlack n) :=
  by_contra fun hnot ↦ by
    push Not at hnot
    refine (Set.infinite_range_of_injective diamondBlack_injective)
      ((finite_deleteEdges_component_of_cutset hL).subset ?_)
    rintro _ ⟨n, rfl⟩
    exact (Nat.eq_zero_or_pos n).elim (fun h0 ↦ h0 ▸ .refl _) (hnot n)

/-- Minimal positive index $N(L) := \min\{n \ge 1 \mid (G \setminus L)\text{ separates }(0, 0)
\text{ from }(2n, 0)\}$ for an edge cutset $L$ separating `diamondOrigin` from $\infty$. -/
noncomputable def diamondCutIndex (L : Set (Sym2 DiamondChainVert))
    (hL : IsEdgeCutsetSeparatingInfinity diamondChainGraph diamondOrigin L) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_not_reachable_deleteEdges_diamondBlack hL)

/-- `diamondCutIndex L hL` is at least $1$ and `(2 N(L), 0)` is unreachable from `(0, 0)` in
`diamondChainGraph.deleteEdges L`. -/
theorem diamondCutIndex_spec {L : Set (Sym2 DiamondChainVert)}
    (hL : IsEdgeCutsetSeparatingInfinity diamondChainGraph diamondOrigin L) :
    1 ≤ diamondCutIndex L hL ∧
      ¬ (diamondChainGraph.deleteEdges L).Reachable diamondOrigin
        (diamondBlack (diamondCutIndex L hL)) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_not_reachable_deleteEdges_diamondBlack hL)

/-- `(2(N(L) - 1), 0)` remains reachable from `(0, 0)` in `diamondChainGraph.deleteEdges L`. -/
theorem reachable_deleteEdges_diamondBlack_pred_diamondCutIndex {L : Set (Sym2 DiamondChainVert)}
    (hL : IsEdgeCutsetSeparatingInfinity diamondChainGraph diamondOrigin L) :
    (diamondChainGraph.deleteEdges L).Reachable diamondOrigin
      (diamondBlack (diamondCutIndex L hL - 1)) := by
  have hge := (diamondCutIndex_spec hL).1
  by_cases h1 : diamondCutIndex L hL = 1
  · rw [h1]; exact .refl _
  · have hlt : diamondCutIndex L hL - 1 < diamondCutIndex L hL := by omega
    have hmin := @Nat.find_min _ (Classical.decPred _)
      (exists_not_reachable_deleteEdges_diamondBlack hL) (diamondCutIndex L hL - 1) hlt
    push Not at hmin; exact hmin (by omega)

private lemma exists_open_diamond_of_reachable_deleteEdges {L : Set (Sym2 DiamondChainVert)}
    {u v : DiamondChainVert} {k : ℕ}
    (hreach : (diamondChainGraph.deleteEdges L).Reachable u v)
    (hu : diamondLayer u ≤ 2 * k) (hv : 2 * (k + 1) ≤ diamondLayer v) :
    ∃ i : Fin (2 ^ k),
      s(diamondBlack k, diamondWhite k i) ∉ L ∧
        s(diamondWhite k i, diamondBlack (k + 1)) ∉ L := by
  by_contra hnot; push Not at hnot
  let S : Set DiamondChainVert := {z | diamondLayer z ≤ 2 * k} ∪
    {z | ∃ i : Fin (2 ^ k), z = diamondWhite k i ∧ s(diamondWhite k i, diamondBlack (k + 1)) ∈ L}
  have hclosed : ∀ {a b : DiamondChainVert}, a ∈ S →
      (diamondChainGraph.deleteEdges L).Adj a b → b ∈ S := fun {a b} ha hadj ↦ by
    obtain ⟨hadjG, hnotL⟩ := diamondChainGraph.deleteEdges_adj.mp hadj
    rcases ha with ha_le | ⟨i, rfl, hiL⟩
    · dsimp only [Set.mem_ofPred_eq] at ha_le
      by_cases ha_lt : diamondLayer a < 2 * k
      · have _ := diamondLayer_adj_diff hadjG
        exact Or.inl (show diamondLayer b ≤ 2 * k by omega)
      · have ha_eq : a = diamondBlack k := eq_diamondBlack_of_diamondLayer_eq_two_mul (by omega)
        subst ha_eq
        rcases hadjG with ⟨n, i, h0 | h1, rfl⟩ | ⟨n, i, _, hwh⟩
        · have hkn : k = n := diamondBlack_injective h0
          subst hkn; exact Or.inr ⟨i, rfl, hnot i hnotL⟩
        · have _ : k = n + 1 := diamondBlack_injective h1
          exact Or.inl (show diamondLayer (diamondWhite n i) ≤ 2 * k by simp; omega)
        · exact absurd hwh (diamondBlack_ne_diamondWhite k n i)
    · rcases (diamondChainGraph_adj_white_iff k i b).mp hadjG with rfl | rfl
      · exact Or.inl (by simp)
      · exact absurd hiL hnotL
  have hwalk : ∀ {a b : DiamondChainVert} (q : (diamondChainGraph.deleteEdges L).Walk a b),
      a ∈ S → b ∈ S := fun q ↦ by
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (hclosed ha hadj)
  obtain ⟨q⟩ := hreach
  rcases hwalk q (Or.inl hu) with hv_le | ⟨i, rfl, _⟩
  · dsimp only [Set.mem_ofPred_eq] at hv_le; omega
  · simp at hv; omega

private noncomputable def buildOpenDiamondChainWalk {L : Set (Sym2 DiamondChainVert)} :
    ∀ (m : ℕ),
      (∀ k < m, ∃ i : Fin (2 ^ k),
        s(diamondBlack k, diamondWhite k i) ∉ L ∧
          s(diamondWhite k i, diamondBlack (k + 1)) ∉ L) →
      {w : diamondChainGraph.Walk (diamondBlack 0) (diamondBlack m) //
        w.IsPath ∧ w.length = 2 * m ∧ (∀ z ∈ w.support, diamondLayer z ≤ 2 * m) ∧
          ∀ e' ∈ w.edges, e' ∉ L}
  | 0, _ =>
    ⟨Walk.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hz; simp [hz],
      fun _ hm ↦ absurd hm List.not_mem_nil⟩
  | k + 1, hall => by
    let ⟨w₀, hpath₀, hlen₀, hlay₀, hedg₀⟩ :=
      buildOpenDiamondChainWalk k fun r hr ↦ hall r (Nat.lt_succ_of_lt hr)
    let hex := hall k (Nat.lt_succ_self k)
    let i : Fin (2 ^ k) := Classical.choose hex
    have hi := Classical.choose_spec hex
    let hadj₁ := diamondChainGraph_adj_black_white k i
    let hadj₂ := (diamondChainGraph_adj_succ_black_white k i).symm
    let w₁ := w₀.concat hadj₁
    let w₂ := w₁.concat hadj₂
    have hpath₁ : w₁.IsPath := (Walk.isPath_concat hadj₁).mpr
      ⟨hpath₀, fun hm ↦ by have := hlay₀ _ hm; simp at this⟩
    have hlay₁ : ∀ z ∈ w₁.support, diamondLayer z ≤ 2 * k + 1 := fun z hz ↦ by
      rcases List.mem_append.mp (Walk.support_concat w₀ hadj₁ ▸ hz) with hz₀ | hzi
      · exact (hlay₀ z hz₀).trans (Nat.le_succ _)
      · rw [List.mem_singleton.mp hzi]; simp
    have hpath₂ : w₂.IsPath := (Walk.isPath_concat hadj₂).mpr
      ⟨hpath₁, fun hm ↦ by have := hlay₁ _ hm; simp at this; omega⟩
    have hlay₂ : ∀ z ∈ w₂.support, diamondLayer z ≤ 2 * (k + 1) := fun z hz ↦ by
      rcases List.mem_append.mp (Walk.support_concat w₁ hadj₂ ▸ hz) with hz₁ | hzb
      · exact (hlay₁ z hz₁).trans (by omega)
      · rw [List.mem_singleton.mp hzb]; simp
    have hedg₂ : ∀ e' ∈ w₂.edges, e' ∉ L := fun e' he' ↦ by
      change e' ∈ ((w₀.concat hadj₁).concat hadj₂).edges at he'
      rw [Walk.edges_concat, Walk.edges_concat, List.concat_eq_append, List.concat_eq_append,
        List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at he'
      rcases he' with (he₀ | rfl) | rfl
      · exact hedg₀ e' he₀
      · exact hi.1
      · exact hi.2
    exact ⟨w₂, hpath₂, by simp [w₂, w₁, hlen₀]; omega, hlay₂, hedg₂⟩

/-- **Sharp lower bound on `edgeCutSum` for `diamondChainGraph`**: for every edge cutset $L$
separating `(0, 0)` from $\infty$ with cut index $N := N(L) \ge 1$ and every $p \in [0, 1]$,
$2^{N - 1} p^{2N + 1} \le \sum_{e \in L} \mathbb{P}_p(A((0, 0), e, L))$. -/
theorem two_pow_mul_pow_le_edgeCutSum_diamondChainGraph (p : unitInterval)
    {L : Set (Sym2 DiamondChainVert)}
    (hL : IsEdgeCutsetSeparatingInfinity diamondChainGraph diamondOrigin L) :
    (2 : ℝ) ^ (diamondCutIndex L hL - 1) * (p : ℝ) ^ (2 * diamondCutIndex L hL + 1) ≤
      edgeCutSum diamondChainGraph p diamondOrigin L := by
  classical
  set N := diamondCutIndex L hL
  obtain ⟨hN_ge, hN_not_reach⟩ := diamondCutIndex_spec hL
  have hreach_pred := reachable_deleteEdges_diamondBlack_pred_diamondCutIndex hL
  obtain ⟨P₀, hP₀_path, hP₀_len, hP₀_lay, hP₀_edg⟩ := buildOpenDiamondChainWalk (N - 1)
    fun k hk ↦ exists_open_diamond_of_reachable_deleteEdges hreach_pred (by simp) (by simp; omega)
  have hadj_right : ∀ i : Fin (2 ^ (N - 1)),
      diamondChainGraph.Adj (diamondWhite (N - 1) i) (diamondBlack N) := fun i ↦
    (diamondChainGraph_adj_white_iff (N - 1) i (diamondBlack N)).mpr
      (Or.inr (congrArg diamondBlack (by omega)))
  have hQ_hit : ∀ i : Fin (2 ^ (N - 1)),
      s(diamondBlack (N - 1), diamondWhite (N - 1) i) ∈ L ∨
        s(diamondWhite (N - 1) i, diamondBlack N) ∈ L := fun i ↦ by
    by_contra hboth; push Not at hboth
    have hadj₁ := diamondChainGraph.deleteEdges_adj.mpr
      ⟨diamondChainGraph_adj_black_white (N - 1) i, hboth.1⟩
    have hadj₂ := diamondChainGraph.deleteEdges_adj.mpr ⟨hadj_right i, hboth.2⟩
    exact hN_not_reach (hreach_pred.trans (hadj₁.reachable.trans hadj₂.reachable))
  let eMinus : Fin (2 ^ (N - 1)) → Sym2 DiamondChainVert :=
    fun i ↦ s(diamondBlack (N - 1), diamondWhite (N - 1) i)
  let ePlus : Fin (2 ^ (N - 1)) → Sym2 DiamondChainVert :=
    fun i ↦ s(diamondWhite (N - 1) i, diamondBlack N)
  let eTilde : Fin (2 ^ (N - 1)) → Sym2 DiamondChainVert :=
    fun i ↦ if eMinus i ∈ L then eMinus i else ePlus i
  have heTilde_mem : ∀ i : Fin (2 ^ (N - 1)), eTilde i ∈ L := fun i ↦ by
    dsimp only [eTilde]; split_ifs with h <;> [exact h; exact (hQ_hit i).resolve_left h]
  have heTilde_inj : Function.Injective eTilde := fun i j hij ↦ by
    have hwi : diamondWhite (N - 1) i ∈ eTilde i := by
      dsimp only [eTilde, eMinus, ePlus]; split_ifs <;>
        [exact Sym2.mem_mk_right _ _; exact Sym2.mem_mk_left _ _]
    rw [hij] at hwi; dsimp only [eTilde, eMinus, ePlus] at hwi; split_ifs at hwi
    · rcases Sym2.mem_iff.mp hwi with hblk | hwh
      · exact absurd hblk.symm (diamondBlack_ne_diamondWhite (N - 1) (N - 1) i)
      · exact diamondWhite_injective (N - 1) hwh
    · rcases Sym2.mem_iff.mp hwi with hwh | hblk
      · exact diamondWhite_injective (N - 1) hwh
      · exact absurd hblk.symm (diamondBlack_ne_diamondWhite N (N - 1) i)
  have hprob_ge : ∀ i : Fin (2 ^ (N - 1)),
      (p : ℝ) ^ (2 * N + 1) ≤
        (diamondChainGraph.siteMeasure p).real
          (edgeCutArmEvent diamondChainGraph diamondOrigin L (eTilde i)) := fun i ↦ by
    let hadj₁ := diamondChainGraph_adj_black_white (N - 1) i
    let hadj₂ := hadj_right i
    let P₁ := P₀.concat hadj₁
    let P₂ := P₁.concat hadj₂
    have hP₁_path : P₁.IsPath := (Walk.isPath_concat hadj₁).mpr
      ⟨hP₀_path, fun hm ↦ by have := hP₀_lay _ hm; simp at this⟩
    have hP₂_path : P₂.IsPath := (Walk.isPath_concat hadj₂).mpr ⟨hP₁_path, fun hm ↦ by
      rcases List.mem_append.mp (Walk.support_concat P₀ hadj₁ ▸ hm) with hm₀ | hmi
      · have := hP₀_lay _ hm₀; simp at this; omega
      · exact diamondBlack_ne_diamondWhite N (N - 1) i (List.mem_singleton.mp hmi)⟩
    rw [show 2 * N + 1 = P₂.length + 1 by simp [P₂, P₁, hP₀_len]; omega]
    refine pow_length_succ_le_siteMeasure_real' p hP₂_path fun ω hω ↦ ?_
    have hsub₁₂ : P₁.support ⊆ P₂.support :=
      fun z hz ↦ Walk.support_concat P₁ hadj₂ ▸ List.mem_append_left _ hz
    have hsub₀₁ : P₀.support ⊆ P₁.support :=
      fun z hz ↦ Walk.support_concat P₀ hadj₁ ▸ List.mem_append_left _ hz
    have hω_bn1 : ω (diamondBlack (N - 1)) = true := hω _ (hsub₁₂ (hsub₀₁ P₀.end_mem_support))
    have hω_wi : ω (diamondWhite (N - 1) i) = true := hω _ (hsub₁₂ P₁.end_mem_support)
    have hω_bN : ω (diamondBlack N) = true := hω _ P₂.end_mem_support
    dsimp only [eTilde]; split_ifs with hminus
    · refine ⟨fun z hz ↦ ?_, diamondBlack (N - 1), Sym2.mem_mk_left _ _, P₀, hP₀_path,
        fun z hz ↦ hω z (hsub₁₂ (hsub₀₁ hz)), fun e' he' he'L ↦ absurd he'L (hP₀_edg e' he')⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    · refine ⟨fun z hz ↦ ?_, diamondWhite (N - 1) i, Sym2.mem_mk_left _ _, P₁, hP₁_path,
        fun z hz ↦ hω z (hsub₁₂ hz), fun e' he' he'L ↦ ?_⟩
      · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · change e' ∈ (P₀.concat hadj₁).edges at he'
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he'
        exact he'.elim (fun he₀ ↦ absurd he'L (hP₀_edg e' he₀)) fun hEq ↦ by
          dsimp only [eMinus] at hminus; exact absurd (hEq ▸ he'L) hminus
  let S : Finset L := Finset.univ.map
    ⟨fun i ↦ ⟨eTilde i, heTilde_mem i⟩, fun _ _ h ↦ heTilde_inj (congrArg Subtype.val h)⟩
  have hsum_le : ∑ e ∈ S,
      (diamondChainGraph.siteMeasure p).real
        (edgeCutArmEvent diamondChainGraph diamondOrigin L e.1) ≤
      edgeCutSum diamondChainGraph p diamondOrigin L := by
    rw [edgeCutSum_def]
    exact (summable_edgeCutArmEvent p hL).sum_le_tsum S fun _ _ ↦ measureReal_nonneg
  have h1 : ∑ _ ∈ S, (p : ℝ) ^ (2 * N + 1) ≤
      ∑ e ∈ S,
        (diamondChainGraph.siteMeasure p).real
          (edgeCutArmEvent diamondChainGraph diamondOrigin L e.1) :=
    Finset.sum_le_sum fun e heS ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp heS; exact hprob_ge i
  exact (by simpa [S] using h1 : (2 : ℝ) ^ (N - 1) * (p : ℝ) ^ (2 * N + 1) ≤ _).trans hsum_le

/-- On `diamondChainGraph`, the edge-cut critical probability satisfies
$p_{\mathrm{cut}, E}'(\mathrm{diamondChainGraph}, (0, 0)) \le \frac{\sqrt{2}}{2}$. -/
theorem edgeCutCritProb_diamondChainGraph_le :
    edgeCutCritProb diamondChainGraph diamondOrigin ≤ Real.sqrt 2 / 2 := by
  rw [edgeCutCritProb_def]
  refine csSup_le ((nonempty_edgeCutSum_eq_zero diamondChainGraph diamondOrigin).image _) ?_
  rintro _ ⟨p, hp0, rfl⟩
  dsimp only [Set.mem_ofPred_eq] at hp0
  by_contra! hgt
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg 2) zero_le_two
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_lt hsqrt_nonneg hgt
  have hsq_gt : 1 < 2 * (p : ℝ) ^ 2 := by
    have hsq_lt : (Real.sqrt 2 / 2) ^ 2 < (p : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg hsqrt_nonneg, abs_of_pos hp_pos])
    have hhalf : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    linarith
  have hp3_le : ∀ L : Set (Sym2 DiamondChainVert),
      IsEdgeCutsetSeparatingInfinity diamondChainGraph diamondOrigin L →
      (p : ℝ) ^ 3 ≤ edgeCutSum diamondChainGraph p diamondOrigin L := fun L hL ↦ by
    set N := diamondCutIndex L hL
    have hN_ge : 1 ≤ N := (diamondCutIndex_spec hL).1
    have hrew : (2 * (p : ℝ) ^ 2) ^ (N - 1) * (p : ℝ) ^ 3 =
        (2 : ℝ) ^ (N - 1) * (p : ℝ) ^ (2 * N + 1) := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, show 2 * (N - 1) + 3 = 2 * N + 1 by omega]
    calc (p : ℝ) ^ 3 = 1 * (p : ℝ) ^ 3 := (one_mul _).symm
      _ ≤ (2 * (p : ℝ) ^ 2) ^ (N - 1) * (p : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hsq_gt.le) (pow_nonneg hp_pos.le 3)
      _ = (2 : ℝ) ^ (N - 1) * (p : ℝ) ^ (2 * N + 1) := hrew
      _ ≤ edgeCutSum diamondChainGraph p diamondOrigin L :=
        two_pow_mul_pow_le_edgeCutSum_diamondChainGraph p hL
  have hsInf_ge := le_csInf
    ((nonempty_isEdgeCutsetSeparatingInfinity diamondChainGraph diamondOrigin).image _)
    (by rintro _ ⟨L, hL, rfl⟩; exact hp3_le L hL)
  linarith [pow_pos hp_pos 3]

/-! ### 4. Singleton Edge-Cutset Evaluation and Strict Separation Theorem -/

/-- The singleton edge set $\{((0, 0), (1, 1))\}$ is an edge cutset separating `diamondOrigin`
from $\infty$ in `diamondChainGraph`. -/
theorem isEdgeCutsetSeparatingInfinity_singleton_origin_white_zero :
    IsEdgeCutsetSeparatingInfinity diamondChainGraph diamondOrigin
      {s(diamondOrigin, diamondWhite 0 0)} := by
  refine ⟨Set.singleton_subset_iff.mpr
    (diamondChainGraph.mem_edgeSet.mpr (diamondChainGraph_adj_black_white 0 0)),
    fun r hr hr0 ↦ ⟨0, Set.mem_singleton_iff.mpr ?_⟩⟩
  rw [(diamondChainGraph_adj_origin_iff (r 1)).mp (hr0 ▸ hr.2 0), hr0]

/-- The cut index `diamondCutIndex` of the singleton edge cutset $\{((0, 0), (1, 1))\}$ equals
$1$. -/
theorem diamondCutIndex_singleton_origin_white_zero :
    diamondCutIndex {s(diamondOrigin, diamondWhite 0 0)}
      isEdgeCutsetSeparatingInfinity_singleton_origin_white_zero = 1 := by
  have hge := (diamondCutIndex_spec isEdgeCutsetSeparatingInfinity_singleton_origin_white_zero).1
  have hreach_eq : ∀ {u v : DiamondChainVert},
      (diamondChainGraph.deleteEdges {s(diamondOrigin, diamondWhite 0 0)}).Walk u v →
      u = diamondOrigin → v = diamondOrigin := fun w ↦ by
    induction w with
    | nil => exact id
    | @cons _ d _ hadj _ _ =>
      rintro rfl; obtain ⟨hadjG, hnotL⟩ := diamondChainGraph.deleteEdges_adj.mp hadj
      exact absurd (Set.mem_singleton_iff.mpr
        (by rw [(diamondChainGraph_adj_origin_iff d).mp hadjG])) hnotL
  exact le_antisymm (@Nat.find_min' _ (Classical.decPred _)
    (exists_not_reachable_deleteEdges_diamondBlack
      isEdgeCutsetSeparatingInfinity_singleton_origin_white_zero) 1 ⟨le_rfl, fun ⟨w⟩ ↦
      Nat.one_ne_zero (diamondBlack_injective (hreach_eq w rfl))⟩) hge

/-- Exact evaluation of `edgeCutSum` on `diamondChainGraph` for the singleton edge cutset
$\{((0, 0), (1, 1))\}$: $\sum_{e \in L_0} \mathbb{P}_p(A((0, 0), e, L_0)) = p^2$. -/
theorem edgeCutSum_diamondChainGraph_singleton_origin (p : unitInterval) :
    edgeCutSum diamondChainGraph p diamondOrigin {s(diamondOrigin, diamondWhite 0 0)} =
      (p : ℝ) ^ 2 := by
  let e₀ : Sym2 DiamondChainVert := s(diamondOrigin, diamondWhite 0 0)
  rw [show ({e₀} : Set (Sym2 DiamondChainVert)) = (({e₀} : Finset (Sym2 DiamondChainVert)) :
      Set (Sym2 DiamondChainVert)) by simp, edgeCutSum_coe_finset, Finset.sum_singleton]
  let f : Fin 2 → DiamondChainVert := ![diamondOrigin, diamondWhite 0 0]
  have hf : Function.Injective f := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;>
      [rfl; exact absurd h (diamondBlack_ne_diamondWhite 0 0 0);
       exact absurd h.symm (diamondBlack_ne_diamondWhite 0 0 0); rfl]
  have hev : edgeCutArmEvent diamondChainGraph diamondOrigin
      (({e₀} : Finset (Sym2 DiamondChainVert)) : Set (Sym2 DiamondChainVert)) e₀ =
      {ω | ∀ k : Fin 2, ω (f k) = true} := by
    ext ω; refine ⟨fun ⟨he, _⟩ k ↦ ?_, fun hω ↦ ?_⟩
    · fin_cases k <;> [exact he _ (Sym2.mem_mk_left _ _); exact he _ (Sym2.mem_mk_right _ _)]
    · have h0 : ω diamondOrigin = true := hω 0
      have h1 : ω (diamondWhite 0 0) = true := hω 1
      refine ⟨fun z hz ↦ ?_, diamondOrigin, Sym2.mem_mk_left _ _, Walk.nil, Walk.IsPath.nil,
        fun z hz ↦ ?_, fun _ he _ ↦ absurd he List.not_mem_nil⟩
      · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ h0
  rw [hev, siteMeasure_real_forall_fin_eq_pow p hf]

/-- At $p = 1/2$, `edgeCutSum` on `diamondChainGraph` for $\{((0, 0), (1, 1))\}$ equals $1/4$. -/
theorem edgeCutSum_diamondChainGraph_singleton_origin_half :
    edgeCutSum diamondChainGraph ⟨1 / 2, by norm_num, by norm_num⟩ diamondOrigin
      {s(diamondOrigin, diamondWhite 0 0)} = 1 / 4 := by
  rw [edgeCutSum_diamondChainGraph_singleton_origin]; norm_num

/-- Strict inequality witnessing that $2^{N - 1} p^{2N - 1}$ exceeds `edgeCutSum` for $N = 1$ at
$p = 1/2$ on the singleton edge cutset $\{((0, 0), (1, 1))\}$. -/
theorem edgeCutSum_diamondChainGraph_singleton_origin_half_lt :
    edgeCutSum diamondChainGraph ⟨1 / 2, by norm_num, by norm_num⟩ diamondOrigin
      {s(diamondOrigin, diamondWhite 0 0)} < (2 : ℝ) ^ (1 - 1) * (1 / 2 : ℝ) ^ (2 * 1 - 1) := by
  rw [edgeCutSum_diamondChainGraph_singleton_origin_half]; norm_num

/-- On `diamondChainGraph`, $p_{\mathrm{cut}, E}'(\mathrm{diamondChainGraph}, x) <
p_c^{\mathrm{site}}(\mathrm{diamondChainGraph})$ at every vertex $x$. -/
theorem edgeCutCritProb_diamondChainGraph_lt_siteCritProbInf (x : DiamondChainVert) :
    edgeCutCritProb diamondChainGraph x < siteCritProbInf diamondChainGraph := by
  rw [edgeCutCritProb_eq diamondChainGraph_connected x diamondOrigin,
    siteCritProbInf_diamondChainGraph]
  have hlt1 : Real.sqrt 2 / 2 < 1 := by
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact edgeCutCritProb_diamondChainGraph_le.trans_lt hlt1

/-- **Strict gap between $p_{\mathrm{cut}, E}'(G)$ and $p_c^{\mathrm{site}}(G)$**: there exists a
locally finite, connected, infinite graph $G$ for which
$p_{\mathrm{cut}, E}'(G, x) < p_c^{\mathrm{site}}(G)$ for all $x$. -/
theorem exists_edgeCutCritProb_lt_siteCritProbInf :
    ∃ (W : Type) (G : SimpleGraph W) (_ : G.LocallyFinite) (_ : Infinite W),
      G.Connected ∧ ∀ x : W, edgeCutCritProb G x < siteCritProbInf G :=
  ⟨DiamondChainVert, diamondChainGraph, inferInstance, inferInstance,
    diamondChainGraph_connected, edgeCutCritProb_diamondChainGraph_lt_siteCritProbInf⟩

end Papers.arxiv_2410_22152
