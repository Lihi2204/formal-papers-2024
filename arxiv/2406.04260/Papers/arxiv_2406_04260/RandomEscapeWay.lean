module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Papers.arxiv_2406_04260.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import PaperLib.Probability.Concentration.BoundedDifferences
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Probabilistic Construction of Escape-Ways in Sparse Graphs

This module formalizes the probabilistic escape-way construction of Girão and Hurley
(arXiv:2406.04260), proving Lemma `lem: ISM` and Corollary `cor:ISM` (for maximum degree
$\Delta \ne 1$), together with the three intermediate claims inside its proof and explicit $K_2$
counterexamples showing that the literal $\Delta = 1$ case fails.

Given a finite graph $F$ of maximum degree at most $\Delta$ and maximum average degree at most $3$,
a spanning subgraph $G \le F$, and an oriented subgraph $H \le F$, we:

1. Orient $F$ into a digraph $G''$ (`orientByDegeneracy`) by copying $H$ and orienting the
   remaining edges along a $3$-degeneracy ordering of $F$, then restrict to available arcs in $G$
   to form $G'$ (`availSubdigraph`).
2. Sample each arc of $G'$ independently with probability $p = 1/16$ (`escapeProb`) and apply
   deterministic clash resolution (`resolveClashes`) to obtain an escape-way $D \le G$ agreeing
   with $H$. Using $p = 1/16$ corrects the paper's forbidden-arc count ($C(C+1) = 12$ rather than
   $C(C-1)$) and yields $\mathbb{P}[(v, u) \in D] \ge (1/16)(15/16)^{12} \ge 1/35$
   (`prob_resolveClashes_adj_ge`).
3. Bound common neighbourhoods in $F$ by $6$ via $\mathrm{mad}(F) \le 3$, showing that changing a
   single arc coordinate alters $\deg^+_D(v)$ by at most $7 \le 8$
   (`abs_outDegree_resolveClashes_sub_le`).
4. Apply McDiarmid's bounded-differences inequality (`measureReal_outDegree_resolveClashes_lt_le`)
   and the symmetric Lovász Local Lemma to obtain a sharp escape-way
   (`exists_escapeWay_agreesWith_sharp`), yielding `lem_ISM` and `cor_ISM` for $\Delta \ne 1$, and
   exhibit $K_2$ counterexamples at $\Delta = 1$ (`exists_counterexample_lem_ISM_delta_one`,
   `exists_counterexample_cor_ISM_delta_one`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_04260

open SimpleGraph Digraph MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ENNReal

/-! ### 1. Degeneracy Orientation, Available Subdigraph, and Clash Resolution -/

section DeterministicConstruction

variable {V : Type*}

/-- Orientation $G''$ of $F$ obtained by copying $H$ on edges of $H$ and orienting all remaining
edges of $F$ from earlier to later vertices in a degeneracy ordering `ord`. -/
def orientByDegeneracy {n : ℕ} (F : SimpleGraph V) (H : Digraph V) (ord : Fin n ≃ V) :
    Digraph V where
  Adj u v := H.Adj u v ∨ (F.Adj u v ∧ ¬ H.Adj v u ∧ ord.symm u < ord.symm v)

/-- Definitional unfolding of `orientByDegeneracy`. -/
lemma orientByDegeneracy_def {n : ℕ} (F : SimpleGraph V) (H : Digraph V) (ord : Fin n ≃ V) :
    orientByDegeneracy F H ord =
      ⟨fun u v ↦ H.Adj u v ∨ (F.Adj u v ∧ ¬ H.Adj v u ∧ ord.symm u < ord.symm v)⟩ := by rfl

/-- Adjacency characterization of `orientByDegeneracy`. -/
@[simp]
theorem orientByDegeneracy_adj {n : ℕ} {F : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V}
    {u v : V} :
    (orientByDegeneracy F H ord).Adj u v ↔
      H.Adj u v ∨ (F.Adj u v ∧ ¬ H.Adj v u ∧ ord.symm u < ord.symm v) := by rfl

/-- `orientByDegeneracy F H ord` is a subdigraph of `F.toDigraph` whenever `H ≤ F.toDigraph`. -/
theorem orientByDegeneracy_le_toDigraph {n : ℕ} {F : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} (hHF : H ≤ F.toDigraph) :
    orientByDegeneracy F H ord ≤ F.toDigraph := by
  rintro u v (hH | ⟨hF, _, _⟩)
  · exact hHF hH
  · exact hF

/-- `orientByDegeneracy F H ord` is oriented whenever `H` is oriented. -/
theorem isOriented_orientByDegeneracy {n : ℕ} {F : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} (hHori : H.IsOriented) :
    (orientByDegeneracy F H ord).IsOriented := by
  intro u v huv hvu
  rcases huv with hHuv | ⟨_, hnHvu, hlt⟩
  · rcases hvu with hHvu | ⟨_, hnHuv, _⟩
    · exact hHori hHuv hHvu
    · exact hnHuv hHuv
  · rcases hvu with hHvu | ⟨_, _, hgt⟩
    · exact hnHvu hHvu
    · exact lt_asymm hlt hgt

/-- Every edge of $F$ receives an orientation in `orientByDegeneracy F H ord`. -/
theorem orientByDegeneracy_adj_or_symm {n : ℕ} {F : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} {u v : V} (hF : F.Adj u v) :
    (orientByDegeneracy F H ord).Adj u v ∨ (orientByDegeneracy F H ord).Adj v u := by
  by_cases hHuv : H.Adj u v
  · exact Or.inl (Or.inl hHuv)
  · by_cases hHvu : H.Adj v u
    · exact Or.inr (Or.inl hHvu)
    · have hne : ord.symm u ≠ ord.symm v := fun h ↦ F.ne_of_adj hF (ord.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inr ⟨hF, hHvu, hlt⟩)
      · exact Or.inr (Or.inr ⟨hF.symm, hHuv, hgt⟩)

/-- Subdigraph $G'$ of $G''$ retaining arcs $v \to u$ whose target $u$ lies in $A_H^G(v)$. -/
def availSubdigraph {n : ℕ} (F G : SimpleGraph V) (H : Digraph V) (ord : Fin n ≃ V) :
    Digraph V where
  Adj v u := (orientByDegeneracy F H ord).Adj v u ∧ u ∈ availNeighborsIn F G H v

/-- Definitional unfolding of `availSubdigraph`. -/
lemma availSubdigraph_def {n : ℕ} (F G : SimpleGraph V) (H : Digraph V) (ord : Fin n ≃ V) :
    availSubdigraph F G H ord =
      ⟨fun v u ↦ (orientByDegeneracy F H ord).Adj v u ∧ u ∈ availNeighborsIn F G H v⟩ := by rfl

/-- Adjacency characterization of `availSubdigraph`. -/
@[simp]
theorem availSubdigraph_adj {n : ℕ} {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V}
    {v u : V} :
    (availSubdigraph F G H ord).Adj v u ↔
      (orientByDegeneracy F H ord).Adj v u ∧ u ∈ availNeighborsIn F G H v := by rfl

/-- `availSubdigraph` is contained in `orientByDegeneracy`. -/
theorem availSubdigraph_le_orientByDegeneracy {n : ℕ} (F G : SimpleGraph V) (H : Digraph V)
    (ord : Fin n ≃ V) :
    availSubdigraph F G H ord ≤ orientByDegeneracy F H ord :=
  fun _ _ h ↦ h.1

/-- `availSubdigraph` is contained in `G.toDigraph`. -/
theorem availSubdigraph_le_toDigraph {n : ℕ} (F G : SimpleGraph V) (H : Digraph V)
    (ord : Fin n ≃ V) :
    availSubdigraph F G H ord ≤ G.toDigraph :=
  fun _ _ h ↦ (mem_availNeighborsIn_iff.mp h.2).2

/-- Deterministic clash resolution: from a subdigraph $J$ of $G''$, delete all arcs of $J$ into a
vertex $v$ whenever $v$ has in-degree at least $2$ in $J$ or there exists an unused arc $u \to v$
of $G''$ whose tail $u$ has an incoming arc in $J$. -/
def resolveClashes (G'' J : Digraph V) : Digraph V where
  Adj x v :=
    J.Adj x v ∧
      (J.inNeighborSet v).Subsingleton ∧
      ∀ u : V, G''.Adj u v → ¬ J.Adj u v → ¬ (J.inNeighborSet u).Nonempty

/-- Definitional unfolding of `resolveClashes`. -/
lemma resolveClashes_def (G'' J : Digraph V) :
    resolveClashes G'' J =
      ⟨fun x v ↦
        J.Adj x v ∧
          (J.inNeighborSet v).Subsingleton ∧
          ∀ u : V, G''.Adj u v → ¬ J.Adj u v → ¬ (J.inNeighborSet u).Nonempty⟩ := by rfl

/-- Adjacency characterization of `resolveClashes`. -/
@[simp]
theorem resolveClashes_adj {G'' J : Digraph V} {x v : V} :
    (resolveClashes G'' J).Adj x v ↔
      J.Adj x v ∧
        (J.inNeighborSet v).Subsingleton ∧
        ∀ u : V, G''.Adj u v → ¬ J.Adj u v → ¬ (J.inNeighborSet u).Nonempty := by rfl

/-- `resolveClashes G'' J` is a subdigraph of `J`. -/
theorem resolveClashes_le (G'' J : Digraph V) : resolveClashes G'' J ≤ J :=
  fun _ _ h ↦ h.1

/-- `resolveClashes` applied to any $J \le G'$ produces an escape-way in $F$. -/
theorem isEscapeWay_resolveClashes {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} (hHF : H ≤ F.toDigraph) (hHori : H.IsOriented)
    {J : Digraph V} (hJ : J ≤ availSubdigraph F G H ord) :
    IsEscapeWay F (resolveClashes (orientByDegeneracy F H ord) J) := by
  set G'' := orientByDegeneracy F H ord
  have hG''F : G'' ≤ F.toDigraph := orientByDegeneracy_le_toDigraph hHF
  have hJG'' : J ≤ G'' := hJ.trans (availSubdigraph_le_orientByDegeneracy F G H ord)
  have hDleJ : resolveClashes G'' J ≤ J := resolveClashes_le G'' J
  rw [isEscapeWay_iff]
  refine ⟨(hDleJ.trans hJG'').trans hG''F,
    (isOriented_orientByDegeneracy hHori).anti (hDleJ.trans hJG''), ?_, ?_⟩
  · intro v x hx y hy
    exact hx.2.1 hx.1 hy.1
  · intro x y hx hy hFxy
    rcases mem_vIn_iff.mp hx with ⟨a, hax⟩
    rcases mem_vIn_iff.mp hy with ⟨b, hby⟩
    rcases orientByDegeneracy_adj_or_symm (ord := ord) (H := H) hFxy with hxy | hyx
    · by_cases hJxy : J.Adj x y
      · have hxb : x = b := hby.2.1 hJxy hby.1
        exact Or.inl (hxb ▸ hby)
      · exact False.elim (hby.2.2 x hxy hJxy ⟨a, hax.1⟩)
    · by_cases hJyx : J.Adj y x
      · have hya : y = a := hax.2.1 hJyx hax.1
        exact Or.inr (hya ▸ hax)
      · exact False.elim (hax.2.2 y hyx hJyx ⟨b, hby.1⟩)

/-- `resolveClashes` applied to any $J \le G'$ is contained in $G.\mathrm{toDigraph}$. -/
theorem resolveClashes_le_toDigraph {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} {J : Digraph V} (hJ : J ≤ availSubdigraph F G H ord) :
    resolveClashes (orientByDegeneracy F H ord) J ≤ G.toDigraph :=
  (resolveClashes_le _ J).trans (hJ.trans (availSubdigraph_le_toDigraph F G H ord))

/-- `resolveClashes` applied to any $J \le G'$ agrees with $H$. -/
theorem agreesWith_resolveClashes {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} {J : Digraph V} (hJ : J ≤ availSubdigraph F G H ord) :
    AgreesWith (resolveClashes (orientByDegeneracy F H ord) J) H := by
  rw [agreesWith_iff]
  refine ⟨fun x hxH hxD ↦ ?_, fun x y hHxy hDyx ↦ ?_⟩
  · rcases mem_vIn_iff.mp hxH with ⟨y, hHyx⟩
    rcases mem_vIn_iff.mp hxD with ⟨v, hDvx⟩
    have hvx : (availSubdigraph F G H ord).Adj v x := hJ hDvx.1
    have hno := (mem_availNeighbors_iff.mp (mem_availNeighborsIn_iff.mp hvx.2).1).2.1
    have hyv : y = v := by
      by_contra hne
      exact hno y hne hHyx
    ext z
    constructor
    · intro hHzx
      have hzv : z = v := by
        by_contra hne
        exact hno z hne hHzx
      exact hzv ▸ hDvx
    · intro hDzx
      have hzv : z = v := hDvx.2.1 hDzx.1 hDvx.1
      exact hzv ▸ (hyv ▸ hHyx)
  · have hG'yx : (availSubdigraph F G H ord).Adj y x := hJ hDyx.1
    exact (mem_availNeighbors_iff.mp (mem_availNeighborsIn_iff.mp hG'yx.2).1).2.2 hHxy

/-- The random subdigraph of $G'$ selected by a Boolean configuration $\omega : V \times V \to
\mathrm{Bool}$. -/
def randomSubdigraph (G' : Digraph V) (ω : V × V → Bool) : Digraph V where
  Adj x y := G'.Adj x y ∧ ω (x, y) = true

/-- Definitional unfolding of `randomSubdigraph`. -/
lemma randomSubdigraph_def (G' : Digraph V) (ω : V × V → Bool) :
    randomSubdigraph G' ω = ⟨fun x y ↦ G'.Adj x y ∧ ω (x, y) = true⟩ := by rfl

/-- Adjacency characterization of `randomSubdigraph`. -/
@[simp]
theorem randomSubdigraph_adj {G' : Digraph V} {ω : V × V → Bool} {x y : V} :
    (randomSubdigraph G' ω).Adj x y ↔ G'.Adj x y ∧ ω (x, y) = true := by rfl

/-- `randomSubdigraph G' ω` is always a subdigraph of `G'`. -/
theorem randomSubdigraph_le (G' : Digraph V) (ω : V × V → Bool) :
    randomSubdigraph G' ω ≤ G' :=
  fun _ _ h ↦ h.1

private lemma ncard_earlier_le [Finite V] {n : ℕ} {F : SimpleGraph V}
    {ord : Fin n ≃ V} (hdeg : F.IsDegeneracyOrdering 3 ord) (u : V) :
    ({w : V | F.Adj w u ∧ ord.symm w < ord.symm u} : Set V).ncard ≤ 3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hle := (SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hdeg)
    (ord.symm u)
  set S : Finset V := Finset.univ.filter (fun w : V ↦ F.Adj w u ∧ ord.symm w < ord.symm u)
  have hS : ({w : V | F.Adj w u ∧ ord.symm w < ord.symm u} : Set V).ncard = S.card := by
    rw [← Set.ncard_coe_finset S]
    congr 1
    ext w
    simp [S]
  have hcard : S.card = (F.earlierNeighborFinset ord (ord.symm u)).card := by
    refine Finset.card_bij (fun w _ ↦ ord.symm w) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_earlierNeighborFinset]
      have hwu := (Finset.mem_filter.mp hw).2
      simpa [ord.apply_symm_apply] using And.intro hwu.2 hwu.1
    · intro w₁ _ w₂ _ h
      exact ord.symm.injective h
    · intro j hj
      rw [SimpleGraph.mem_earlierNeighborFinset] at hj
      refine ⟨ord j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ord.symm_apply_apply j⟩
      simpa [ord.symm_apply_apply, ord.apply_symm_apply] using And.intro hj.2 hj.1
  omega

private lemma ncard_inNeighbors_orientByDegeneracy_ne_le [Finite V] {n : ℕ}
    {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V}
    (hdeg : F.IsDegeneracyOrdering 3 ord) {v u : V}
    (hvu : (availSubdigraph F G H ord).Adj v u) :
    ({w : V | w ≠ v ∧ (orientByDegeneracy F H ord).Adj w u} : Set V).ncard ≤ 3 := by
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (ncard_earlier_le hdeg u)
  intro w hw
  have hno := (mem_availNeighbors_iff.mp (mem_availNeighborsIn_iff.mp hvu.2).1).2.1
  rcases hw with ⟨hne, hH | ⟨hF, _, hlt⟩⟩
  · exact False.elim (hno w hne hH)
  · exact ⟨hF, hlt⟩

private lemma ncard_inNeighbors_availSubdigraph_le [Finite V] {n : ℕ}
    {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V}
    (hdeg : F.IsDegeneracyOrdering 3 ord) (w : V) :
    ({w' : V | (availSubdigraph F G H ord).Adj w' w} : Set V).ncard ≤ 3 := by
  by_cases hH : ∃ y : V, H.Adj y w
  · rcases hH with ⟨y, hHyw⟩
    have hsub : {w' : V | (availSubdigraph F G H ord).Adj w' w} ⊆ ({y} : Set V) := by
      intro w' hw'
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hno := (mem_availNeighbors_iff.mp (mem_availNeighborsIn_iff.mp hw'.2).1).2.1
      exact hno y (Ne.symm hne) hHyw
    have h1 := Set.ncard_le_ncard hsub (Set.finite_singleton y)
    rw [Set.ncard_singleton] at h1
    omega
  · push Not at hH
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (ncard_earlier_le hdeg w)
    intro w' hw'
    rcases hw'.1 with hHw' | ⟨hF, _, hlt⟩
    · exact False.elim (hH w' hHw')
    · exact ⟨hF, hlt⟩

/-- Every vertex $v$ retains at least $|A_H^G(v)| - 3$ out-neighbours in `availSubdigraph`. -/
theorem availNeighborsIn_ncard_sub_three_le_outDegree_availSubdigraph [Fintype V] {n : ℕ}
    {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V}
    (hdeg : F.IsDegeneracyOrdering 3 ord) (v : V) :
    (availNeighborsIn F G H v).ncard - 3 ≤ (availSubdigraph F G H ord).outDegree v := by
  classical
  set A : Finset V := Finset.univ.filter (fun u : V ↦ u ∈ availNeighborsIn F G H v)
  set B : Finset V := Finset.univ.filter (fun u : V ↦ (availSubdigraph F G H ord).Adj v u)
  set E : Finset V := Finset.univ.filter (fun u : V ↦ F.Adj u v ∧ ord.symm u < ord.symm v)
  have hAcard : (availNeighborsIn F G H v).ncard = A.card := by
    rw [← Set.ncard_coe_finset A]
    congr 1
    ext u
    simp [A]
  have hBcard : (availSubdigraph F G H ord).outDegree v = B.card :=
    Digraph.outDegree_eq_card_filter (availSubdigraph F G H ord) v
  have hEcard : E.card ≤ 3 := by
    have h1 := ncard_earlier_le hdeg v
    have h2 : ({u : V | F.Adj u v ∧ ord.symm u < ord.symm v} : Set V).ncard = E.card := by
      rw [← Set.ncard_coe_finset E]
      congr 1
      ext u
      simp [E]
    omega
  have hsub : A ⊆ B ∪ E := by
    intro u hu
    have huA : u ∈ availNeighborsIn F G H v := (Finset.mem_filter.mp hu).2
    have hmem := mem_availNeighbors_iff.mp (mem_availNeighborsIn_iff.mp huA).1
    rw [Finset.mem_union]
    by_cases hHvu : H.Adj v u
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hHvu, huA⟩)
    · have hne : ord.symm v ≠ ord.symm u :=
        fun h ↦ F.ne_of_adj hmem.1 (ord.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr ⟨hmem.1, hmem.2.2, hlt⟩, huA⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1.symm, hgt⟩)
  have hcardA : A.card ≤ B.card + E.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le B E)
  rw [hAcard, hBcard]
  omega

end DeterministicConstruction

/-! ### 2. Forbidden Arcs and Claim 1 (`claim:expected_deg`) -/

section ExpectedDegree

variable {V : Type*}

/-- Sampling probability $p = 1 / 16$ for each arc of $G'$. -/
noncomputable def escapeProb : unitInterval :=
  ⟨1 / 16, by norm_num, by norm_num⟩

/-- Definitional unfolding of `escapeProb`. -/
lemma escapeProb_def : escapeProb = ⟨1 / 16, by norm_num, by norm_num⟩ := by rfl

/-- Real value of `escapeProb`. -/
@[simp]
theorem coe_escapeProb : (escapeProb : ℝ) = 1 / 16 := by rfl

private noncomputable def badArcs [Fintype V] {n : ℕ} (F G : SimpleGraph V) (H : Digraph V)
    (ord : Fin n ≃ V) (v u : V) : Finset (V × V) := by
  classical
  let G'' := orientByDegeneracy F H ord
  let G' := availSubdigraph F G H ord
  let W := Finset.univ.filter (fun w : V ↦ w ≠ v ∧ G''.Adj w u)
  exact (W.filter (fun w ↦ G'.Adj w u)).image (fun w ↦ (w, u)) ∪
    W.biUnion (fun w ↦ (Finset.univ.filter (fun w' : V ↦ G'.Adj w' w)).image (fun w' ↦ (w', w)))

private lemma mem_badArcs_iff [Fintype V] {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} {v u : V} {e : V × V} :
    e ∈ badArcs F G H ord v u ↔
      (e.2 = u ∧ e.1 ≠ v ∧ (orientByDegeneracy F H ord).Adj e.1 u ∧
        (availSubdigraph F G H ord).Adj e.1 u) ∨
      (e.2 ≠ v ∧ (orientByDegeneracy F H ord).Adj e.2 u ∧
        (availSubdigraph F G H ord).Adj e.1 e.2) := by
  classical
  rcases e with ⟨a, b⟩
  simp only [badArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion, Prod.mk.injEq]
  constructor
  · rintro (⟨w, ⟨⟨hne, hG''⟩, hG'⟩, rfl, rfl⟩ | ⟨w, ⟨hne, hG''⟩, w', hG', rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hne, hG'', hG'⟩
    · exact Or.inr ⟨hne, hG'', hG'⟩
  · rintro (⟨rfl, hne, hG'', hG'⟩ | ⟨hne, hG'', hG'⟩)
    · exact Or.inl ⟨a, ⟨⟨hne, hG''⟩, hG'⟩, rfl, rfl⟩
    · exact Or.inr ⟨b, ⟨hne, hG''⟩, a, hG', rfl, rfl⟩

private lemma notMem_badArcs_self [Fintype V] {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} (hHF : H ≤ F.toDigraph) (v u : V) :
    (v, u) ∉ badArcs F G H ord v u := by
  rw [mem_badArcs_iff]
  rintro (⟨_, hne, _, _⟩ | ⟨_, hG'', _⟩)
  · exact hne rfl
  · exact F.ne_of_adj (orientByDegeneracy_le_toDigraph hHF hG'') rfl

private lemma card_badArcs_le [Fintype V] {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} (hdeg : F.IsDegeneracyOrdering 3 ord) {v u : V}
    (hvu : (availSubdigraph F G H ord).Adj v u) :
    (badArcs F G H ord v u).card ≤ 12 := by
  classical
  set G'' := orientByDegeneracy F H ord
  set G' := availSubdigraph F G H ord
  set W := Finset.univ.filter (fun w : V ↦ w ≠ v ∧ G''.Adj w u)
  have hW : W.card ≤ 3 := by
    have h1 := ncard_inNeighbors_orientByDegeneracy_ne_le hdeg hvu
    have h2 : ({w : V | w ≠ v ∧ G''.Adj w u} : Set V).ncard = W.card := by
      rw [← Set.ncard_coe_finset W]
      congr 1
      ext w
      simp [W]
    rw [← h2]
    exact h1
  have h1 : ((W.filter (fun w ↦ G'.Adj w u)).image (fun w ↦ (w, u))).card ≤ 3 :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hW
  have h2 :
      (W.biUnion (fun w ↦
        (Finset.univ.filter (fun w' : V ↦ G'.Adj w' w)).image (fun w' ↦ (w', w)))).card ≤ 9 := by
    calc
      (W.biUnion (fun w ↦
        (Finset.univ.filter (fun w' : V ↦ G'.Adj w' w)).image (fun w' ↦ (w', w)))).card
        ≤ ∑ w ∈ W,
            ((Finset.univ.filter (fun w' : V ↦ G'.Adj w' w)).image (fun w' ↦ (w', w))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W, 3 := Finset.sum_le_sum fun w _ ↦ by
          refine Finset.card_image_le.trans ?_
          have hw1 := ncard_inNeighbors_availSubdigraph_le (G := G) (H := H) hdeg w
          have hw2 : ({w' : V | G'.Adj w' w} : Set V).ncard =
              (Finset.univ.filter (fun w' : V ↦ G'.Adj w' w)).card := by
            rw [← Set.ncard_coe_finset]
            congr 1
            ext w'
            simp
          rw [← hw2]
          exact hw1
      _ = W.card * 3 := by simp
      _ ≤ 3 * 3 := Nat.mul_le_mul_right 3 hW
      _ = 9 := by norm_num
  have hle : (badArcs F G H ord v u).card ≤
      ((W.filter (fun w ↦ G'.Adj w u)).image (fun w ↦ (w, u))).card +
      (W.biUnion (fun w ↦
        (Finset.univ.filter (fun w' : V ↦ G'.Adj w' w)).image (fun w' ↦ (w', w)))).card :=
    Finset.card_union_le _ _
  omega

private lemma resolveClashes_randomSubdigraph_adj_iff [Fintype V] {n : ℕ}
    {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V} {v u : V}
    (hvu : (availSubdigraph F G H ord).Adj v u) (ω : V × V → Bool) :
    (resolveClashes (orientByDegeneracy F H ord)
      (randomSubdigraph (availSubdigraph F G H ord) ω)).Adj v u ↔
      ω (v, u) = true ∧ ∀ e ∈ badArcs F G H ord v u, ω e = false := by
  set G'' := orientByDegeneracy F H ord
  set G' := availSubdigraph F G H ord
  constructor
  · rintro ⟨⟨_, hωvu⟩, hsub, hno⟩
    refine ⟨hωvu, fun e he ↦ ?_⟩
    rcases (mem_badArcs_iff.mp he) with ⟨rfl, hne, _, hG'⟩ | ⟨hne, hG'', hG'⟩
    · cases hval : ω (e.1, e.2)
      · rfl
      · exact False.elim (hne (hsub ⟨hG', hval⟩ ⟨hvu, hωvu⟩))
    · cases hval : ω (e.1, e.2)
      · rfl
      · have hnJ : ¬ (randomSubdigraph G' ω).Adj e.2 u := fun hJ ↦
          hne (hsub hJ ⟨hvu, hωvu⟩)
        exact False.elim (hno e.2 hG'' hnJ ⟨e.1, ⟨hG', hval⟩⟩)
  · rintro ⟨hωvu, hbad⟩
    refine ⟨⟨hvu, hωvu⟩, ?_, ?_⟩
    · intro x hx y hy
      have hxv : x = v := by
        by_contra hne
        have hmem : (x, u) ∈ badArcs F G H ord v u :=
          mem_badArcs_iff.mpr (Or.inl ⟨rfl, hne, hx.1.1, hx.1⟩)
        have hf := hbad (x, u) hmem
        rw [hx.2] at hf
        exact Bool.noConfusion hf
      have hyv : y = v := by
        by_contra hne
        have hmem : (y, u) ∈ badArcs F G H ord v u :=
          mem_badArcs_iff.mpr (Or.inl ⟨rfl, hne, hy.1.1, hy.1⟩)
        have hf := hbad (y, u) hmem
        rw [hy.2] at hf
        exact Bool.noConfusion hf
      exact hxv.trans hyv.symm
    · intro w hG''wu hnJwu ⟨w', hJw'w⟩
      have hne : w ≠ v := fun h ↦ hnJwu (h ▸ ⟨hvu, hωvu⟩)
      have hmem : (w', w) ∈ badArcs F G H ord v u :=
        mem_badArcs_iff.mpr (Or.inr ⟨hne, hG''wu, hJw'w.1⟩)
      have hf := hbad (w', w) hmem
      rw [hJw'w.2] at hf
      exact Bool.noConfusion hf

private lemma measureReal_true_and_forall_false {ι : Type*} [Finite ι]
    (p : unitInterval) (e₀ : ι) (B : Finset ι) (he₀ : e₀ ∉ B) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ω e₀ = true ∧ ∀ e ∈ B, ω e = false} =
      (p : ℝ) * (1 - (p : ℝ)) ^ B.card := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let ν : Measure Bool := bernoulliMeasure true false p
  let t : ι → Set Bool := fun e ↦
    if e = e₀ then {true} else if e ∈ B then {false} else Set.univ
  have hset : {ω : ι → Bool | ω e₀ = true ∧ ∀ e ∈ B, ω e = false} = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, t]
    constructor
    · rintro ⟨h1, h2⟩ e
      by_cases he1 : e = e₀
      · simp [he1, h1]
      · by_cases he2 : e ∈ B
        · simp [he1, he2, h2 e he2]
        · simp [he1, he2]
    · intro h
      refine ⟨by simpa using h e₀, fun e he ↦ ?_⟩
      have hne : e ≠ e₀ := fun h' ↦ he₀ (h' ▸ he)
      simpa [hne, he] using h e
  have hpi : bernoulliHomMeasure ι p = Measure.pi (fun _ : ι ↦ ν) := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
  have hmeas : bernoulliHomMeasure ι p (Set.univ.pi t) = ∏ e : ι, ν (t e) := by
    rw [hpi, Measure.pi_pi]
  have hν_true : (ν {true}).toReal = (p : ℝ) := by
    simp [ν]
  have hν_false : (ν {false}).toReal = 1 - (p : ℝ) := by
    simp [ν, unitInterval.coe_symm_eq]
  have hν_univ : (ν Set.univ).toReal = 1 := by simp [ν]
  rw [hset, measureReal_def, hmeas, ENNReal.toReal_prod]
  have hprod : (∏ e : ι, (ν (t e)).toReal) =
      ∏ e ∈ insert e₀ B, (ν (t e)).toReal := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    have h1 : e ≠ e₀ := fun h ↦ he (Finset.mem_insert.mpr (Or.inl h))
    have h2 : e ∉ B := fun h ↦ he (Finset.mem_insert.mpr (Or.inr h))
    have hte : t e = Set.univ := by simp [t, h1, h2]
    rw [hte, hν_univ]
  rw [hprod, Finset.prod_insert he₀]
  have hfirst : (ν (t e₀)).toReal = (p : ℝ) := by
    have hte : t e₀ = {true} := by simp [t]
    rw [hte, hν_true]
  have hrest : (∏ e ∈ B, (ν (t e)).toReal) = (1 - (p : ℝ)) ^ B.card := by
    calc
      ∏ e ∈ B, (ν (t e)).toReal = ∏ _e ∈ B, (1 - (p : ℝ)) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
        have hte : t e = {false} := by simp [t, hne, he]
        rw [hte, hν_false]
      _ = (1 - (p : ℝ)) ^ B.card := Finset.prod_const _
  rw [hfirst, hrest]

/-- Expected-degree lower bound: for every arc $(v, u)$ of $G'$, with sampling probability
$p = 1/16$, the probability that $(v, u)$ survives clash resolution in $\mathbf{D}$ is at least
$p (1 - p)^{12} \ge 1 / 35$. -/
theorem prob_resolveClashes_adj_ge [Finite V] {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} (hHF : H ≤ F.toDigraph) (hdeg : F.IsDegeneracyOrdering 3 ord)
    {v u : V} (hvu : (availSubdigraph F G H ord).Adj v u) :
    (1 / 35 : ℝ) ≤
      (bernoulliHomMeasure (V × V) escapeProb).real
        {ω : V × V → Bool |
          (resolveClashes (orientByDegeneracy F H ord)
            (randomSubdigraph (availSubdigraph F G H ord) ω)).Adj v u} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hset :
      {ω : V × V → Bool |
        (resolveClashes (orientByDegeneracy F H ord)
          (randomSubdigraph (availSubdigraph F G H ord) ω)).Adj v u} =
      {ω : V × V → Bool | ω (v, u) = true ∧ ∀ e ∈ badArcs F G H ord v u, ω e = false} := by
    ext ω
    exact resolveClashes_randomSubdigraph_adj_iff hvu ω
  rw [hset, measureReal_true_and_forall_false escapeProb (v, u) (badArcs F G H ord v u)
    (notMem_badArcs_self hHF v u)]
  have hcard : (badArcs F G H ord v u).card ≤ 12 := card_badArcs_le hdeg hvu
  have hpow : (1 - (escapeProb : ℝ)) ^ 12 ≤ (1 - (escapeProb : ℝ)) ^ (badArcs F G H ord v u).card :=
    pow_le_pow_of_le_one (by norm_num [coe_escapeProb]) (by norm_num [coe_escapeProb]) hcard
  have h1 : (escapeProb : ℝ) * (1 - (escapeProb : ℝ)) ^ 12 ≤
      (escapeProb : ℝ) * (1 - (escapeProb : ℝ)) ^ (badArcs F G H ord v u).card :=
    mul_le_mul_of_nonneg_left hpow (by norm_num [coe_escapeProb])
  have hnum : (1 / 35 : ℝ) ≤ (escapeProb : ℝ) * (1 - (escapeProb : ℝ)) ^ 12 := by
    simp only [coe_escapeProb]
    norm_num
  exact hnum.trans h1

end ExpectedDegree

/-! ### 3. Common Neighbourhood Bound and Claim 2 (`claim:independent_neighbours`) -/

section BoundedDifferences

variable {V : Type*}

private lemma ncard_commonNeighbors_le_six [Fintype V] {F : SimpleGraph V}
    (hmad : F.maxAverageDegree ≤ 3) {v w : V} (hvw : v ≠ w) :
    ({u : V | F.Adj v u ∧ F.Adj w u} : Set V).ncard ≤ 6 := by
  classical
  set U : Finset V := Finset.univ.filter (fun u : V ↦ F.Adj v u ∧ F.Adj w u)
  have hUeq : ({u : V | F.Adj v u ∧ F.Adj w u} : Set V).ncard = U.card := by
    rw [← Set.ncard_coe_finset U]
    congr 1
    ext u
    simp [U]
  set S : Finset V := insert v (insert w U)
  have hvU : v ∉ U := by simp [U]
  have hwU : w ∉ U := by simp [U]
  have hv_ins : v ∉ insert w U := by simp [hvw, hvU]
  have hScard : S.card = U.card + 2 := by
    rw [Finset.card_insert_of_notMem hv_ins, Finset.card_insert_of_notMem hwU]
  have hSne : S.Nonempty := ⟨v, Finset.mem_insert_self v _⟩
  have havg : F.inducedAverageDegree S ≤ 3 :=
    (F.inducedAverageDegree_le_maxAverageDegree hSne).trans hmad
  rw [SimpleGraph.inducedAverageDegree_def] at havg
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hsum_le : (∑ x ∈ S, ((S.filter (F.Adj x)).card : ℝ)) ≤ 3 * (S.card : ℝ) :=
    (div_le_iff₀ hSpos).mp havg
  have hv_deg : U.card ≤ (S.filter (F.Adj v)).card := by
    refine Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hu).2.1⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  have hw_deg : U.card ≤ (S.filter (F.Adj w)).card := by
    refine Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hu).2.2⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  have hu_deg : ∀ u ∈ U, 2 ≤ (S.filter (F.Adj u)).card := by
    intro u hu
    have hsub : ({v, w} : Finset V) ⊆ S.filter (F.Adj u) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_insert_self x _, (Finset.mem_filter.mp hu).2.1.symm⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self x _),
            (Finset.mem_filter.mp hu).2.2.symm⟩
    have hpair : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw
    exact hpair ▸ Finset.card_le_card hsub
  have hsum_ge : 4 * U.card ≤ ∑ x ∈ S, (S.filter (F.Adj x)).card := by
    rw [Finset.sum_insert hv_ins, Finset.sum_insert hwU]
    have hUsum : 2 * U.card ≤ ∑ u ∈ U, (S.filter (F.Adj u)).card := by
      calc
        2 * U.card = ∑ _u ∈ U, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ U, (S.filter (F.Adj u)).card := Finset.sum_le_sum hu_deg
    omega
  have hsum_ge_real : (4 * U.card : ℝ) ≤ ∑ x ∈ S, ((S.filter (F.Adj x)).card : ℝ) := by
    exact_mod_cast hsum_ge
  have hScard_real : (S.card : ℝ) = (U.card : ℝ) + 2 := by exact_mod_cast hScard
  have hUreal : (U.card : ℝ) ≤ 6 := by linarith
  have hUnat : U.card ≤ 6 := by exact_mod_cast hUreal
  omega

private noncomputable def arcSupport [Fintype V] {n : ℕ} (F G : SimpleGraph V) (H : Digraph V)
    (ord : Fin n ≃ V) (v : V) : Finset (V × V) := by
  classical
  exact (Finset.univ.filter (fun u : V ↦ (availSubdigraph F G H ord).Adj v u)).biUnion
    (fun u ↦ insert (v, u) (badArcs F G H ord v u))

private lemma outDegree_resolveClashes_eq_of_eq_on_arcSupport [Fintype V] {n : ℕ}
    {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V} {v : V} {ω ω' : V × V → Bool}
    (heq : ∀ e ∈ arcSupport F G H ord v, ω e = ω' e) :
    (resolveClashes (orientByDegeneracy F H ord)
      (randomSubdigraph (availSubdigraph F G H ord) ω)).outDegree v =
    (resolveClashes (orientByDegeneracy F H ord)
      (randomSubdigraph (availSubdigraph F G H ord) ω')).outDegree v := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hvu : (availSubdigraph F G H ord).Adj v u
  · rw [resolveClashes_randomSubdigraph_adj_iff hvu ω,
      resolveClashes_randomSubdigraph_adj_iff hvu ω']
    have hmem_self : (v, u) ∈ arcSupport F G H ord v := by
      simp only [arcSupport, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hvu, Finset.mem_insert_self _ _⟩
    have hmem_bad : ∀ e ∈ badArcs F G H ord v u, e ∈ arcSupport F G H ord v := by
      intro e he
      simp only [arcSupport, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hvu, Finset.mem_insert_of_mem he⟩
    rw [heq (v, u) hmem_self]
    exact and_congr_right fun _ ↦
      forall₂_congr fun e he ↦ by rw [heq e (hmem_bad e he)]
  · constructor <;> intro h <;> exact False.elim (hvu h.1.1)

private lemma card_arcSupport_le [Fintype V] {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} (hdeg : F.IsDegeneracyOrdering 3 ord) (v : V) :
    (arcSupport F G H ord v).card ≤ 13 * (availNeighborsIn F G H v).ncard := by
  classical
  set outG' := Finset.univ.filter (fun u : V ↦ (availSubdigraph F G H ord).Adj v u)
  set A := Finset.univ.filter (fun u : V ↦ u ∈ availNeighborsIn F G H v)
  have hAcard : (availNeighborsIn F G H v).ncard = A.card := by
    rw [← Set.ncard_coe_finset A]
    congr 1
    ext u
    simp [A]
  have hout_le : outG'.card ≤ A.card := by
    refine Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
  calc
    (arcSupport F G H ord v).card
      ≤ ∑ u ∈ outG', (insert (v, u) (badArcs F G H ord v u)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ outG', 13 := Finset.sum_le_sum fun u hu ↦ by
        have hbad := card_badArcs_le hdeg (Finset.mem_filter.mp hu).2
        have hins := Finset.card_insert_le (v, u) (badArcs F G H ord v u)
        omega
    _ = outG'.card * 13 := by simp
    _ = 13 * outG'.card := mul_comm _ _
    _ ≤ 13 * A.card := Nat.mul_le_mul_left 13 hout_le
    _ = 13 * (availNeighborsIn F G H v).ncard := by rw [hAcard]

private lemma card_arcSupport_pos [Fintype V] {n : ℕ} {F G : SimpleGraph V} {H : Digraph V}
    {ord : Fin n ≃ V} (hdeg : F.IsDegeneracyOrdering 3 ord) {v : V}
    (hA : 4 ≤ (availNeighborsIn F G H v).ncard) :
    0 < (arcSupport F G H ord v).card := by
  classical
  have hout : 0 < (availSubdigraph F G H ord).outDegree v := by
    have h := availNeighborsIn_ncard_sub_three_le_outDegree_availSubdigraph (G := G) (H := H) hdeg v
    omega
  rcases Digraph.outDegree_pos_iff.mp hout with ⟨u, hvu⟩
  refine Finset.card_pos.mpr ⟨(v, u), ?_⟩
  simp only [arcSupport, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨u, hvu, Finset.mem_insert_self _ _⟩

/-- Bounded-differences Lipschitz property: changing the outcome of a single arc coordinate $e$
affects at most $8$ (in fact at most $7$) out-neighbours of $v$ in $\mathbf{D}$. -/
theorem abs_outDegree_resolveClashes_sub_le [Fintype V] {n : ℕ} {F G : SimpleGraph V}
    {H : Digraph V} {ord : Fin n ≃ V} (hHF : H ≤ F.toDigraph)
    (hmad : F.maxAverageDegree ≤ 3) (v : V) (e : V × V) (ω ω' : V × V → Bool)
    (hagree : ∀ e', e' ≠ e → ω e' = ω' e') :
    |((resolveClashes (orientByDegeneracy F H ord)
        (randomSubdigraph (availSubdigraph F G H ord) ω)).outDegree v : ℝ) -
      ((resolveClashes (orientByDegeneracy F H ord)
        (randomSubdigraph (availSubdigraph F G H ord) ω')).outDegree v : ℝ)| ≤ 8 := by
  classical
  set G'' := orientByDegeneracy F H ord
  set G' := availSubdigraph F G H ord
  set D₁ := resolveClashes G'' (randomSubdigraph G' ω)
  set D₂ := resolveClashes G'' (randomSubdigraph G' ω')
  set S₁ : Finset V := Finset.univ.filter (fun u : V ↦ D₁.Adj v u)
  set S₂ : Finset V := Finset.univ.filter (fun u : V ↦ D₂.Adj v u)
  rcases e with ⟨q, w⟩
  have hdiff_sub : ∀ (A B : Digraph V) (f₁ f₂ : V × V → Bool),
      A = resolveClashes G'' (randomSubdigraph G' f₁) →
      B = resolveClashes G'' (randomSubdigraph G' f₂) →
      (∀ e', e' ≠ (q, w) → f₁ e' = f₂ e') →
      ∀ u : V, A.Adj v u → ¬ B.Adj v u → u = w ∨ (w ≠ v ∧ F.Adj v u ∧ F.Adj w u) := by
    intro A B f₁ f₂ hA hB hf u hAu hnotBu
    subst hA; subst hB
    have hvu : G'.Adj v u := hAu.1.1
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨huw, hne_or⟩
    have hneq_self : (v, u) ≠ (q, w) := fun h ↦ huw (Prod.mk.inj h).2
    have hneq_bad : ∀ e' ∈ badArcs F G H ord v u, e' ≠ (q, w) := by
      intro e' he' hEq
      subst hEq
      rcases mem_badArcs_iff.mp he' with ⟨rfl, _, _, _⟩ | ⟨hwne, hG''wu, _⟩
      · exact huw rfl
      · exact hne_or hwne (orientByDegeneracy_le_toDigraph hHF hvu.1)
          (orientByDegeneracy_le_toDigraph hHF hG''wu)
    rw [resolveClashes_randomSubdigraph_adj_iff hvu f₁] at hAu
    rw [resolveClashes_randomSubdigraph_adj_iff hvu f₂] at hnotBu
    refine hnotBu ⟨by rw [← hf (v, u) hneq_self]; exact hAu.1, fun e' he' ↦ ?_⟩
    rw [← hf e' (hneq_bad e' he')]
    exact hAu.2 e' he'
  set T : Finset V := insert w (Finset.univ.filter (fun u : V ↦ w ≠ v ∧ F.Adj v u ∧ F.Adj w u))
  have hTcard : T.card ≤ 7 := by
    by_cases hwv : w = v
    · have hemp : Finset.univ.filter (fun u : V ↦ w ≠ v ∧ F.Adj v u ∧ F.Adj w u) = ∅ := by
        ext u; simp [hwv]
      simp [T, hemp]
    · set C : Finset V := Finset.univ.filter (fun u : V ↦ F.Adj v u ∧ F.Adj w u)
      have hsub :
          Finset.univ.filter (fun u : V ↦ w ≠ v ∧ F.Adj v u ∧ F.Adj w u) ⊆ C := by
        intro u hu
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
      have hCcard : C.card ≤ 6 := by
        have h1 := ncard_commonNeighbors_le_six hmad (Ne.symm hwv)
        have h2 : ({u : V | F.Adj v u ∧ F.Adj w u} : Set V).ncard = C.card := by
          rw [← Set.ncard_coe_finset C]
          congr 1
          ext u
          simp [C]
        omega
      have hcomm := (Finset.card_le_card hsub).trans hCcard
      have hins := Finset.card_insert_le w
        (Finset.univ.filter (fun u : V ↦ w ≠ v ∧ F.Adj v u ∧ F.Adj w u))
      dsimp only [T]
      omega
  have hS₁_sub : S₁ ⊆ S₂ ∪ T := by
    intro u hu
    by_cases hu2 : u ∈ S₂
    · exact Finset.mem_union_left T hu2
    · refine Finset.mem_union_right S₂ ?_
      have h1 : D₁.Adj v u := (Finset.mem_filter.mp hu).2
      have h2 : ¬ D₂.Adj v u := fun h ↦ hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases hdiff_sub D₁ D₂ ω ω' rfl rfl hagree u h1 h2 with rfl | hcomm
      · exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomm⟩)
  have hS₂_sub : S₂ ⊆ S₁ ∪ T := by
    intro u hu
    by_cases hu1 : u ∈ S₁
    · exact Finset.mem_union_left T hu1
    · refine Finset.mem_union_right S₁ ?_
      have h2 : D₂.Adj v u := (Finset.mem_filter.mp hu).2
      have h1 : ¬ D₁.Adj v u := fun h ↦ hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hagree' : ∀ e', e' ≠ (q, w) → ω' e' = ω e' := fun e' he' ↦ (hagree e' he').symm
      rcases hdiff_sub D₂ D₁ ω' ω rfl rfl hagree' u h2 h1 with rfl | hcomm
      · exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomm⟩)
  have hle1 : S₁.card ≤ S₂.card + T.card :=
    (Finset.card_le_card hS₁_sub).trans (Finset.card_union_le S₂ T)
  have hle2 : S₂.card ≤ S₁.card + T.card :=
    (Finset.card_le_card hS₂_sub).trans (Finset.card_union_le S₁ T)
  rw [Digraph.outDegree_eq_card_filter D₁ v, Digraph.outDegree_eq_card_filter D₂ v]
  have h1r : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hle1
  have h2r : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hle2
  have hTr : (T.card : ℝ) ≤ 7 := by exact_mod_cast hTcard
  rw [abs_le]
  constructor <;> linarith

end BoundedDifferences

/-! ### 4. McDiarmid Concentration — Claim 3 (`claim:degree_concentration`) -/

section DegreeConcentration

variable {V : Type*}

private lemma integral_finset_sum_of_finite {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → Ω → ℝ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma integral_outDegree_resolveClashes_ge [Fintype V] {n : ℕ}
    {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V}
    (hHF : H ≤ F.toDigraph) (hdeg : F.IsDegeneracyOrdering 3 ord) (v : V) :
    (((availNeighborsIn F G H v).ncard : ℝ) - 3) / 35 ≤
      ∫ ω, ((resolveClashes (orientByDegeneracy F H ord)
        (randomSubdigraph (availSubdigraph F G H ord) ω)).outDegree v : ℝ)
        ∂bernoulliHomMeasure (V × V) escapeProb := by
  classical
  set P := bernoulliHomMeasure (V × V) escapeProb
  set G'' := orientByDegeneracy F H ord
  set G' := availSubdigraph F G H ord
  set outG' : Finset V := Finset.univ.filter (fun u : V ↦ G'.Adj v u)
  have hfun :
      (fun ω : V × V → Bool ↦ ((resolveClashes G'' (randomSubdigraph G' ω)).outDegree v : ℝ)) =
      fun ω ↦ ∑ u ∈ outG',
        ({ω' : V × V → Bool | (resolveClashes G'' (randomSubdigraph G' ω')).Adj v u}.indicator
          (1 : (V × V → Bool) → ℝ) ω) := by
    funext ω
    rw [Digraph.outDegree_eq_card_filter]
    have hsub :
        Finset.univ.filter (fun u : V ↦ (resolveClashes G'' (randomSubdigraph G' ω)).Adj v u) =
        outG'.filter (fun u : V ↦ (resolveClashes G'' (randomSubdigraph G' ω)).Adj v u) := by
      ext u
      simp only [outG', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h.1.1, h⟩, fun h ↦ h.2⟩
    rw [hsub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : (resolveClashes G'' (randomSubdigraph G' ω)).Adj v u
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply, Nat.cast_one]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, Nat.cast_zero]
  rw [hfun, integral_finset_sum_of_finite P outG']
  have hterm : ∀ u ∈ outG',
      (1 / 35 : ℝ) ≤
        ∫ ω, {ω' : V × V → Bool | (resolveClashes G'' (randomSubdigraph G' ω')).Adj v u}.indicator
          (1 : (V × V → Bool) → ℝ) ω ∂P := by
    intro u hu
    have hmeas : MeasurableSet
        {ω' : V × V → Bool | (resolveClashes G'' (randomSubdigraph G' ω')).Adj v u} := by
      rw [measurableSpace_pi_bool_eq_top]
      trivial
    rw [integral_indicator_one hmeas]
    exact prob_resolveClashes_adj_ge hHF hdeg (Finset.mem_filter.mp hu).2
  have hsum : (outG'.card : ℝ) / 35 ≤
      ∑ u ∈ outG',
        ∫ ω, {ω' : V × V → Bool | (resolveClashes G'' (randomSubdigraph G' ω')).Adj v u}.indicator
          (1 : (V × V → Bool) → ℝ) ω ∂P := by
    calc
      (outG'.card : ℝ) / 35 = ∑ _u ∈ outG', (1 / 35 : ℝ) := by
        simp [div_eq_mul_inv]
      _ ≤ ∑ u ∈ outG',
            ∫ ω,
              {ω' : V × V → Bool |
                (resolveClashes G'' (randomSubdigraph G' ω')).Adj v u}.indicator
                (1 : (V × V → Bool) → ℝ) ω ∂P := Finset.sum_le_sum hterm
  have hout_ge : ((availNeighborsIn F G H v).ncard : ℝ) - 3 ≤ (outG'.card : ℝ) := by
    have hnat : (availNeighborsIn F G H v).ncard - 3 ≤ outG'.card := by
      have h := availNeighborsIn_ncard_sub_three_le_outDegree_availSubdigraph (G := G) (H := H)
        hdeg v
      rw [Digraph.outDegree_eq_card_filter] at h
      exact h
    have hnat' : (availNeighborsIn F G H v).ncard ≤ outG'.card + 3 := by omega
    have hreal : ((availNeighborsIn F G H v).ncard : ℝ) ≤ (outG'.card : ℝ) + 3 := by
      exact_mod_cast hnat'
    linarith
  exact (div_le_div_of_nonneg_right hout_ge (by norm_num)).trans hsum

/-- Out-degree concentration via McDiarmid's inequality: for every vertex $v$ with
$|A_H^G(v)| \ge 100$, the out-degree of $v$ in $\mathbf{D}$ concentrates exponentially below
$(|A_H^G(v)| - 3) / 70$. -/
theorem measureReal_outDegree_resolveClashes_lt_le [Fintype V] {n : ℕ}
    {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V}
    (hHF : H ≤ F.toDigraph) (hmad : F.maxAverageDegree ≤ 3)
    (hdeg : F.IsDegeneracyOrdering 3 ord) {v : V}
    (hA : 100 ≤ (availNeighborsIn F G H v).ncard) :
    (bernoulliHomMeasure (V × V) escapeProb).real
      {ω : V × V → Bool |
        ((resolveClashes (orientByDegeneracy F H ord)
          (randomSubdigraph (availSubdigraph F G H ord) ω)).outDegree v : ℝ) <
        (((availNeighborsIn F G H v).ncard : ℝ) - 3) / 70} ≤
      Real.exp (- (((availNeighborsIn F G H v).ncard : ℝ) - 3) ^ 2 /
        (2038400 * ((availNeighborsIn F G H v).ncard : ℝ))) := by
  classical
  set P := bernoulliHomMeasure (V × V) escapeProb
  set μ : V × V → Measure Bool := fun _ ↦ bernoulliMeasure true false escapeProb
  have hPpi : P = Measure.pi μ := by
    rw [show P = bernoulliHomMeasure (V × V) escapeProb from rfl,
      bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
  set f : (V × V → Bool) → ℝ := fun ω ↦
    ((resolveClashes (orientByDegeneracy F H ord)
      (randomSubdigraph (availSubdigraph F G H ord) ω)).outDegree v : ℝ)
  set S := arcSupport F G H ord v
  set c : V × V → ℝ := fun e ↦ if e ∈ S then 8 else 0
  have hf_meas : Measurable f := by
    intro t _
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  have hbd : HasBoundedDifferences f c := by
    rw [hasBoundedDifferences_iff]
    intro e ω ω' hagree
    by_cases he : e ∈ S
    · simp only [c, he, ↓reduceIte]
      exact abs_outDegree_resolveClashes_sub_le hHF hmad v e ω ω' hagree
    · simp only [c, he, ↓reduceIte]
      have heq : f ω = f ω' := by
        dsimp only [f]
        congr 1
        exact outDegree_resolveClashes_eq_of_eq_on_arcSupport fun e' he' ↦
          hagree e' (fun h ↦ he (h ▸ he'))
      rw [heq, sub_self, abs_zero]
  set A : ℝ := ((availNeighborsIn F G H v).ncard : ℝ)
  have hA100 : (100 : ℝ) ≤ A := by
    dsimp only [A]
    exact_mod_cast hA
  set ε : ℝ := (A - 3) / 70
  have hε : 0 ≤ ε := by dsimp only [ε]; linarith
  have hmean : 2 * ε ≤ ∫ ω, f ω ∂Measure.pi μ := by
    rw [← hPpi]
    have h := integral_outDegree_resolveClashes_ge (G := G) hHF hdeg v
    have h2ε : 2 * ε = (A - 3) / 35 := by dsimp only [ε]; ring
    rw [h2ε]
    exact h
  have hsub : {ω : V × V → Bool | f ω < ε} ⊆
      {ω : V × V → Bool | f ω - ∫ y, f y ∂Measure.pi μ ≤ -ε} := by
    intro ω hω
    change f ω - ∫ y, f y ∂Measure.pi μ ≤ -ε
    change f ω < ε at hω
    linarith
  have htail := hbd.measureReal_sub_integral_le_neg_le μ hf_meas hε
  have hmono : P.real {ω : V × V → Bool | f ω < ε} ≤
      (Measure.pi μ).real {ω : V × V → Bool | f ω - ∫ y, f y ∂Measure.pi μ ≤ -ε} := by
    rw [hPpi]
    exact measureReal_mono hsub
  have hsum_eq : ∑ e : V × V, c e ^ 2 = 64 * (S.card : ℝ) := by
    have h1 : ∀ e : V × V, c e ^ 2 = if e ∈ S then (64 : ℝ) else 0 := by
      intro e
      by_cases he : e ∈ S
      · simp [c, he]; norm_num
      · simp [c, he]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSpos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (card_arcSupport_pos hdeg (by omega))
  have hSle : (S.card : ℝ) ≤ 13 * A := by
    dsimp only [S, A]
    exact_mod_cast card_arcSupport_le hdeg v
  have hsum_pos : 0 < ∑ e : V × V, c e ^ 2 := by
    rw [hsum_eq]; positivity
  have hsum_le : ∑ e : V × V, c e ^ 2 ≤ 832 * A := by
    rw [hsum_eq]; linarith
  have hexp_le :
      -2 * ε ^ 2 / (∑ e : V × V, c e ^ 2) ≤ -(A - 3) ^ 2 / (2038400 * A) := by
    have hnum_nonneg : 0 ≤ 2 * ε ^ 2 := by positivity
    have hdiv : 2 * ε ^ 2 / (832 * A) ≤ 2 * ε ^ 2 / (∑ e : V × V, c e ^ 2) :=
      div_le_div_of_nonneg_left hnum_nonneg hsum_pos hsum_le
    have hEq : 2 * ε ^ 2 / (832 * A) = (A - 3) ^ 2 / (2038400 * A) := by
      dsimp only [ε]
      have hAne : A ≠ 0 := by linarith
      field_simp [hAne]
      ring
    have hneg : -(2 * ε ^ 2 / (∑ e : V × V, c e ^ 2)) ≤ -(2 * ε ^ 2 / (832 * A)) :=
      neg_le_neg hdiv
    rw [hEq] at hneg
    simpa only [neg_div, neg_mul] using hneg
  exact (hmono.trans htail).trans (Real.exp_le_exp.mpr hexp_le)

end DegreeConcentration

/-! ### 5. Lovász Local Lemma Assembly, Main Results, and $\Delta = 1$ Counterexamples -/

section MainResults

variable {V : Type*}

private lemma measurableSet_blockSigma_of_dependsOn {ι : Type*}
    (S : Finset ι) {A : Set (ι → Bool)}
    (hA : ∀ ω ω' : ι → Bool, (∀ e ∈ S, ω e = ω' e) → (ω ∈ A ↔ ω' ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : ι → Bool) ↦ ω e) (S : Set ι)] A := by
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  refine ⟨(fun ω : ι → Bool ↦ S.restrict ω) '' A, ?_, ?_⟩
  · rw [measurableSpace_pi_bool_eq_top]
    trivial
  · ext ω
    constructor
    · rintro ⟨ω', hω', hEq⟩
      refine (hA ω ω' fun e he ↦ ?_).mpr hω'
      exact (congrFun hEq ⟨e, he⟩).symm
    · intro hω
      exact ⟨ω, hω, rfl⟩

private def WithinTwoSteps (F : SimpleGraph V) (v w : V) : Prop :=
  F.Adj v w ∨ ∃ u : V, F.Adj v u ∧ F.Adj u w

private lemma withinTwoSteps_symm {F : SimpleGraph V} {v w : V}
    (h : WithinTwoSteps F v w) : WithinTwoSteps F w v := by
  rcases h with hvw | ⟨u, hvu, huw⟩
  · exact Or.inl hvw.symm
  · exact Or.inr ⟨u, huw.symm, hvu.symm⟩

private lemma withinTwoSteps_of_mem_arcSupport [Fintype V] {n : ℕ}
    {F G : SimpleGraph V} {H : Digraph V} {ord : Fin n ≃ V}
    (hHF : H ≤ F.toDigraph) {v : V} {e : V × V}
    (he : e ∈ arcSupport F G H ord v) :
    WithinTwoSteps F v e.2 := by
  classical
  simp only [arcSupport, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert] at he
  rcases he with ⟨u, hvu, rfl | hbad⟩
  · exact Or.inl (orientByDegeneracy_le_toDigraph hHF hvu.1)
  · rcases mem_badArcs_iff.mp hbad with ⟨h2, _, _, _⟩ | ⟨_, hG''wu, _⟩
    · rw [h2]
      exact Or.inl (orientByDegeneracy_le_toDigraph hHF hvu.1)
    · exact Or.inr ⟨u, orientByDegeneracy_le_toDigraph hHF hvu.1,
        (orientByDegeneracy_le_toDigraph hHF hG''wu).symm⟩

private def ballTwo [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (v : V) : Finset V :=
  F.neighborFinset v ∪ (F.neighborFinset v).biUnion (fun u ↦ F.neighborFinset u)

private lemma mem_ballTwo_of_withinTwoSteps [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {v w : V} (h : WithinTwoSteps F v w) : w ∈ ballTwo F v := by
  simp only [ballTwo, Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
  exact h

private lemma card_ballTwo_le [Fintype V] [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : ∀ v : V, F.degree v ≤ Δ) (v : V) :
    (ballTwo F v).card ≤ Δ + Δ ^ 2 := by
  have h1 : (F.neighborFinset v).card ≤ Δ := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hΔ v
  have h2 : ((F.neighborFinset v).biUnion (fun u ↦ F.neighborFinset u)).card ≤ Δ ^ 2 := by
    calc
      ((F.neighborFinset v).biUnion (fun u ↦ F.neighborFinset u)).card
        ≤ ∑ u ∈ F.neighborFinset v, (F.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ F.neighborFinset v, Δ := Finset.sum_le_sum fun u _ ↦ by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using hΔ u
      _ = (F.neighborFinset v).card * Δ := by simp
      _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ h1
      _ = Δ ^ 2 := by ring
  have hu : (ballTwo F v).card ≤ (F.neighborFinset v).card +
      ((F.neighborFinset v).biUnion (fun u ↦ F.neighborFinset u)).card :=
    Finset.card_union_le _ _
  omega

private lemma card_biUnion_ballTwo_le [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {Δ : ℕ} (hΔ : ∀ v : V, F.degree v ≤ Δ) (v : V) :
    ((ballTwo F v).biUnion (fun w ↦ ballTwo F w)).card ≤ (Δ + Δ ^ 2) ^ 2 := by
  calc
    ((ballTwo F v).biUnion (fun w ↦ ballTwo F w)).card
      ≤ ∑ w ∈ ballTwo F v, (ballTwo F w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ ballTwo F v, (Δ + Δ ^ 2) := Finset.sum_le_sum fun w _ ↦ card_ballTwo_le hΔ w
    _ = (ballTwo F v).card * (Δ + Δ ^ 2) := by simp
    _ ≤ (Δ + Δ ^ 2) * (Δ + Δ ^ 2) := Nat.mul_le_mul_right _ (card_ballTwo_le hΔ v)
    _ = (Δ + Δ ^ 2) ^ 2 := by ring

private lemma availNeighborsIn_ncard_le_degree [Fintype V] {F G : SimpleGraph V}
    [DecidableRel F.Adj] {H : Digraph V} (hGF : G ≤ F) (v : V) :
    (availNeighborsIn F G H v).ncard ≤ F.degree v := by
  have hsub : availNeighborsIn F G H v ⊆ F.neighborSet v :=
    fun _ hu ↦ hGF (mem_availNeighborsIn_iff.mp hu).2
  calc
    (availNeighborsIn F G H v).ncard ≤ (F.neighborSet v).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = F.degree v := SimpleGraph.ncard_neighborSet F v

/-- Sharp quantitative probabilistic escape-way theorem combining the strong linear lower bound
$\deg^+_D(v) \ge |A_H^G(v)| / 100$ above threshold $5 \cdot 10^7 \log(\max(\Delta, 1)) + 100$
(unconditional for all $\Delta$) with the paper's Lemma `lem: ISM` bound
$\deg^+_D(v) \ge |A_H^G(v)| / 10^7 - 5 \log \Delta$ for all $\Delta \ne 1$. -/
theorem exists_escapeWay_agreesWith_sharp [Fintype V] {F G : SimpleGraph V} [DecidableRel F.Adj]
    {H : Digraph V} {Δ : ℕ} (hGF : G ≤ F) (hHF : H ≤ F.toDigraph) (hHori : H.IsOriented)
    (hΔ : ∀ v : V, F.degree v ≤ Δ) (hmad : F.maxAverageDegree ≤ 3) :
    ∃ D : Digraph V,
      IsEscapeWay F D ∧
      D ≤ G.toDigraph ∧
      AgreesWith D H ∧
      (∀ v : V,
        5 * 10 ^ 7 * Real.log (max (Δ : ℝ) 1) + 100 ≤ ((availNeighborsIn F G H v).ncard : ℝ) →
          ((availNeighborsIn F G H v).ncard : ℝ) / 100 ≤ (D.outDegree v : ℝ)) ∧
      (Δ ≠ 1 → ∀ v : V,
        ((availNeighborsIn F G H v).ncard : ℝ) / 10 ^ 7 - 5 * Real.log (Δ : ℝ) ≤
          (D.outDegree v : ℝ)) := by
  classical
  by_cases hΔ2 : 2 ≤ Δ
  · obtain ⟨ord, hdeg⟩ := (SimpleGraph.isDegenerate_of_maxAverageDegree_le hmad)
    set G'' := orientByDegeneracy F H ord
    set G' := availSubdigraph F G H ord
    set P := bernoulliHomMeasure (V × V) escapeProb
    set J : Finset V := Finset.univ.filter fun v : V ↦
      5 * 10 ^ 7 * Real.log (Δ : ℝ) ≤ ((availNeighborsIn F G H v).ncard : ℝ)
    set B : V → Set (V × V → Bool) := fun v ↦
      {ω : V × V → Bool |
        ((resolveClashes G'' (randomSubdigraph G' ω)).outDegree v : ℝ) <
          (((availNeighborsIn F G H v).ncard : ℝ) - 3) / 70}
    set depD : Digraph V := ⟨fun v₁ v₂ ↦ ∃ w : V, WithinTwoSteps F v₁ w ∧ WithinTwoSteps F v₂ w⟩
    have hΔ_real : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
    have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlogΔ : (0.69 : ℝ) < Real.log (Δ : ℝ) :=
      lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hΔ_real)
    have hdep : IsEventDependencyDigraph depD B P := by
      refine isEventDependencyDigraph_of_blockSigma
        (Ξ := fun e (ω : V × V → Bool) ↦ ω e)
        (fun e ↦ measurable_pi_apply e)
        (by rw [show P = bernoulliHomMeasure (V × V) escapeProb from rfl,
          bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _)
        (fun v ↦ (arcSupport F G H ord v : Set (V × V))) ?_ ?_
      · intro v
        refine measurableSet_blockSigma_of_dependsOn (arcSupport F G H ord v) fun ω ω' heq ↦ ?_
        have hdeg_eq := outDegree_resolveClashes_eq_of_eq_on_arcSupport heq
        simp only [B, Set.mem_ofPred_eq, G'', G', hdeg_eq]
      · intro v₁ v₂ _ hnd
        rw [Set.not_disjoint_iff] at hnd
        rcases hnd with ⟨e, he1, he2⟩
        exact ⟨e.2, withinTwoSteps_of_mem_arcSupport hHF he1,
          withinTwoSteps_of_mem_arcSupport hHF he2⟩
    set pBad : ℝ := ((Δ : ℝ) ^ (20 : ℕ))⁻¹
    have hp : ∀ v ∈ J, P.real (B v) ≤ pBad := by
      intro v hv
      have hvJ : 5 * 10 ^ 7 * Real.log (Δ : ℝ) ≤ ((availNeighborsIn F G H v).ncard : ℝ) :=
        (Finset.mem_filter.mp hv).2
      have hA_real : (100 : ℝ) ≤ ((availNeighborsIn F G H v).ncard : ℝ) := by linarith
      have hA_nat : 100 ≤ (availNeighborsIn F G H v).ncard := by exact_mod_cast hA_real
      have hconc := measureReal_outDegree_resolveClashes_lt_le hHF hmad hdeg hA_nat
      set A : ℝ := ((availNeighborsIn F G H v).ncard : ℝ)
      have hApos : 0 < A := by linarith
      have hexp1 : -(A - 3) ^ 2 / (2038400 * A) ≤ -A / 2500000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hexp2 : -A / 2500000 ≤ -(20 * Real.log (Δ : ℝ)) := by linarith
      have hexp_eq : Real.exp (-(20 * Real.log (Δ : ℝ))) = pBad := by
        rw [Real.exp_neg, show (20 : ℝ) * Real.log (Δ : ℝ) = ((20 : ℕ) : ℝ) * Real.log (Δ : ℝ)
          by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
      exact hconc.trans ((Real.exp_le_exp.mpr (hexp1.trans hexp2)).trans_eq hexp_eq)
    have hdeg_dep : ∀ v ∈ J, (depD.outNeighborFinsetIn J v).card ≤ (Δ + Δ ^ 2) ^ 2 := by
      intro v _
      have hsub : depD.outNeighborFinsetIn J v ⊆
          (ballTwo F v).biUnion (fun w ↦ ballTwo F w) := by
        intro u hu
        rcases (Digraph.mem_outNeighborFinsetIn.mp hu).2.2 with ⟨w, hvw, huw⟩
        exact Finset.mem_biUnion.mpr
          ⟨w, mem_ballTwo_of_withinTwoSteps hvw,
            mem_ballTwo_of_withinTwoSteps (withinTwoSteps_symm huw)⟩
      exact (Finset.card_le_card hsub).trans (card_biUnion_ballTwo_le hΔ v)
    have hcrit : Real.exp 1 * pBad * (((Δ + Δ ^ 2) ^ 2 : ℕ) + 1 : ℝ) ≤ 1 := by
      have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hΔpos : (0 : ℝ) < (Δ : ℝ) ^ (20 : ℕ) := by positivity
      have hpoly : (((Δ + Δ ^ 2) ^ 2 : ℕ) + 1 : ℝ) ≤ 5 * (Δ : ℝ) ^ 4 := by
        push_cast
        nlinarith [sq_nonneg ((Δ : ℝ) - 2)]
      have hpow16 : (15 : ℝ) ≤ (Δ : ℝ) ^ 16 := by
        calc
          (15 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
          _ ≤ (Δ : ℝ) ^ 16 := pow_le_pow_left₀ (by norm_num) hΔ_real 16
      have hnum : Real.exp 1 * (((Δ + Δ ^ 2) ^ 2 : ℕ) + 1 : ℝ) ≤ (Δ : ℝ) ^ 20 := by
        calc
          Real.exp 1 * (((Δ + Δ ^ 2) ^ 2 : ℕ) + 1 : ℝ)
            ≤ 3 * (5 * (Δ : ℝ) ^ 4) := by nlinarith [Real.exp_pos 1]
          _ = 15 * (Δ : ℝ) ^ 4 := by ring
          _ ≤ (Δ : ℝ) ^ 16 * (Δ : ℝ) ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Δ) 4]
          _ = (Δ : ℝ) ^ 20 := by ring
      dsimp only [pBad]
      rw [show Real.exp 1 * ((Δ : ℝ) ^ 20)⁻¹ * (((Δ + Δ ^ 2) ^ 2 : ℕ) + 1 : ℝ) =
        (Real.exp 1 * (((Δ + Δ ^ 2) ^ 2 : ℕ) + 1 : ℝ)) / (Δ : ℝ) ^ 20 by ring]
      exact (div_le_one hΔpos).mpr hnum
    obtain ⟨ω, hω⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma hdep hp hdeg_dep hcrit
    refine ⟨resolveClashes G'' (randomSubdigraph G' ω),
      isEscapeWay_resolveClashes hHF hHori (randomSubdigraph_le G' ω),
      resolveClashes_le_toDigraph (randomSubdigraph_le G' ω),
      agreesWith_resolveClashes (randomSubdigraph_le G' ω), ?_, ?_⟩
    · intro v hv
      have hmax : max (Δ : ℝ) 1 = (Δ : ℝ) := max_eq_left (by linarith)
      rw [hmax] at hv
      have hvJ : v ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      have hnotB := hω v hvJ
      simp only [B, Set.mem_ofPred_eq, not_lt] at hnotB
      linarith
    · intro _ v
      by_cases hvJ : v ∈ J
      · have hnotB := hω v hvJ
        simp only [B, Set.mem_ofPred_eq, not_lt] at hnotB
        have hv_ge : 5 * 10 ^ 7 * Real.log (Δ : ℝ) ≤ ((availNeighborsIn F G H v).ncard : ℝ) :=
          (Finset.mem_filter.mp hvJ).2
        linarith
      · have hv_lt : ((availNeighborsIn F G H v).ncard : ℝ) < 5 * 10 ^ 7 * Real.log (Δ : ℝ) := by
          simpa [J] using hvJ
        have hnonneg : (0 : ℝ) ≤ ((resolveClashes G'' (randomSubdigraph G' ω)).outDegree v : ℝ) :=
          Nat.cast_nonneg _
        linarith
  · refine ⟨⊥, isEscapeWay_bot F, bot_le,
      agreesWith_iff.mpr ⟨fun _ _ hx ↦ by simp at hx, fun _ _ _ h ↦ h⟩, ?_, ?_⟩
    · intro v hv
      have hle_deg : (availNeighborsIn F G H v).ncard ≤ Δ :=
        (availNeighborsIn_ncard_le_degree hGF v).trans (hΔ v)
      have hΔle1 : (Δ : ℝ) ≤ 1 := by exact_mod_cast (show Δ ≤ 1 by omega)
      have hmax : max (Δ : ℝ) 1 = 1 := max_eq_right hΔle1
      rw [hmax, Real.log_one] at hv
      have hle_real : ((availNeighborsIn F G H v).ncard : ℝ) ≤ 1 := by
        exact_mod_cast hle_deg.trans (by omega : Δ ≤ 1)
      linarith
    · intro hΔ1 v
      have hΔ0 : Δ = 0 := by omega
      subst hΔ0
      have hA0 : (availNeighborsIn F G H v).ncard = 0 :=
        Nat.eq_zero_of_le_zero ((availNeighborsIn_ncard_le_degree hGF v).trans (hΔ v))
      simp [hA0]

/-- Probabilistic escape-way existence lemma for $\Delta \ne 1$: in a finite graph $F$ of maximum
degree at most $\Delta \ne 1$ and maximum average degree at most $3$, with a spanning subgraph
$G \le F$ and an oriented subgraph $H \le F$, there exists an escape-way $D$ in $F$ with
$D \le G.\mathrm{toDigraph}$ that agrees with $H$ and satisfies
$\deg^+_D(v) \ge |A_H^G(v)| / 10^7 - 5 \log \Delta$ for every vertex $v$. -/
theorem lem_ISM [Fintype V] {F G : SimpleGraph V} [DecidableRel F.Adj] {H : Digraph V} {Δ : ℕ}
    (hGF : G ≤ F) (hHF : H ≤ F.toDigraph) (hHori : H.IsOriented)
    (hΔ : ∀ v : V, F.degree v ≤ Δ) (hΔ1 : Δ ≠ 1) (hmad : F.maxAverageDegree ≤ 3) :
    ∃ D : Digraph V,
      IsEscapeWay F D ∧
      D ≤ G.toDigraph ∧
      AgreesWith D H ∧
      ∀ v : V,
        ((availNeighborsIn F G H v).ncard : ℝ) / 10 ^ 7 - 5 * Real.log (Δ : ℝ) ≤
          (D.outDegree v : ℝ) := by
  obtain ⟨D, hEsc, hDG, hAg, _, hBound⟩ :=
    exists_escapeWay_agreesWith_sharp hGF hHF hHori hΔ hmad
  exact ⟨D, hEsc, hDG, hAg, hBound hΔ1⟩

/-- Escape-way existence corollary for $\Delta \ne 1$: in a finite graph $G$ of maximum degree at
most $\Delta \ne 1$ and maximum average degree at most $3$, there exists an escape-way $D$ in $G$
with $\deg^+_D(v) \ge \deg_G(v) / 10^7 - 5 \log \Delta$ for all $v$. -/
theorem cor_ISM [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hΔ1 : Δ ≠ 1) (hmad : G.maxAverageDegree ≤ 3) :
    ∃ D : Digraph V,
      IsEscapeWay G D ∧
      ∀ v : V, (G.degree v : ℝ) / 10 ^ 7 - 5 * Real.log (Δ : ℝ) ≤ (D.outDegree v : ℝ) := by
  obtain ⟨D, hEsc, _, _, hBound⟩ :=
    lem_ISM (G := G) (F := G) (H := ⊥) le_rfl bot_le isOriented_bot hΔ hΔ1 hmad
  refine ⟨D, hEsc, fun v ↦ ?_⟩
  have havail : (availNeighborsIn G G ⊥ v).ncard = G.degree v := by
    rw [availNeighborsIn_def, availNeighbors_bot, Set.inter_self, SimpleGraph.ncard_neighborSet]
  simpa [havail] using hBound v

/-- Counterexample showing that the literal statement of Lemma `lem: ISM` fails at $\Delta = 1$:
on $F = G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) with $H = \bot$, both vertices have
$|A_\bot^{K_2}(v)| = 1$ and $1 / 10^7 - 5 \log 1 = 10^{-7} > 0$, which would require both vertices
to have out-degree at least $1$, impossible in an oriented subgraph of $K_2$. -/
theorem exists_counterexample_lem_ISM_delta_one :
    ∃ (F G : SimpleGraph (Fin 2)) (_ : DecidableRel F.Adj) (H : Digraph (Fin 2)),
      G ≤ F ∧ H ≤ F.toDigraph ∧ H.IsOriented ∧
      (∀ v : Fin 2, F.degree v ≤ 1) ∧
      F.maxAverageDegree ≤ 3 ∧
      ∀ D : Digraph (Fin 2), IsEscapeWay F D → AgreesWith D H →
        ¬ ∀ v : Fin 2,
          ((availNeighborsIn F G H v).ncard : ℝ) / 10 ^ 7 - 5 * Real.log (1 : ℝ) ≤
            (D.outDegree v : ℝ) := by
  refine ⟨⊤, ⊤, inferInstance, ⊥, le_rfl, bot_le, isOriented_bot, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp
  · rw [SimpleGraph.maxAverageDegree_top]
    norm_num
  · intro D hEsc _ hBound
    rw [isEscapeWay_iff] at hEsc
    have hdeg_pos : ∀ v : Fin 2, 0 < D.outDegree v := by
      intro v
      have havail : (availNeighborsIn (⊤ : SimpleGraph (Fin 2)) ⊤ ⊥ v).ncard = 1 := by
        rw [availNeighborsIn_def, availNeighbors_bot, Set.inter_self, SimpleGraph.ncard_neighborSet]
        fin_cases v <;> simp
      have hv := hBound v
      rw [havail, Real.log_one] at hv
      have hpos : (0 : ℝ) < (D.outDegree v : ℝ) := by linarith
      exact Nat.cast_pos.mp hpos
    obtain ⟨y₀, hy₀⟩ := Digraph.outDegree_pos_iff.mp (hdeg_pos 0)
    obtain ⟨y₁, hy₁⟩ := Digraph.outDegree_pos_iff.mp (hdeg_pos 1)
    have h01 : D.Adj 0 1 := by
      have hne : (0 : Fin 2) ≠ y₀ := hEsc.1 hy₀
      fin_cases y₀
      · exact False.elim (hne rfl)
      · exact hy₀
    have h10 : D.Adj 1 0 := by
      have hne : (1 : Fin 2) ≠ y₁ := hEsc.1 hy₁
      fin_cases y₁
      · exact hy₁
      · exact False.elim (hne rfl)
    exact hEsc.2.1 h01 h10

/-- Counterexample showing that the literal statement of Corollary `cor:ISM` fails at $\Delta = 1$:
on $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`), both vertices have degree $1$ and
$1 / 10^7 - 5 \log 1 = 10^{-7} > 0$, impossible for any escape-way in $K_2$. -/
theorem exists_counterexample_cor_ISM_delta_one :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj),
      (∀ v : Fin 2, G.degree v ≤ 1) ∧
      G.maxAverageDegree ≤ 3 ∧
      ∀ D : Digraph (Fin 2), IsEscapeWay G D →
        ¬ ∀ v : Fin 2, (G.degree v : ℝ) / 10 ^ 7 - 5 * Real.log (1 : ℝ) ≤ (D.outDegree v : ℝ) := by
  refine ⟨⊤, inferInstance, ?_, ?_, fun D hEsc hBound ↦ ?_⟩
  · intro v; fin_cases v <;> simp
  · rw [SimpleGraph.maxAverageDegree_top]; norm_num
  · rw [isEscapeWay_iff] at hEsc
    have hdeg_pos : ∀ v : Fin 2, 0 < D.outDegree v := by
      intro v
      have hdeg1 : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by fin_cases v <;> simp
      have hv := hBound v
      rw [hdeg1, Real.log_one] at hv
      have hpos : (0 : ℝ) < (D.outDegree v : ℝ) := by linarith
      exact Nat.cast_pos.mp hpos
    obtain ⟨y₀, hy₀⟩ := Digraph.outDegree_pos_iff.mp (hdeg_pos 0)
    obtain ⟨y₁, hy₁⟩ := Digraph.outDegree_pos_iff.mp (hdeg_pos 1)
    have h01 : D.Adj 0 1 := by
      have hne : (0 : Fin 2) ≠ y₀ := hEsc.1 hy₀
      fin_cases y₀
      · exact False.elim (hne rfl)
      · exact hy₀
    have h10 : D.Adj 1 0 := by
      have hne : (1 : Fin 2) ≠ y₁ := hEsc.1 hy₁
      fin_cases y₁
      · exact hy₁
      · exact False.elim (hne rfl)
    exact hEsc.2.1 h01 h10

end MainResults

end Papers.arxiv_2406_04260
