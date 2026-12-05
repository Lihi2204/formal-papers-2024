module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.SplitDecomposition
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation

/-!
# Comparability Graphs under Split Recomposition

This module formalizes Section 4.1, the graph-theoretic characterization theorems of Section 4.3,
and Examples 1 and 2 of Tithi Dwary and K. V. Krishna, *Word-Representability of Graphs with
respect to Split Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.IsSource`, `Papers.arxiv_2401_01954.IsSink`,
  `Papers.arxiv_2401_01954.HasSourceOrientation`,
  `Papers.arxiv_2401_01954.HasSinkOrientation`,
  `Papers.arxiv_2401_01954.IsAllAdjacent`: source, sink, and all-adjacent vertex predicates.
- `Papers.arxiv_2401_01954.edgeJoin`: the bridge graph
  $H = (V \cup V' \cup \{m, m'\}, E \cup E' \cup \{\overline{mm'}\})$ (`paper.tex`, line 231).
- `Papers.arxiv_2401_01954.edgeJoin_isComparabilityGraph_iff`: Theorem 3.
- `Papers.arxiv_2401_01954.splitRecomp_isComparabilityGraph_of_source_sink`,
  `splitRecomp_isComparabilityGraph_of_sink_source`: Theorem 4 and its dual remark.
- `Papers.arxiv_2401_01954.IsBipartite.splitRecomp_isComparabilityGraph`: Corollary 4.
- `Papers.arxiv_2401_01954.IsBipartite.splitRecomp`: Proposition 1.
- `Papers.arxiv_2401_01954.pendantExt`,
  `Papers.arxiv_2401_01954.hasSourceOrientation_iff_pendantExt_isComparabilityGraph`: Theorem 8
  (`\label{source}`, Gimbel 1992 / Olariu 1992).
- `Papers.arxiv_2401_01954.allAdjacent_of_not_hasSourceOrientation`:
  Theorem 9 (`paper.tex`, line 544).
- `Papers.arxiv_2401_01954.not_isComparabilityGraph_splitRecomp_example8`,
  `Papers.arxiv_2401_01954.isComparabilityGraph_splitRecomp_example20`: Examples 1 and 2.

## Source correspondence

- Section 4 & Subsection 4.1 (`paper.tex`, lines 168–291):
  Example 1, bridge graph $H$, Theorem 3, Theorem 4, Corollary 4, and Proposition 1.
- Subsection 4.3 (`paper.tex`, lines 443–555): Example 2, Theorem 8, and Theorem 9.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section SourceSinkAllAdjacent

variable {V : Type*} {W : Type*}

/-- A vertex $v$ is a **source** with respect to a transitive orientation $\rho$ of $G$ if it has
no incoming arcs in $\rho$. -/
def IsSource {G : SimpleGraph V} (ρ : G.TransitiveOrientation) (v : V) : Prop :=
  ∀ u : V, ¬ ρ.toDigraph.Adj u v

/-- A vertex $v$ is a **sink** with respect to a transitive orientation $\rho$ of $G$ if it has
no outgoing arcs in $\rho$. -/
def IsSink {G : SimpleGraph V} (ρ : G.TransitiveOrientation) (v : V) : Prop :=
  ∀ u : V, ¬ ρ.toDigraph.Adj v u

/-- A vertex $v$ is a source with respect to some transitive orientation of $G$. -/
def HasSourceOrientation (G : SimpleGraph V) (v : V) : Prop :=
  ∃ ρ : G.TransitiveOrientation, IsSource ρ v

/-- A vertex $v$ is a sink with respect to some transitive orientation of $G$. -/
def HasSinkOrientation (G : SimpleGraph V) (v : V) : Prop :=
  ∃ ρ : G.TransitiveOrientation, IsSink ρ v

/-- A vertex $v$ of $G$ is **all-adjacent** (universal) if $v$ is adjacent to every other vertex
of $G$ (`paper.tex`, line 503). -/
def IsAllAdjacent (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u : V, u ≠ v → G.Adj v u

lemma isAllAdjacent_iff {G : SimpleGraph V} {v : V} :
    IsAllAdjacent G v ↔ ∀ u : V, u ≠ v → G.Adj v u :=
  Iff.rfl

lemma IsSource.reverse {G : SimpleGraph V} {ρ : G.TransitiveOrientation} {v : V}
    (h : IsSource ρ v) : IsSink ρ.reverse v :=
  fun u hadj ↦ h u hadj

lemma IsSink.reverse {G : SimpleGraph V} {ρ : G.TransitiveOrientation} {v : V}
    (h : IsSink ρ v) : IsSource ρ.reverse v :=
  fun u hadj ↦ h u hadj

theorem hasSourceOrientation_iff_hasSinkOrientation {G : SimpleGraph V} {v : V} :
    HasSourceOrientation G v ↔ HasSinkOrientation G v :=
  ⟨fun ⟨ρ, h⟩ ↦ ⟨ρ.reverse, h.reverse⟩, fun ⟨ρ, h⟩ ↦ ⟨ρ.reverse, h.reverse⟩⟩

theorem IsAllAdjacent.iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {v : V}
    (h : IsAllAdjacent G v) : IsAllAdjacent H (e v) := by
  intro w hw
  have hne : e.symm w ≠ v := fun heq ↦ hw (by simpa using congrArg e heq)
  simpa using (e.map_rel_iff').mpr (h (e.symm w) hne)

private def mkTransitiveOrientation {W : Type*} {G : SimpleGraph W}
    (adj : W → W → Prop)
    (hor : ∀ ⦃u v⦄, adj u v → ¬ adj v u)
    (hor_or : ∀ ⦃u v⦄, G.Adj u v → adj u v ∨ adj v u)
    (hadj : ∀ ⦃u v⦄, adj u v → G.Adj u v)
    (htrans : ∀ ⦃a b c⦄, adj a b → adj b c → adj a c) :
    G.TransitiveOrientation where
  toDigraph := ⟨adj⟩
  isOrientationOf := ⟨hor, by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨fun h ↦ h.2.elim (fun h1 ↦ hadj (u := u) (v := v) h1)
      (fun h2 ↦ (hadj (u := v) (v := u) h2).symm), fun huv ↦ ⟨G.ne_of_adj huv, hor_or huv⟩⟩⟩
  isTransitive := htrans

/-- Every graph embedding into a comparability graph induces a comparability graph. -/
theorem IsComparabilityGraph.of_embedding {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) (hG : G.IsComparabilityGraph) : H.IsComparabilityGraph := by
  obtain ⟨ρ⟩ := hG
  exact ⟨mkTransitiveOrientation (fun u v ↦ ρ.toDigraph.Adj (f u) (f v))
    (fun u v h1 h2 ↦ ρ.not_adj_symm h1 h2)
    (fun u v huv ↦ ρ.isOrientationOf.adj_or_adj_of_adj (f.map_rel_iff.mpr huv))
    (fun u v h ↦ f.map_rel_iff.mp (ρ.adj_of_toDigraph_adj h))
    (fun a b c hab hbc ↦ ρ.trans hab hbc)⟩

theorem IsComparabilityGraph.congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsComparabilityGraph ↔ H.IsComparabilityGraph :=
  ⟨IsComparabilityGraph.of_embedding e.symm.toEmbedding,
    IsComparabilityGraph.of_embedding e.toEmbedding⟩

theorem hasSourceOrientation_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : HasSourceOrientation G v ↔ HasSourceOrientation H (e v) := by
  refine ⟨fun ⟨ρ, hsrc⟩ ↦ ⟨mkTransitiveOrientation
      (fun x y ↦ ρ.toDigraph.Adj (e.symm x) (e.symm y))
      (fun x y h1 h2 ↦ ρ.not_adj_symm h1 h2)
      (fun x y hxy ↦ ρ.isOrientationOf.adj_or_adj_of_adj ((e.symm.map_rel_iff').mpr hxy))
      (fun x y h ↦ (e.symm.map_rel_iff').mp (ρ.adj_of_toDigraph_adj h))
      (fun a b c hab hbc ↦ ρ.trans hab hbc),
      fun u hadj ↦ hsrc (e.symm u) (by
        have h' : ρ.toDigraph.Adj (e.symm u) (e.symm (e v)) := hadj
        rwa [e.symm_apply_apply] at h')⟩,
    fun ⟨ρ, hsrc⟩ ↦ ⟨mkTransitiveOrientation
      (fun x y ↦ ρ.toDigraph.Adj (e x) (e y))
      (fun x y h1 h2 ↦ ρ.not_adj_symm h1 h2)
      (fun x y hxy ↦ ρ.isOrientationOf.adj_or_adj_of_adj ((e.map_rel_iff').mpr hxy))
      (fun x y h ↦ (e.map_rel_iff').mp (ρ.adj_of_toDigraph_adj h))
      (fun a b c hab hbc ↦ ρ.trans hab hbc),
      fun u hadj ↦ hsrc (e u) hadj⟩⟩

end SourceSinkAllAdjacent

section BridgeAndSufficientCondition

variable {V : Type*} {V' : Type*}

/-- The bridge graph $H = (V \cup V' \cup \{m, m'\}, E \cup E' \cup \{\overline{mm'}\})$
obtained from $G = (V \cup \{m\}, E)$ and $G' = (V' \cup \{m'\}, E')$ by adding the single edge
$\overline{mm'}$ (`paper.tex`, line 231). -/
def edgeJoin (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit)) :
    SimpleGraph ((V ⊕ Unit) ⊕ (V' ⊕ Unit)) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inr u', .inr v' => G'.Adj u' v'
    | .inl (.inr ()), .inr (.inr ()) => True
    | .inr (.inr ()), .inl (.inr ()) => True
    | _, _ => False
  symm := ⟨fun x y ↦ by
    cases x with
    | inl u => cases y with
      | inl v => exact fun h ↦ h.symm
      | inr v' => cases u <;> cases v' <;> simp
    | inr u' => cases y with
      | inl v => cases u' <;> cases v <;> simp
      | inr v' => exact fun h ↦ h.symm⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u
    | inr u' => exact G'.loopless.irrefl u'⟩

@[simp]
lemma edgeJoin_adj_inl_inl (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    (u v : V ⊕ Unit) : (edgeJoin G G').Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp]
lemma edgeJoin_adj_inr_inr (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    (u' v' : V' ⊕ Unit) : (edgeJoin G G').Adj (.inr u') (.inr v') ↔ G'.Adj u' v' :=
  Iff.rfl

@[simp]
lemma edgeJoin_adj_inl_inr (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    (u : V ⊕ Unit) (v' : V' ⊕ Unit) :
    (edgeJoin G G').Adj (.inl u) (.inr v') ↔ u = .inr () ∧ v' = .inr () := by
  cases u <;> cases v' <;> simp [edgeJoin]

@[simp]
lemma edgeJoin_adj_inr_inl (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    (u' : V' ⊕ Unit) (v : V ⊕ Unit) :
    (edgeJoin G G').Adj (.inr u') (.inl v) ↔ u' = .inr () ∧ v = .inr () := by
  cases u' <;> cases v <;> simp [edgeJoin]

/-- Canonical graph embedding of $G$ into `edgeJoin G G'`. -/
def edgeJoinLeftEmbedding (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit)) :
    G ↪g edgeJoin G G' where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Canonical graph embedding of $G'$ into `edgeJoin G G'`. -/
def edgeJoinRightEmbedding (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit)) :
    G' ↪g edgeJoin G G' where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

private def edgeJoinOrientForward {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (ρ : G.TransitiveOrientation) (ρ' : G'.TransitiveOrientation)
    (hsrc : IsSource ρ (.inr ())) (hsink : IsSink ρ' (.inr ())) :
    (edgeJoin G G').TransitiveOrientation :=
  mkTransitiveOrientation
    (fun x y ↦ match x, y with
      | .inl u, .inl v => ρ.toDigraph.Adj u v
      | .inr u', .inr v' => ρ'.toDigraph.Adj u' v'
      | .inl (.inr ()), .inr (.inr ()) => True
      | _, _ => False)
    (fun x y ↦ by
      cases x with
      | inl u => cases y with
        | inl v => exact ρ.not_adj_symm
        | inr v' => cases u <;> cases v' <;> simp
      | inr u' => cases y with
        | inl v => simp
        | inr v' => exact ρ'.not_adj_symm)
    (fun x y ↦ by
      cases x with
      | inl u => cases y with
        | inl v => exact ρ.isOrientationOf.adj_or_adj_of_adj
        | inr v' => cases u <;> cases v' <;> simp [edgeJoin]
      | inr u' => cases y with
        | inl v => cases u' <;> cases v <;> simp [edgeJoin]
        | inr v' => exact ρ'.isOrientationOf.adj_or_adj_of_adj)
    (fun x y ↦ by
      cases x with
      | inl u => cases y with
        | inl v => exact ρ.adj_of_toDigraph_adj
        | inr v' => cases u <;> cases v' <;> simp [edgeJoin]
      | inr u' => cases y with
        | inl v => simp
        | inr v' => exact ρ'.adj_of_toDigraph_adj)
    (fun a b c hab hbc ↦ by
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          cases c with
          | inl w => exact ρ.trans hab hbc
          | inr w' =>
            cases v with
            | inl _ => cases w' <;> simp at hbc
            | inr _ => exact absurd hab (hsrc u)
        | inr v' =>
          cases u <;> cases v' <;> simp at hab
          cases c with
          | inl w => simp at hbc
          | inr w' => exact absurd hbc (hsink w')
      | inr u' =>
        cases b with
        | inl v => simp at hab
        | inr v' =>
          cases c with
          | inl w => simp at hbc
          | inr w' => exact ρ'.trans hab hbc)

/-- **Theorem 3**: the graph $H = (V \cup V' \cup \{m, m'\}, E \cup E' \cup
\{\overline{mm'}\})$ is a comparability graph if and only if there exist transitive orientations
$T$ and $T'$ of $G$ and $G'$, respectively, such that $m$ is a source of $T$ and $m'$ is a sink
of $T'$, or vice versa. -/
theorem edgeJoin_isComparabilityGraph_iff {G : SimpleGraph (V ⊕ Unit)}
    {G' : SimpleGraph (V' ⊕ Unit)} :
    (edgeJoin G G').IsComparabilityGraph ↔
      ∃ (ρ : G.TransitiveOrientation) (ρ' : G'.TransitiveOrientation),
        (IsSource ρ (.inr ()) ∧ IsSink ρ' (.inr ())) ∨
        (IsSink ρ (.inr ()) ∧ IsSource ρ' (.inr ())) := by
  refine ⟨fun ⟨ρH⟩ ↦ ?_, fun ⟨ρ, ρ', h⟩ ↦ ?_⟩
  · let ρ : G.TransitiveOrientation :=
      mkTransitiveOrientation (fun u v ↦ ρH.toDigraph.Adj (.inl u) (.inl v))
        (fun u v ↦ ρH.not_adj_symm)
        (fun u v huv ↦ ρH.isOrientationOf.adj_or_adj_of_adj huv)
        (fun u v hadj ↦ ρH.adj_of_toDigraph_adj hadj)
        (fun a b c hab hbc ↦ ρH.trans hab hbc)
    let ρ' : G'.TransitiveOrientation :=
      mkTransitiveOrientation (fun u v ↦ ρH.toDigraph.Adj (.inr u) (.inr v))
        (fun u v ↦ ρH.not_adj_symm)
        (fun u v huv ↦ ρH.isOrientationOf.adj_or_adj_of_adj huv)
        (fun u v hadj ↦ ρH.adj_of_toDigraph_adj hadj)
        (fun a b c hab hbc ↦ ρH.trans hab hbc)
    have hmm' : (edgeJoin G G').Adj (.inl (.inr ())) (.inr (.inr ())) := trivial
    rcases ρH.isOrientationOf.adj_or_adj_of_adj hmm' with hfwd | hrev
    · refine ⟨ρ, ρ', Or.inl ⟨fun u hadj ↦ ?_, fun u' hadj ↦ ?_⟩⟩
      · cases u with
        | inl _ =>
          have hcontra := ρH.adj_of_toDigraph_adj (ρH.trans hadj hfwd)
          simp [edgeJoin] at hcontra
        | inr w => cases w; exact ρ.ne_of_adj hadj rfl
      · cases u' with
        | inl _ =>
          have hcontra := ρH.adj_of_toDigraph_adj (ρH.trans hfwd hadj)
          simp [edgeJoin] at hcontra
        | inr w => cases w; exact ρ'.ne_of_adj hadj rfl
    · refine ⟨ρ, ρ', Or.inr ⟨fun u hadj ↦ ?_, fun u' hadj ↦ ?_⟩⟩
      · cases u with
        | inl _ =>
          have hcontra := ρH.adj_of_toDigraph_adj (ρH.trans hrev hadj)
          simp [edgeJoin] at hcontra
        | inr w => cases w; exact ρ.ne_of_adj hadj rfl
      · cases u' with
        | inl _ =>
          have hcontra := ρH.adj_of_toDigraph_adj (ρH.trans hadj hrev)
          simp [edgeJoin] at hcontra
        | inr w => cases w; exact ρ'.ne_of_adj hadj rfl
  · rcases h with ⟨hsrc, hsink⟩ | ⟨hsink, hsrc⟩
    · exact ⟨edgeJoinOrientForward ρ ρ' hsrc hsink⟩
    · exact ⟨(edgeJoinOrientForward ρ.reverse ρ'.reverse hsink.reverse hsrc.reverse).reverse⟩

/-- **Theorem 4**: if $G$ and $G'$ are comparability graphs such
that $m$ is a source of $G$ and $m'$ is a sink of $G'$ with respect to some transitive
orientations of $G$ and $G'$, then $G \odot G'$ is a comparability graph. -/
theorem splitRecomp_isComparabilityGraph_of_source_sink {G : SimpleGraph (V ⊕ Unit)}
    {G' : SimpleGraph (V' ⊕ Unit)}
    (hsrc : HasSourceOrientation G (.inr ())) (hsink : HasSinkOrientation G' (.inr ())) :
    (splitRecomp G G').IsComparabilityGraph := by
  obtain ⟨ρ, hρ⟩ := hsrc
  obtain ⟨ρ', hρ'⟩ := hsink
  refine ⟨mkTransitiveOrientation
    (fun x y ↦ match x, y with
      | .inl a, .inl c => ρ.toDigraph.Adj (.inl a) (.inl c)
      | .inr b, .inr d => ρ'.toDigraph.Adj (.inl b) (.inl d)
      | .inr b, .inl a => G.Adj (.inl a) (.inr ()) ∧ G'.Adj (.inl b) (.inr ())
      | .inl _, .inr _ => False)
    (fun x y hxy hyx ↦ by
      cases x with
      | inl a => cases y with
        | inl c => exact ρ.not_adj_symm hxy hyx
        | inr b => exact hxy
      | inr b => cases y with
        | inl a => exact hyx
        | inr d => exact ρ'.not_adj_symm hxy hyx)
    (fun x y hxy ↦ by
      cases x with
      | inl a => cases y with
        | inl c => exact ρ.isOrientationOf.adj_or_adj_of_adj hxy
        | inr b => exact Or.inr hxy
      | inr b => cases y with
        | inl a => exact Or.inl hxy
        | inr d => exact ρ'.isOrientationOf.adj_or_adj_of_adj hxy)
    (fun x y hxy ↦ by
      cases x with
      | inl a => cases y with
        | inl c => exact ρ.adj_of_toDigraph_adj hxy
        | inr b => exact hxy.elim
      | inr b => cases y with
        | inl a => exact hxy
        | inr d => exact ρ'.adj_of_toDigraph_adj hxy)
    (fun x y z hxy hyz ↦ by
      cases x with
      | inl a =>
        cases y with
        | inl c =>
          cases z with
          | inl e => exact ρ.trans hxy hyz
          | inr d => exact hyz.elim
        | inr b => exact hxy.elim
      | inr b =>
        cases y with
        | inl a =>
          cases z with
          | inl c =>
            have hma : ρ.toDigraph.Adj (.inr ()) (.inl a) :=
              (ρ.isOrientationOf.adj_or_adj_of_adj hxy.1.symm).resolve_right (hρ (.inl a))
            have hmc : ρ.toDigraph.Adj (.inr ()) (.inl c) := ρ.trans hma hyz
            exact ⟨(ρ.adj_of_toDigraph_adj hmc).symm, hxy.2⟩
          | inr d => exact hyz.elim
        | inr d =>
          cases z with
          | inl a =>
            have hdm' : ρ'.toDigraph.Adj (.inl d) (.inr ()) :=
              (ρ'.isOrientationOf.adj_or_adj_of_adj hyz.2).resolve_right (hρ' (.inl d))
            have hbm' : ρ'.toDigraph.Adj (.inl b) (.inr ()) := ρ'.trans hxy hdm'
            exact ⟨hyz.1, ρ'.adj_of_toDigraph_adj hbm'⟩
          | inr f => exact ρ'.trans hxy hyz)⟩

/-- **Remark 3 (`paper.tex`, line 267)**: if $m$ is a sink and $m'$ is a
source with respect to some transitive orientations of $G$ and $G'$, then $G \odot G'$ is also
a comparability graph. -/
theorem splitRecomp_isComparabilityGraph_of_sink_source {G : SimpleGraph (V ⊕ Unit)}
    {G' : SimpleGraph (V' ⊕ Unit)}
    (hsink : HasSinkOrientation G (.inr ())) (hsrc : HasSourceOrientation G' (.inr ())) :
    (splitRecomp G G').IsComparabilityGraph :=
  (IsComparabilityGraph.congr (splitRecompCommIso G G')).mpr
    (splitRecomp_isComparabilityGraph_of_source_sink hsrc hsink)

private theorem exists_source_or_sink_of_isBipartite {W : Type*} {G : SimpleGraph W}
    (hbip : G.IsBipartite) (m : W) :
    HasSourceOrientation G m ∨ HasSinkOrientation G m := by
  obtain ⟨c⟩ := hbip
  let ρ : G.TransitiveOrientation :=
    mkTransitiveOrientation (fun u v ↦ G.Adj u v ∧ c u = 0 ∧ c v = 1)
      (fun u v ⟨_, _, hv⟩ ⟨_, hu, _⟩ ↦ by omega)
      (fun u v huv ↦ by
        have hne : c u ≠ c v := c.valid huv
        have h0 : c u = 0 ∨ c u = 1 := by omega
        have h1 : c v = 0 ∨ c v = 1 := by omega
        rcases h0 with hu | hu <;> rcases h1 with hv | hv
        · exact absurd (hu.trans hv.symm) hne
        · exact Or.inl ⟨huv, hu, hv⟩
        · exact Or.inr ⟨huv.symm, hv, hu⟩
        · exact absurd (hu.trans hv.symm) hne)
      (fun u v h ↦ h.1)
      (fun a b c' ⟨_, _, hb⟩ ⟨_, hb', _⟩ ↦ by omega)
  have hm : c m = 0 ∨ c m = 1 := by omega
  rcases hm with hm0 | hm1
  · exact Or.inl ⟨ρ, fun u ⟨_, _, hu⟩ ↦ by omega⟩
  · exact Or.inr ⟨ρ, fun u ⟨_, hu, _⟩ ↦ by omega⟩

/-- **Corollary 4**: if $G$ and $G'$ are bipartite graphs, then for
any choice of marked vertices $m$ and $m'$, the split recomposition $G \odot G'$ is a
comparability graph. -/
theorem IsBipartite.splitRecomp_isComparabilityGraph {G : SimpleGraph (V ⊕ Unit)}
    {G' : SimpleGraph (V' ⊕ Unit)} (hG : G.IsBipartite) (hG' : G'.IsBipartite) :
    (splitRecomp G G').IsComparabilityGraph := by
  rcases exists_source_or_sink_of_isBipartite hG (.inr ()) with hsrc | hsink
  · rcases exists_source_or_sink_of_isBipartite hG' (.inr ()) with hsrc' | hsink'
    · exact splitRecomp_isComparabilityGraph_of_source_sink hsrc
        (hasSourceOrientation_iff_hasSinkOrientation.mp hsrc')
    · exact splitRecomp_isComparabilityGraph_of_source_sink hsrc hsink'
  · rcases exists_source_or_sink_of_isBipartite hG' (.inr ()) with hsrc' | hsink'
    · exact splitRecomp_isComparabilityGraph_of_sink_source hsink hsrc'
    · exact splitRecomp_isComparabilityGraph_of_sink_source hsink
        (hasSourceOrientation_iff_hasSinkOrientation.mpr hsink')

/-- **Proposition 1**: if $G$ and $G'$ are bipartite graphs, then for any
choice of marked vertices $m$ and $m'$, the split recomposition $G \odot G'$ is a bipartite
graph. -/
theorem IsBipartite.splitRecomp {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsBipartite) (hG' : G'.IsBipartite) :
    (Papers.arxiv_2401_01954.splitRecomp G G').IsBipartite := by
  obtain ⟨c⟩ := hG
  obtain ⟨c'⟩ := hG'
  let f : V ⊕ V' → Fin 2
    | .inl a => if c (.inl a) = c (.inr ()) then 0 else 1
    | .inr b => if c' (.inl b) = c' (.inr ()) then 1 else 0
  refine ⟨Coloring.mk f fun {x y} hxy ↦ ?_⟩
  cases x with
  | inl a =>
    cases y with
    | inl c₀ =>
      have hne : c (.inl a) ≠ c (.inl c₀) := c.valid hxy
      have ha : c (.inl a) = 0 ∨ c (.inl a) = 1 := by omega
      have hc₀ : c (.inl c₀) = 0 ∨ c (.inl c₀) = 1 := by omega
      have hm : c (.inr ()) = 0 ∨ c (.inr ()) = 1 := by omega
      dsimp [f]
      split_ifs <;> omega
    | inr b =>
      have ha : c (.inl a) ≠ c (.inr ()) := c.valid hxy.1
      have hb : c' (.inl b) ≠ c' (.inr ()) := c'.valid hxy.2
      simp [f, ha, hb]
  | inr b =>
    cases y with
    | inl a =>
      have ha : c (.inl a) ≠ c (.inr ()) := c.valid hxy.1
      have hb : c' (.inl b) ≠ c' (.inr ()) := c'.valid hxy.2
      simp [f, ha, hb]
    | inr d =>
      have hne : c' (.inl b) ≠ c' (.inl d) := c'.valid hxy
      have hb : c' (.inl b) = 0 ∨ c' (.inl b) = 1 := by omega
      have hd : c' (.inl d) = 0 ∨ c' (.inl d) = 1 := by omega
      have hm : c' (.inr ()) = 0 ∨ c' (.inr ()) = 1 := by omega
      dsimp [f]
      split_ifs <;> omega

end BridgeAndSufficientCondition

section SourceCharacterization

variable {V : Type*} {V' : Type*}

/-- The pendant-vertex extension $C^v$ obtained from a graph $C$ by adding a new vertex $v'$
adjacent only to $v$ (`paper.tex`, line 535). -/
def pendantExt (C : SimpleGraph V) (v : V) : SimpleGraph (V ⊕ Unit) where
  Adj x y := match x, y with
    | .inl a, .inl b => C.Adj a b
    | .inl a, .inr () => a = v
    | .inr (), .inl b => b = v
    | .inr (), .inr () => False
  symm := ⟨fun x y ↦ by
    cases x <;> cases y <;> simp [adj_comm, eq_comm]⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | inl a => exact C.loopless.irrefl a
    | inr u => cases u; exact id⟩

/-- **Theorem 8 (`\label{source}`, Gimbel 1992 / Olariu 1992)**: for a comparability graph $C$
and vertex $v$, $v$ is a source with respect to some transitive orientation of $C$ if and only
if $C^v$ is a comparability graph. -/
theorem hasSourceOrientation_iff_pendantExt_isComparabilityGraph {C : SimpleGraph V} (v : V) :
    HasSourceOrientation C v ↔ (pendantExt C v).IsComparabilityGraph := by
  refine ⟨fun ⟨ρ, hsrc⟩ ↦ ⟨mkTransitiveOrientation
      (fun x y ↦ match x, y with
        | .inl a, .inl b => ρ.toDigraph.Adj a b
        | .inl a, .inr () => a = v
        | _, _ => False)
      (fun x y hxy hyx ↦ by
        cases x with
        | inl a => cases y with
          | inl b => exact ρ.not_adj_symm hxy hyx
          | inr _ => exact hyx
        | inr _ => exact hxy)
      (fun x y hxy ↦ by
        cases x with
        | inl a => cases y with
          | inl b => exact ρ.isOrientationOf.adj_or_adj_of_adj hxy
          | inr u => cases u; exact Or.inl hxy
        | inr u => cases u; cases y with
          | inl b => exact Or.inr hxy
          | inr u' => cases u'; exact hxy.elim)
      (fun x y hxy ↦ by
        cases x with
        | inl a => cases y with
          | inl b => exact ρ.adj_of_toDigraph_adj hxy
          | inr u => cases u; exact hxy
        | inr _ => exact hxy.elim)
      (fun a b c hab hbc ↦ by
        cases a with
        | inl x => cases b with
          | inl y => cases c with
            | inl z => exact ρ.trans hab hbc
            | inr u => cases u; subst hbc; exact absurd hab (hsrc x)
          | inr _ => exact hbc.elim
        | inr _ => exact hab.elim)⟩, fun ⟨ρ'⟩ ↦ ?_⟩
  classical
  let ρ₀ : (pendantExt C v).TransitiveOrientation :=
    if ρ'.toDigraph.Adj (.inl v) (.inr ()) then ρ' else ρ'.reverse
  have hp : ρ₀.toDigraph.Adj (.inl v) (.inr ()) := by
    dsimp [ρ₀]
    split_ifs with h
    · exact h
    · have hadj : (pendantExt C v).Adj (.inl v) (.inr ()) := rfl
      exact (ρ'.isOrientationOf.adj_or_adj_of_adj hadj).resolve_left h
  refine ⟨mkTransitiveOrientation (fun a b ↦ ρ₀.toDigraph.Adj (.inl a) (.inl b))
    (fun a b ↦ ρ₀.not_adj_symm)
    (fun a b hab ↦ ρ₀.isOrientationOf.adj_or_adj_of_adj hab)
    (fun a b h ↦ ρ₀.adj_of_toDigraph_adj h)
    (fun a b c hab hbc ↦ ρ₀.trans hab hbc), fun u hu ↦ ?_⟩
  have hcontra := ρ₀.adj_of_toDigraph_adj (ρ₀.trans hu hp)
  change u = v at hcontra
  subst hcontra
  exact ρ₀.ne_of_adj hu rfl

private lemma walk_to_non_neighbor {V' : Type*} {G' : SimpleGraph (V' ⊕ Unit)} (n : ℕ) :
    ∀ {x y : V' ⊕ Unit} (q : G'.Walk x y),
      q.length ≤ n → x = .inr () → x ≠ y → ¬ G'.Adj (.inr ()) y →
      ∃ (b' c' : V'), G'.Adj (.inl b') (.inr ()) ∧ ¬ G'.Adj (.inl c') (.inr ()) ∧
        G'.Adj (.inl b') (.inl c') := by
  induction n with
  | zero =>
    intro x y q hlen _ hne _
    cases q with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro x y q hlen hx hne hy
    subst hx
    cases q with
    | nil => exact absurd rfl hne
    | @cons _ z _ hxz q₁ =>
      cases z with
      | inr u => cases u; exact absurd hxz (G'.loopless.irrefl _)
      | inl b' =>
        cases q₁ with
        | nil => exact absurd hxz hy
        | @cons _ z₂ _ hbz q' =>
          simp only [Walk.length_cons] at hlen
          cases z₂ with
          | inr u =>
            cases u
            by_cases hmy : (.inr () : V' ⊕ Unit) = y
            · exact absurd hmy hne
            · exact ih q' (by omega) rfl hmy hy
          | inl c' =>
            by_cases hc'_adj : G'.Adj (.inl c') (.inr ())
            · by_cases hmy : (.inr () : V' ⊕ Unit) = y
              · exact absurd hmy hne
              · exact ih (Walk.cons hc'_adj.symm q')
                  (by simp only [Walk.length_cons]; omega) rfl hmy hy
            · exact ⟨b', c', hxz.symm, hc'_adj, hbz⟩

/-- **Theorem 9 (`paper.tex`, line 544)**: let $G$ and $G'$ be connected comparability graphs
such that $m$ is not a source with respect to any transitive orientation of $G$. If $G \odot G'$ is
a comparability graph, then $m'$ is an all-adjacent vertex of $G'$. -/
theorem allAdjacent_of_not_hasSourceOrientation
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hconn' : G'.Connected)
    (hnot_src : ¬ HasSourceOrientation G (.inr ()))
    (hcomp : (splitRecomp G G').IsComparabilityGraph) :
    IsAllAdjacent G' (.inr ()) := by
  by_contra hnot_all
  dsimp [IsAllAdjacent] at hnot_all
  push Not at hnot_all
  obtain ⟨w, hw_ne, hw_nadj⟩ := hnot_all
  obtain ⟨p⟩ := hconn' (.inr ()) w
  obtain ⟨b', c', hb'm', hc'm', hb'c'⟩ :=
    walk_to_non_neighbor p.length p le_rfl rfl hw_ne.symm hw_nadj
  have hf_inj : Function.Injective (fun x : (V ⊕ Unit) ⊕ Unit ↦ match x with
      | .inl (.inl a) => (Sum.inl a : V ⊕ V')
      | .inl (.inr ()) => .inr b'
      | .inr () => .inr c') := by
    intro x y hxy
    rcases x with (a | u) | u <;> rcases y with (c | v) | v
    all_goals try cases u
    all_goals try cases v
    · injection hxy with h; subst h; rfl
    · cases hxy
    · cases hxy
    · cases hxy
    · rfl
    · injection hxy with h; exact absurd (h ▸ hb'm') hc'm'
    · cases hxy
    · injection hxy with h; exact absurd (h.symm ▸ hb'm') hc'm'
    · rfl
  let f : pendantExt G (.inr ()) ↪g splitRecomp G G' := by
    refine ⟨⟨_, hf_inj⟩, fun {x y} ↦ ?_⟩
    rcases x with (a | ⟨⟩) | ⟨⟩ <;> rcases y with (c | ⟨⟩) | ⟨⟩ <;>
      simp [pendantExt, splitRecomp, hb'm', hc'm', hb'c', adj_comm]
  have hp_comp : (pendantExt G (.inr ())).IsComparabilityGraph :=
    IsComparabilityGraph.of_embedding f hcomp
  exact hnot_src
    ((hasSourceOrientation_iff_pendantExt_isComparabilityGraph (Sum.inr ())).mpr hp_comp)

end SourceCharacterization

section Examples

/-- Graph $G$ in **Example 1 (`\label{ex_1}`, Fig. 1)**: path $1 - 2 - m$ with $V = \{1, 2\}$
and marked vertex $m$. -/
def example8_G : SimpleGraph (Fin 2 ⊕ Unit) where
  Adj x y := (match x, y with
    | .inl 0, .inl 1 => true
    | .inl 1, .inl 0 => true
    | .inl 1, .inr () => true
    | .inr (), .inl 1 => true
    | _, _ => false) = true
  symm := ⟨fun x y ↦ by decide +revert⟩
  loopless := ⟨fun x ↦ by decide +revert⟩

/-- Graph $G'$ in **Example 1 (`\label{ex_1}`, Fig. 1)**: triangle $\{m', 4, 5\}$ with pendant
edges $\overline{43}$ and $\overline{56}$, where $V' = \{3, 4, 5, 6\}$ (`Fin 4`) and marked
vertex $m'$. -/
def example8_G' : SimpleGraph (Fin 4 ⊕ Unit) where
  Adj x y := (match x, y with
    | .inr (), .inl 1 => true
    | .inl 1, .inr () => true
    | .inr (), .inl 2 => true
    | .inl 2, .inr () => true
    | .inl 1, .inl 2 => true
    | .inl 2, .inl 1 => true
    | .inl 1, .inl 0 => true
    | .inl 0, .inl 1 => true
    | .inl 2, .inl 3 => true
    | .inl 3, .inl 2 => true
    | _, _ => false) = true
  symm := ⟨fun x y ↦ by decide +revert⟩
  loopless := ⟨fun x ↦ by decide +revert⟩

theorem example8_G_isComparabilityGraph : example8_G.IsComparabilityGraph := by
  refine ⟨⟨⟨fun x y ↦ (match x, y with
    | .inl 0, .inl 1 => true
    | .inr (), .inl 1 => true
    | _, _ => false) = true⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · intro u v; decide +revert
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, example8_G]
    decide +revert
  · intro a b c; decide +revert

theorem example8_G'_isComparabilityGraph : example8_G'.IsComparabilityGraph := by
  refine ⟨⟨⟨fun x y ↦ (match x, y with
    | .inr (), .inl 1 => true
    | .inl 2, .inr () => true
    | .inl 2, .inl 1 => true
    | .inl 0, .inl 1 => true
    | .inl 2, .inl 3 => true
    | _, _ => false) = true⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · intro u v; decide +revert
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, example8_G']
    decide +revert
  · intro a b c; decide +revert

/-- **Example 1**: $G \odot G'$ is the net graph (triangle $\{2, 4, 5\}$ with
pendant leaves $1, 3, 6$), which is not a comparability graph even though both $G$ and $G'$
are comparability graphs. -/
theorem not_isComparabilityGraph_splitRecomp_example8 :
    ¬ (splitRecomp example8_G example8_G').IsComparabilityGraph := by
  rintro ⟨ρ⟩
  let N := splitRecomp example8_G example8_G'
  have h24 : N.Adj (.inl 1) (.inr 1) := by simp [N, splitRecomp, example8_G, example8_G']
  have h25 : N.Adj (.inl 1) (.inr 2) := by simp [N, splitRecomp, example8_G, example8_G']
  have h45 : N.Adj (.inr 1) (.inr 2) := by simp [N, splitRecomp, example8_G']
  have h21 : N.Adj (.inl 1) (.inl 0) := by simp [N, splitRecomp, example8_G]
  have h43 : N.Adj (.inr 1) (.inr 0) := by simp [N, splitRecomp, example8_G']
  have h56 : N.Adj (.inr 2) (.inr 3) := by simp [N, splitRecomp, example8_G']
  have hn14 : ¬ N.Adj (.inl 0) (.inr 1) := by simp [N, splitRecomp, example8_G]
  have hn15 : ¬ N.Adj (.inl 0) (.inr 2) := by simp [N, splitRecomp, example8_G]
  have hn32 : ¬ N.Adj (.inr 0) (.inl 1) := by simp [N, splitRecomp, example8_G']
  have hn35 : ¬ N.Adj (.inr 0) (.inr 2) := by simp [N, splitRecomp, example8_G']
  have hn62 : ¬ N.Adj (.inr 3) (.inl 1) := by simp [N, splitRecomp, example8_G']
  have hn64 : ¬ N.Adj (.inr 3) (.inr 1) := by simp [N, splitRecomp, example8_G']
  have p1 := ρ.isTransitiveOrientationOf.adj_iff_of_p3 h21.symm h24 hn14
  have p2 := ρ.isTransitiveOrientationOf.adj_iff_of_p3 h21.symm h25 hn15
  have p3 := ρ.isTransitiveOrientationOf.adj_iff_of_p3 h43.symm h24.symm hn32
  have p4 := ρ.isTransitiveOrientationOf.adj_iff_of_p3 h43.symm h45 hn35
  have p5 := ρ.isTransitiveOrientationOf.adj_iff_of_p3 h56.symm h25.symm hn62
  have p6 := ρ.isTransitiveOrientationOf.adj_iff_of_p3 h56.symm h45.symm hn64
  rcases ρ.isOrientationOf.adj_or_adj_of_adj h24 with h | h
  · have h34 : ρ.toDigraph.Adj (.inr 0) (.inr 1) := p3.mpr h
    have h54 : ρ.toDigraph.Adj (.inr 2) (.inr 1) := p4.mp h34
    have hn45 : ¬ ρ.toDigraph.Adj (.inr 1) (.inr 2) := ρ.not_adj_symm h54
    have hn65 : ¬ ρ.toDigraph.Adj (.inr 3) (.inr 2) := mt p6.mp hn45
    have hn25 : ¬ ρ.toDigraph.Adj (.inl 1) (.inr 2) := mt p5.mpr hn65
    have h52 : ρ.toDigraph.Adj (.inr 2) (.inl 1) :=
      (ρ.isOrientationOf.adj_or_adj_of_adj h25).resolve_left hn25
    have h12 : ρ.toDigraph.Adj (.inl 0) (.inl 1) := p2.mpr h52
    exact ρ.not_adj_symm h (p1.mp h12)
  · have h12 : ρ.toDigraph.Adj (.inl 0) (.inl 1) := p1.mpr h
    have h52 : ρ.toDigraph.Adj (.inr 2) (.inl 1) := p2.mp h12
    have hn25 : ¬ ρ.toDigraph.Adj (.inl 1) (.inr 2) := ρ.not_adj_symm h52
    have hn65 : ¬ ρ.toDigraph.Adj (.inr 3) (.inr 2) := mt p5.mp hn25
    have hn45 : ¬ ρ.toDigraph.Adj (.inr 1) (.inr 2) := mt p6.mpr hn65
    have h54 : ρ.toDigraph.Adj (.inr 2) (.inr 1) :=
      (ρ.isOrientationOf.adj_or_adj_of_adj h45).resolve_left hn45
    have h34 : ρ.toDigraph.Adj (.inr 0) (.inr 1) := p4.mpr h54
    exact ρ.not_adj_symm (p3.mp h34) h

/-- Graph $G_1$ in **Example 2 (`\label{EX_2}`, Fig. 2)**: $K_{1,2}$ with all-adjacent marked
vertex $a$ and $V_1 = \{1, 2\}$ (`Fin 2`). -/
def example20_G1 : SimpleGraph (Fin 2 ⊕ Unit) where
  Adj x y := (match x, y with
    | .inl _, .inr () => true
    | .inr (), .inl _ => true
    | _, _ => false) = true
  symm := ⟨fun x y ↦ by decide +revert⟩
  loopless := ⟨fun x ↦ by decide +revert⟩

theorem example20_G1_allAdjacent : IsAllAdjacent example20_G1 (.inr ()) := by
  intro u hu
  cases u with
  | inl _ => rfl
  | inr v => cases v; exact absurd rfl hu

theorem not_hasSourceOrientation_example8_G' :
    ¬ HasSourceOrientation example8_G' (.inr ()) := by
  rintro ⟨ρ, hsrc⟩
  have h14 : example8_G'.Adj (.inr ()) (.inl 1) := rfl
  have h43 : example8_G'.Adj (.inl 1) (.inl 0) := rfl
  have hn3 : ¬ example8_G'.Adj (.inr ()) (.inl 0) := by simp [example8_G']
  have hm4 : ρ.toDigraph.Adj (.inr ()) (.inl 1) :=
    (ρ.isOrientationOf.adj_or_adj_of_adj h14).resolve_right (hsrc (.inl 1))
  have h34 : ρ.toDigraph.Adj (.inl 0) (.inl 1) :=
    (ρ.isTransitiveOrientationOf.adj_iff_of_p3 h14 h43 hn3).mp hm4
  have h25 : example8_G'.Adj (.inr ()) (.inl 2) := rfl
  have h56 : example8_G'.Adj (.inl 2) (.inl 3) := rfl
  have hn6 : ¬ example8_G'.Adj (.inr ()) (.inl 3) := by simp [example8_G']
  have hm5 : ρ.toDigraph.Adj (.inr ()) (.inl 2) :=
    (ρ.isOrientationOf.adj_or_adj_of_adj h25).resolve_right (hsrc (.inl 2))
  have h65 : ρ.toDigraph.Adj (.inl 3) (.inl 2) :=
    (ρ.isTransitiveOrientationOf.adj_iff_of_p3 h25 h56 hn6).mp hm5
  have h45 : example8_G'.Adj (.inl 1) (.inl 2) := rfl
  have hn35 : ¬ example8_G'.Adj (.inl 0) (.inl 2) := by simp [example8_G']
  have hn64 : ¬ example8_G'.Adj (.inl 3) (.inl 1) := by simp [example8_G']
  have h54' : ρ.toDigraph.Adj (.inl 2) (.inl 1) :=
    (ρ.isTransitiveOrientationOf.adj_iff_of_p3 h43.symm h45 hn35).mp h34
  have h45' : ρ.toDigraph.Adj (.inl 1) (.inl 2) :=
    (ρ.isTransitiveOrientationOf.adj_iff_of_p3 h56.symm h45.symm hn64).mp h65
  exact ρ.not_adj_symm h45' h54'

/-- **Example 2**: $b$ is neither a source nor a sink in any transitive
orientation of $G_2 = \text{example8\_G'}$, yet $G_1 \odot G_2$ is a comparability graph. -/
theorem isComparabilityGraph_splitRecomp_example20 :
    ¬ HasSourceOrientation example8_G' (.inr ()) ∧
    ¬ HasSinkOrientation example8_G' (.inr ()) ∧
    (splitRecomp example20_G1 example8_G').IsComparabilityGraph := by
  refine ⟨not_hasSourceOrientation_example8_G',
    mt hasSourceOrientation_iff_hasSinkOrientation.mpr not_hasSourceOrientation_example8_G', ?_⟩
  · refine ⟨⟨⟨fun x y ↦ (match x, y with
      | .inl _, .inr 1 => true
      | .inr 2, .inl _ => true
      | .inr 0, .inr 1 => true
      | .inr 2, .inr 3 => true
      | .inr 2, .inr 1 => true
      | _, _ => false) = true⟩, ⟨?_, ?_⟩, ?_⟩⟩
    · intro u v; decide +revert
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, splitRecomp,
        example20_G1, example8_G']
      rcases u with a | b <;> rcases v with c | d <;> decide +revert
    · intro a b c; decide +revert

end Examples

end Papers.arxiv_2401_01954
