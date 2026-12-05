module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Li, Ruhui Lu, Xueli Su, Shenggui
   Zhang, "The absence of monochromatic triangle implies various properly colored spanning
   trees", arXiv:2403.09082 (v3), https://arxiv.org/abs/2403.09082, DOI:
   https://doi.org/10.1016/j.disc.2026.115131. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.ProperWalk
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.Ramsey.GallaiRamsey
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Core Definitions and API for `arxiv-2403.09082`

Core definitions, structures, and `@[simp]` API lemmas for formalizing Ruonan Li, Ruhui Lu, Xueli
Su, and Shenggui Zhang, *"The absence of monochromatic triangle implies various properly colored
spanning trees"* (`arXiv:2403.09082v3`, *Discrete Mathematics*, DOI `10.1016/j.disc.2026.115131`).

## Main declarations

- Monochromatic-triangle-free edge colorings and color degrees (`IsMonoTriangleFree`,
  `minColorDegree`, `monoColorDegree`, `maxMonoDegree`, `colorSetBetween`,
  `CopyIsProperlyColored`, `HasProperlyColoredCopy`).
- Spanning subdivisions $\mathcal{T}(n, T_0)$ and Conjecture 1 (`IsSubdivisionOf`,
  `SpanningTreeSubdivisionConjecture`), constraint Ramsey number $g(S_k, C_3)$
  (`constraintRamseyStarTriangle`), and $k$-spiders (`SpiderGraph`).
- Extensible edge-colored structures from Section 2 (`IsCenterEdge`, `IsPCPathList`,
  `NiceShovel`, `NiceShortBowtie`, `NiceLongBowtie`, `IsNiceBowtieAt`, `IsNiceOctopus`).
- Monochromatic-triangle-free multipartite tournaments (`IsMonoC3FreeTournament`) and directed
  spider-like trees $T^*_{\ell_2,\dots,\ell_k}$ (`DirectedTreeStar`).

## Source correspondence

- `main-submit.tex` (`arXiv:2403.09082v3`): Sections 1, 2, 3, and 4
  definitions.
-/

public section

namespace Papers.arxiv_2403_09082

open SimpleGraph Finset

section ColoringsAndDegrees

variable {V W K K' : Type*} {G : SimpleGraph V}

/-- An edge labeling `C : G.EdgeLabeling K` is *mono-$C_3$-free* (`IsMonoTriangleFree`) if it
contains no monochromatic triangle `(⊤ : SimpleGraph (Fin 3))`. -/
def IsMonoTriangleFree (C : G.EdgeLabeling K) : Prop :=
  ¬ C.HasMonoCopy (⊤ : SimpleGraph (Fin 3))

lemma isMonoTriangleFree_def (C : G.EdgeLabeling K) :
    IsMonoTriangleFree C = ¬ C.HasMonoCopy (⊤ : SimpleGraph (Fin 3)) := by
  rfl

@[simp, grind =]
theorem isMonoTriangleFree_iff {C : G.EdgeLabeling K} :
    IsMonoTriangleFree C ↔ ¬ C.HasMonoCopy (⊤ : SimpleGraph (Fin 3)) :=
  Iff.rfl

/-- Vertex-triple characterization of `IsMonoTriangleFree`: no three distinct vertices form a
triangle in `G` whose three edges share the same color under `C`. -/
theorem isMonoTriangleFree_iff_forall {C : G.EdgeLabeling K} :
    IsMonoTriangleFree C ↔
      ∀ u v w : V, ∀ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
        ¬ (C.get u v huv = C.get v w hvw ∧ C.get v w hvw = C.get w u hwu) := by
  classical
  rw [isMonoTriangleFree_iff, EdgeLabeling.hasMonoCopy_iff_exists_copy]
  constructor
  · intro hno u v w huv hvw hwu ⟨h1, h2⟩
    apply hno
    let f : (⊤ : SimpleGraph (Fin 3)) →g G :=
      { toFun := ![u, v, w]
        map_rel' := by
          intro a b hab
          fin_cases a <;> fin_cases b <;>
            simp only [top_adj, ne_eq, not_true_eq_false] at hab <;>
            first | exact huv | exact huv.symm | exact hvw | exact hvw.symm |
              exact hwu | exact hwu.symm }
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab huv.ne
      · exact absurd hab hwu.ne.symm
      · exact absurd hab huv.ne.symm
      · rfl
      · exact absurd hab hvw.ne
      · exact absurd hab hwu.ne
      · exact absurd hab hvw.ne.symm
      · rfl
    refine ⟨C.get u v huv, ⟨f, hinj⟩, fun {a b} hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp only [top_adj, ne_eq, not_true_eq_false] at hab
    · rfl
    · exact (EdgeLabeling.get_comm (C := C) ..).trans (h1.trans h2).symm
    · exact EdgeLabeling.get_comm (C := C) ..
    · exact h1.symm
    · exact (h1.trans h2).symm
    · rw [EdgeLabeling.get_comm]; exact h1.symm
  · rintro hall ⟨c, f, hf⟩
    have huv : G.Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
    have hvw : G.Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
    have hwu : G.Adj (f 2) (f 0) := f.toHom.map_adj (by decide)
    exact hall (f 0) (f 1) (f 2) huv hvw hwu
      ⟨(hf (by decide)).trans (hf (by decide)).symm,
       (hf (by decide)).trans (hf (by decide)).symm⟩

/-- Alternate simple triple statement for `IsMonoTriangleFree` on `TopEdgeLabeling`. -/
theorem isMonoTriangleFree_top_iff {C : TopEdgeLabeling V K} :
    IsMonoTriangleFree C ↔
      ∀ {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u),
        C.get u v huv = C.get v w hvw → C.get v w hvw ≠ C.get w u hwu := by
  rw [isMonoTriangleFree_iff_forall]
  exact ⟨fun h u v w huv hvw hwu h1 h2 ↦ h u v w huv hvw hwu ⟨h1, h2⟩,
    fun h u v w huv hvw hwu ⟨h1, h2⟩ ↦ h huv hvw hwu h1 h2⟩

/-- Pulling back a mono-$C_3$-free edge labeling along a copy preserves `IsMonoTriangleFree`. -/
theorem IsMonoTriangleFree.pullback {G' : SimpleGraph W} {C : G.EdgeLabeling K}
    (hC : IsMonoTriangleFree C) (f : Copy G' G) :
    IsMonoTriangleFree (C.pullback f.toHom) := by
  rw [isMonoTriangleFree_iff_forall] at hC ⊢
  intro u v w huv hvw hwu ⟨h1, h2⟩
  exact hC (f u) (f v) (f w) (f.toHom.map_adj huv) (f.toHom.map_adj hvw)
    (f.toHom.map_adj hwu) ⟨h1, h2⟩

/-- Pulling back a mono-$C_3$-free edge labeling along an injective homomorphism preserves
`IsMonoTriangleFree`. -/
theorem IsMonoTriangleFree.pullback_hom {G' : SimpleGraph W} {C : G.EdgeLabeling K}
    (hC : IsMonoTriangleFree C) (f : G' →g G) (hf : Function.Injective f) :
    IsMonoTriangleFree (C.pullback f) :=
  hC.pullback ⟨f, hf⟩

/-- Post-composing a mono-$C_3$-free labeling with an injective map preserves `IsMonoTriangleFree`.
-/
theorem IsMonoTriangleFree.compRight_of_injective {C : G.EdgeLabeling K}
    (hC : IsMonoTriangleFree C) {g : K → K'} (hg : Function.Injective g) :
    IsMonoTriangleFree (C.compRight g) := by
  rw [isMonoTriangleFree_iff_forall] at hC ⊢
  intro u v w huv hvw hwu ⟨h1, h2⟩
  exact hC u v w huv hvw hwu ⟨hg h1, hg h2⟩

/-- Shortcut for `C.get u v _` when `C` is mono-$C_3$-free: if two edges of a triangle share
a color, the third edge has a different color. -/
theorem IsMonoTriangleFree.ne_third {C : G.EdgeLabeling K} (hC : IsMonoTriangleFree C)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (heq : C.get u v huv = C.get v w hvw) : C.get u v huv ≠ C.get w u hwu := by
  intro h2
  exact (isMonoTriangleFree_iff_forall.mp hC) u v w huv hvw hwu ⟨heq, heq.symm.trans h2⟩

/-- Minimum color degree `δ^c(G)` over nonempty finite vertex sets. -/
noncomputable def minColorDegree [Fintype V] [Nonempty V] (C : G.EdgeLabeling K) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun v ↦ C.colorDegree v)

lemma minColorDegree_def [Fintype V] [Nonempty V] (C : G.EdgeLabeling K) :
    minColorDegree C = Finset.univ.inf' Finset.univ_nonempty (fun v ↦ C.colorDegree v) := by
  rfl

theorem minColorDegree_le [Fintype V] [Nonempty V] (C : G.EdgeLabeling K) (v : V) :
    minColorDegree C ≤ C.colorDegree v :=
  Finset.inf'_le (fun u ↦ C.colorDegree u) (Finset.mem_univ v)

/-- Monochromatic degree of `v` in color `c`: number of neighbors `u` of `v` with `col(uv) = c`. -/
noncomputable def monoColorDegree (C : G.EdgeLabeling K) (v : V) (c : K) : ℕ :=
  {u : V | ∃ h : G.Adj v u, C.get v u h = c}.ncard

lemma monoColorDegree_def (C : G.EdgeLabeling K) (v : V) (c : K) :
    monoColorDegree C v c = {u : V | ∃ h : G.Adj v u, C.get v u h = c}.ncard := by
  rfl

/-- Maximum monochromatic degree `Δ^{mon}_G(v)` of vertex `v` under edge labeling `C`. -/
noncomputable def maxMonoDegree (C : G.EdgeLabeling K) (v : V) : ℕ :=
  sSup {m : ℕ | ∃ c ∈ C.incidentColorSet v, monoColorDegree C v c = m}

lemma maxMonoDegree_def (C : G.EdgeLabeling K) (v : V) :
    maxMonoDegree C v = sSup {m : ℕ | ∃ c ∈ C.incidentColorSet v, monoColorDegree C v c = m} := by
  rfl

/-- Exact maximum property for `maxMonoDegree`: bounded above by `Nat.card V`, and attained at
some color whenever `v` has at least one incident edge. -/
theorem monoColorDegree_le_maxMonoDegree [Finite V] (C : G.EdgeLabeling K) (v : V) (c : K) :
    monoColorDegree C v c ≤ maxMonoDegree C v := by
  by_cases hc : c ∈ C.incidentColorSet v
  · refine le_csSup ⟨Nat.card V, ?_⟩ ⟨c, hc, rfl⟩
    rintro m ⟨d, -, rfl⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq (Set.ncard_univ V)
  · have hemp : {u : V | ∃ h : G.Adj v u, C.get v u h = c} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, rfl⟩; exact hc ⟨u, h, rfl⟩
    rw [monoColorDegree_def, hemp, Set.ncard_empty]
    exact Nat.zero_le _

theorem exists_monoColorDegree_eq_maxMonoDegree [Finite V] (C : G.EdgeLabeling K) {v : V}
    (hne : (C.incidentColorSet v).Nonempty) :
    ∃ c ∈ C.incidentColorSet v, monoColorDegree C v c = maxMonoDegree C v := by
  have hS_ne : {m : ℕ | ∃ c ∈ C.incidentColorSet v, monoColorDegree C v c = m}.Nonempty :=
    let ⟨c, hc⟩ := hne; ⟨monoColorDegree C v c, c, hc, rfl⟩
  have hS_bdd : BddAbove {m : ℕ | ∃ c ∈ C.incidentColorSet v, monoColorDegree C v c = m} :=
    ⟨Nat.card V, by
      rintro m ⟨d, -, rfl⟩
      exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq (Set.ncard_univ V)⟩
  exact Nat.sSup_mem hS_ne hS_bdd

theorem incidentColorSet_nonempty_of_maxMonoDegree_pos (C : G.EdgeLabeling K) {v : V}
    (hpos : 0 < maxMonoDegree C v) : (C.incidentColorSet v).Nonempty := by
  by_contra hemp
  have hS : {m : ℕ | ∃ c ∈ C.incidentColorSet v, monoColorDegree C v c = m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨c, hc, -⟩
    exact hemp ⟨c, hc⟩
  rw [maxMonoDegree_def, hS] at hpos
  simp at hpos

/-- Set of colors appearing on edges between subsets `V₁` and `V₂` in `G`. -/
def colorSetBetween (C : G.EdgeLabeling K) (V₁ V₂ : Set V) : Set K :=
  {c : K | ∃ u ∈ V₁, ∃ v ∈ V₂, ∃ h : G.Adj u v, C.get u v h = c}

lemma colorSetBetween_def (C : G.EdgeLabeling K) (V₁ V₂ : Set V) :
    colorSetBetween C V₁ V₂ =
      {c : K | ∃ u ∈ V₁, ∃ v ∈ V₂, ∃ h : G.Adj u v, C.get u v h = c} := by
  rfl

@[simp, grind =]
theorem mem_colorSetBetween_iff {C : G.EdgeLabeling K} {V₁ V₂ : Set V} {c : K} :
    c ∈ colorSetBetween C V₁ V₂ ↔ ∃ u ∈ V₁, ∃ v ∈ V₂, ∃ h : G.Adj u v, C.get u v h = c :=
  Iff.rfl

/-- A copy `f : Copy H G` is *properly colored* under `C : G.EdgeLabeling K` if the pulled-back
edge labeling `C.pullback f.toHom` on `H` is a proper edge coloring. -/
def CopyIsProperlyColored {H : SimpleGraph W} (f : Copy H G) (C : G.EdgeLabeling K) : Prop :=
  H.IsProperEdgeColoring (C.pullback f.toHom)

lemma copyIsProperlyColored_def {H : SimpleGraph W} (f : Copy H G) (C : G.EdgeLabeling K) :
    CopyIsProperlyColored f C = H.IsProperEdgeColoring (C.pullback f.toHom) := by
  rfl

@[simp, grind =]
theorem copyIsProperlyColored_iff {H : SimpleGraph W} {f : Copy H G} {C : G.EdgeLabeling K} :
    CopyIsProperlyColored f C ↔ H.IsProperEdgeColoring (C.pullback f.toHom) :=
  Iff.rfl

/-- `G` contains a properly colored copy of `H` under edge labeling `C`. -/
def HasProperlyColoredCopy (C : G.EdgeLabeling K) (H : SimpleGraph W) : Prop :=
  ∃ f : Copy H G, CopyIsProperlyColored f C

lemma hasProperlyColoredCopy_def (C : G.EdgeLabeling K) (H : SimpleGraph W) :
    HasProperlyColoredCopy C H = ∃ f : Copy H G, CopyIsProperlyColored f C := by
  rfl

@[simp, grind =]
theorem hasProperlyColoredCopy_iff {C : G.EdgeLabeling K} {H : SimpleGraph W} :
    HasProperlyColoredCopy C H ↔ ∃ f : Copy H G, CopyIsProperlyColored f C :=
  Iff.rfl

theorem HasProperlyColoredCopy.of_pullback {G' : SimpleGraph W} {U : Type*} {H : SimpleGraph U}
    {C : G.EdgeLabeling K} (g : Copy G' G)
    (h : HasProperlyColoredCopy (C.pullback g.toHom) H) : HasProperlyColoredCopy C H := by
  obtain ⟨f, hf⟩ := h
  refine ⟨g.comp f, ?_⟩
  rw [copyIsProperlyColored_iff, EdgeLabeling.pullback_comp_copy]
  exact hf

theorem HasProperlyColoredCopy.of_target_iso {U : Type*} {H₁ : SimpleGraph W} {H₂ : SimpleGraph U}
    {C : G.EdgeLabeling K} (e : H₁ ≃g H₂) (h : HasProperlyColoredCopy C H₁) :
    HasProperlyColoredCopy C H₂ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.comp e.symm.toCopy, ?_⟩
  rw [copyIsProperlyColored_iff, EdgeLabeling.pullback_comp_copy]
  exact hf.pullback_of_injective e.symm.toHom e.symm.injective

end ColoringsAndDegrees

section SubdivisionsSpidersAndRamsey

variable {V W : Type*}

/-- A graph `T : SimpleGraph V` is a *subdivision* of `T₀ : SimpleGraph W` (`IsSubdivisionOf T₀ T`)
if there is a spanning topological minor model `(f, P)` of `T₀` in `T` whose edge paths
`(P h).edges` exhaust every edge of `T` (so `T` arises from `T₀` purely by replacing edges with
internally disjoint simple paths, with no extra edges between branch or subdivision vertices). -/
def IsSubdivisionOf (T₀ : SimpleGraph W) (T : SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, T₀.Adj u v → T.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : T₀.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : T₀.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : T₀.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : T₀.Adj u₁ v₁) (h₂ : T₀.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
      (∀ z : V, (∃ w : W, f w = z) ∨ ∃ (u v : W) (h : T₀.Adj u v), z ∈ (P h).support) ∧
      (∀ ⦃a b : V⦄, T.Adj a b → ∃ (u v : W) (h : T₀.Adj u v), s(a, b) ∈ (P h).edges)

lemma isSubdivisionOf_def (T₀ : SimpleGraph W) (T : SimpleGraph V) :
    IsSubdivisionOf T₀ T =
      (∃ f : W → V, Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, T₀.Adj u v → T.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : T₀.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : T₀.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : T₀.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : T₀.Adj u₁ v₁) (h₂ : T₀.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
          (∀ z : V, (∃ w : W, f w = z) ∨ ∃ (u v : W) (h : T₀.Adj u v), z ∈ (P h).support) ∧
          (∀ ⦃a b : V⦄, T.Adj a b → ∃ (u v : W) (h : T₀.Adj u v), s(a, b) ∈ (P h).edges)) := by
  rfl

@[simp, grind =]
theorem isSubdivisionOf_iff {T₀ : SimpleGraph W} {T : SimpleGraph V} :
    IsSubdivisionOf T₀ T ↔
      ∃ f : W → V, Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, T₀.Adj u v → T.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : T₀.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : T₀.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : T₀.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : T₀.Adj u₁ v₁) (h₂ : T₀.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
          (∀ z : V, (∃ w : W, f w = z) ∨ ∃ (u v : W) (h : T₀.Adj u v), z ∈ (P h).support) ∧
          (∀ ⦃a b : V⦄, T.Adj a b → ∃ (u v : W) (h : T₀.Adj u v), s(a, b) ∈ (P h).edges) :=
  Iff.rfl

/-- Every subdivision of `T₀` in `T` realizes `T₀` as a topological minor of `T`. -/
theorem IsSubdivisionOf.isTopologicalMinor {T₀ : SimpleGraph W} {T : SimpleGraph V}
    (h : IsSubdivisionOf T₀ T) : T₀.IsTopologicalMinor T := by
  obtain ⟨f, hf, P, h1, h2, h3, h4, -, -⟩ := h
  exact ⟨f, hf, P, h1, h2, h3, h4⟩

/-- Every graph is a subdivision of itself (`T ∈ \mathcal{T}(n, T)`). -/
theorem isSubdivisionOf_refl (T : SimpleGraph V) : IsSubdivisionOf T T := by
  refine ⟨id, Function.injective_id, fun _ _ h ↦ h.toWalk, ?_, ?_, ?_, ?_,
    fun z ↦ .inl ⟨z, rfl⟩, fun a b hab ↦ ⟨a, b, hab, by simp⟩⟩
  · intro _ _ _; rfl
  · intro _ _ h; exact Walk.IsPath.mk' (by simp [Adj.toWalk, h.ne])
  · intro _ _ h w hw; simpa [Adj.toWalk] using hw
  · intro _ _ _ _ _ _ _ z hz₁ hz₂
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz₁ hz₂
    exact ⟨hz₁, hz₂⟩

/-- Transporting `IsSubdivisionOf` across a target isomorphism `T₁ ≃g T₂`. -/
theorem Iso.isSubdivisionOf_iff {U : Type*} {T₀ : SimpleGraph W} {T₁ : SimpleGraph V}
    {T₂ : SimpleGraph U} (e : T₁ ≃g T₂) :
    IsSubdivisionOf T₀ T₁ ↔ IsSubdivisionOf T₀ T₂ := by
  constructor
  · rintro ⟨f, hf, P, hsymm, hpath, havoid, hdisj, hcov, hedge⟩
    refine ⟨e ∘ f, e.injective.comp hf, fun _ _ h ↦ (P h).map e.toHom, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v h; dsimp; rw [hsymm h, Walk.reverse_map]
    · intro u v h; exact (hpath h).map e.injective
    · intro u v h w hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨z, hz, hzeq⟩ := hw
      exact havoid h w (e.injective hzeq ▸ hz)
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
      rw [Walk.support_map, List.mem_map] at hz₁ hz₂
      obtain ⟨z₁, hz₁', rfl⟩ := hz₁
      obtain ⟨z₂, hz₂', hzeq⟩ := hz₂
      rcases hdisj h₁ h₂ hne z₁ hz₁' (e.injective hzeq ▸ hz₂') with ⟨hL, hR⟩
      exact ⟨hL.imp (congrArg e) (congrArg e), hR.imp (congrArg e) (congrArg e)⟩
    · intro z
      rcases hcov (e.symm z) with ⟨w, hw⟩ | ⟨u, v, h, hz⟩
      · exact .inl ⟨w, by simp [hw]⟩
      · exact .inr ⟨u, v, h, Walk.support_map e.toHom (P h) ▸ List.mem_map.mpr
          ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
    · intro a b hab
      have hab' : T₁.Adj (e.symm a) (e.symm b) := e.symm.toHom.map_adj hab
      obtain ⟨u, v, h, he⟩ := hedge hab'
      refine ⟨u, v, h, ?_⟩
      rw [Walk.edges_map, List.mem_map]
      refine ⟨s(e.symm a, e.symm b), he, ?_⟩
      simp
  · rintro ⟨f, hf, P, hsymm, hpath, havoid, hdisj, hcov, hedge⟩
    refine ⟨e.symm ∘ f, e.symm.injective.comp hf, fun _ _ h ↦ (P h).map e.symm.toHom,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v h; dsimp; rw [hsymm h, Walk.reverse_map]
    · intro u v h; exact (hpath h).map e.symm.injective
    · intro u v h w hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨z, hz, hzeq⟩ := hw
      exact havoid h w (e.symm.injective hzeq ▸ hz)
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
      rw [Walk.support_map, List.mem_map] at hz₁ hz₂
      obtain ⟨z₁, hz₁', rfl⟩ := hz₁
      obtain ⟨z₂, hz₂', hzeq⟩ := hz₂
      rcases hdisj h₁ h₂ hne z₁ hz₁' (e.symm.injective hzeq ▸ hz₂') with ⟨hL, hR⟩
      exact ⟨hL.imp (congrArg e.symm) (congrArg e.symm),
        hR.imp (congrArg e.symm) (congrArg e.symm)⟩
    · intro z
      rcases hcov (e z) with ⟨w, hw⟩ | ⟨u, v, h, hz⟩
      · exact .inl ⟨w, by simp [hw]⟩
      · exact .inr ⟨u, v, h, Walk.support_map e.symm.toHom (P h) ▸ List.mem_map.mpr
          ⟨e z, hz, e.symm_apply_apply z⟩⟩
    · intro a b hab
      have hab' : T₂.Adj (e a) (e b) := e.toHom.map_adj hab
      obtain ⟨u, v, h, he⟩ := hedge hab'
      refine ⟨u, v, h, ?_⟩
      rw [Walk.edges_map, List.mem_map]
      refine ⟨s(e a, e b), he, ?_⟩
      simp

/-- **Conjecture 1** (`\label{conj:spanning tree}`, `arXiv:2403.09082v3`): for every fixed
tree `T₀`, there exists `f(T₀)` such that for every `n ≥ f(T₀)`, every `n`-vertex subdivision
`T` of `T₀`, and every mono-$C_3$-free edge coloring of `K_n`, there is a properly colored
copy of `T` in `K_n`. -/
def SpanningTreeSubdivisionConjecture : Prop :=
  ∀ (W : Type) [Fintype W] (T₀ : SimpleGraph W), T₀.IsTree →
    ∃ f : ℕ, ∀ (n : ℕ), f ≤ n →
    ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n → T.IsTree → IsSubdivisionOf T₀ T →
    ∀ (K : Type) (C : TopEdgeLabeling (Fin n) K),
      IsMonoTriangleFree C → HasProperlyColoredCopy C T

lemma spanningTreeSubdivisionConjecture_def :
    SpanningTreeSubdivisionConjecture =
      (∀ (W : Type) [Fintype W] (T₀ : SimpleGraph W), T₀.IsTree →
        ∃ f : ℕ, ∀ (n : ℕ), f ≤ n →
        ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
          Fintype.card V = n → T.IsTree → IsSubdivisionOf T₀ T →
        ∀ (K : Type) (C : TopEdgeLabeling (Fin n) K),
          IsMonoTriangleFree C → HasProperlyColoredCopy C T) := by
  rfl

/-- Equivalence unfolding `SpanningTreeSubdivisionConjecture` (`Conjecture 1`, `v3`). -/
theorem spanningTreeSubdivisionConjecture_iff :
    SpanningTreeSubdivisionConjecture ↔
      ∀ (W : Type) [Fintype W] (T₀ : SimpleGraph W), T₀.IsTree →
        ∃ f : ℕ, ∀ (n : ℕ), f ≤ n →
        ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
          Fintype.card V = n → T.IsTree → IsSubdivisionOf T₀ T →
        ∀ (K : Type) (C : TopEdgeLabeling (Fin n) K),
          IsMonoTriangleFree C → HasProperlyColoredCopy C T :=
  Iff.rfl

/-- Canonical `k`-spider with leg lengths `legs : Fin k → ℕ` (`k ≥ 3` and `1 ≤ legs i`).
Uses PaperLib's canonical `SimpleGraph.spiderGraph`. -/
abbrev SpiderGraph {k : ℕ} (legs : Fin k → ℕ) :
    SimpleGraph (Option (Σ i : Fin k, Fin (legs i))) :=
  SimpleGraph.spiderGraph legs

/-- Constraint Ramsey number `g(S_k, C_3)`: the maximum `N` such that there exists an edge-colored
`K_N` avoiding both a rainbow `k`-star `S_k` and a monochromatic triangle `C_3`. -/
noncomputable def constraintRamseyStarTriangle (k : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ (K : Type) (C : TopEdgeLabeling (Fin N) K),
    IsMonoTriangleFree C ∧ ¬ C.HasRainbowCopy (starGraph (0 : Fin (k + 1)))}

lemma constraintRamseyStarTriangle_def (k : ℕ) :
    constraintRamseyStarTriangle k =
      sSup {N : ℕ | ∃ (K : Type) (C : TopEdgeLabeling (Fin N) K),
        IsMonoTriangleFree C ∧ ¬ C.HasRainbowCopy (starGraph (0 : Fin (k + 1)))} := by
  rfl

end SubdivisionsSpidersAndRamsey

section ExtensibleStructures

variable {V K : Type*} {G : SimpleGraph V}

/-- Definition 1 (`Center edge of a colored triangle`): an edge `u v` of triangle `{u, v, w}`
is a center edge if its color differs from both of the other two edges of the triangle. -/
def IsCenterEdge (C : G.EdgeLabeling K) (u v w : V) : Prop :=
  ∃ (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w),
    C.get u v huv ≠ C.get u w huw ∧ C.get u v huv ≠ C.get v w hvw

lemma isCenterEdge_def (C : G.EdgeLabeling K) (u v w : V) :
    IsCenterEdge C u v w =
      (∃ (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w),
        C.get u v huv ≠ C.get u w huw ∧ C.get u v huv ≠ C.get v w hvw) := by
  rfl

@[simp, grind =]
theorem isCenterEdge_iff {C : G.EdgeLabeling K} {u v w : V} :
    IsCenterEdge C u v w ↔
      ∃ (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w),
        C.get u v huv ≠ C.get u w huw ∧ C.get u v huv ≠ C.get v w hvw :=
  Iff.rfl

theorem IsCenterEdge.symm {C : G.EdgeLabeling K} {u v w : V} (h : IsCenterEdge C u v w) :
    IsCenterEdge C v u w := by
  rcases h with ⟨huv, huw, hvw, h1, h2⟩
  refine ⟨huv.symm, hvw, huw, ?_, ?_⟩
  · rwa [EdgeLabeling.get_comm]
  · rwa [EdgeLabeling.get_comm]

theorem IsCenterEdge.distinct {C : G.EdgeLabeling K} {u v w : V} (h : IsCenterEdge C u v w) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  rcases h with ⟨huv, huw, hvw, _⟩
  exact ⟨huv.ne, huw.ne, hvw.ne⟩

/-- Simple list characterization of a properly colored path in `G` under `C`. -/
def IsPCPathList (C : G.EdgeLabeling K) (P : List V) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj ∧
    ∀ (i : ℕ) (hi : i + 2 < P.length),
      ∃ (h₁ : G.Adj (P[i]'(by omega)) (P[i + 1]'(by omega)))
        (h₂ : G.Adj (P[i + 1]'(by omega)) (P[i + 2]'hi)),
        C.get (P[i]'(by omega)) (P[i + 1]'(by omega)) h₁ ≠
          C.get (P[i + 1]'(by omega)) (P[i + 2]'hi) h₂

lemma isPCPathList_def (C : G.EdgeLabeling K) (P : List V) :
    IsPCPathList C P =
      (P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj ∧
        ∀ (i : ℕ) (hi : i + 2 < P.length),
          ∃ (h₁ : G.Adj (P[i]'(by omega)) (P[i + 1]'(by omega)))
            (h₂ : G.Adj (P[i + 1]'(by omega)) (P[i + 2]'hi)),
            C.get (P[i]'(by omega)) (P[i + 1]'(by omega)) h₁ ≠
              C.get (P[i + 1]'(by omega)) (P[i + 2]'hi) h₂) := by
  rfl

@[simp, grind =]
theorem isPCPathList_iff {C : G.EdgeLabeling K} {P : List V} :
    IsPCPathList C P ↔
      P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj ∧
        ∀ (i : ℕ) (hi : i + 2 < P.length),
          ∃ (h₁ : G.Adj (P[i]'(by omega)) (P[i + 1]'(by omega)))
            (h₂ : G.Adj (P[i + 1]'(by omega)) (P[i + 2]'hi)),
            C.get (P[i]'(by omega)) (P[i + 1]'(by omega)) h₁ ≠
              C.get (P[i + 1]'(by omega)) (P[i + 2]'hi) h₂ :=
  Iff.rfl

theorem isPCPathList_singleton (C : G.EdgeLabeling K) (v : V) : IsPCPathList C [v] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v, fun _ hi ↦ by simp at hi⟩

theorem isPCPathList_pair (C : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    IsPCPathList C [u, v] :=
  ⟨List.cons_ne_nil _ _, by simp [h.ne], List.isChain_pair.mpr h, fun _ hi ↦ by simp at hi⟩

theorem IsPCPathList.ne_nil {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P) :
    P ≠ [] := hP.1

theorem IsPCPathList.nodup {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P) :
    P.Nodup := hP.2.1

theorem IsPCPathList.isChain {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P) :
    P.IsChain G.Adj := hP.2.2.1

theorem IsPCPathList.length_pos {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P) :
    0 < P.length := List.length_pos_iff.mpr hP.ne_nil

theorem IsPCPathList.adj_getElem {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P)
    {i : ℕ} (hi : i + 1 < P.length) : G.Adj (P[i]'(by omega)) (P[i + 1]'hi) :=
  (List.isChain_iff_getElem.mp hP.isChain) i hi

theorem IsPCPathList.reverse {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P) :
    IsPCPathList C P.reverse := by
  have hlen : P.reverse.length = P.length := List.length_reverse
  have hchain : P.reverse.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [hlen] at hi
    have hri : P.reverse[i]'(by rw [hlen]; omega) = P[P.length - 2 - i + 1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hri1 : P.reverse[i + 1]'(by rw [hlen]; omega) = P[P.length - 2 - i]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [hri, hri1]
    exact (hP.adj_getElem (i := P.length - 2 - i) (by omega)).symm
  refine ⟨List.reverse_ne_nil_iff.mpr hP.ne_nil, List.nodup_reverse.mpr hP.nodup, hchain,
    fun i hi ↦ ?_⟩
  rw [hlen] at hi
  let j := P.length - 3 - i
  have hj : j + 2 < P.length := by omega
  obtain ⟨h₁, h₂, hne⟩ := hP.2.2.2 j hj
  have hri : P.reverse[i]'(by rw [hlen]; omega) = P[j + 2]'hj := by
    rw [List.getElem_reverse]; congr 1; omega
  have hri1 : P.reverse[i + 1]'(by rw [hlen]; omega) = P[j + 1]'(by omega) := by
    rw [List.getElem_reverse]; congr 1; omega
  have hri2 : P.reverse[i + 2]'(by rw [hlen]; omega) = P[j]'(by omega) := by
    rw [List.getElem_reverse]; congr 1; omega
  have ha1 : G.Adj (P.reverse[i]'(by rw [hlen]; omega))
      (P.reverse[i + 1]'(by rw [hlen]; omega)) := by rw [hri, hri1]; exact h₂.symm
  have ha2 : G.Adj (P.reverse[i + 1]'(by rw [hlen]; omega))
      (P.reverse[i + 2]'(by rw [hlen]; omega)) := by rw [hri1, hri2]; exact h₁.symm
  refine ⟨ha1, ha2, fun heq ↦ ?_⟩
  have hc1 : C.get (P.reverse[i]'(by rw [hlen]; omega))
      (P.reverse[i + 1]'(by rw [hlen]; omega)) ha1 = C.get _ _ h₂ := by
    simp only [hri, hri1]; exact EdgeLabeling.get_comm ..
  have hc2 : C.get (P.reverse[i + 1]'(by rw [hlen]; omega))
      (P.reverse[i + 2]'(by rw [hlen]; omega)) ha2 = C.get _ _ h₁ := by
    simp only [hri1, hri2]; exact EdgeLabeling.get_comm ..
  exact hne (hc2.symm.trans (heq.symm.trans hc1))

theorem IsPCPathList.take {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P)
    {m : ℕ} (hm : 1 ≤ m) : IsPCPathList C (P.take m) := by
  refine ⟨?_, hP.nodup.sublist (List.take_sublist m P), hP.isChain.take m, fun i hi ↦ ?_⟩
  · intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_take, List.length_nil] at hlen
    have := hP.length_pos
    omega
  · rw [List.length_take] at hi
    have hi2 : i + 2 < P.length := by omega
    obtain ⟨h₁, h₂, hne⟩ := hP.2.2.2 i hi2
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem_take, List.getElem_take]; exact h₁
    · rw [List.getElem_take, List.getElem_take]; exact h₂
    · simp only [List.getElem_take]; exact hne

theorem IsPCPathList.drop {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P)
    {m : ℕ} (hm : m < P.length) : IsPCPathList C (P.drop m) := by
  refine ⟨?_, hP.nodup.sublist (List.drop_sublist m P), hP.isChain.drop m, fun i hi ↦ ?_⟩
  · intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_drop, List.length_nil] at hlen
    omega
  · rw [List.length_drop] at hi
    obtain ⟨h₁, h₂, hne⟩ := hP.2.2.2 (m + i) (by omega)
    have he1 : (P.drop m)[i]'(by rw [List.length_drop]; omega) = P[m + i]'(by omega) :=
      List.getElem_drop
    have he2 : (P.drop m)[i + 1]'(by rw [List.length_drop]; omega) = P[m + i + 1]'(by omega) := by
      simp [Nat.add_assoc]
    have he3 : (P.drop m)[i + 2]'(by rw [List.length_drop]; omega) = P[m + i + 2]'(by omega) := by
      simp [Nat.add_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [he1, he2]; exact h₁
    · rw [he2, he3]; exact h₂
    · simp only [he1, he2, he3]; exact hne

theorem IsPCPathList.cons {C : G.EdgeLabeling K} {u v : V} {vs : List V}
    (hu : u ∉ v :: vs) (huv : G.Adj u v) (hP : IsPCPathList C (v :: vs))
    (hcol : ∀ w ∈ vs.head?, ∃ (h₁ : G.Adj u v) (h₂ : G.Adj v w),
      C.get u v h₁ ≠ C.get v w h₂) :
    IsPCPathList C (u :: v :: vs) := by
  refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu, hP.nodup⟩,
    List.isChain_cons_cons.mpr ⟨huv, hP.isChain⟩, fun i hi ↦ ?_⟩
  cases i with
  | zero =>
    cases vs with
    | nil => simp at hi
    | cons w ws =>
      obtain ⟨h₁, h₂, hne⟩ := hcol w rfl
      exact ⟨h₁, h₂, hne⟩
  | succ i =>
    exact hP.2.2.2 i (by simpa using hi)

/-- Clean non-dependent list predicate for a nice `t`-shovel (`Def. 2`): `P = w₁ :: rest`
(`t = rest.length + 1 ≥ 1`), triangle `{w₁, u₂, u₃}` disjoint from `rest` with center edge
`u₂ u₃`, and when `rest = w₂ :: rest'`, `col(w₁ w₂) ∉ {col(w₁ u₂), col(w₁ u₃)}`. -/
def NiceShovel (C : G.EdgeLabeling K) (w₁ : V) (rest : List V) (u₂ u₃ : V) : Prop :=
  IsPCPathList C (w₁ :: rest) ∧ u₂ ∉ w₁ :: rest ∧ u₃ ∉ w₁ :: rest ∧
    IsCenterEdge C u₂ u₃ w₁ ∧
    (∀ (w₂ : V) (rest' : List V), rest = w₂ :: rest' →
      ∀ (hw₁₂ : G.Adj w₁ w₂) (hwu₂ : G.Adj w₁ u₂) (hwu₃ : G.Adj w₁ u₃),
        C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₂ hwu₂ ∧ C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₃ hwu₃)

lemma niceShovel_def (C : G.EdgeLabeling K) (w₁ : V) (rest : List V) (u₂ u₃ : V) :
    NiceShovel C w₁ rest u₂ u₃ =
      (IsPCPathList C (w₁ :: rest) ∧ u₂ ∉ w₁ :: rest ∧ u₃ ∉ w₁ :: rest ∧
        IsCenterEdge C u₂ u₃ w₁ ∧
        (∀ (w₂ : V) (rest' : List V), rest = w₂ :: rest' →
          ∀ (hw₁₂ : G.Adj w₁ w₂) (hwu₂ : G.Adj w₁ u₂) (hwu₃ : G.Adj w₁ u₃),
            C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₂ hwu₂ ∧ C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₃ hwu₃)) := by
  rfl

@[simp, grind =]
theorem niceShovel_iff {C : G.EdgeLabeling K} {w₁ : V} {rest : List V} {u₂ u₃ : V} :
    NiceShovel C w₁ rest u₂ u₃ ↔
      IsPCPathList C (w₁ :: rest) ∧ u₂ ∉ w₁ :: rest ∧ u₃ ∉ w₁ :: rest ∧
        IsCenterEdge C u₂ u₃ w₁ ∧
        (∀ (w₂ : V) (rest' : List V), rest = w₂ :: rest' →
          ∀ (hw₁₂ : G.Adj w₁ w₂) (hwu₂ : G.Adj w₁ u₂) (hwu₃ : G.Adj w₁ u₃),
            C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₂ hwu₂ ∧ C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₃ hwu₃) :=
  Iff.rfl

/-- All five vertices in a nice short bowtie `{u₀, u₁, u₂, u₃, u₄}` (`Fig. 1(b)`) form two
triangles sharing `u₀` with center edges `u₁ u₂` and `u₃ u₄` and
`col(u₀, {u₁, u₂}) ∩ col(u₀, {u₃, u₄}) = ∅`. -/
def NiceShortBowtie (C : G.EdgeLabeling K) (u₀ u₁ u₂ u₃ u₄ : V) : Prop :=
  ([u₀, u₁, u₂, u₃, u₄] : List V).Nodup ∧
  IsCenterEdge C u₁ u₂ u₀ ∧
  IsCenterEdge C u₃ u₄ u₀ ∧
  ∃ (h₀₁ : G.Adj u₀ u₁) (h₀₂ : G.Adj u₀ u₂) (h₀₃ : G.Adj u₀ u₃) (h₀₄ : G.Adj u₀ u₄),
    C.get u₀ u₁ h₀₁ ≠ C.get u₀ u₃ h₀₃ ∧ C.get u₀ u₁ h₀₁ ≠ C.get u₀ u₄ h₀₄ ∧
    C.get u₀ u₂ h₀₂ ≠ C.get u₀ u₃ h₀₃ ∧ C.get u₀ u₂ h₀₂ ≠ C.get u₀ u₄ h₀₄

lemma niceShortBowtie_def (C : G.EdgeLabeling K) (u₀ u₁ u₂ u₃ u₄ : V) :
    NiceShortBowtie C u₀ u₁ u₂ u₃ u₄ =
      (([u₀, u₁, u₂, u₃, u₄] : List V).Nodup ∧
        IsCenterEdge C u₁ u₂ u₀ ∧
        IsCenterEdge C u₃ u₄ u₀ ∧
        ∃ (h₀₁ : G.Adj u₀ u₁) (h₀₂ : G.Adj u₀ u₂) (h₀₃ : G.Adj u₀ u₃) (h₀₄ : G.Adj u₀ u₄),
          C.get u₀ u₁ h₀₁ ≠ C.get u₀ u₃ h₀₃ ∧ C.get u₀ u₁ h₀₁ ≠ C.get u₀ u₄ h₀₄ ∧
          C.get u₀ u₂ h₀₂ ≠ C.get u₀ u₃ h₀₃ ∧ C.get u₀ u₂ h₀₂ ≠ C.get u₀ u₄ h₀₄) := by
  rfl

@[simp, grind =]
theorem niceShortBowtie_iff {C : G.EdgeLabeling K} {u₀ u₁ u₂ u₃ u₄ : V} :
    NiceShortBowtie C u₀ u₁ u₂ u₃ u₄ ↔
      ([u₀, u₁, u₂, u₃, u₄] : List V).Nodup ∧
        IsCenterEdge C u₁ u₂ u₀ ∧
        IsCenterEdge C u₃ u₄ u₀ ∧
        ∃ (h₀₁ : G.Adj u₀ u₁) (h₀₂ : G.Adj u₀ u₂) (h₀₃ : G.Adj u₀ u₃) (h₀₄ : G.Adj u₀ u₄),
          C.get u₀ u₁ h₀₁ ≠ C.get u₀ u₃ h₀₃ ∧ C.get u₀ u₁ h₀₁ ≠ C.get u₀ u₄ h₀₄ ∧
          C.get u₀ u₂ h₀₂ ≠ C.get u₀ u₃ h₀₃ ∧ C.get u₀ u₂ h₀₂ ≠ C.get u₀ u₄ h₀₄ :=
  Iff.rfl

/-- Six vertices `{v₁, v₂, v₃, v₄, v₅, v₆}` form a nice long bowtie (`Fig. 1(c)`) with centers
`v₃` and `v₄` if `F₂ - {v₁, v₂}` and `F₂ - {v₅, v₆}` are nice `2`-shovels. -/
def NiceLongBowtie (C : G.EdgeLabeling K) (v₁ v₂ v₃ v₄ v₅ v₆ : V) : Prop :=
  ([v₁, v₂, v₃, v₄, v₅, v₆] : List V).Nodup ∧
  NiceShovel C v₄ [v₃] v₅ v₆ ∧
  NiceShovel C v₃ [v₄] v₁ v₂

lemma niceLongBowtie_def (C : G.EdgeLabeling K) (v₁ v₂ v₃ v₄ v₅ v₆ : V) :
    NiceLongBowtie C v₁ v₂ v₃ v₄ v₅ v₆ =
      (([v₁, v₂, v₃, v₄, v₅, v₆] : List V).Nodup ∧
        NiceShovel C v₄ [v₃] v₅ v₆ ∧
        NiceShovel C v₃ [v₄] v₁ v₂) := by
  rfl

@[simp, grind =]
theorem niceLongBowtie_iff {C : G.EdgeLabeling K} {v₁ v₂ v₃ v₄ v₅ v₆ : V} :
    NiceLongBowtie C v₁ v₂ v₃ v₄ v₅ v₆ ↔
      ([v₁, v₂, v₃, v₄, v₅, v₆] : List V).Nodup ∧
        NiceShovel C v₄ [v₃] v₅ v₆ ∧
        NiceShovel C v₃ [v₄] v₁ v₂ :=
  Iff.rfl

/-- A *nice bowtie* in `(G, C)` with designated center vertex `c` and vertex finset `S`
(of size `5` for a nice short bowtie, or `6` for a nice long bowtie). -/
def IsNiceBowtieAt (C : G.EdgeLabeling K) (S : Finset V) (c : V) : Prop :=
  c ∈ S ∧
  ((∃ u₁ u₂ u₃ u₄ : V,
      (∀ z : V, z ∈ S ↔ z = c ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z = u₄) ∧
      NiceShortBowtie C c u₁ u₂ u₃ u₄) ∨
   (∃ v₁ v₂ v₄ v₅ v₆ : V,
      (∀ z : V, z ∈ S ↔ z = v₁ ∨ z = v₂ ∨ z = c ∨ z = v₄ ∨ z = v₅ ∨ z = v₆) ∧
      NiceLongBowtie C v₁ v₂ c v₄ v₅ v₆))

lemma isNiceBowtieAt_def (C : G.EdgeLabeling K) (S : Finset V) (c : V) :
    IsNiceBowtieAt C S c =
      (c ∈ S ∧
        ((∃ u₁ u₂ u₃ u₄ : V,
            (∀ z : V, z ∈ S ↔ z = c ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z = u₄) ∧
            NiceShortBowtie C c u₁ u₂ u₃ u₄) ∨
         (∃ v₁ v₂ v₄ v₅ v₆ : V,
            (∀ z : V, z ∈ S ↔ z = v₁ ∨ z = v₂ ∨ z = c ∨ z = v₄ ∨ z = v₅ ∨ z = v₆) ∧
            NiceLongBowtie C v₁ v₂ c v₄ v₅ v₆))) := by
  rfl

@[simp, grind =]
theorem isNiceBowtieAt_iff {C : G.EdgeLabeling K} {S : Finset V} {c : V} :
    IsNiceBowtieAt C S c ↔
      c ∈ S ∧
        ((∃ u₁ u₂ u₃ u₄ : V,
            (∀ z : V, z ∈ S ↔ z = c ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z = u₄) ∧
            NiceShortBowtie C c u₁ u₂ u₃ u₄) ∨
         (∃ v₁ v₂ v₄ v₅ v₆ : V,
            (∀ z : V, z ∈ S ↔ z = v₁ ∨ z = v₂ ∨ z = c ∨ z = v₄ ∨ z = v₅ ∨ z = v₆) ∧
            NiceLongBowtie C v₁ v₂ c v₄ v₅ v₆)) :=
  Iff.rfl

/-- Every nice bowtie has at most `6` vertices. -/
theorem IsNiceBowtieAt.card_le_six {C : G.EdgeLabeling K} {S : Finset V}
    {c : V} (h : IsNiceBowtieAt C S c) : S.card ≤ 6 := by
  classical
  rcases h with ⟨-, ⟨u₁, u₂, u₃, u₄, hmem, -⟩ | ⟨v₁, v₂, v₄, v₅, v₆, hmem, -⟩⟩
  · have hsub : S ⊆ {c, u₁, u₂, u₃, u₄} := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (hmem z).mp hz
    have h1 := Finset.card_le_card hsub
    have h2 : ({c, u₁, u₂, u₃, u₄} : Finset V).card ≤ 5 := by
      have := Finset.card_insert_le c {u₁, u₂, u₃, u₄}
      have := Finset.card_insert_le u₁ {u₂, u₃, u₄}
      have := Finset.card_insert_le u₂ {u₃, u₄}
      have := Finset.card_insert_le u₃ {u₄}
      have : ({u₄} : Finset V).card = 1 := Finset.card_singleton u₄
      omega
    omega
  · have hsub : S ⊆ {v₁, v₂, c, v₄, v₅, v₆} := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (hmem z).mp hz
    have h1 := Finset.card_le_card hsub
    have h2 : ({v₁, v₂, c, v₄, v₅, v₆} : Finset V).card ≤ 6 := by
      have := Finset.card_insert_le v₁ {v₂, c, v₄, v₅, v₆}
      have := Finset.card_insert_le v₂ {c, v₄, v₅, v₆}
      have := Finset.card_insert_le c {v₄, v₅, v₆}
      have := Finset.card_insert_le v₄ {v₅, v₆}
      have := Finset.card_insert_le v₅ {v₆}
      have : ({v₆} : Finset V).card = 1 := Finset.card_singleton v₆
      omega
    omega

/-- Nice octopus `O^*_{ℓ₂, ..., ℓ_k}` (`§4 Case 2`): a center `u` together with two triangle
vertices `x, y` forming a triangle `u x y u` with center edge `x y`, and `k - 1` internally
disjoint properly colored legs from `u` of lengths `ℓ i` (`i : Fin (k - 1)`), each combining with
`u x y u` into a nice shovel (no two incident edges at `u` or along any leg share a color). -/
def IsNiceOctopus {k : ℕ} (C : G.EdgeLabeling K) (u x y : V)
    (legs : Fin (k - 1) → List V) (ℓ : Fin (k - 1) → ℕ) : Prop :=
  IsCenterEdge C x y u ∧
  (∀ i, (legs i).length = ℓ i + 1) ∧
  (∀ i, (legs i).head? = some u) ∧
  (∀ i, NiceShovel C u (legs i).tail x y) ∧
  (∀ i, x ∉ legs i ∧ y ∉ legs i) ∧
  (∀ i j, i ≠ j → ∀ z ∈ legs i, z ∈ legs j → z = u) ∧
  (∀ i j (hi : 2 ≤ (legs i).length) (hj : 2 ≤ (legs j).length), i ≠ j →
    ∀ (h₁ : G.Adj u ((legs i)[1]'(by omega))) (h₂ : G.Adj u ((legs j)[1]'(by omega))),
      C.get u ((legs i)[1]'(by omega)) h₁ ≠ C.get u ((legs j)[1]'(by omega)) h₂)

lemma isNiceOctopus_def {k : ℕ} (C : G.EdgeLabeling K) (u x y : V)
    (legs : Fin (k - 1) → List V) (ℓ : Fin (k - 1) → ℕ) :
    IsNiceOctopus C u x y legs ℓ =
      (IsCenterEdge C x y u ∧
        (∀ i, (legs i).length = ℓ i + 1) ∧
        (∀ i, (legs i).head? = some u) ∧
        (∀ i, NiceShovel C u (legs i).tail x y) ∧
        (∀ i, x ∉ legs i ∧ y ∉ legs i) ∧
        (∀ i j, i ≠ j → ∀ z ∈ legs i, z ∈ legs j → z = u) ∧
        (∀ i j (hi : 2 ≤ (legs i).length) (hj : 2 ≤ (legs j).length), i ≠ j →
          ∀ (h₁ : G.Adj u ((legs i)[1]'(by omega))) (h₂ : G.Adj u ((legs j)[1]'(by omega))),
            C.get u ((legs i)[1]'(by omega)) h₁ ≠
              C.get u ((legs j)[1]'(by omega)) h₂)) := by
  rfl

end ExtensibleStructures

section MonoC3FreeTournaments

variable {V ι : Type*}

/-- Definition (`def:monoC3-free-tournament`): a multipartite tournament `(D, part)` on at least
two parts (`Nontrivial ι`) in which every partite set has at most `2` vertices and vertices in the
same partite set have disjoint out-neighborhoods. -/
def IsMonoC3FreeTournament (D : Digraph V) (part : V → ι) : Prop :=
  D.IsMultipartiteTournament part ∧
  (∀ x y z : V, part x = part y → part y = part z → x = y ∨ x = z ∨ y = z) ∧
  (∀ x y : V, x ≠ y → part x = part y → Disjoint (D.outNeighborSet x) (D.outNeighborSet y))

lemma isMonoC3FreeTournament_def (D : Digraph V) (part : V → ι) :
    IsMonoC3FreeTournament D part =
      (D.IsMultipartiteTournament part ∧
        (∀ x y z : V, part x = part y → part y = part z → x = y ∨ x = z ∨ y = z) ∧
        (∀ x y : V, x ≠ y → part x = part y →
          Disjoint (D.outNeighborSet x) (D.outNeighborSet y))) := by
  rfl

@[simp, grind =]
theorem isMonoC3FreeTournament_iff {D : Digraph V} {part : V → ι} :
    IsMonoC3FreeTournament D part ↔
      D.IsMultipartiteTournament part ∧
        (∀ x y z : V, part x = part y → part y = part z → x = y ∨ x = z ∨ y = z) ∧
        (∀ x y : V, x ≠ y → part x = part y →
          Disjoint (D.outNeighborSet x) (D.outNeighborSet y)) :=
  Iff.rfl

theorem IsMonoC3FreeTournament.multipartite {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) : D.IsMultipartiteTournament part :=
  hD.1

theorem IsMonoC3FreeTournament.not_adj_both_of_ne_part_eq {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {x y z : V} (hxy : x ≠ y) (hpart : part x = part y)
    (hxz : D.Adj x z) : ¬ D.Adj y z :=
  fun hyz ↦ (Set.disjoint_left.mp (hD.2.2 x y hxy hpart)) hxz hyz

theorem IsMonoC3FreeTournament.in_of_adj_of_mate {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {x y z : V} (hxy : x ≠ y) (hpart : part x = part y)
    (hxz : D.Adj x z) : D.Adj z y := by
  have hpart_zy : part z ≠ part y := hpart ▸ (hD.1.ne_part_of_adj hxz).symm
  exact (hD.1.adj_or_adj_of_ne_part hpart_zy).resolve_right
    (hD.not_adj_both_of_ne_part_eq hxy hpart hxz)

/-- Every induced subdigraph on a set `S : Set V` of a mono-$C_3$-free tournament with at least
two parts represented in `S` is again a mono-$C_3$-free tournament on its restricted partition
`{i : ι // ∃ v ∈ S, part v = i}`. -/
theorem IsMonoC3FreeTournament.induce {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) (S : Set V)
    (hnt : ∃ a ∈ S, ∃ b ∈ S, part a ≠ part b) :
    IsMonoC3FreeTournament (D.induce S)
      (fun v : S ↦ (⟨part v.1, v.1, v.2, rfl⟩ : {i : ι // ∃ x ∈ S, part x = i})) := by
  refine ⟨⟨fun a b hab hba ↦
    hD.1.isOriented.not_adj_symm (Digraph.induce_adj.mp hab) (Digraph.induce_adj.mp hba),
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u v
    constructor
    · rintro (huv | hvu)
      · exact fun h ↦ hD.1.ne_part_of_adj (Digraph.induce_adj.mp huv) (congrArg Subtype.val h)
      · exact fun h ↦ hD.1.ne_part_of_adj (Digraph.induce_adj.mp hvu)
          (congrArg Subtype.val h).symm
    · intro hne
      have hne' : part u.1 ≠ part v.1 := fun heq ↦ hne (Subtype.ext heq)
      rcases hD.1.adj_or_adj_of_ne_part hne' with huv | hvu
      · exact .inl (Digraph.induce_adj.mpr huv)
      · exact .inr (Digraph.induce_adj.mpr hvu)
  · rintro ⟨i, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hnt
    exact ⟨⟨⟨part a, a, ha, rfl⟩, ⟨part b, b, hb, rfl⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
  · intro x y z hxy hyz
    have h1 := hD.2.1 x.1 y.1 z.1 (congrArg Subtype.val hxy) (congrArg Subtype.val hyz)
    rcases h1 with h | h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (.inl (Subtype.ext h))
    · exact .inr (.inr (Subtype.ext h))
  · intro x y hxy hpart
    rw [Set.disjoint_left]
    intro z hxz hyz
    exact (Set.disjoint_left.mp (hD.2.2 x.1 y.1 (fun h ↦ hxy (Subtype.ext h))
      (congrArg Subtype.val hpart))) (Digraph.induce_adj.mp hxz) (Digraph.induce_adj.mp hyz)

/-- Directed tree $T^*_{\ell_2, \dots, \ell_k}$ (`Section 3`): root `u`, two distinct
out-neighbors `x, y` of `u`, and `k - 1` vertex-disjoint directed paths `P_i` ending at `u` of
edge-length `ℓ_i` (`0 ≤ ℓ_i`, so vertex-length `ℓ_i + 1`; when `ℓ_i = 0`, `P_i = [u]`), pairwise
meeting only at `u`, and all disjoint from `{x, y}`. -/
def DirectedTreeStar {k : ℕ} (D : Digraph V) (u x y : V)
    (P : Fin (k - 1) → List V) (ℓ : Fin (k - 1) → ℕ) : Prop :=
  x ≠ y ∧ D.Adj u x ∧ D.Adj u y ∧
  (∀ i, D.IsDirectedPath (P i)) ∧
  (∀ i, (P i).length = ℓ i + 1) ∧
  (∀ i, (P i).getLast? = some u) ∧
  (∀ i, x ∉ P i ∧ y ∉ P i) ∧
  (∀ i j, i ≠ j → ∀ z ∈ P i, z ∈ P j → z = u)

lemma directedTreeStar_def {k : ℕ} (D : Digraph V) (u x y : V)
    (P : Fin (k - 1) → List V) (ℓ : Fin (k - 1) → ℕ) :
    DirectedTreeStar D u x y P ℓ =
      (x ≠ y ∧ D.Adj u x ∧ D.Adj u y ∧
        (∀ i, D.IsDirectedPath (P i)) ∧
        (∀ i, (P i).length = ℓ i + 1) ∧
        (∀ i, (P i).getLast? = some u) ∧
        (∀ i, x ∉ P i ∧ y ∉ P i) ∧
        (∀ i j, i ≠ j → ∀ z ∈ P i, z ∈ P j → z = u)) := by
  rfl

@[simp, grind =]
theorem directedTreeStar_iff {k : ℕ} {D : Digraph V} {u x y : V}
    {P : Fin (k - 1) → List V} {ℓ : Fin (k - 1) → ℕ} :
    DirectedTreeStar D u x y P ℓ ↔
      x ≠ y ∧ D.Adj u x ∧ D.Adj u y ∧
        (∀ i, D.IsDirectedPath (P i)) ∧
        (∀ i, (P i).length = ℓ i + 1) ∧
        (∀ i, (P i).getLast? = some u) ∧
        (∀ i, x ∉ P i ∧ y ∉ P i) ∧
        (∀ i j, i ≠ j → ∀ z ∈ P i, z ∈ P j → z = u) :=
  Iff.rfl

theorem DirectedTreeStar.mono {k : ℕ} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {u x y : V}
    {P : Fin (k - 1) → List V} {ℓ : Fin (k - 1) → ℕ} (h : DirectedTreeStar D₁ u x y P ℓ) :
    DirectedTreeStar D₂ u x y P ℓ :=
  ⟨h.1, hle h.2.1, hle h.2.2.1, fun i ↦ (h.2.2.2.1 i).mono hle, h.2.2.2.2⟩

end MonoC3FreeTournaments

end Papers.arxiv_2403_09082
