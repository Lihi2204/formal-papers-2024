module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei, Rozhin Zarifian, "Exact double
   domination in subdivision, Mycielskian and middle graphs", arXiv:2408.05783,
   https://arxiv.org/abs/2408.05783v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei and Rozhin Zarifian,
"Exact double domination in subdivision, Mycielskian and middle graphs",
arXiv:2408.05783 (v1), https://arxiv.org/abs/2408.05783v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_05783/README.md.
-/

public import Papers.arxiv_2408_05783.ExactDoubleDomination

/-!
# Exact Double Domination in Mycielskian Graphs and Their Complements

Formalization of the Mycielskian construction $\mu(G)$ on simple graphs and the complete
determination of exact doubly dominating sets in $\mu(G)$ and its complement $\overline{\mu(G)}$,
corresponding to the Mycielskian portion of Section 2 (`main.tex`, lines 286–324) of Ali Behtoei
and Rozhin Zarifian, *Exact double domination in subdivision, Mycielskian and middle graphs*
(arXiv:2408.05783v1).

## Main declarations

- **Mycielskian vertex carrier and order**:
  - `Papers.arxiv_2408_05783.MycielskianVert`,
    `Papers.arxiv_2408_05783.MycielskianVert.equivSum`,
    `Papers.arxiv_2408_05783.instFintypeMycielskianVert`,
    `Papers.arxiv_2408_05783.instFiniteMycielskianVert`,
    `Papers.arxiv_2408_05783.card_mycielskianVert`,
    `Papers.arxiv_2408_05783.natCard_mycielskianVert`,
    `Papers.arxiv_2408_05783.natCard_mycielskian_pathGraph_five`.
- **Mycielskian graph $\mu(G)$ and structural properties**:
  - `Papers.arxiv_2408_05783.mycielskian`, `Papers.arxiv_2408_05783.mycielskian_def`,
    `Papers.arxiv_2408_05783.instDecidableRelMycielskianAdj`,
    `Papers.arxiv_2408_05783.mycielskianOrigEmbedding`,
    `Papers.arxiv_2408_05783.mycielskianIso`.
  - Shadow independence/clique and apex neighborhoods:
    `Papers.arxiv_2408_05783.isIndepSet_range_shadow_mycielskian`,
    `Papers.arxiv_2408_05783.isClique_range_shadow_compl_mycielskian`,
    `Papers.arxiv_2408_05783.neighborSet_mycielskian_apex`,
    `Papers.arxiv_2408_05783.neighborSet_compl_mycielskian_apex`,
    `Papers.arxiv_2408_05783.isIsolated_mycielskian_orig_iff`,
    `Papers.arxiv_2408_05783.not_isIsolated_mycielskian_shadow`,
    `Papers.arxiv_2408_05783.isIsolated_mycielskian_apex_iff`.
  - Classic Mycielskian benchmarks:
    `Papers.arxiv_2408_05783.cliqueFree_mycielskian`,
    `Papers.arxiv_2408_05783.cliqueFree_three_mycielskian_iff`,
    `Papers.arxiv_2408_05783.mycielskianPathGraphTwoIsoCycleGraphFive`.
- **Nonexistence of exact doubly dominating sets in $\mu(G)$**:
  - `Papers.arxiv_2408_05783.not_isExactDoubleDominatingSet_mycielskian`,
    `Papers.arxiv_2408_05783.not_exists_isExactDoubleDominatingSet_mycielskian`.
- **Exact doubly dominating sets in $\overline{\mu(G)}$ and concrete witnesses**:
  - `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_compl_mycielskian_iff`,
    `Papers.arxiv_2408_05783.exists_isExactDoubleDominatingSet_compl_mycielskian_iff`,
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_compl_mycielskian_edge`,
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_compl_mycielskian_edge_iff`,
    `Papers.arxiv_2408_05783.not_isExactDoubleDominatingSet_compl_mycielskian_pathGraph_two`.

## Source correspondence

- Mycielskian graph $\mu(G)$ of order $2 n + 1$ (`main.tex`, line 287,
  line 173):
  `MycielskianVert`, `card_mycielskianVert`, `natCard_mycielskian_pathGraph_five`,
  `mycielskian`, `mycielskianOrigEmbedding`, `mycielskianIso`,
  `cliqueFree_mycielskian`, `mycielskianPathGraphTwoIsoCycleGraphFive`.
- Nonexistence of exact doubly dominating sets in $\mu(G)$ (`main.tex`, lines 289–302):
  `not_isExactDoubleDominatingSet_mycielskian`,
  `not_exists_isExactDoubleDominatingSet_mycielskian`.
- Characterization of exact doubly dominating sets in $\overline{\mu(G)}$ (`main.tex`,
  lines 306–323):
  `isExactDoubleDominatingSet_compl_mycielskian_iff`,
  `exists_isExactDoubleDominatingSet_compl_mycielskian_iff`,
  `isExactDoubleDominatingSet_compl_mycielskian_edge_iff`.

## Formalization Notes

All theorem statements hold unconditionally for every finite simple graph. As a minor formalization
note on the proof of nonexistence for $\mu(G)$ (`main.tex`, line 301): when $w \notin D$ and
$D \cap \{u_1, \dots, u_n\} = \{u_i, u_j\}$, the equality $N_{\mu(G)}[v_i] \cap D = \{v_r\}$ assumes
$v_i v_j \notin E(G)$ (if $v_i v_j \in E(G)$, then $u_j$ also belongs to $N_{\mu(G)}(v_i) \cap D$).
The proof below handles both cases uniformly by comparing open-neighborhood intersections at
`shadow v` and `orig v` across all $v \in V(G)$.
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

/-! ### 1. Vertex Carrier of the Mycielskian -/

section VertexCarrier

variable {V : Type*}

/-- Vertex type of the Mycielskian $\mu(G)$ of a graph on `V`, consisting of original vertices
`orig v` ($v_i \in V(G)$), shadow vertices `shadow v` ($u_i$), and the apex vertex `apex` ($w$). -/
inductive MycielskianVert (V : Type*)
  /-- An original vertex $v_i \in V(G)$. -/
  | orig (v : V)
  /-- The shadow twin $u_i$ associated with $v_i \in V(G)$. -/
  | shadow (v : V)
  /-- The apex vertex $w$ adjacent to all shadow vertices. -/
  | apex
  deriving DecidableEq

/-- `MycielskianVert V` is always inhabited by the apex vertex. -/
instance instInhabitedMycielskianVert : Inhabited (MycielskianVert V) := ⟨.apex⟩

lemma MycielskianVert.orig_injective : Function.Injective (@MycielskianVert.orig V) :=
  fun _ _ h ↦ MycielskianVert.orig.inj h

lemma MycielskianVert.shadow_injective : Function.Injective (@MycielskianVert.shadow V) :=
  fun _ _ h ↦ MycielskianVert.shadow.inj h

/-- Canonical equivalence between `MycielskianVert V` and `(V ⊕ V) ⊕ Unit`. -/
def MycielskianVert.equivSum : MycielskianVert V ≃ (V ⊕ V) ⊕ Unit where
  toFun
    | .orig v => Sum.inl (Sum.inl v)
    | .shadow v => Sum.inl (Sum.inr v)
    | .apex => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl v) => .orig v
    | Sum.inl (Sum.inr v) => .shadow v
    | Sum.inr () => .apex
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (v | v) | ⟨⟩ <;> rfl

@[simp, grind =]
lemma MycielskianVert.equivSum_orig (v : V) :
    MycielskianVert.equivSum (.orig v) = Sum.inl (Sum.inl v) := rfl

@[simp, grind =]
lemma MycielskianVert.equivSum_shadow (v : V) :
    MycielskianVert.equivSum (.shadow v) = Sum.inl (Sum.inr v) := rfl

@[simp, grind =]
lemma MycielskianVert.equivSum_apex :
    MycielskianVert.equivSum (.apex : MycielskianVert V) = Sum.inr () := rfl

@[simp, grind =]
lemma MycielskianVert.equivSum_symm_inl_inl (v : V) :
    MycielskianVert.equivSum.symm (Sum.inl (Sum.inl v)) = .orig v := rfl

@[simp, grind =]
lemma MycielskianVert.equivSum_symm_inl_inr (v : V) :
    MycielskianVert.equivSum.symm (Sum.inl (Sum.inr v)) = .shadow v := rfl

@[simp, grind =]
lemma MycielskianVert.equivSum_symm_inr (u : Unit) :
    (MycielskianVert.equivSum (V := V)).symm (Sum.inr u) = .apex := by
  cases u; rfl

/-- `Fintype` structure on `MycielskianVert V` induced via `MycielskianVert.equivSum`. -/
instance instFintypeMycielskianVert [Fintype V] : Fintype (MycielskianVert V) :=
  Fintype.ofEquiv ((V ⊕ V) ⊕ Unit) MycielskianVert.equivSum.symm

/-- `Finite` structure on `MycielskianVert V` when `V` is finite. -/
instance instFiniteMycielskianVert [Finite V] : Finite (MycielskianVert V) :=
  Finite.of_equiv ((V ⊕ V) ⊕ Unit) MycielskianVert.equivSum.symm

/-- For an $n$-vertex type `V`, `MycielskianVert V` has cardinality $2 n + 1$. -/
@[simp]
theorem card_mycielskianVert [Fintype V] :
    Fintype.card (MycielskianVert V) = 2 * Fintype.card V + 1 := by
  rw [Fintype.card_congr MycielskianVert.equivSum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, two_mul]

/-- `Nat.card` version of the order formula $|V(\mu(G))| = 2 |V(G)| + 1$ for finite `V`. -/
@[simp]
theorem natCard_mycielskianVert [Finite V] :
    Nat.card (MycielskianVert V) = 2 * Nat.card V + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp [Nat.card_eq_fintype_card]

end VertexCarrier

/-! ### 2. The Mycielskian Graph and Structural Properties -/

section MycielskianGraph

variable {V W : Type*}

/-- The **Mycielskian** $\mu(G)$ of a simple graph `G` on `V`: original vertices `orig v` induce a
copy of `G`, each shadow vertex `shadow v` is adjacent to `orig u` whenever `G.Adj u v` (with no
edges among shadow vertices), and `apex` is adjacent precisely to all shadow vertices. -/
def mycielskian (G : SimpleGraph V) : SimpleGraph (MycielskianVert V) where
  Adj x y :=
    match x, y with
    | .orig u, .orig v => G.Adj u v
    | .orig u, .shadow v => G.Adj u v
    | .shadow u, .orig v => G.Adj u v
    | .apex, .shadow _ => True
    | .shadow _, .apex => True
    | _, _ => False
  symm := ⟨fun x y ↦ by
    cases x <;> cases y <;> simp only <;> exact fun h ↦ by first | exact h.symm | trivial⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

lemma mycielskian_def (G : SimpleGraph V) :
    mycielskian G =
      { Adj := fun x y ↦
          match x, y with
          | .orig u, .orig v => G.Adj u v
          | .orig u, .shadow v => G.Adj u v
          | .shadow u, .orig v => G.Adj u v
          | .apex, .shadow _ => True
          | .shadow _, .apex => True
          | _, _ => False
        symm := (mycielskian G).symm
        loopless := (mycielskian G).loopless } := rfl

@[simp, grind =]
lemma mycielskian_adj_orig_orig (G : SimpleGraph V) (u v : V) :
    (mycielskian G).Adj (.orig u) (.orig v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
lemma mycielskian_adj_orig_shadow (G : SimpleGraph V) (u v : V) :
    (mycielskian G).Adj (.orig u) (.shadow v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
lemma mycielskian_adj_shadow_orig (G : SimpleGraph V) (u v : V) :
    (mycielskian G).Adj (.shadow u) (.orig v) ↔ G.Adj u v := Iff.rfl

@[simp]
lemma not_mycielskian_adj_shadow_shadow (G : SimpleGraph V) (u v : V) :
    ¬ (mycielskian G).Adj (.shadow u) (.shadow v) := id

@[simp]
lemma not_mycielskian_adj_orig_apex (G : SimpleGraph V) (u : V) :
    ¬ (mycielskian G).Adj (.orig u) .apex := id

@[simp]
lemma not_mycielskian_adj_apex_orig (G : SimpleGraph V) (v : V) :
    ¬ (mycielskian G).Adj .apex (.orig v) := id

@[simp]
lemma mycielskian_adj_shadow_apex (G : SimpleGraph V) (u : V) :
    (mycielskian G).Adj (.shadow u) .apex := trivial

@[simp]
lemma mycielskian_adj_apex_shadow (G : SimpleGraph V) (v : V) :
    (mycielskian G).Adj .apex (.shadow v) := trivial

/-- Decidability of adjacency in `mycielskian G` from decidability of `G.Adj`. -/
instance instDecidableRelMycielskianAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (mycielskian G).Adj
  | .orig u, .orig v => inferInstanceAs (Decidable (G.Adj u v))
  | .orig u, .shadow v => inferInstanceAs (Decidable (G.Adj u v))
  | .shadow u, .orig v => inferInstanceAs (Decidable (G.Adj u v))
  | .apex, .shadow _ => isTrue trivial
  | .shadow _, .apex => isTrue trivial
  | .shadow _, .shadow _ => isFalse id
  | .orig _, .apex => isFalse id
  | .apex, .orig _ => isFalse id
  | .apex, .apex => isFalse id

/-- Canonical induced-subgraph embedding of `G` into `mycielskian G` via
`MycielskianVert.orig`. -/
def mycielskianOrigEmbedding (G : SimpleGraph V) : G ↪g mycielskian G where
  toFun := MycielskianVert.orig
  inj' := MycielskianVert.orig_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma mycielskianOrigEmbedding_apply (G : SimpleGraph V) (v : V) :
    mycielskianOrigEmbedding G v = .orig v := rfl

/-- Functoriality of the Mycielskian under graph isomorphism. -/
def mycielskianIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    mycielskian G ≃g mycielskian H where
  toFun
    | .orig v => .orig (f v)
    | .shadow v => .shadow (f v)
    | .apex => .apex
  invFun
    | .orig w => .orig (f.symm w)
    | .shadow w => .shadow (f.symm w)
    | .apex => .apex
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [f.map_adj_iff]

@[simp, grind =]
lemma mycielskianIso_apply_orig {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (v : V) :
    mycielskianIso f (.orig v) = .orig (f v) := rfl

@[simp, grind =]
lemma mycielskianIso_apply_shadow {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (v : V) :
    mycielskianIso f (.shadow v) = .shadow (f v) := rfl

@[simp, grind =]
lemma mycielskianIso_apply_apex {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    mycielskianIso f .apex = .apex := rfl

@[simp]
lemma mycielskianIso_symm {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    (mycielskianIso f).symm = mycielskianIso f.symm := rfl

/-- The shadow vertices form an independent set in `mycielskian G`. -/
theorem isIndepSet_range_shadow_mycielskian (G : SimpleGraph V) :
    (mycielskian G).IsIndepSet (Set.range MycielskianVert.shadow) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _
  exact not_mycielskian_adj_shadow_shadow G u v

/-- The shadow vertices form a clique in the complement `(mycielskian G)ᶜ`. -/
theorem isClique_range_shadow_compl_mycielskian (G : SimpleGraph V) :
    (mycielskian G)ᶜ.IsClique (Set.range MycielskianVert.shadow) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
  exact ⟨hne, not_mycielskian_adj_shadow_shadow G u v⟩

/-- In `mycielskian G`, the open neighborhood of `.apex` is the set of all shadow vertices. -/
@[simp]
theorem neighborSet_mycielskian_apex (G : SimpleGraph V) :
    (mycielskian G).neighborSet .apex = Set.range MycielskianVert.shadow := by
  ext x
  cases x <;> simp

/-- In the complement `(mycielskian G)ᶜ`, the open neighborhood of `.apex` is the set of all
original vertices. -/
theorem neighborSet_compl_mycielskian_apex (G : SimpleGraph V) :
    (mycielskian G)ᶜ.neighborSet .apex = Set.range MycielskianVert.orig := by
  ext x
  cases x <;> simp [compl_adj]

/-- An original vertex `.orig v` is isolated in `mycielskian G` if and only if `v` is isolated in
`G`. -/
@[simp]
theorem isIsolated_mycielskian_orig_iff (G : SimpleGraph V) (v : V) :
    (mycielskian G).IsIsolated (.orig v) ↔ G.IsIsolated v := by
  refine ⟨fun h w hadj ↦ h (.orig w) hadj, fun h x ↦ ?_⟩
  cases x
  · exact h _
  · exact h _
  · exact not_mycielskian_adj_orig_apex G v

/-- No shadow vertex is isolated in `mycielskian G`, since every shadow vertex is adjacent to
`.apex`. -/
theorem not_isIsolated_mycielskian_shadow (G : SimpleGraph V) (v : V) :
    ¬ (mycielskian G).IsIsolated (.shadow v) :=
  fun h ↦ h .apex (mycielskian_adj_shadow_apex G v)

/-- The apex vertex is isolated in `mycielskian G` if and only if `V` is empty. -/
@[simp]
theorem isIsolated_mycielskian_apex_iff (G : SimpleGraph V) :
    (mycielskian G).IsIsolated .apex ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ h (.shadow v) (mycielskian_adj_apex_shadow G v)⟩, fun _ x ↦ ?_⟩
  cases x
  · exact not_mycielskian_adj_apex_orig G _
  · exact isEmptyElim ‹V›
  · exact (mycielskian G).irrefl

/-- Mycielski's triangle-preservation property: if `G` is triangle-free (`G.CliqueFree 3`), then
`mycielskian G` is also triangle-free. -/
theorem cliqueFree_mycielskian {G : SimpleGraph V} (h : G.CliqueFree 3) :
    (mycielskian G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  cases a <;> cases b <;> cases c <;>
    simp only [mycielskian_adj_orig_orig, mycielskian_adj_orig_shadow, mycielskian_adj_shadow_orig,
      not_mycielskian_adj_shadow_shadow, not_mycielskian_adj_orig_apex,
      not_mycielskian_adj_apex_orig, SimpleGraph.irrefl] at hab hac hbc
  all_goals
    exact h _ (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- `mycielskian G` is triangle-free if and only if `G` is triangle-free. -/
@[simp]
theorem cliqueFree_three_mycielskian_iff (G : SimpleGraph V) :
    (mycielskian G).CliqueFree 3 ↔ G.CliqueFree 3 :=
  ⟨CliqueFree.comap (mycielskianOrigEmbedding G).isContained, cliqueFree_mycielskian⟩

/-- The Mycielskian of $P_2 \cong K_2$ (`pathGraph 2`) is isomorphic to the $5$-cycle $C_5$
(`cycleGraph 5`). -/
def mycielskianPathGraphTwoIsoCycleGraphFive :
    mycielskian (pathGraph 2) ≃g cycleGraph 5 where
  toFun
    | .orig v => if v = 0 then 0 else 1
    | .shadow v => if v = 0 then 2 else 4
    | .apex => 3
  invFun i :=
    if i = 0 then .orig 0
    else if i = 1 then .orig 1
    else if i = 2 then .shadow 0
    else if i = 3 then .apex
    else .shadow 1
  left_inv x := by
    rcases x with v | v | _
    · fin_cases v <;> rfl
    · fin_cases v <;> rfl
    · rfl
  right_inv i := by
    fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with u | u | _ <;> rcases y with v | v | _
    · fin_cases u <;> fin_cases v <;> decide
    · fin_cases u <;> fin_cases v <;> decide
    · fin_cases u <;> decide
    · fin_cases u <;> fin_cases v <;> decide
    · fin_cases u <;> fin_cases v <;> decide
    · fin_cases u <;> decide
    · fin_cases v <;> decide
    · fin_cases v <;> decide
    · decide

end MycielskianGraph

/-! ### 3. Nonexistence of Exact Doubly Dominating Sets in $\mu(G)$ -/

section NonexistenceMycielskian

variable {V : Type*}

private lemma neighborSet_mycielskian_shadow_inter_of_apex_notMem (G : SimpleGraph V)
    {D : Set (MycielskianVert V)} (hapex : .apex ∉ D) (v : V) :
    (mycielskian G).neighborSet (.shadow v) ∩ D =
      MycielskianVert.orig '' (G.neighborSet v ∩ {w | .orig w ∈ D}) := by
  ext z
  cases z with
  | orig w => simp
  | shadow w => simp
  | apex => simp [hapex]

private lemma ncard_neighborSet_mycielskian_shadow_inter_of_apex_notMem
    (G : SimpleGraph V) {D : Set (MycielskianVert V)} (hapex : .apex ∉ D) (v : V) :
    ((mycielskian G).neighborSet (.shadow v) ∩ D).ncard =
      (G.neighborSet v ∩ {w | .orig w ∈ D}).ncard := by
  rw [neighborSet_mycielskian_shadow_inter_of_apex_notMem G hapex v,
    Set.ncard_image_of_injective _ MycielskianVert.orig_injective]

private lemma neighborSet_mycielskian_orig_inter (G : SimpleGraph V)
    (D : Set (MycielskianVert V)) (v : V) :
    (mycielskian G).neighborSet (.orig v) ∩ D =
      (MycielskianVert.orig '' (G.neighborSet v ∩ {w | .orig w ∈ D})) ∪
        (MycielskianVert.shadow '' (G.neighborSet v ∩ {w | .shadow w ∈ D})) := by
  ext z
  cases z with
  | orig w => simp
  | shadow w => simp
  | apex => simp

private lemma ncard_neighborSet_mycielskian_orig_inter [Finite V] (G : SimpleGraph V)
    (D : Set (MycielskianVert V)) (v : V) :
    ((mycielskian G).neighborSet (.orig v) ∩ D).ncard =
      (G.neighborSet v ∩ {w | .orig w ∈ D}).ncard +
        (G.neighborSet v ∩ {w | .shadow w ∈ D}).ncard := by
  rw [neighborSet_mycielskian_orig_inter G D v, Set.ncard_union_eq]
  · rw [Set.ncard_image_of_injective _ MycielskianVert.orig_injective,
      Set.ncard_image_of_injective _ MycielskianVert.shadow_injective]
  · rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, hb⟩
    exact absurd hb (by simp)

/-- For every finite simple graph `G`, no subset `D` of vertices is an exact doubly dominating set
of the Mycielskian `mycielskian G`. -/
theorem not_isExactDoubleDominatingSet_mycielskian [Finite V] (G : SimpleGraph V)
    (D : Set (MycielskianVert V)) : ¬ IsExactDoubleDominatingSet (mycielskian G) D := by
  intro hD
  by_cases hapex : .apex ∈ D
  · obtain ⟨x, ⟨hxD, hadj⟩, huniq⟩ := hD.existsUnique_adj_mem hapex
    have hx_mem : x ∈ (mycielskian G).neighborSet .apex := hadj
    rw [neighborSet_mycielskian_apex] at hx_mem
    obtain ⟨vi, rfl⟩ := hx_mem
    have hshadow_eq : ∀ v : V, .shadow v ∈ D → v = vi := fun v hvD ↦
      MycielskianVert.shadow.inj (huniq (.shadow v) ⟨hvD, mycielskian_adj_apex_shadow G v⟩)
    obtain ⟨y, _, huniq_vi⟩ := hD.existsUnique_adj_mem hxD
    have hy_apex : .apex = y := huniq_vi .apex ⟨hapex, mycielskian_adj_shadow_apex G vi⟩
    have horig_notMem : ∀ vj : V, G.Adj vi vj → .orig vj ∉ D := fun vj hadj_ij hvjD ↦ by
      have h1 : .orig vj = y := huniq_vi (.orig vj) ⟨hvjD, hadj_ij⟩
      exact absurd (h1.trans hy_apex.symm) (by simp)
    have hsub : (mycielskian G).closedNeighborSet (.orig vi) ∩ D ⊆ {.orig vi} := by
      rintro z ⟨hzN, hzD⟩
      rw [mem_closedNeighborSet] at hzN
      rcases hzN with rfl | hadj_z
      · exact Set.mem_singleton _
      · cases z with
        | orig vj => exact absurd hzD (horig_notMem vj hadj_z)
        | shadow vj =>
          have hvj : vj = vi := hshadow_eq vj hzD
          subst hvj
          exact absurd hadj_z G.irrefl
        | apex => exact absurd hadj_z (not_mycielskian_adj_orig_apex G vi)
    have hle : ((mycielskian G).closedNeighborSet (.orig vi) ∩ D).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton _)
    have heq := hD.ncard_closedNeighborSet_inter (.orig vi)
    omega
  · obtain ⟨x, y, -, hset⟩ := hD.exists_adj_of_notMem hapex
    have hx_range : x ∈ (mycielskian G).neighborSet .apex :=
      (hset.symm ▸ Set.mem_insert x {y}).1
    have hy_range : y ∈ (mycielskian G).neighborSet .apex :=
      (hset.symm ▸ Set.mem_insert_of_mem x rfl).1
    rw [neighborSet_mycielskian_apex] at hx_range hy_range
    obtain ⟨vi, rfl⟩ := hx_range
    obtain ⟨vj, rfl⟩ := hy_range
    let S : Set V := {w | .shadow w ∈ D}
    let D₀ : Set V := {w | .orig w ∈ D}
    have hS_eq : S = {vi, vj} := by
      ext v
      have hmem : MycielskianVert.shadow v ∈ (mycielskian G).neighborSet .apex ∩ D ↔
          MycielskianVert.shadow v ∈ ({.shadow vi, .shadow vj} : Set (MycielskianVert V)) := by
        rw [hset]
      simpa [S, neighborSet_mycielskian_apex] using hmem
    have hU_mem : ∀ v ∈ S, (G.neighborSet v ∩ D₀).ncard = 1 := fun v hvS ↦ by
      rw [← ncard_neighborSet_mycielskian_shadow_inter_of_apex_notMem G hapex v]
      exact hD.ncard_neighborSet_inter_of_mem hvS
    have hU_notMem : ∀ v ∉ S, (G.neighborSet v ∩ D₀).ncard = 2 := fun v hvS ↦ by
      rw [← ncard_neighborSet_mycielskian_shadow_inter_of_apex_notMem G hapex v]
      exact hD.ncard_neighborSet_inter_of_notMem hvS
    have hV_mem : ∀ v ∈ D₀, (G.neighborSet v ∩ D₀).ncard + (G.neighborSet v ∩ S).ncard = 1 :=
      fun v hvD₀ ↦ by
        rw [← ncard_neighborSet_mycielskian_orig_inter G D v]
        exact hD.ncard_neighborSet_inter_of_mem hvD₀
    have hV_notMem : ∀ v ∉ D₀, (G.neighborSet v ∩ D₀).ncard + (G.neighborSet v ∩ S).ncard = 2 :=
      fun v hvD₀ ↦ by
        rw [← ncard_neighborSet_mycielskian_orig_inter G D v]
        exact hD.ncard_neighborSet_inter_of_notMem hvD₀
    have hD₀_sub : D₀ ⊆ S := fun v hvD₀ ↦ by
      by_contra hvS
      have h1 := hU_notMem v hvS
      have h2 := hV_mem v hvD₀
      omega
    have huniv_S : ∀ v : V, v ∈ S := fun v ↦ by
      by_contra hvS
      have hvD₀ : v ∉ D₀ := fun hvD₀ ↦ hvS (hD₀_sub hvD₀)
      have h1 := hU_notMem v hvS
      have h2 := hV_notMem v hvD₀
      have hle : (G.neighborSet v ∩ D₀).ncard ≤ (G.neighborSet v ∩ S).ncard :=
        Set.ncard_le_ncard (Set.inter_subset_inter_right _ hD₀_sub)
      omega
    have hvi_S : vi ∈ S := hS_eq ▸ Set.mem_insert vi {vj}
    have hvj_S : vj ∈ S := hS_eq ▸ Set.mem_insert_of_mem vi rfl
    have hvi_U := hU_mem vi hvi_S
    obtain ⟨w₁, hadj₁, hw₁D₀⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet vi ∩ D₀).ncard ≠ 0)
    have hw₁_eq : w₁ = vj := by
      rcases hS_eq ▸ huniv_S w₁ with rfl | rfl
      · exact absurd hadj₁ G.irrefl
      · rfl
    subst w₁
    have hvj_U := hU_mem vj hvj_S
    obtain ⟨w₂, hadj₂, hw₂D₀⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet vj ∩ D₀).ncard ≠ 0)
    have hw₂_eq : w₂ = vi := by
      rcases hS_eq ▸ huniv_S w₂ with rfl | rfl
      · rfl
      · exact absurd hadj₂ G.irrefl
    subst w₂
    have hvj_mem_inter : vj ∈ G.neighborSet vi ∩ S := ⟨hadj₁, hvj_S⟩
    have hpos_S : 1 ≤ (G.neighborSet vi ∩ S).ncard :=
      (Set.ncard_pos).mpr ⟨vj, hvj_mem_inter⟩
    have hvi_V := hV_mem vi hw₂D₀
    omega

/-- For every finite simple graph `G`, the Mycielskian `mycielskian G` admits no exact doubly
dominating set. -/
theorem not_exists_isExactDoubleDominatingSet_mycielskian [Finite V] (G : SimpleGraph V) :
    ¬ ∃ D, IsExactDoubleDominatingSet (mycielskian G) D :=
  fun ⟨D, hD⟩ ↦ not_isExactDoubleDominatingSet_mycielskian G D hD

end NonexistenceMycielskian

/-! ### 4. Exact Doubly Dominating Sets in the Complement $\overline{\mu(G)}$ -/

section ComplementMycielskian

variable {V : Type*}

private lemma orig_mem_closedNeighborSet_compl_mycielskian_shadow (G : SimpleGraph V) (v : V) :
    MycielskianVert.orig v ∈ (mycielskian G)ᶜ.closedNeighborSet (.shadow v) := by
  rw [mem_closedNeighborSet]
  exact Or.inr ⟨by simp, by simp⟩

private lemma eq_union_inter_ranges_of_apex_notMem {D : Set (MycielskianVert V)}
    (hapex : .apex ∉ D) :
    D = (D ∩ Set.range MycielskianVert.orig) ∪ (D ∩ Set.range MycielskianVert.shadow) := by
  ext x
  cases x with
  | orig v => simp
  | shadow v => simp
  | apex => simp [hapex]

private lemma disjoint_inter_range_orig_shadow (D : Set (MycielskianVert V)) :
    Disjoint (D ∩ Set.range MycielskianVert.orig) (D ∩ Set.range MycielskianVert.shadow) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, a, rfl⟩ ⟨_, b, hb⟩
  exact absurd hb (by simp)

private lemma apex_notMem_of_isExactDoubleDominatingSet_compl_mycielskian [Finite V]
    {G : SimpleGraph V} {D : Set (MycielskianVert V)}
    (hD : IsExactDoubleDominatingSet (mycielskian G)ᶜ D) : .apex ∉ D := fun hw ↦ by
  obtain ⟨x, ⟨hxD, hadj⟩, huniq⟩ := hD.existsUnique_adj_mem hw
  have hx_orig : x ∈ (mycielskian G)ᶜ.neighborSet .apex := hadj
  rw [neighborSet_compl_mycielskian_apex] at hx_orig
  obtain ⟨vi, rfl⟩ := hx_orig
  have horig_inter : D ∩ Set.range MycielskianVert.orig = {.orig vi} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hzD, v, rfl⟩
      exact huniq (.orig v) ⟨hzD, by simp [compl_adj]⟩
    · rintro rfl
      exact ⟨hxD, vi, rfl⟩
  have hN_shadow : (mycielskian G)ᶜ.closedNeighborSet (.shadow vi) ∩ D =
      insert (.orig vi) (D ∩ Set.range MycielskianVert.shadow) := by
    ext z
    cases z with
    | orig v =>
      simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_insert_iff,
        Set.mem_range, reduceCtorEq, exists_false, and_false, or_false]
      refine ⟨fun ⟨_, hzD⟩ ↦ ?_, ?_⟩
      · have : MycielskianVert.orig v ∈ D ∩ Set.range MycielskianVert.orig := ⟨hzD, v, rfl⟩
        rwa [horig_inter, Set.mem_singleton_iff] at this
      · intro h
        cases h
        exact ⟨Or.inr ⟨by simp, by simp⟩, hxD⟩
    | shadow v =>
      simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_insert_iff,
        Set.mem_range, reduceCtorEq, false_or, exists_apply_eq_apply, and_true]
      refine ⟨fun ⟨_, hzD⟩ ↦ hzD, fun hzD ↦ ⟨?_, hzD⟩⟩
      by_cases hv : v = vi
      · exact Or.inl (congrArg MycielskianVert.shadow hv)
      · exact Or.inr (isClique_range_shadow_compl_mycielskian G ⟨vi, rfl⟩ ⟨v, rfl⟩
          fun h ↦ hv (MycielskianVert.shadow.inj h).symm)
    | apex =>
      simp [compl_adj]
  have hcard_shadow : (D ∩ Set.range MycielskianVert.shadow).ncard = 1 := by
    have hc := hD.ncard_closedNeighborSet_inter (.shadow vi)
    rw [hN_shadow, Set.ncard_insert_of_notMem (by simp)] at hc
    omega
  have hdecomp : D = insert .apex
      ((D ∩ Set.range MycielskianVert.orig) ∪ (D ∩ Set.range MycielskianVert.shadow)) := by
    ext z
    cases z with
    | orig v => simp
    | shadow v => simp
    | apex => simp [hw]
  have hcD : D.ncard = 3 := by
    rw [hdecomp, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_union_eq (disjoint_inter_range_orig_shadow D), horig_inter,
      Set.ncard_singleton, hcard_shadow]
  exact hD.ncard_ne_three hcD

/-- A subset `D` is an exact doubly dominating set of the complement $\overline{\mu(G)}$
(`(mycielskian G)ᶜ`) if and only if `D` consists of two distinct original vertices that are
isolated in `G`. -/
theorem isExactDoubleDominatingSet_compl_mycielskian_iff [Finite V] {G : SimpleGraph V}
    {D : Set (MycielskianVert V)} :
    IsExactDoubleDominatingSet (mycielskian G)ᶜ D ↔
      ∃ u v : V, u ≠ v ∧ G.IsIsolated u ∧ G.IsIsolated v ∧ D = {.orig u, .orig v} := by
  refine ⟨fun hD ↦ ?_, ?_⟩
  · have hapex := apex_notMem_of_isExactDoubleDominatingSet_compl_mycielskian hD
    obtain ⟨x, y, hxy, hset⟩ := hD.exists_adj_of_notMem hapex
    have hx_orig : x ∈ (mycielskian G)ᶜ.neighborSet .apex :=
      (hset.symm ▸ Set.mem_insert x {y}).1
    have hy_orig : y ∈ (mycielskian G)ᶜ.neighborSet .apex :=
      (hset.symm ▸ Set.mem_insert_of_mem x rfl).1
    rw [neighborSet_compl_mycielskian_apex] at hx_orig hy_orig
    obtain ⟨u, rfl⟩ := hx_orig
    obtain ⟨v, rfl⟩ := hy_orig
    have huv : u ≠ v := fun h ↦ hxy (congrArg MycielskianVert.orig h)
    have horig_eq : D ∩ Set.range MycielskianVert.orig = {.orig u, .orig v} := by
      rw [Set.inter_comm, ← neighborSet_compl_mycielskian_apex, hset]
    have huD : .orig u ∈ D :=
      (hset.symm ▸ Set.mem_insert (MycielskianVert.orig u) {MycielskianVert.orig v}).2
    have hvD : .orig v ∈ D :=
      (hset.symm ▸ Set.mem_insert_of_mem (MycielskianVert.orig u) rfl).2
    have hsub_shadow : insert (.orig u) (D ∩ Set.range MycielskianVert.shadow) ⊆
        (mycielskian G)ᶜ.closedNeighborSet (.shadow u) ∩ D := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨hzD, w, rfl⟩
      · exact ⟨orig_mem_closedNeighborSet_compl_mycielskian_shadow G u, huD⟩
      · refine ⟨?_, hzD⟩
        rw [mem_closedNeighborSet]
        by_cases hwu : w = u
        · exact Or.inl (congrArg MycielskianVert.shadow hwu)
        · exact Or.inr (isClique_range_shadow_compl_mycielskian G ⟨u, rfl⟩ ⟨w, rfl⟩
            fun h ↦ hwu (MycielskianVert.shadow.inj h).symm)
    have hle_shadow : (D ∩ Set.range MycielskianVert.shadow).ncard ≤ 1 := by
      have hle := (Set.ncard_le_ncard hsub_shadow).trans_eq
        (hD.ncard_closedNeighborSet_inter (.shadow u))
      rw [Set.ncard_insert_of_notMem (by simp)] at hle
      omega
    have hncard_le : D.ncard ≤ 3 := by
      rw [eq_union_inter_ranges_of_apex_notMem hapex,
        Set.ncard_union_eq (disjoint_inter_range_orig_shadow D), horig_eq, Set.ncard_pair hxy]
      omega
    have hpair_sub : ({.orig u, .orig v} : Set (MycielskianVert V)) ⊆ D := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hzv
      · exact huD
      · exact Set.mem_singleton_iff.mp hzv ▸ hvD
    have htwo_le : 2 ≤ D.ncard :=
      (Set.ncard_pair hxy).symm.trans_le (Set.ncard_le_ncard hpair_sub)
    have hncard_two : D.ncard = 2 := by
      have hne3 := hD.ncard_ne_three
      omega
    have hD_eq : D = {.orig u, .orig v} :=
      (Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hncard_two, Set.ncard_pair hxy])).symm
    have hiso : ∀ t ∈ ({u, v} : Set V), G.IsIsolated t := fun t ht w ↦ by
      have hmem_pair : MycielskianVert.orig t ∈ ({.orig u, .orig v} : Set (MycielskianVert V)) := by
        rcases Set.mem_insert_iff.mp ht with rfl | htv
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _
            (congrArg MycielskianVert.orig (Set.mem_singleton_iff.mp htv))
      have hN_eq : (mycielskian G)ᶜ.closedNeighborSet (.orig w) ∩ {.orig u, .orig v} =
          {.orig u, .orig v} :=
        Set.eq_of_subset_of_ncard_le Set.inter_subset_right
          (by rw [← hD_eq, hD.ncard_closedNeighborSet_inter (.orig w), hncard_two])
      have ht_N : MycielskianVert.orig t ∈ (mycielskian G)ᶜ.closedNeighborSet (.orig w) :=
        (hN_eq.symm ▸ hmem_pair).1
      rw [mem_closedNeighborSet] at ht_N
      rcases ht_N with heq | hadj_compl
      · rw [MycielskianVert.orig.inj heq]
        exact G.irrefl
      · exact fun hadj ↦ hadj_compl.2 hadj.symm
    exact ⟨u, v, huv, hiso u (Set.mem_insert u {v}),
      hiso v (Set.mem_insert_of_mem u rfl), hD_eq⟩
  · rintro ⟨u, v, huv, hu, hv, rfl⟩
    exact isExactDoubleDominatingSet_compl_pair_of_isIsolated
      (fun h ↦ huv (MycielskianVert.orig.inj h))
      ((isIsolated_mycielskian_orig_iff G u).mpr hu)
      ((isIsolated_mycielskian_orig_iff G v).mpr hv)

/-- The complement $\overline{\mu(G)}$ (`(mycielskian G)ᶜ`) admits an exact doubly dominating set
if and only if `G` contains at least two distinct isolated vertices. -/
theorem exists_isExactDoubleDominatingSet_compl_mycielskian_iff [Finite V] {G : SimpleGraph V} :
    (∃ D, IsExactDoubleDominatingSet (mycielskian G)ᶜ D) ↔
      ∃ u v : V, u ≠ v ∧ G.IsIsolated u ∧ G.IsIsolated v := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨{.orig u, .orig v}, ?_⟩⟩
  · obtain ⟨u, v, huv, hu, hv, -⟩ := isExactDoubleDominatingSet_compl_mycielskian_iff.mp hD
    exact ⟨u, v, huv, hu, hv⟩
  · exact isExactDoubleDominatingSet_compl_mycielskian_iff.mpr ⟨u, v, huv, hu, hv, rfl⟩

end ComplementMycielskian

/-! ### 5. Non-Trivial Concrete Witnesses -/

section Witnesses

private lemma isIsolated_edge_fin_four_iff (v : Fin 4) :
    (edge (0 : Fin 4) 1).IsIsolated v ↔ v = 2 ∨ v = 3 := by
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · fin_cases v
    · exact absurd ((edge_adj (0 : Fin 4) 1 0 1).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩) (h 1)
    · exact absurd ((edge_adj (0 : Fin 4) 1 1 0).mpr ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩) (h 0)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl <;> fin_cases w <;> simp [edge_adj]

/-- Non-trivial witness on the $9$-vertex Mycielskian of `edge (0 : Fin 4) 1` (one edge `{0, 1}`
plus two isolated vertices `2, 3`): `{.orig 2, .orig 3}` is an exact doubly dominating set of
`(mycielskian (edge (0 : Fin 4) 1))ᶜ`. -/
theorem isExactDoubleDominatingSet_compl_mycielskian_edge :
    IsExactDoubleDominatingSet (mycielskian (edge (0 : Fin 4) 1))ᶜ {.orig 2, .orig 3} :=
  isExactDoubleDominatingSet_compl_mycielskian_iff.mpr
    ⟨2, 3, by decide, (isIsolated_edge_fin_four_iff 2).mpr (Or.inl rfl),
      (isIsolated_edge_fin_four_iff 3).mpr (Or.inr rfl), rfl⟩

/-- On `edge (0 : Fin 4) 1`, `{.orig 2, .orig 3}` is the unique exact doubly dominating set of
`(mycielskian (edge (0 : Fin 4) 1))ᶜ`. -/
theorem isExactDoubleDominatingSet_compl_mycielskian_edge_iff
    (D : Set (MycielskianVert (Fin 4))) :
    IsExactDoubleDominatingSet (mycielskian (edge (0 : Fin 4) 1))ᶜ D ↔ D = {.orig 2, .orig 3} := by
  rw [isExactDoubleDominatingSet_compl_mycielskian_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨2, 3, by decide, (isIsolated_edge_fin_four_iff 2).mpr (Or.inl rfl),
    (isIsolated_edge_fin_four_iff 3).mpr (Or.inr rfl), rfl⟩⟩
  rintro ⟨u, v, huv, hu, hv, rfl⟩
  rcases (isIsolated_edge_fin_four_iff u).mp hu with rfl | rfl <;>
    rcases (isIsolated_edge_fin_four_iff v).mp hv with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · exact Set.pair_comm _ _
  · exact absurd rfl huv

/-- Negative witness: since `pathGraph 2` has no isolated vertices, `(mycielskian (pathGraph 2))ᶜ`
admits no exact doubly dominating set. -/
theorem not_isExactDoubleDominatingSet_compl_mycielskian_pathGraph_two :
    ¬ ∃ D, IsExactDoubleDominatingSet (mycielskian (pathGraph 2))ᶜ D := by
  rw [exists_isExactDoubleDominatingSet_compl_mycielskian_iff]
  rintro ⟨u, -, -, hu, -⟩
  fin_cases u
  · exact hu 1 (by decide)
  · exact hu 0 (by decide)

/-- The Mycielskian $\mu(P_5)$ has $2 \cdot 5 + 1 = 11$ vertices. -/
theorem natCard_mycielskian_pathGraph_five : Nat.card (MycielskianVert (Fin 5)) = 11 := by
  simp

end Witnesses

end Papers.arxiv_2408_05783
