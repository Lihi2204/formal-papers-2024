module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2405_17819.CoSchlafli

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Extremal `(P₂ + P₃, gem)`-Free Graphs Attaining `optChiBound`

This module constructs and verifies under standard Lean axioms all extremal `(P₂ + P₃, gem)`-free
graphs attaining the optimal `\chi`-binding bound `\phi(k) = \mathrm{optChiBound}\ k` for every
`k ≥ 1`, as well as the non-`\mathcal{C}` extremal blowups of `G^*` at clique numbers `4` and `5`,
from Arnab Char and T. Karthick, *An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs*
(`arXiv:2405.17819`, `P2P3-Gem-27-05-Final.tex`, Section 1,
lines 137–173).

## Main declarations

- **`k = 1` (`\ell K_1`)**: `isP2P3GemFree_bot`, `isP2P3GemFree_bot_fin`, `cliqueNum_bot_fin`,
  `chromaticNumber_bot_fin`, `chromaticNumber_bot_fin_eq_optChiBound`.
- **`k = 2` (Grötzsch graph `μ(C₅)`)**: `grotzschGraph`, `card_grotzschVert`,
  `natCard_grotzschVert`, `cliqueFree_three_grotzschGraph`, `isP2P3GemFree_grotzschGraph`,
  `cliqueNum_grotzschGraph`, `chromaticNumber_grotzschGraph`,
  `chromaticNumber_grotzschGraph_eq_optChiBound`.
- **`k ≥ 4` (`C₅` clique blowups)**: `indepNum_cliqueBlowup_cycleFive`,
  `card_le_indepNum_mul_chromaticNumber`, `tableOneWeights`, `tableOneGraph`,
  `inClassC_tableOneGraph`, `isP2P3GemFree_tableOneGraph`, `cliqueNum_tableOneGraph`,
  `indepNum_tableOneGraph`, `chromaticNumber_tableOneGraph`,
  `chromaticNumber_tableOneGraph_eq_optChiBound`, `inClassCAt_tableOneGraph`.
- **Uniform extremal attainment (`k ≥ 1`)**: `exists_p2p3GemFree_extremal` (combining `\ell K_1`,
  `grotzschGraph`, `coSchlafliGraph`, and `tableOneGraph k`).
- **Blowups of `G^*` outside `\mathcal{C}` (`ω ∈ {4, 5}`)**: `gStarGraph`, `gStarBlowup`,
  `isP2P3GemFree_gStarBlowup`, `not_inClassC_gStarBlowup`, `cliqueNum_gStarBlowup`,
  `chromaticNumber_gStarBlowup`, `chromaticNumber_gStarBlowup_eq_ceil`,
  `forall_mem_four_five_exists_extremal_not_inClassC`,
  `exists_p2p3GemFree_extremal_not_inClassC`.

## Source correspondence

- **Section 1, line 137 (`\label{optchrombd}`, `k = 1`)**: `isP2P3GemFree_bot_fin`,
  `cliqueNum_bot_fin`, `chromaticNumber_bot_fin_eq_optChiBound`.
- **Section 1, line 137 (`\label{optchrombd}`, `k = 2`)**: `grotzschGraph`,
  `isP2P3GemFree_grotzschGraph`, `cliqueNum_grotzschGraph`,
  `chromaticNumber_grotzschGraph_eq_optChiBound`.
- **Section 1, lines 140–158**: `tableOneWeights`, `tableOneGraph`,
  `inClassC_tableOneGraph`, `cliqueNum_tableOneGraph`, `indepNum_tableOneGraph`,
  `chromaticNumber_tableOneGraph`.
- **Section 1, lines 137–158 (`\label{optchrombd}` attainment)**: `exists_p2p3GemFree_extremal`.
- **Section 1, lines 167 & 172 (`\label{optattaingr}(ii)`)**: `gStarGraph`, `gStarBlowup`,
  `exists_p2p3GemFree_extremal_not_inClassC`.

## Formalization Notes

- **Section 1, line 172 (parameter range in proof of `\label{optattaingr}(ii)`)**: Line 172 of
  `arXiv:2405.17819` writes "For $t \in \{3, 4\}$, consider the graph
  $H \cong G^*\langle K_{t-1}, K_1, K_{t-1}, K_1, K_1, K_1\rangle$ ... $\omega(H) = t$ and
  $\chi(H) = t + 1$" while proving the existence of $H \notin \mathcal{C}$ with
  $\omega(H) \in \{4, 5\}$. Since $\omega(H) = t$ for all $t \ge 2$ (`cliqueNum_gStarBlowup`),
  setting $t = 3$ gives $\omega(H) = 3 \notin \{4, 5\}$ (`cliqueNum_gStarBlowup_three_notMem`);
  taking $t \in \{4, 5\}$ (so the two blown-up fibers have size $t - 1 \in \{3, 4\}$) yields
  $\omega(H) = t \in \{4, 5\}$ and $\chi(H) = t + 1 = \lceil(5\omega(H) - 1)/4\rceil$
  (`chromaticNumber_gStarBlowup_eq_ceil`, `exists_p2p3GemFree_extremal_not_inClassC`).
-/

public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Edgeless Graphs `\ell K_1` (`k = 1` Extremal Family) -/

section EdgelessExtremal

/-- Every edgeless simple graph `⊥ : SimpleGraph V` is `(P₂ + P₃, gem)`-free. -/
theorem isP2P3GemFree_bot (V : Type*) : IsP2P3GemFree (⊥ : SimpleGraph V) := by
  refine ⟨?_, ?_⟩ <;> rw [isInducedSubgraphFree_iff] <;> refine ⟨fun f ↦ ?_⟩
  · exact f.map_adj_iff.mpr (by decide : p2PlusP3Graph.Adj (.inl 0) (.inl 1))
  · exact f.map_adj_iff.mpr (by decide : gemGraph.Adj (.inl 0) (.inr 0))

/-- For every `ℓ : ℕ`, the edgeless graph `ℓ K₁` (`⊥ : SimpleGraph (Fin ℓ)`) is
`(P₂ + P₃, gem)`-free. -/
theorem isP2P3GemFree_bot_fin (ℓ : ℕ) : IsP2P3GemFree (⊥ : SimpleGraph (Fin ℓ)) :=
  isP2P3GemFree_bot (Fin ℓ)

/-- For `1 ≤ ℓ`, `ℓ K₁` (`⊥ : SimpleGraph (Fin ℓ)`) has clique number `1`. -/
theorem cliqueNum_bot_fin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (⊥ : SimpleGraph (Fin ℓ)).cliqueNum = 1 := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  exact SimpleGraph.cliqueNum_bot (Fin ℓ)

/-- For `1 ≤ ℓ`, `ℓ K₁` (`⊥ : SimpleGraph (Fin ℓ)`) has chromatic number `1`. -/
theorem chromaticNumber_bot_fin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (⊥ : SimpleGraph (Fin ℓ)).chromaticNumber = (1 : ℕ∞) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  exact SimpleGraph.chromaticNumber_bot

/-- For `1 ≤ ℓ`, `ℓ K₁` attains `χ = optChiBound 1`. -/
theorem chromaticNumber_bot_fin_eq_optChiBound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (⊥ : SimpleGraph (Fin ℓ)).chromaticNumber = (optChiBound 1 : ℕ∞) :=
  chromaticNumber_bot_fin hℓ

end EdgelessExtremal

/-! ### 2. The Grötzsch Graph `μ(C₅)` (`k = 2` Extremal Graph) -/

section GrotzschExtremal

/-- Vertex type of the Mycielskian `μ(G)` of a graph on `V`: original vertices `.orig v`,
shadow copies `.shadow v`, and the apex vertex `.apex`. -/
inductive MycielskiVert (V : Type*) where
  /-- Original vertex from `V`. -/
  | orig : V → MycielskiVert V
  /-- Shadow copy of a vertex from `V`. -/
  | shadow : V → MycielskiVert V
  /-- Universal apex vertex adjacent to all shadow vertices. -/
  | apex : MycielskiVert V
  deriving DecidableEq

instance instInhabitedMycielskiVert {V : Type*} : Inhabited (MycielskiVert V) := ⟨.apex⟩

/-- Equivalence `MycielskiVert V ≃ (V ⊕ V) ⊕ Unit`. -/
def MycielskiVert.equivSum (V : Type*) : MycielskiVert V ≃ (V ⊕ V) ⊕ Unit where
  toFun
    | .orig v => .inl (.inl v)
    | .shadow v => .inl (.inr v)
    | .apex => .inr ()
  invFun
    | .inl (.inl v) => .orig v
    | .inl (.inr v) => .shadow v
    | .inr () => .apex
  left_inv := by rintro (v | v | _) <;> rfl
  right_inv := by rintro ((v | v) | ⟨⟩) <;> rfl

instance instFintypeMycielskiVert {V : Type*} [Fintype V] : Fintype (MycielskiVert V) :=
  Fintype.ofEquiv _ (MycielskiVert.equivSum V).symm

/-- Adjacency relation of the Mycielskian `μ(G)` of `G`. -/
@[expose]
def mycielskiAdj {V : Type*} (G : SimpleGraph V) : MycielskiVert V → MycielskiVert V → Prop
  | .orig u, .orig v => G.Adj u v
  | .orig u, .shadow v => G.Adj u v
  | .shadow u, .orig v => G.Adj u v
  | .shadow _, .apex => True
  | .apex, .shadow _ => True
  | _, _ => False

/-- The **Mycielskian** `μ(G)` of a simple graph `G`. -/
@[expose]
def mycielski {V : Type*} (G : SimpleGraph V) : SimpleGraph (MycielskiVert V) where
  Adj := mycielskiAdj G
  symm := ⟨by
    rintro (u | u | _) (v | v | _) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (u | u | _) h
    · exact G.loopless.irrefl u h
    · exact h
    · exact h⟩

instance instDecidableRelMycielski {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (mycielski G).Adj := by
  rintro (u | u | _) (v | v | _) <;> dsimp [mycielski, mycielskiAdj] <;> infer_instance

private lemma mycielski_adj_apex_shadow {V : Type*} {G : SimpleGraph V} {v : V} :
    (mycielski G).Adj .apex (.shadow v) := trivial

private lemma mycielski_adj_shadow_apex {V : Type*} {G : SimpleGraph V} {v : V} :
    (mycielski G).Adj (.shadow v) .apex := trivial

private lemma not_mycielski_adj_orig_apex {V : Type*} {G : SimpleGraph V} {v : V} :
    ¬ (mycielski G).Adj (.orig v) .apex := id

private lemma not_mycielski_adj_apex_orig {V : Type*} {G : SimpleGraph V} {v : V} :
    ¬ (mycielski G).Adj .apex (.orig v) := id

private lemma not_mycielski_adj_apex_apex {V : Type*} {G : SimpleGraph V} :
    ¬ (mycielski G).Adj .apex .apex := id

private lemma not_mycielski_adj_shadow_shadow {V : Type*} {G : SimpleGraph V} {u v : V} :
    ¬ (mycielski G).Adj (.shadow u) (.shadow v) := id

private def mycielskiIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : mycielski G ≃g mycielski H where
  toEquiv :=
    { toFun := fun
        | .orig v => .orig (φ v)
        | .shadow v => .shadow (φ v)
        | .apex => .apex
      invFun := fun
        | .orig v => .orig (φ.symm v)
        | .shadow v => .shadow (φ.symm v)
        | .apex => .apex
      left_inv := by rintro (v | v | _) <;> simp
      right_inv := by rintro (v | v | _) <;> simp }
  map_rel_iff' := by
    rintro (u | u | _) (v | v | _) <;> simp [mycielski, mycielskiAdj, φ.map_rel_iff]

/-- The 11-vertex **Grötzsch graph** (Mycielski's 4-chromatic triangle-free graph), defined as the
Mycielskian `mycielski (cycleGraph 5)` on `MycielskiVert (Fin 5)`. -/
@[expose]
def grotzschGraph : SimpleGraph (MycielskiVert (Fin 5)) :=
  mycielski (SimpleGraph.cycleGraph 5)

/-- Definitional expansion of `grotzschGraph`. -/
lemma grotzschGraph_def :
    grotzschGraph = mycielski (SimpleGraph.cycleGraph 5) := rfl

instance instDecidableRelGrotzschGraph : DecidableRel grotzschGraph.Adj :=
  inferInstanceAs (DecidableRel (mycielski (SimpleGraph.cycleGraph 5)).Adj)

/-- `MycielskiVert (Fin 5)` has `Fintype.card = 11`. -/
theorem card_grotzschVert : Fintype.card (MycielskiVert (Fin 5)) = 11 := by
  rw [Fintype.card_congr (MycielskiVert.equivSum (Fin 5))]
  decide

/-- `MycielskiVert (Fin 5)` has `Nat.card = 11`. -/
theorem natCard_grotzschVert : Nat.card (MycielskiVert (Fin 5)) = 11 := by
  rw [Nat.card_eq_fintype_card, card_grotzschVert]

private lemma cliqueFree_three_cycleFive : (cycleGraph 5).CliqueFree 3 := by
  by_contra hnot
  let f : completeGraph (Fin 3) ↪g cycleGraph 5 := topEmbeddingOfNotCliqueFree hnot
  have hno_tri : ∀ a b c : Fin 5,
      (cycleGraph 5).Adj a b → (cycleGraph 5).Adj b c → ¬ (cycleGraph 5).Adj a c := by
    decide
  exact hno_tri (f 0) (f 1) (f 2) (f.map_rel_iff.mpr (by decide))
    (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))

private lemma mycielski_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) : (mycielski G).CliqueFree 3 := by
  classical
  intro t ⟨hcl, hcard⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hadj_xy : (mycielski G).Adj x y := hcl (by simp) (by simp) hxy
  have hadj_xz : (mycielski G).Adj x z := hcl (by simp) (by simp) hxz
  have hadj_yz : (mycielski G).Adj y z := hcl (by simp) (by simp) hyz
  have mk_tri : ∀ a b c : V, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc ↦ by
    refine hG ({a, b, c} : Finset V) ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | exact hab | exact hab.symm |
          exact hac | exact hac.symm | exact hbc | exact hbc.symm
    · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
        Finset.card_pair hbc.ne]
  rcases x with a | a | _ <;> rcases y with b | b | _ <;> rcases z with c | c | _ <;>
    first
    | exact mk_tri a b c hadj_xy hadj_xz hadj_yz
    | exact hadj_xy.elim
    | exact hadj_xz.elim
    | exact hadj_yz.elim

/-- The Grötzsch graph is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_grotzschGraph : grotzschGraph.CliqueFree 3 :=
  mycielski_cliqueFree_three cliqueFree_three_cycleFive

/-- The Grötzsch graph has clique number `2`. -/
theorem cliqueNum_grotzschGraph : grotzschGraph.cliqueNum = 2 := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨s, hs⟩ := grotzschGraph.exists_isNClique_cliqueNum
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (by rw [hs.card_eq]; omega : 3 ≤ s.card)
    exact cliqueFree_three_grotzschGraph t ⟨hs.isClique.subset hts, htc⟩
  · let t : Finset (MycielskiVert (Fin 5)) := {.orig 0, .orig 1}
    have htc : t.card = 2 := by decide
    have hcl : grotzschGraph.IsClique (t : Set (MycielskiVert (Fin 5))) := by
      intro x hx y hy hxy
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | decide
    exact htc ▸ hcl.card_le_cliqueNum

private theorem colorable_mycielski_succ_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    (mycielski G).Colorable (k + 1) ↔ G.Colorable k := by
  constructor
  · rintro ⟨c⟩
    let a : Fin (k + 1) := c .apex
    have hsh : ∀ v : V, c (.shadow v) ≠ a := fun v h ↦
      c.valid mycielski_adj_shadow_apex h
    have hcard : Fintype.card {x : Fin (k + 1) // x ≠ a} = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      omega
    let e : {x : Fin (k + 1) // x ≠ a} ≃ Fin k := Fintype.equivFinOfCardEq hcard
    let f : V → {x : Fin (k + 1) // x ≠ a} := fun v ↦
      if h : c (.orig v) = a then ⟨c (.shadow v), hsh v⟩ else ⟨c (.orig v), h⟩
    refine ⟨Coloring.mk (fun v ↦ e (f v)) ?_⟩
    intro u v huv heq
    have hval : (f u).val = (f v).val := congrArg Subtype.val (e.injective heq)
    by_cases hu : c (.orig u) = a <;> by_cases hv : c (.orig v) = a
    · exact c.valid (show (mycielski G).Adj (.orig u) (.orig v) from huv) (hu.trans hv.symm)
    · simp only [f, hu, hv, ↓reduceDIte] at hval
      exact c.valid (show (mycielski G).Adj (.shadow u) (.orig v) from huv) hval
    · simp only [f, hu, hv, ↓reduceDIte] at hval
      exact c.valid (show (mycielski G).Adj (.orig u) (.shadow v) from huv) hval
    · simp only [f, hu, hv, ↓reduceDIte] at hval
      exact c.valid (show (mycielski G).Adj (.orig u) (.orig v) from huv) hval
  · rintro ⟨c⟩
    refine ⟨Coloring.mk (fun
      | .orig v => (c v).castSucc
      | .shadow v => (c v).castSucc
      | .apex => Fin.last k) ?_⟩
    rintro (u | u | _) (v | v | _) huv
    · exact fun h ↦ c.valid huv (Fin.castSucc_inj.mp h)
    · exact fun h ↦ c.valid huv (Fin.castSucc_inj.mp h)
    · exact huv.elim
    · exact fun h ↦ c.valid huv (Fin.castSucc_inj.mp h)
    · exact huv.elim
    · exact Fin.castSucc_ne_last (c u)
    · exact huv.elim
    · exact (Fin.castSucc_ne_last (c v)).symm
    · exact huv.elim

private lemma colorable_three_cycleFive : (cycleGraph 5).Colorable 3 :=
  ⟨Coloring.mk ![0, 1, 0, 1, 2] fun {u v} hadj heq ↦ by revert u v hadj heq; decide⟩

private lemma not_colorable_two_cycleFive : ¬ (cycleGraph 5).Colorable 2 := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h23 : c 2 ≠ c 3 := c.valid (by decide)
  have h34 : c 3 ≠ c 4 := c.valid (by decide)
  have h40 : c 4 ≠ c 0 := c.valid (by decide)
  have eq_of_ne : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  exact h40 ((eq_of_ne _ _ _ h23 h34).symm.trans (eq_of_ne _ _ _ h01 h12).symm)

/-- The Grötzsch graph has chromatic number `4`. -/
theorem chromaticNumber_grotzschGraph : grotzschGraph.chromaticNumber = (4 : ℕ∞) := by
  have h4 : (4 : ℕ∞) = (3 : ℕ) + 1 := rfl
  rw [h4, chromaticNumber_eq_iff_colorable_not_colorable, grotzschGraph_def,
    colorable_mycielski_succ_iff, colorable_mycielski_succ_iff]
  exact ⟨colorable_three_cycleFive, not_colorable_two_cycleFive⟩

/-- The Grötzsch graph attains `χ = optChiBound 2`. -/
theorem chromaticNumber_grotzschGraph_eq_optChiBound :
    grotzschGraph.chromaticNumber = (optChiBound 2 : ℕ∞) :=
  chromaticNumber_grotzschGraph

private def triangleEmbeddingGemGraph : completeGraph (Fin 3) ↪g gemGraph where
  toFun
    | 0 => .inl 0
    | 1 => .inr 2
    | 2 => .inr 0
  inj' a b h := by fin_cases a <;> fin_cases b <;> first | rfl | cases h
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- Every triangle-free graph is `gemGraph`-free since `gemGraph` contains `K₃`. -/
private theorem isInducedSubgraphFree_gem_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) : G.IsInducedSubgraphFree gemGraph := by
  rw [isInducedSubgraphFree_iff]
  exact ⟨fun f ↦ (f.comp triangleEmbeddingGemGraph).isContained.not_cliqueFree hG⟩

/-- Rotational translation `x ↦ x - i` of `cycleGraph 5`. -/
private def cycleFiveShift (i : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv :=
    { toFun := fun x ↦ x - i
      invFun := fun x ↦ x + i
      left_inv := fun x ↦ sub_add_cancel x i
      right_inv := fun x ↦ add_sub_cancel_right x i }
  map_rel_iff' {u v} := by
    rw [cycleGraph_adj, cycleGraph_adj]
    simp [sub_sub_sub_cancel_right]

/-- Reflection `x ↦ -x` of `cycleGraph 5`. -/
private def cycleFiveNeg : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.neg (Fin 5)
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

/-- `cycleGraph 5` is arc-transitive: every ordered adjacent pair `(i, j)` maps to `(0, 1)`. -/
private lemma exists_cycleFive_aut_edge {i j : Fin 5} (hij : (cycleGraph 5).Adj i j) :
    ∃ φ : cycleGraph 5 ≃g cycleGraph 5, φ i = 0 ∧ φ j = 1 := by
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
  · refine ⟨cycleFiveShift i, ?_, ?_⟩
    · change i - i = 0; simp
    · change (i + 1) - i = 1; simp
  · refine ⟨(cycleFiveShift (j + 1)).trans cycleFiveNeg, ?_, ?_⟩
    · change -((j + 1) - (j + 1)) = 0; simp
    · change -(j - (j + 1)) = 1
      fin_cases j <;> decide

/-- In `grotzschGraph`, the common non-neighbors of `.apex` and `.shadow 0` are
`{.orig 0, .orig 2, .orig 3}`, which induce only the single edge `{.orig 2, .orig 3}` and hence no
vertex has two distinct neighbors inside the common non-neighborhood. -/
private lemma no_two_adj_nonNbr_apex_shadow_zero
    {w₁ w₂ w₃ : MycielskiVert (Fin 5)} (hw₁₃ : w₁ ≠ w₃)
    (hn1 : ¬ grotzschGraph.Adj .apex w₁ ∧ ¬ grotzschGraph.Adj (.shadow 0) w₁)
    (hn2 : ¬ grotzschGraph.Adj .apex w₂ ∧ ¬ grotzschGraph.Adj (.shadow 0) w₂)
    (hn3 : ¬ grotzschGraph.Adj .apex w₃ ∧ ¬ grotzschGraph.Adj (.shadow 0) w₃)
    (h12 : grotzschGraph.Adj w₂ w₁) (h23 : grotzschGraph.Adj w₂ w₃) : False := by
  revert w₁ w₂ w₃ hw₁₃ hn1 hn2 hn3 h12 h23
  rintro (a | a | _) (b | b | _) (c | c | _) hw₁₃ ⟨hna1, hns1⟩ ⟨hna2, hns2⟩ ⟨hna3, hns3⟩ h12 h23
  · have hna : ¬ (cycleGraph 5).Adj 0 a := hns1
    have hnb : ¬ (cycleGraph 5).Adj 0 b := hns2
    have hnc : ¬ (cycleGraph 5).Adj 0 c := hns3
    have hab : (cycleGraph 5).Adj b a := h12
    have hbc : (cycleGraph 5).Adj b c := h23
    have hac : a ≠ c := fun h ↦ hw₁₃ (congrArg MycielskiVert.orig h)
    fin_cases b
    · exact hna hab
    · exact absurd (by decide : (cycleGraph 5).Adj 0 1) hnb
    · fin_cases a <;> fin_cases c <;>
        first
        | exact hac rfl
        | exact absurd (by decide) hna
        | exact absurd (by decide) hnc
        | exact absurd hab (by decide)
        | exact absurd hbc (by decide)
    · fin_cases a <;> fin_cases c <;>
        first
        | exact hac rfl
        | exact absurd (by decide) hna
        | exact absurd (by decide) hnc
        | exact absurd hab (by decide)
        | exact absurd hbc (by decide)
    · exact absurd (by decide : (cycleGraph 5).Adj 0 4) hnb
  all_goals
    first
    | exact hna1 mycielski_adj_apex_shadow
    | exact hna2 mycielski_adj_apex_shadow
    | exact hna3 mycielski_adj_apex_shadow
    | exact not_mycielski_adj_orig_apex h12
    | exact not_mycielski_adj_orig_apex h23
    | exact not_mycielski_adj_apex_orig h12
    | exact not_mycielski_adj_apex_apex h12

/-- In `grotzschGraph`, the common non-neighbors of `.orig 0` and `.orig 1` are
`{.orig 3, .shadow 3, .apex}`, whose only edge is `{.shadow 3, .apex}`. -/
private lemma no_two_adj_nonNbr_orig_zero_orig_one
    {w₁ w₂ w₃ : MycielskiVert (Fin 5)} (hw₁₃ : w₁ ≠ w₃)
    (hn1 : ¬ grotzschGraph.Adj (.orig 0) w₁ ∧ ¬ grotzschGraph.Adj (.orig 1) w₁)
    (hn2 : ¬ grotzschGraph.Adj (.orig 0) w₂ ∧ ¬ grotzschGraph.Adj (.orig 1) w₂)
    (hn3 : ¬ grotzschGraph.Adj (.orig 0) w₃ ∧ ¬ grotzschGraph.Adj (.orig 1) w₃)
    (h12 : grotzschGraph.Adj w₂ w₁) (h23 : grotzschGraph.Adj w₂ w₃) : False := by
  have onlyThree : ∀ {v : Fin 5}, ¬ (cycleGraph 5).Adj 0 v → ¬ (cycleGraph 5).Adj 1 v →
      v = 0 ∨ v = 1 ∨ v = 3 := by
    intro v; fin_cases v <;> decide
  have memThree : ∀ {w : MycielskiVert (Fin 5)},
      ¬ grotzschGraph.Adj (.orig 0) w → ¬ grotzschGraph.Adj (.orig 1) w →
      w = .orig 3 ∨ w = .shadow 3 ∨ w = .apex := by
    rintro (v | v | _) h0 h1
    · rcases onlyThree h0 h1 with rfl | rfl | rfl
      · exact absurd (by decide : (cycleGraph 5).Adj 1 0) h1
      · exact absurd (by decide : (cycleGraph 5).Adj 0 1) h0
      · exact Or.inl rfl
    · rcases onlyThree h0 h1 with rfl | rfl | rfl
      · exact absurd (by decide : (cycleGraph 5).Adj 1 0) h1
      · exact absurd (by decide : (cycleGraph 5).Adj 0 1) h0
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases memThree hn1.1 hn1.2 with rfl | rfl | rfl <;>
    rcases memThree hn2.1 hn2.2 with rfl | rfl | rfl <;>
    rcases memThree hn3.1 hn3.2 with rfl | rfl | rfl
  all_goals
    first
    | exact hw₁₃ rfl
    | exact grotzschGraph.loopless.irrefl _ h12
    | exact grotzschGraph.loopless.irrefl _ h23
    | exact not_mycielski_adj_orig_apex h12
    | exact not_mycielski_adj_orig_apex h23
    | exact not_mycielski_adj_apex_orig h12
    | exact not_mycielski_adj_apex_orig h23
    | (change (cycleGraph 5).Adj 3 3 at h12; exact absurd h12 (by decide))
    | (change (cycleGraph 5).Adj 3 3 at h23; exact absurd h23 (by decide))

/-- In `grotzschGraph`, the common non-neighbors of `.orig 0` and `.shadow 1` are
`{.orig 3, .shadow 0, .shadow 2, .shadow 3}`, whose only edge is `{.orig 3, .shadow 2}`. -/
private lemma no_two_adj_nonNbr_orig_zero_shadow_one
    {w₁ w₂ w₃ : MycielskiVert (Fin 5)} (hw₁₃ : w₁ ≠ w₃)
    (hn1 : ¬ grotzschGraph.Adj (.orig 0) w₁ ∧ ¬ grotzschGraph.Adj (.shadow 1) w₁)
    (hn2 : ¬ grotzschGraph.Adj (.orig 0) w₂ ∧ ¬ grotzschGraph.Adj (.shadow 1) w₂)
    (hn3 : ¬ grotzschGraph.Adj (.orig 0) w₃ ∧ ¬ grotzschGraph.Adj (.shadow 1) w₃)
    (h12 : grotzschGraph.Adj w₂ w₁) (h23 : grotzschGraph.Adj w₂ w₃) : False := by
  have memFour : ∀ {w : MycielskiVert (Fin 5)},
      ¬ grotzschGraph.Adj (.orig 0) w → ¬ grotzschGraph.Adj (.shadow 1) w →
      w = .orig 3 ∨ w = .shadow 0 ∨ w = .shadow 2 ∨ w = .shadow 3 := by
    rintro (v | v | _) h0 h1
    · have hv0 : ¬ (cycleGraph 5).Adj 0 v := h0
      have hv1 : ¬ (cycleGraph 5).Adj 1 v := h1
      fin_cases v <;>
        first
        | exact absurd (by decide) hv0
        | exact absurd (by decide) hv1
        | exact Or.inl rfl
    · have hv0 : ¬ (cycleGraph 5).Adj 0 v := h0
      fin_cases v <;>
        first
        | exact absurd (by decide) hv0
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
    · exact (h1 mycielski_adj_shadow_apex).elim
  rcases memFour hn1.1 hn1.2 with rfl | rfl | rfl | rfl <;>
    rcases memFour hn2.1 hn2.2 with rfl | rfl | rfl | rfl <;>
    rcases memFour hn3.1 hn3.2 with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact hw₁₃ rfl
    | exact grotzschGraph.loopless.irrefl _ h12
    | exact grotzschGraph.loopless.irrefl _ h23
    | exact not_mycielski_adj_shadow_shadow h12
    | exact not_mycielski_adj_shadow_shadow h23
    | (change (cycleGraph 5).Adj 3 0 at h12; exact absurd h12 (by decide))
    | (change (cycleGraph 5).Adj 3 0 at h23; exact absurd h23 (by decide))
    | (change (cycleGraph 5).Adj 3 3 at h12; exact absurd h12 (by decide))
    | (change (cycleGraph 5).Adj 3 3 at h23; exact absurd h23 (by decide))

/-- The Grötzsch graph is `(P₂ + P₃)`-free. -/
theorem isInducedSubgraphFree_p2PlusP3_grotzschGraph :
    grotzschGraph.IsInducedSubgraphFree p2PlusP3Graph := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let u₁ := f (.inl 0)
  let u₂ := f (.inl 1)
  have hu : grotzschGraph.Adj u₁ u₂ := f.map_adj_iff.mpr (by decide)
  have check_transport :
      ∀ (ψ : mycielski (cycleGraph 5) ≃g mycielski (cycleGraph 5))
        (u₁' u₂' : MycielskiVert (Fin 5)),
        ψ u₁ = u₁' → ψ u₂ = u₂' →
        (∀ {w₁ w₂ w₃ : MycielskiVert (Fin 5)}, w₁ ≠ w₃ →
          (¬ grotzschGraph.Adj u₁' w₁ ∧ ¬ grotzschGraph.Adj u₂' w₁) →
          (¬ grotzschGraph.Adj u₁' w₂ ∧ ¬ grotzschGraph.Adj u₂' w₂) →
          (¬ grotzschGraph.Adj u₁' w₃ ∧ ¬ grotzschGraph.Adj u₂' w₃) →
          grotzschGraph.Adj w₂ w₁ → grotzschGraph.Adj w₂ w₃ → False) → False := by
    intro ψ u₁' u₂' he1 he2 hno
    let ψ' : grotzschGraph ≃g grotzschGraph := ψ
    let g : p2PlusP3Graph ↪g grotzschGraph := ψ'.toEmbedding.comp f
    have hg0 : g (.inl 0) = u₁' := he1
    have hg1 : g (.inl 1) = u₂' := he2
    have hnn : ∀ r : Fin 3,
        ¬ grotzschGraph.Adj u₁' (g (.inr r)) ∧ ¬ grotzschGraph.Adj u₂' (g (.inr r)) := fun r ↦ by
      rw [← hg0, ← hg1]
      exact ⟨mt g.map_rel_iff.mp (by simp), mt g.map_rel_iff.mp (by simp)⟩
    exact hno (g.injective.ne (by decide)) (hnn 0) (hnn 1) (hnn 2)
      (g.map_rel_iff.mpr (by decide)) (g.map_rel_iff.mpr (by decide))
  rcases hu₁ : u₁ with i | i | _ <;> rcases hu₂ : u₂ with j | j | _
  · rw [hu₁, hu₂] at hu
    obtain ⟨φ, hi, hj⟩ := exists_cycleFive_aut_edge hu
    exact check_transport (mycielskiIso φ) (.orig 0) (.orig 1)
      (by rw [hu₁]; exact congrArg MycielskiVert.orig hi)
      (by rw [hu₂]; exact congrArg MycielskiVert.orig hj)
      no_two_adj_nonNbr_orig_zero_orig_one
  · rw [hu₁, hu₂] at hu
    obtain ⟨φ, hi, hj⟩ := exists_cycleFive_aut_edge hu
    exact check_transport (mycielskiIso φ) (.orig 0) (.shadow 1)
      (by rw [hu₁]; exact congrArg MycielskiVert.orig hi)
      (by rw [hu₂]; exact congrArg MycielskiVert.shadow hj)
      no_two_adj_nonNbr_orig_zero_shadow_one
  · rw [hu₁, hu₂] at hu; exact not_mycielski_adj_orig_apex hu
  · rw [hu₁, hu₂] at hu
    obtain ⟨φ, hj, hi⟩ := exists_cycleFive_aut_edge (hu.symm : (cycleGraph 5).Adj j i)
    exact check_transport (mycielskiIso φ) (.shadow 1) (.orig 0)
      (by rw [hu₁]; exact congrArg MycielskiVert.shadow hi)
      (by rw [hu₂]; exact congrArg MycielskiVert.orig hj)
      (fun hw₁₃ hn1 hn2 hn3 ↦
        no_two_adj_nonNbr_orig_zero_shadow_one hw₁₃ hn1.symm hn2.symm hn3.symm)
  · rw [hu₁, hu₂] at hu; exact not_mycielski_adj_shadow_shadow hu
  · exact check_transport (mycielskiIso (cycleFiveShift i)) (.shadow 0) .apex
      (by rw [hu₁]; change MycielskiVert.shadow (i - i) = _; simp)
      (by rw [hu₂]; rfl)
      (fun hw₁₃ hn1 hn2 hn3 ↦
        no_two_adj_nonNbr_apex_shadow_zero hw₁₃ hn1.symm hn2.symm hn3.symm)
  · rw [hu₁, hu₂] at hu; exact not_mycielski_adj_apex_orig hu
  · exact check_transport (mycielskiIso (cycleFiveShift j)) .apex (.shadow 0)
      (by rw [hu₁]; rfl)
      (by rw [hu₂]; change MycielskiVert.shadow (j - j) = _; simp)
      no_two_adj_nonNbr_apex_shadow_zero
  · rw [hu₁, hu₂] at hu; exact not_mycielski_adj_apex_apex hu

/-- The Grötzsch graph is `(P₂ + P₃, gem)`-free. -/
theorem isP2P3GemFree_grotzschGraph : IsP2P3GemFree grotzschGraph :=
  ⟨isInducedSubgraphFree_p2PlusP3_grotzschGraph,
    isInducedSubgraphFree_gem_of_cliqueFree_three cliqueFree_three_grotzschGraph⟩

end GrotzschExtremal

/-! ### 3. `C₅` Clique Blowups (`k ≥ 4` Extremal Family) -/

section CycleFiveExtremal

/-- Pigeonhole color-class bound: if a finite simple graph `G` is `n`-colorable, then
`Fintype.card V ≤ G.indepNum * n`. -/
private lemma card_le_indepNum_mul_of_colorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hc : G.Colorable n) :
    Fintype.card V ≤ G.indepNum * n := by
  classical
  obtain ⟨C⟩ := hc
  have hpart : Fintype.card V = ∑ c : Fin n, (Finset.univ.filter (fun v : V ↦ C v = c)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hcls : ∀ c : Fin n, (Finset.univ.filter (fun v : V ↦ C v = c)).card ≤ G.indepNum := by
    intro c
    have hind : G.IsIndepSet ((Finset.univ.filter (fun v : V ↦ C v = c) : Finset V) : Set V) := by
      intro u hu v hv _
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hu hv
      exact C.not_adj_of_mem_colorClass hu hv
    exact hind.card_le_indepNum
  calc Fintype.card V
      = ∑ c : Fin n, (Finset.univ.filter (fun v : V ↦ C v = c)).card := hpart
    _ ≤ ∑ _c : Fin n, G.indepNum := Finset.sum_le_sum fun c _ ↦ hcls c
    _ = G.indepNum * n := by simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For every finite simple graph `G`, `|V(G)| ≤ α(G) · χ(G)` in `ℕ∞`. -/
theorem card_le_indepNum_mul_chromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℕ∞) ≤ (G.indepNum : ℕ∞) * G.chromaticNumber := by
  have hne : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩
  have hcol : G.Colorable G.chromaticNumber.toNat := G.colorable_chromaticNumber_of_fintype
  have hnat := card_le_indepNum_mul_of_colorable hcol
  have heq : ((G.indepNum * G.chromaticNumber.toNat : ℕ) : ℕ∞) =
      (G.indepNum : ℕ∞) * G.chromaticNumber := by
    rw [Nat.cast_mul, ENat.natCast_toNat hne]
  exact heq ▸ Nat.cast_le.mpr hnat

/-- Every clique blowup `C₅⟨K_{w₀}, …, K_{w₄}⟩` with `wᵢ ≥ 1` for all `i : Fin 5` has independence
number `2`: `{⟨0, 0⟩, ⟨2, 0⟩}` is independent, while any three vertices either share a fiber or
occupy three distinct fibers of `C₅` (among which two are adjacent). -/
theorem indepNum_cliqueBlowup_cycleFive {w : Fin 5 → ℕ} (hw : ∀ i, 1 ≤ w i) :
    (cliqueBlowup (cycleGraph 5) w).indepNum = 2 := by
  classical
  set G := cliqueBlowup (cycleGraph 5) w
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (by rw [hs.card_eq]; omega : 3 ≤ s.card)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp htc
    have hind : G.IsIndepSet (({x, y, z} : Finset _) : Set _) :=
      hs.isIndepSet.mono (by exact_mod_cast hts)
    have hpair : ∀ {u v : Σ i : Fin 5, Fin (w i)},
        u ∈ ({x, y, z} : Finset _) → v ∈ ({x, y, z} : Finset _) → u ≠ v →
        u.1 ≠ v.1 ∧ ¬ (cycleGraph 5).Adj u.1 v.1 := by
      intro u v hu hv huv
      have hna : ¬ G.Adj u v := hind hu hv huv
      rw [cliqueBlowup_adj] at hna
      refine ⟨fun hf ↦ hna (Or.inl ⟨hf, huv⟩), ?_⟩
      intro hc
      exact hna (Or.inr ⟨fun hf ↦ hna (Or.inl ⟨hf, huv⟩), hc⟩)
    have hx_mem : x ∈ ({x, y, z} : Finset _) := by simp
    have hy_mem : y ∈ ({x, y, z} : Finset _) := by simp
    have hz_mem : z ∈ ({x, y, z} : Finset _) := by simp
    obtain ⟨h12, hc12⟩ := hpair hx_mem hy_mem hxy
    obtain ⟨h13, hc13⟩ := hpair hx_mem hz_mem hxz
    obtain ⟨h23, hc23⟩ := hpair hy_mem hz_mem hyz
    have hno3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        ¬ (cycleGraph 5).Adj a b → ¬ (cycleGraph 5).Adj a c →
        ¬ (cycleGraph 5).Adj b c → False := by
      decide
    exact hno3 x.1 y.1 z.1 h12 h13 h23 hc12 hc13 hc23
  · let x₀ : Σ i : Fin 5, Fin (w i) := ⟨0, ⟨0, hw 0⟩⟩
    let x₂ : Σ i : Fin 5, Fin (w i) := ⟨2, ⟨0, hw 2⟩⟩
    have hne : x₀ ≠ x₂ := fun h ↦ by
      have : (0 : Fin 5) = 2 := congrArg Sigma.fst h
      exact absurd this (by decide)
    have hna : ¬ G.Adj x₀ x₂ := by
      rw [cliqueBlowup_adj_mk_of_ne (by decide)]
      decide
    have hind : G.IsIndepSet (({x₀, x₂} : Finset _) : Set _) := by
      rw [Finset.coe_insert, Finset.coe_singleton]
      rintro u (rfl | rfl) v (rfl | rfl) huv
      · exact absurd rfl huv
      · exact hna
      · exact fun h ↦ hna h.symm
      · exact absurd rfl huv
    simpa only [Finset.card_pair hne] using hind.card_le_indepNum

/-- Canonical isomorphism `H ≃g ((⊥ : SimpleGraph (Fin 0)) ⊕g H)` for placing pure `C₅` blowups
into `InClassC` with `ℓ = 0`. -/
private def isoZeroBotSum {W : Type*} (H : SimpleGraph W) :
    H ≃g ((⊥ : SimpleGraph (Fin 0)) ⊕g H) where
  toFun x := .inr x
  invFun
    | .inl i => i.elim0
    | .inr x => x
  left_inv _ := rfl
  right_inv
    | .inl i => i.elim0
    | .inr _ => rfl
  map_rel_iff' := by simp

/-- Fiber clique weights `(w₀, w₁, w₂, w₃, w₄)` for the `C₅`-blowup extremal graphs (`k ≥ 4`),
determined by `t = k / 4` and `k % 4`:
- `k % 4 = 0`: `(2t, 2t, 2t, 2t, 2t)`
- `k % 4 = 1`: `(2t + 1, 2t, 2t + 1, 2t, 2t)`
- `k % 4 = 2`: `(2t + 1, 2t + 1, 2t + 1, 2t + 1, 2t + 1)`
- `k % 4 = 3`: `(2t + 2, 2t + 1, 2t + 2, 2t + 1, 2t + 1)`. -/
@[expose]
def tableOneWeights (k : ℕ) : Fin 5 → ℕ :=
  let t := k / 4
  if k % 4 = 0 then ![2 * t, 2 * t, 2 * t, 2 * t, 2 * t]
  else if k % 4 = 1 then ![2 * t + 1, 2 * t, 2 * t + 1, 2 * t, 2 * t]
  else if k % 4 = 2 then ![2 * t + 1, 2 * t + 1, 2 * t + 1, 2 * t + 1, 2 * t + 1]
  else ![2 * t + 2, 2 * t + 1, 2 * t + 2, 2 * t + 1, 2 * t + 1]

/-- Definitional expansion of `tableOneWeights`. -/
lemma tableOneWeights_def (k : ℕ) :
    tableOneWeights k =
      let t := k / 4
      if k % 4 = 0 then ![2 * t, 2 * t, 2 * t, 2 * t, 2 * t]
      else if k % 4 = 1 then ![2 * t + 1, 2 * t, 2 * t + 1, 2 * t, 2 * t]
      else if k % 4 = 2 then ![2 * t + 1, 2 * t + 1, 2 * t + 1, 2 * t + 1, 2 * t + 1]
      else ![2 * t + 2, 2 * t + 1, 2 * t + 2, 2 * t + 1, 2 * t + 1] := rfl

/-- For `4 ≤ k`, every fiber weight `tableOneWeights k i` is at least `1` (in fact at least `2`). -/
theorem one_le_tableOneWeights {k : ℕ} (hk : 4 ≤ k) (i : Fin 5) :
    1 ≤ tableOneWeights k i := by
  fin_cases i <;> dsimp [tableOneWeights] <;> split_ifs <;> dsimp <;> omega

/-- Extremal `C₅` clique-blowup graph `G_k = C₅⟨K_{w₀}, K_{w₁}, K_{w₂}, K_{w₃}, K_{w₄}⟩` for
`k ≥ 4`. -/
@[expose]
def tableOneGraph (k : ℕ) : SimpleGraph (Σ i : Fin 5, Fin (tableOneWeights k i)) :=
  cliqueBlowup (SimpleGraph.cycleGraph 5) (tableOneWeights k)

/-- Definitional expansion of `tableOneGraph`. -/
lemma tableOneGraph_def (k : ℕ) :
    tableOneGraph k = cliqueBlowup (SimpleGraph.cycleGraph 5) (tableOneWeights k) := rfl

/-- For `4 ≤ k`, `tableOneGraph k` belongs to the class `\mathcal{C}`. -/
theorem inClassC_tableOneGraph {k : ℕ} (hk : 4 ≤ k) : InClassC (tableOneGraph k) :=
  ⟨0, tableOneWeights k, one_le_tableOneWeights hk, ⟨isoZeroBotSum (tableOneGraph k)⟩⟩

/-- For `4 ≤ k`, `tableOneGraph k` is `(P₂ + P₃, gem)`-free. -/
theorem isP2P3GemFree_tableOneGraph {k : ℕ} (hk : 4 ≤ k) : IsP2P3GemFree (tableOneGraph k) :=
  (inClassC_tableOneGraph hk).isP2P3GemFree

/-- For every `k : ℕ`, `tableOneGraph k` has clique number `k`. -/
theorem cliqueNum_tableOneGraph (k : ℕ) :
    (tableOneGraph k).cliqueNum = k := by
  rw [tableOneGraph_def, cliqueNum_cliqueBlowup_cycleFive]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i <;> dsimp [tableOneWeights] <;> split_ifs <;> dsimp <;> omega
  · have h0 := Finset.le_sup'
      (fun i : Fin 5 ↦ tableOneWeights k i + tableOneWeights k (i + 1))
      (Finset.mem_univ (0 : Fin 5))
    have heq : tableOneWeights k 0 + tableOneWeights k (0 + 1) = k := by
      change tableOneWeights k 0 + tableOneWeights k 1 = k
      dsimp [tableOneWeights]
      split_ifs <;> dsimp <;> omega
    omega

/-- For `4 ≤ k`, `tableOneGraph k` has independence number `2`. -/
theorem indepNum_tableOneGraph {k : ℕ} (hk : 4 ≤ k) :
    (tableOneGraph k).indepNum = 2 :=
  indepNum_cliqueBlowup_cycleFive (one_le_tableOneWeights hk)

private lemma card_tableOneGraph_vert (k : ℕ) :
    Fintype.card (Σ i : Fin 5, Fin (tableOneWeights k i)) = ∑ i : Fin 5, tableOneWeights k i := by
  simp [Fintype.card_sigma]

/-- For `4 ≤ k`, `tableOneGraph k` attains `χ(G_k) = optChiBound k`. -/
theorem chromaticNumber_tableOneGraph_eq_optChiBound {k : ℕ} (hk : 4 ≤ k) :
    (tableOneGraph k).chromaticNumber = (optChiBound k : ℕ∞) := by
  apply le_antisymm
  · have hle := (inClassC_tableOneGraph hk).chromaticNumber_le
    rw [cliqueNum_tableOneGraph k, ← optChiBound_of_four_le hk] at hle
    exact hle
  · rw [le_chromaticNumber_iff_colorable]
    intro m hm
    have hpig := card_le_indepNum_mul_of_colorable hm
    rw [indepNum_tableOneGraph hk, card_tableOneGraph_vert, Fin.sum_univ_five] at hpig
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 4 := ⟨k - 4, by omega⟩
    simp only [optChiBound]
    dsimp [tableOneWeights] at hpig
    split_ifs at hpig <;> dsimp at hpig <;> omega

/-- For `4 ≤ k`, `tableOneGraph k` has chromatic number `⌈(5k - 1) / 4⌉`. -/
theorem chromaticNumber_tableOneGraph {k : ℕ} (hk : 4 ≤ k) :
    (tableOneGraph k).chromaticNumber = (⌈((5 : ℚ) * k - 1) / 4⌉₊ : ℕ∞) := by
  rw [chromaticNumber_tableOneGraph_eq_optChiBound hk, optChiBound_of_four_le hk]

/-- For `4 ≤ k`, `tableOneGraph k` belongs to the extremal subclass `\mathcal{C}_k`
(`InClassCAt k`). -/
theorem inClassCAt_tableOneGraph {k : ℕ} (hk : 4 ≤ k) : InClassCAt k (tableOneGraph k) :=
  ⟨inClassC_tableOneGraph hk, cliqueNum_tableOneGraph k, chromaticNumber_tableOneGraph hk⟩

end CycleFiveExtremal

/-! ### 4. Uniform Extremal Attainment Across All `k ≥ 1` -/

/-- For every `k ≥ 1`, there exists a finite nonempty `(P₂ + P₃, gem)`-free graph `G` with
`ω(G) = k` and `χ(G) = optChiBound k` (realized by `K₁` for `k = 1`, `grotzschGraph` for `k = 2`,
`coSchlafliGraph` for `k = 3`, and `tableOneGraph k` for `k ≥ 4`). -/
theorem exists_p2p3GemFree_extremal (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      IsP2P3GemFree G ∧ G.cliqueNum = k ∧ G.chromaticNumber = (optChiBound k : ℕ∞) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
  · exact ⟨Fin 1, inferInstance, inferInstance, ⊥,
      isP2P3GemFree_bot_fin 1, cliqueNum_bot_fin le_rfl,
      chromaticNumber_bot_fin_eq_optChiBound le_rfl⟩
  · exact ⟨MycielskiVert (Fin 5), inferInstance, inferInstance, grotzschGraph,
      isP2P3GemFree_grotzschGraph, cliqueNum_grotzschGraph,
      chromaticNumber_grotzschGraph_eq_optChiBound⟩
  · exact ⟨CoSchlafliVert, inferInstance, inferInstance, coSchlafliGraph,
      isP2P3GemFree_coSchlafliGraph, cliqueNum_coSchlafliGraph,
      chromaticNumber_coSchlafliGraph_eq_optChiBound⟩
  · have hne : Nonempty (Σ i : Fin 5, Fin (tableOneWeights k i)) :=
      ⟨⟨0, ⟨0, one_le_tableOneWeights hk4 0⟩⟩⟩
    exact ⟨Σ i : Fin 5, Fin (tableOneWeights k i), inferInstance, hne, tableOneGraph k,
      isP2P3GemFree_tableOneGraph hk4, cliqueNum_tableOneGraph k,
      chromaticNumber_tableOneGraph_eq_optChiBound hk4⟩

/-! ### 5. Blowups of `G^*` Outside `\mathcal{C}` (`ω ∈ {4, 5}`) -/

section GStarBlowup

/-- Adjacency relation of the 6-vertex graph `G^*`: vertices `0..4` (`u₁..u₅`) form the 5-cycle
`cycleGraph 5`, and vertex `5` (`a`) is adjacent solely to vertex `1` (`u₂`). -/
@[expose]
def gStarAdj (u v : Fin 6) : Prop :=
  (∃ (hu : u.val < 5) (hv : v.val < 5),
    (SimpleGraph.cycleGraph 5).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5)

/-- Definitional expansion of `gStarAdj`. -/
lemma gStarAdj_def (u v : Fin 6) :
    gStarAdj u v =
      ((∃ (hu : u.val < 5) (hv : v.val < 5),
        (SimpleGraph.cycleGraph 5).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
        (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5)) := rfl

/-- Symmetry of `gStarAdj`. -/
lemma gStarAdj_symm {u v : Fin 6} (h : gStarAdj u v) : gStarAdj v u := by
  rcases h with ⟨hu, hv, hc⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hv, hu, hc.symm⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Irreflexivity of `gStarAdj`. -/
lemma gStarAdj_irrefl (u : Fin 6) : ¬ gStarAdj u u := by
  rintro (⟨hu, _, hc⟩ | ⟨h5, h1⟩ | ⟨h1, h5⟩)
  · exact (cycleGraph 5).loopless.irrefl ⟨u.val, hu⟩ hc
  · exact absurd (h5.symm.trans h1) (by decide)
  · exact absurd (h1.symm.trans h5) (by decide)

/-- The 6-vertex graph `G^*` obtained by attaching a pendant vertex `5` (`a`) to vertex `1` (`u₂`)
of the 5-cycle `0 - 1 - 2 - 3 - 4 - 0`. -/
@[expose]
def gStarGraph : SimpleGraph (Fin 6) where
  Adj := gStarAdj
  symm := ⟨fun _ _ ↦ gStarAdj_symm⟩
  loopless := ⟨gStarAdj_irrefl⟩

/-- Definitional expansion of `gStarGraph`. -/
lemma gStarGraph_def :
    gStarGraph =
      { Adj := gStarAdj
        symm := ⟨fun _ _ ↦ gStarAdj_symm⟩
        loopless := ⟨gStarAdj_irrefl⟩ } := rfl

@[simp, grind =]
theorem gStarGraph_adj (u v : Fin 6) : gStarGraph.Adj u v ↔ gStarAdj u v := Iff.rfl

instance instDecidableRelGStarGraph : DecidableRel gStarGraph.Adj := fun u v ↦
  if hu : u.val < 5 then
    if hv : v.val < 5 then
      decidable_of_iff ((SimpleGraph.cycleGraph 5).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩)
        ⟨fun hc ↦ Or.inl ⟨hu, hv, hc⟩, fun h ↦ by
          rcases h with ⟨_, _, hc⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hc
          · simp at hu
          · simp at hv⟩
    else
      decidable_of_iff (v = 5 ∧ u = 1)
        ⟨fun ⟨hv5, hu1⟩ ↦ Or.inr (Or.inr ⟨hu1, hv5⟩), fun h ↦ by
          rcases h with ⟨_, hv', _⟩ | ⟨rfl, _⟩ | ⟨hu1, hv5⟩
          · exact (hv hv').elim
          · simp at hu
          · exact ⟨hv5, hu1⟩⟩
  else
    decidable_of_iff (u = 5 ∧ v = 1)
      ⟨fun h ↦ Or.inr (Or.inl h), fun h ↦ by
        rcases h with ⟨hu', _, _⟩ | h51 | ⟨rfl, _⟩
        · exact (hu hu').elim
        · exact h51
        · simp at hu⟩

/-- Clique blowup `G^*⟨K_{t-1}, K_1, K_{t-1}, K_1, K_1, K_1⟩` on `Fin 6`. -/
@[expose]
def gStarBlowup (t : ℕ) :
    SimpleGraph (Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i)) :=
  cliqueBlowup gStarGraph ![t - 1, 1, t - 1, 1, 1, 1]

/-- Definitional expansion of `gStarBlowup`. -/
lemma gStarBlowup_def (t : ℕ) :
    gStarBlowup t = cliqueBlowup gStarGraph ![t - 1, 1, t - 1, 1, 1, 1] := rfl

instance instDecidableRelGStarBlowup (t : ℕ) : DecidableRel (gStarBlowup t).Adj :=
  inferInstanceAs (DecidableRel (cliqueBlowup gStarGraph ![t - 1, 1, t - 1, 1, 1, 1]).Adj)

instance instInhabitedGStarBlowupVert (t : ℕ) :
    Inhabited (Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i)) :=
  ⟨⟨1, ⟨0, Nat.zero_lt_one⟩⟩⟩

private abbrev gStarV1 (t : ℕ) : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i) :=
  ⟨1, ⟨0, Nat.zero_lt_one⟩⟩

private abbrev gStarV3 (t : ℕ) : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i) :=
  ⟨3, ⟨0, Nat.zero_lt_one⟩⟩

private abbrev gStarV4 (t : ℕ) : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i) :=
  ⟨4, ⟨0, Nat.zero_lt_one⟩⟩

private abbrev gStarV5 (t : ℕ) : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i) :=
  ⟨5, ⟨0, Nat.zero_lt_one⟩⟩

private abbrev gStarCycleWeights (t : ℕ) : Fin 5 → ℕ :=
  ![t - 1, 1, t - 1, 1, 1]

private lemma gStarWeight_cast (t : ℕ) (i : Fin 5) :
    (![t - 1, 1, t - 1, 1, 1, 1] : Fin 6 → ℕ) ⟨i.val, by omega⟩ = gStarCycleWeights t i := by
  fin_cases i <;> rfl

/-- Canonical induced embedding of the `C₅` blowup `C₅⟨K_{t-1}, K_1, K_{t-1}, K_1, K_1⟩` onto
fibers `0..4` of `gStarBlowup t`. -/
private def cycleBlowupEmbeddingGStarBlowup (t : ℕ) :
    cliqueBlowup (cycleGraph 5) (gStarCycleWeights t) ↪g gStarBlowup t where
  toFun := fun ⟨i, u⟩ ↦ ⟨⟨i.val, by omega⟩, u.cast (gStarWeight_cast t i).symm⟩
  inj' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have hi : i = j := Fin.ext (congrArg (fun z : Σ k : Fin 6, _ ↦ z.1.val) h)
    subst hi
    have hv : u.val = v.val := by
      simpa using congrArg (fun z : Σ k : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] k) ↦ z.2.val) h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    change (gStarBlowup t).Adj ⟨⟨i.val, by omega⟩, u.cast (gStarWeight_cast t i).symm⟩
      ⟨⟨j.val, by omega⟩, v.cast (gStarWeight_cast t j).symm⟩ ↔
      (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)).Adj ⟨i, u⟩ ⟨j, v⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [gStarBlowup_def, cliqueBlowup_adj_mk_same, cliqueBlowup_adj_mk_same]
      exact ⟨fun hne huv ↦ hne (Fin.ext (by simpa using congrArg Fin.val huv)),
        fun hne huv ↦ hne (Fin.ext (by simpa using congrArg Fin.val huv))⟩
    · have hij6 : (⟨i.val, by omega⟩ : Fin 6) ≠ ⟨j.val, by omega⟩ := fun h ↦
        hij (Fin.ext (Fin.mk.inj h))
      rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne hij6, cliqueBlowup_adj_mk_of_ne hij,
        gStarGraph_adj, gStarAdj]
      refine ⟨fun h ↦ ?_, fun hc ↦ Or.inl ⟨i.isLt, j.isLt, hc⟩⟩
      rcases h with ⟨_, _, hc⟩ | ⟨h5, _⟩ | ⟨_, h5⟩
      · exact hc
      · have := congrArg Fin.val h5; dsimp at this; omega
      · have := congrArg Fin.val h5; dsimp at this; omega

/-- Project a vertex `x` of `gStarBlowup t` with `x.1 ≠ 5` onto
`C₅⟨K_{t-1}, K_1, K_{t-1}, K_1, K_1⟩`. -/
private def projNonFive {t : ℕ} (x : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i))
    (hx : x.1 ≠ 5) : Σ i : Fin 5, Fin (gStarCycleWeights t i) :=
  have hlt : x.1.val < 5 := by have := x.1.isLt; have : x.1.val ≠ 5 := Fin.val_ne_of_ne hx; omega
  let i : Fin 5 := ⟨x.1.val, hlt⟩
  have heq : (⟨i.val, by omega⟩ : Fin 6) = x.1 := Fin.ext rfl
  ⟨i, x.2.cast ((congrArg (![t - 1, 1, t - 1, 1, 1, 1] : Fin 6 → ℕ) heq).symm.trans
    (gStarWeight_cast t i))⟩

private lemma cycleBlowupEmbedding_projNonFive {t : ℕ}
    (x : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i)) (hx : x.1 ≠ 5) :
    cycleBlowupEmbeddingGStarBlowup t (projNonFive x hx) = x := by
  rcases x with ⟨k, u⟩
  have hlt : k.val < 5 := by have := k.isLt; have : k.val ≠ 5 := Fin.val_ne_of_ne hx; omega
  have hk : (⟨k.val, by omega⟩ : Fin 6) = k := Fin.ext rfl
  refine Sigma.ext hk ?_
  apply (Fin.heq_ext_iff (congrArg (![t - 1, 1, t - 1, 1, 1, 1] : Fin 6 → ℕ) hk)).mpr
  rfl

/-- Every vertex in fiber `5` of `gStarBlowup t` equals `gStarV5 t` and its **unique** neighbor in
`gStarBlowup t` is `gStarV1 t`. -/
private lemma eq_five_zero_of_fst_eq_five {t : ℕ}
    {x : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i)} (hx : x.1 = 5) :
    x = gStarV5 t := by
  rcases x with ⟨i, u⟩
  dsimp at hx
  subst hx
  fin_cases u
  rfl

private lemma gStarBlowup_adj_five_iff (t : ℕ)
    (y : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i)) :
    (gStarBlowup t).Adj (gStarV5 t) y ↔ y = gStarV1 t := by
  rw [gStarBlowup_def, cliqueBlowup_adj]
  constructor
  · rintro (⟨h5, hne⟩ | ⟨_, hg⟩)
    · exact (hne (eq_five_zero_of_fst_eq_five h5.symm).symm).elim
    · rw [gStarGraph_adj, gStarAdj] at hg
      rcases hg with ⟨h5, _, _⟩ | ⟨_, hy1⟩ | ⟨h51, _⟩
      · simp at h5
      · rcases y with ⟨j, v⟩
        dsimp at hy1
        subst hy1
        fin_cases v
        rfl
      · exact absurd h51 (by decide : (5 : Fin 6) ≠ 1)
  · rintro rfl
    refine Or.inr ⟨fun h ↦ absurd h (by decide : (5 : Fin 6) ≠ 1), ?_⟩
    rw [gStarGraph_adj]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- In `gStarBlowup t`, the pendant vertex in fiber `5` has degree `1`. -/
@[simp]
theorem degree_gStarBlowup_pendant (t : ℕ) :
    (gStarBlowup t).degree ⟨5, ⟨0, Nat.zero_lt_one⟩⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have heq : (gStarBlowup t).neighborFinset (gStarV5 t) = {gStarV1 t} := by
    ext y
    simp [mem_neighborFinset, gStarBlowup_adj_five_iff]
  change ((gStarBlowup t).neighborFinset (gStarV5 t)).card = 1
  rw [heq, Finset.card_singleton]

/-- For every `t : ℕ`, `gStarBlowup t` does not belong to `\mathcal{C}` (`InClassC`): its pendant
vertex in fiber `5` has a unique neighbor, whereas every vertex in any graph of `\mathcal{C}` has
either `0` neighbors or at least `2` neighbors. -/
theorem not_inClassC_gStarBlowup (t : ℕ) : ¬ InClassC (gStarBlowup t) := by
  rintro ⟨ℓ, w, hw, ⟨e⟩⟩
  set H := (⊥ : SimpleGraph (Fin ℓ)) ⊕g cliqueBlowup (cycleGraph 5) w
  let p := e (gStarV5 t)
  let q := e (gStarV1 t)
  have huniq : ∀ z, H.Adj p z ↔ z = q := fun z ↦ by
    have : H.Adj (e (gStarV5 t)) (e (e.symm z)) ↔
        (gStarBlowup t).Adj (gStarV5 t) (e.symm z) := e.map_rel_iff
    rw [e.apply_symm_apply] at this
    rw [this, gStarBlowup_adj_five_iff]
    exact ⟨fun h ↦ by dsimp only [q]; rw [← h, e.apply_symm_apply],
      fun h ↦ by dsimp only [q] at h; rw [h, e.symm_apply_apply]⟩
  rcases hp : p with a | ⟨i, u⟩
  · have hadj : H.Adj p q := (huniq q).mpr rfl
    rw [hp] at hadj
    rcases q with b | q'
    · rw [sum_adj_inl] at hadj
      exact hadj
    · simp [H] at hadj
  · let y₁ : Fin ℓ ⊕ Σ j : Fin 5, Fin (w j) := .inr ⟨i - 1, ⟨0, hw (i - 1)⟩⟩
    let y₂ : Fin ℓ ⊕ Σ j : Fin 5, Fin (w j) := .inr ⟨i + 1, ⟨0, hw (i + 1)⟩⟩
    have hc1 : i ≠ i - 1 ∧ (cycleGraph 5).Adj i (i - 1) := by fin_cases i <;> decide
    have hc2 : i ≠ i + 1 ∧ (cycleGraph 5).Adj i (i + 1) := by fin_cases i <;> decide
    have hc12 : i - 1 ≠ i + 1 := by fin_cases i <;> decide
    have hadj1 : H.Adj p y₁ := by
      rw [hp]
      exact sum_adj_inr.mpr ((cliqueBlowup_adj_mk_of_ne hc1.1).mpr hc1.2)
    have hadj2 : H.Adj p y₂ := by
      rw [hp]
      exact sum_adj_inr.mpr ((cliqueBlowup_adj_mk_of_ne hc2.1).mpr hc2.2)
    have heq12 : y₁ = y₂ := ((huniq y₁).mp hadj1).trans ((huniq y₂).mp hadj2).symm
    exact hc12 (congrArg Sigma.fst (Sum.inr.inj heq12))

private lemma inClassC_gStarCycleBlowup {t : ℕ} (ht : 2 ≤ t) :
    InClassC (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)) := by
  refine ⟨0, gStarCycleWeights t, fun i ↦ ?_, ⟨isoZeroBotSum _⟩⟩
  fin_cases i <;> dsimp [gStarCycleWeights] <;> omega

/-- If `y` is non-adjacent to `gStarV1 t` and `y ≠ gStarV1 t` in `gStarBlowup t`, then `y` is
either `gStarV3 t` or `gStarV4 t`. -/
private lemma eq_three_or_four_of_not_adj_one_zero {t : ℕ}
    {y : Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i)}
    (hne : y ≠ gStarV1 t) (hna : ¬ (gStarBlowup t).Adj (gStarV1 t) y) :
    y = gStarV3 t ∨ y = gStarV4 t := by
  rcases y with ⟨j, v⟩
  fin_cases j
  · exfalso; apply hna
    change (gStarBlowup t).Adj (gStarV1 t) ⟨0, v⟩
    rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne (by decide : (1 : Fin 6) ≠ 0), gStarGraph_adj]
    exact Or.inl ⟨by decide, by decide, by decide⟩
  · fin_cases v; exact (hne rfl).elim
  · exfalso; apply hna
    change (gStarBlowup t).Adj (gStarV1 t) ⟨2, v⟩
    rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne (by decide : (1 : Fin 6) ≠ 2), gStarGraph_adj]
    exact Or.inl ⟨by decide, by decide, by decide⟩
  · fin_cases v; exact Or.inl rfl
  · fin_cases v; exact Or.inr rfl
  · fin_cases v
    exfalso; apply hna
    exact ((gStarBlowup_adj_five_iff t (gStarV1 t)).mpr rfl).symm

/-- For every `t ≥ 2`, `gStarBlowup t` is `(P₂ + P₃, gem)`-free. -/
theorem isP2P3GemFree_gStarBlowup {t : ℕ} (ht : 2 ≤ t) : IsP2P3GemFree (gStarBlowup t) := by
  have hC5 : IsP2P3GemFree (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)) :=
    (inClassC_gStarCycleBlowup ht).isP2P3GemFree
  constructor
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    by_cases h5 : ∃ p : Fin 2 ⊕ Fin 3, (f p).1 = 5
    · obtain ⟨p, hp5⟩ := h5
      have hfp : f p = gStarV5 t := eq_five_zero_of_fst_eq_five hp5
      have not_inl_five : ∀ a b : Fin 2, a ≠ b → f (.inl a) ≠ gStarV5 t := by
        intro a b hab hfa
        have hadj : (gStarBlowup t).Adj (gStarV5 t) (f (.inl b)) := by
          rw [← hfa]; exact f.map_adj_iff.mpr (p2PlusP3Graph_adj_inl.mpr hab)
        have hfb : f (.inl b) = gStarV1 t := (gStarBlowup_adj_five_iff t _).mp hadj
        have h0_ne : f (.inr 0) ≠ gStarV1 t := fun h ↦
          absurd (f.injective (h.trans hfb.symm)) (by simp)
        have h2_ne : f (.inr 2) ≠ gStarV1 t := fun h ↦
          absurd (f.injective (h.trans hfb.symm)) (by simp)
        have hn0 : ¬ (gStarBlowup t).Adj (gStarV1 t) (f (.inr 0)) := by
          rw [← hfb]; exact mt f.map_adj_iff.mp (by simp)
        have hn2 : ¬ (gStarBlowup t).Adj (gStarV1 t) (f (.inr 2)) := by
          rw [← hfb]; exact mt f.map_adj_iff.mp (by simp)
        have h02_ne : f (.inr 0) ≠ f (.inr 2) := f.injective.ne (by decide)
        have h02_na : ¬ (gStarBlowup t).Adj (f (.inr 0)) (f (.inr 2)) :=
          mt f.map_adj_iff.mp (by decide)
        have hadj34 : (gStarBlowup t).Adj (gStarV3 t) (gStarV4 t) := by
          rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne (by decide : (3 : Fin 6) ≠ 4),
            gStarGraph_adj]
          exact Or.inl ⟨by decide, by decide, by decide⟩
        rcases eq_three_or_four_of_not_adj_one_zero h0_ne hn0 with h0 | h0 <;>
          rcases eq_three_or_four_of_not_adj_one_zero h2_ne hn2 with h2 | h2
        · exact h02_ne (h0.trans h2.symm)
        · rw [h0, h2] at h02_na; exact h02_na hadj34
        · rw [h0, h2] at h02_na; exact h02_na hadj34.symm
        · exact h02_ne (h0.trans h2.symm)
      have not_inr_end_five : ∀ a q : Fin 3,
          p2PlusP3Graph.Adj (.inr a) (.inr 1) → p2PlusP3Graph.Adj (.inr 1) (.inr q) →
          a ≠ q → f (.inr a) ≠ gStarV5 t := by
        intro a q ha1 h1q haq hfa
        have hadj1 : (gStarBlowup t).Adj (gStarV5 t) (f (.inr 1)) := by
          rw [← hfa]; exact f.map_adj_iff.mpr ha1
        have hf1 : f (.inr 1) = gStarV1 t := (gStarBlowup_adj_five_iff t _).mp hadj1
        have hu0_ne : f (.inl 0) ≠ gStarV1 t := fun h ↦
          absurd (f.injective (h.trans hf1.symm)) (by simp)
        have hu1_ne : f (.inl 1) ≠ gStarV1 t := fun h ↦
          absurd (f.injective (h.trans hf1.symm)) (by simp)
        have hnu0 : ¬ (gStarBlowup t).Adj (gStarV1 t) (f (.inl 0)) := by
          rw [← hf1]; exact mt f.map_adj_iff.mp (by simp)
        have hnu1 : ¬ (gStarBlowup t).Adj (gStarV1 t) (f (.inl 1)) := by
          rw [← hf1]; exact mt f.map_adj_iff.mp (by simp)
        have hu01_ne : f (.inl 0) ≠ f (.inl 1) := f.injective.ne (by decide)
        have hhas34 :
            (f (.inl 0) = gStarV3 t ∨ f (.inl 1) = gStarV3 t) ∧
            (f (.inl 0) = gStarV4 t ∨ f (.inl 1) = gStarV4 t) := by
          rcases eq_three_or_four_of_not_adj_one_zero hu0_ne hnu0 with h0 | h0 <;>
            rcases eq_three_or_four_of_not_adj_one_zero hu1_ne hnu1 with h1 | h1
          · exact absurd (h0.trans h1.symm) hu01_ne
          · exact ⟨Or.inl h0, Or.inr h1⟩
          · exact ⟨Or.inr h1, Or.inl h0⟩
          · exact absurd (h0.trans h1.symm) hu01_ne
        have hadj_q : (gStarBlowup t).Adj (gStarV1 t) (f (.inr q)) := by
          rw [← hf1]; exact f.map_adj_iff.mpr h1q
        have hnq0 : ¬ (gStarBlowup t).Adj (f (.inl 0)) (f (.inr q)) :=
          mt f.map_adj_iff.mp (by simp)
        have hnq1 : ¬ (gStarBlowup t).Adj (f (.inl 1)) (f (.inr q)) :=
          mt f.map_adj_iff.mp (by simp)
        have hq_ne5 : (f (.inr q)).1 ≠ 5 := fun hq5 ↦
          haq (Sum.inr.inj (f.injective (hfa.trans (eq_five_zero_of_fst_eq_five hq5).symm)))
        rcases hfq : f (.inr q) with ⟨jq, vq⟩
        rw [hfq] at hadj_q hq_ne5 hnq0 hnq1
        fin_cases jq
        · have hadj40 : (gStarBlowup t).Adj (gStarV4 t) ⟨0, vq⟩ := by
            rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne (by decide : (4 : Fin 6) ≠ 0),
              gStarGraph_adj]
            exact Or.inl ⟨by decide, by decide, by decide⟩
          rcases hhas34.2 with h4 | h4
          · rw [h4] at hnq0; exact hnq0 hadj40
          · rw [h4] at hnq1; exact hnq1 hadj40
        · fin_cases vq; exact (gStarBlowup t).loopless.irrefl _ hadj_q
        · have hadj32 : (gStarBlowup t).Adj (gStarV3 t) ⟨2, vq⟩ := by
            rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne (by decide : (3 : Fin 6) ≠ 2),
              gStarGraph_adj]
            exact Or.inl ⟨by decide, by decide, by decide⟩
          rcases hhas34.1 with h3 | h3
          · rw [h3] at hnq0; exact hnq0 hadj32
          · rw [h3] at hnq1; exact hnq1 hadj32
        · exfalso
          change (gStarBlowup t).Adj (gStarV1 t) ⟨3, vq⟩ at hadj_q
          rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne (by decide : (1 : Fin 6) ≠ 3),
            gStarGraph_adj, gStarAdj] at hadj_q
          rcases hadj_q with ⟨_, _, hc⟩ | ⟨h1, _⟩ | ⟨_, h3⟩
          · have hnc : ¬ (cycleGraph 5).Adj 1 3 := by decide
            exact hnc hc
          · exact absurd h1 (by decide)
          · exact absurd h3 (by decide)
        · exfalso
          change (gStarBlowup t).Adj (gStarV1 t) ⟨4, vq⟩ at hadj_q
          rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne (by decide : (1 : Fin 6) ≠ 4),
            gStarGraph_adj, gStarAdj] at hadj_q
          rcases hadj_q with ⟨_, _, hc⟩ | ⟨h1, _⟩ | ⟨_, h4⟩
          · have hnc : ¬ (cycleGraph 5).Adj 1 4 := by decide
            exact hnc hc
          · exact absurd h1 (by decide)
          · exact absurd h4 (by decide)
        · exact hq_ne5 rfl
      rcases p with a | b
      · fin_cases a
        · exact not_inl_five 0 1 (by decide) hfp
        · exact not_inl_five 1 0 (by decide) hfp
      · fin_cases b
        · exact not_inr_end_five 0 2 (by decide) (by decide) (by decide) hfp
        · have h10 : (gStarBlowup t).Adj (gStarV5 t) (f (.inr 0)) := by
            rw [← hfp]; exact f.map_adj_iff.mpr (by decide)
          have h12 : (gStarBlowup t).Adj (gStarV5 t) (f (.inr 2)) := by
            rw [← hfp]; exact f.map_adj_iff.mpr (by decide)
          have heq02 : f (.inr 0) = f (.inr 2) :=
            ((gStarBlowup_adj_five_iff t _).mp h10).trans
              ((gStarBlowup_adj_five_iff t _).mp h12).symm
          exact absurd (f.injective heq02) (by decide)
        · exact not_inr_end_five 2 0 (by decide) (by decide) (by decide) hfp
    · push Not at h5
      let gFun : Fin 2 ⊕ Fin 3 → Σ i : Fin 5, Fin (gStarCycleWeights t i) :=
        fun p ↦ projNonFive (f p) (h5 p)
      have hg_eq : ∀ p, cycleBlowupEmbeddingGStarBlowup t (gFun p) = f p :=
        fun p ↦ cycleBlowupEmbedding_projNonFive (f p) (h5 p)
      let g : p2PlusP3Graph ↪g cliqueBlowup (cycleGraph 5) (gStarCycleWeights t) :=
        { toFun := gFun
          inj' := fun p q h ↦ f.injective (by rw [← hg_eq p, ← hg_eq q, h])
          map_rel_iff' := fun {p q} ↦ by
            change (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)).Adj (gFun p) (gFun q) ↔
              p2PlusP3Graph.Adj p q
            rw [← (cycleBlowupEmbeddingGStarBlowup t).map_rel_iff, hg_eq p, hg_eq q,
              f.map_rel_iff] }
      exact ((isInducedSubgraphFree_iff _ _).mp hC5.1).false g
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have htwo_nbrs : ∀ p : Fin 1 ⊕ Fin 4,
        ∃ q₁ q₂ : Fin 1 ⊕ Fin 4, q₁ ≠ q₂ ∧ gemGraph.Adj p q₁ ∧ gemGraph.Adj p q₂ := by
      rintro (u | u)
      · fin_cases u
        exact ⟨.inr 0, .inr 1, by decide, by decide, by decide⟩
      · fin_cases u
        · exact ⟨.inl 0, .inr 2, by decide, by decide, by decide⟩
        · exact ⟨.inl 0, .inr 3, by decide, by decide, by decide⟩
        · exact ⟨.inl 0, .inr 0, by decide, by decide, by decide⟩
        · exact ⟨.inl 0, .inr 1, by decide, by decide, by decide⟩
    have hno5 : ∀ p : Fin 1 ⊕ Fin 4, (f p).1 ≠ 5 := fun p hp5 ↦ by
      have hfp : f p = gStarV5 t := eq_five_zero_of_fst_eq_five hp5
      obtain ⟨q₁, q₂, hne, h1, h2⟩ := htwo_nbrs p
      have hadj1 : (gStarBlowup t).Adj (gStarV5 t) (f q₁) := by
        rw [← hfp]; exact f.map_adj_iff.mpr h1
      have hadj2 : (gStarBlowup t).Adj (gStarV5 t) (f q₂) := by
        rw [← hfp]; exact f.map_adj_iff.mpr h2
      have heq : f q₁ = f q₂ :=
        ((gStarBlowup_adj_five_iff t _).mp hadj1).trans
          ((gStarBlowup_adj_five_iff t _).mp hadj2).symm
      exact hne (f.injective heq)
    let gFun : Fin 1 ⊕ Fin 4 → Σ i : Fin 5, Fin (gStarCycleWeights t i) :=
      fun p ↦ projNonFive (f p) (hno5 p)
    have hg_eq : ∀ p, cycleBlowupEmbeddingGStarBlowup t (gFun p) = f p :=
      fun p ↦ cycleBlowupEmbedding_projNonFive (f p) (hno5 p)
    let g : gemGraph ↪g cliqueBlowup (cycleGraph 5) (gStarCycleWeights t) :=
      { toFun := gFun
        inj' := fun p q h ↦ f.injective (by rw [← hg_eq p, ← hg_eq q, h])
        map_rel_iff' := fun {p q} ↦ by
          change (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)).Adj (gFun p) (gFun q) ↔
            gemGraph.Adj p q
          rw [← (cycleBlowupEmbeddingGStarBlowup t).map_rel_iff, hg_eq p, hg_eq q,
            f.map_rel_iff] }
    exact ((isInducedSubgraphFree_iff _ _).mp hC5.2).false g

/-- For every `t ≥ 2`, `gStarBlowup t` has clique number `t`. -/
theorem cliqueNum_gStarBlowup {t : ℕ} (ht : 2 ≤ t) :
    (gStarBlowup t).cliqueNum = t := by
  classical
  have hC5_cl : (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)).cliqueNum = t := by
    rw [cliqueNum_cliqueBlowup_cycleFive]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> dsimp [gStarCycleWeights] <;> omega
    · have h0 := Finset.le_sup'
        (fun i : Fin 5 ↦ gStarCycleWeights t i + gStarCycleWeights t (i + 1))
        (Finset.mem_univ (0 : Fin 5))
      change (t - 1) + 1 ≤ _ at h0
      omega
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (gStarBlowup t).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_cases h5 : gStarV5 t ∈ s
    · have hsub : s ⊆ {gStarV5 t, gStarV1 t} := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_ne y (gStarV5 t) with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr ((gStarBlowup_adj_five_iff t y).mp (hs.isClique h5 hy hne.symm))
      exact (Finset.card_le_card hsub).trans (by
        have hc : ({gStarV5 t, gStarV1 t} :
            Finset (Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i))).card ≤ 2 :=
          Finset.card_insert_le _ _
        omega)
    · have hno5 : ∀ x ∈ s, x.1 ≠ 5 := fun x hx hx5 ↦
        h5 (eq_five_zero_of_fst_eq_five hx5 ▸ hx)
      let f : { x // x ∈ s } → Σ i : Fin 5, Fin (gStarCycleWeights t i) :=
        fun ⟨x, hx⟩ ↦ projNonFive x (hno5 x hx)
      have hf_eq : ∀ z : { x // x ∈ s }, cycleBlowupEmbeddingGStarBlowup t (f z) = z.1 :=
        fun ⟨x, hx⟩ ↦ cycleBlowupEmbedding_projNonFive x (hno5 x hx)
      have hf_inj : Injective f := fun z₁ z₂ h ↦
        Subtype.ext (by rw [← hf_eq z₁, ← hf_eq z₂, h])
      let s' : Finset (Σ i : Fin 5, Fin (gStarCycleWeights t i)) :=
        Finset.univ.map ⟨f, hf_inj⟩
      have hs'_cl : (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)).IsClique
          (s' : Set _) := by
        rw [Finset.coe_map]
        rintro _ ⟨z₁, -, rfl⟩ _ ⟨z₂, -, rfl⟩ hne
        have hz_ne : z₁.1 ≠ z₂.1 := fun h ↦ hne (congrArg f (Subtype.ext h))
        apply (cycleBlowupEmbeddingGStarBlowup t).map_rel_iff.mp
        change (gStarBlowup t).Adj (cycleBlowupEmbeddingGStarBlowup t (f z₁))
          (cycleBlowupEmbeddingGStarBlowup t (f z₂))
        rw [hf_eq z₁, hf_eq z₂]
        exact hs.isClique z₁.2 z₂.2 hz_ne
      have hcard : s'.card = s.card := by
        simp [s']
      exact hcard ▸ (hs'_cl.card_le_cliqueNum.trans_eq hC5_cl)
  · obtain ⟨s, hs⟩ := (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)).exists_isNClique_cliqueNum
    let s' := s.map (cycleBlowupEmbeddingGStarBlowup t).toEmbedding
    have hs'_cl : (gStarBlowup t).IsClique (s' : Set _) := by
      rw [Finset.coe_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact (cycleBlowupEmbeddingGStarBlowup t).map_rel_iff.mpr
        (hs.isClique hx hy (fun hxy ↦ hne (congrArg _ hxy)))
    have hle : s.card ≤ (gStarBlowup t).cliqueNum := by
      simpa only [s', Finset.card_map] using hs'_cl.card_le_cliqueNum
    rw [hs.card_eq, hC5_cl] at hle
    exact hle

/-- Explicit proper `(t + 1)`-coloring of `gStarBlowup t` for `t ≥ 2`. -/
def gStarBlowupColoring {t : ℕ} (ht : 2 ≤ t) :
    (gStarBlowup t).Coloring (Fin (t + 1)) :=
  let col : (Σ i : Fin 6, Fin (![t - 1, 1, t - 1, 1, 1, 1] i)) → Fin (t + 1) := fun ⟨i, u⟩ ↦
    match i, u with
    | 0, u => ⟨u.val, by have := u.isLt; dsimp at this; omega⟩
    | 1, _ => ⟨t - 1, by omega⟩
    | 2, u =>
        if u.val = t - 2 then ⟨t, by omega⟩
        else ⟨u.val, by have := u.isLt; dsimp at this; omega⟩
    | 3, _ => ⟨t - 2, by omega⟩
    | 4, _ => ⟨t, by omega⟩
    | 5, _ => ⟨0, by omega⟩
  Coloring.mk col fun {x y} hadj heq ↦ by
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    have hv := congrArg Fin.val heq
    have hnot_adj : ∀ {a b : Fin 6}
        {u' : Fin (![t - 1, 1, t - 1, 1, 1, 1] a)}
        {v' : Fin (![t - 1, 1, t - 1, 1, 1, 1] b)},
        a ≠ b → ¬ gStarGraph.Adj a b → ¬ (gStarBlowup t).Adj ⟨a, u'⟩ ⟨b, v'⟩ := by
      intro a b u' v' hne hna h
      rw [gStarBlowup_def, cliqueBlowup_adj_mk_of_ne hne] at h
      exact hna h
    fin_cases i <;> fin_cases j <;> dsimp [col] at hv
    -- Row 0 (`0..5`)
    · rw [gStarBlowup_def, cliqueBlowup_adj_mk_same] at hadj
      exact hadj (Fin.ext hv)
    · have hu := u.isLt; dsimp at hu; omega
    · exact hnot_adj (by decide) (by decide) hadj
    · exact hnot_adj (by decide) (by decide) hadj
    · have hu := u.isLt; dsimp at hu; omega
    · exact hnot_adj (by decide) (by decide) hadj
    -- Row 1 (`0..5`)
    · have hv' := v.isLt; dsimp at hv'; omega
    · fin_cases u; fin_cases v; exact (gStarBlowup t).loopless.irrefl _ hadj
    · have hv' := v.isLt; dsimp at hv'
      split_ifs at hv with h2 <;> dsimp at hv <;> omega
    · exact hnot_adj (by decide) (by decide) hadj
    · exact hnot_adj (by decide) (by decide) hadj
    · omega
    -- Row 2 (`0..5`)
    · exact hnot_adj (by decide) (by decide) hadj
    · have hu := u.isLt; dsimp at hu
      split_ifs at hv with h2 <;> dsimp at hv <;> omega
    · rw [gStarBlowup_def, cliqueBlowup_adj_mk_same] at hadj
      have hu := u.isLt; have hv' := v.isLt; dsimp at hu hv'
      split_ifs at hv with hu2 hv2 hv2 <;> dsimp at hv
      · exact hadj (Fin.ext (hu2.trans hv2.symm))
      · omega
      · omega
      · exact hadj (Fin.ext hv)
    · have hu := u.isLt; dsimp at hu
      split_ifs at hv with hu2 <;> dsimp at hv <;> omega
    · exact hnot_adj (by decide) (by decide) hadj
    · exact hnot_adj (by decide) (by decide) hadj
    -- Row 3 (`0..5`)
    · exact hnot_adj (by decide) (by decide) hadj
    · exact hnot_adj (by decide) (by decide) hadj
    · have hv' := v.isLt; dsimp at hv'
      split_ifs at hv with hv2 <;> dsimp at hv <;> omega
    · fin_cases u; fin_cases v; exact (gStarBlowup t).loopless.irrefl _ hadj
    · omega
    · exact hnot_adj (by decide) (by decide) hadj
    -- Row 4 (`0..5`)
    · have hv' := v.isLt; dsimp at hv'; omega
    · exact hnot_adj (by decide) (by decide) hadj
    · exact hnot_adj (by decide) (by decide) hadj
    · omega
    · fin_cases u; fin_cases v; exact (gStarBlowup t).loopless.irrefl _ hadj
    · exact hnot_adj (by decide) (by decide) hadj
    -- Row 5 (`0..5`)
    · exact hnot_adj (by decide) (by decide) hadj
    · omega
    · exact hnot_adj (by decide) (by decide) hadj
    · exact hnot_adj (by decide) (by decide) hadj
    · exact hnot_adj (by decide) (by decide) hadj
    · fin_cases u; fin_cases v; exact (gStarBlowup t).loopless.irrefl _ hadj

/-- For every `t ≥ 2`, `gStarBlowup t` has chromatic number `t + 1`. -/
theorem chromaticNumber_gStarBlowup {t : ℕ} (ht : 2 ≤ t) :
    (gStarBlowup t).chromaticNumber = ((t + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact Colorable.chromaticNumber_le ⟨gStarBlowupColoring ht⟩
  · refine le_trans ?_ (chromaticNumber_mono_of_hom (cycleBlowupEmbeddingGStarBlowup t).toHom)
    rw [le_chromaticNumber_iff_colorable]
    intro m hm
    have hpig := card_le_indepNum_mul_of_colorable hm
    have hind : (cliqueBlowup (cycleGraph 5) (gStarCycleWeights t)).indepNum = 2 := by
      refine indepNum_cliqueBlowup_cycleFive fun i ↦ ?_
      fin_cases i <;> dsimp [gStarCycleWeights] <;> omega
    have hcard : Fintype.card (Σ i : Fin 5, Fin (gStarCycleWeights t i)) = 2 * t + 1 := by
      simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_five, gStarCycleWeights]
      dsimp
      omega
    rw [hind, hcard] at hpig
    omega

/-- At `t = 3`, `(gStarBlowup 3).cliqueNum = 3 ∉ {4, 5}` (illustrating why `t ∈ {4, 5}` rather than
`t ∈ {3, 4}` realizes `ω(H) ∈ {4, 5}`). -/
theorem cliqueNum_gStarBlowup_three_notMem :
    (gStarBlowup 3).cliqueNum = 3 ∧ (gStarBlowup 3).cliqueNum ∉ ({4, 5} : Set ℕ) := by
  have hcl : (gStarBlowup 3).cliqueNum = 3 := cliqueNum_gStarBlowup (by decide)
  exact ⟨hcl, by simp [hcl]⟩

/-- For `t ∈ {4, 5}`, `gStarBlowup t` attains the optimal bound
`χ(H) = ⌈(5 ω(H) - 1) / 4⌉ = optChiBound ω(H)`. -/
theorem chromaticNumber_gStarBlowup_eq_ceil {t : ℕ} (ht : t ∈ ({4, 5} : Set ℕ)) :
    (gStarBlowup t).chromaticNumber =
      (⌈((5 : ℚ) * (gStarBlowup t).cliqueNum - 1) / 4⌉₊ : ℕ∞) := by
  have ht2 : 2 ≤ t := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    omega
  have ht4 : 4 ≤ t := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    omega
  rw [chromaticNumber_gStarBlowup ht2, cliqueNum_gStarBlowup ht2, ← optChiBound_of_four_le ht4]
  congr 1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl <;> rfl

/-- For each `k ∈ {4, 5}`, `gStarBlowup k` is a finite nonempty `(P₂ + P₃, gem)`-free graph outside
`\mathcal{C}` with `ω(H) = k` and `χ(H) = ⌈(5 ω(H) - 1) / 4⌉`. -/
theorem forall_mem_four_five_exists_extremal_not_inClassC :
    ∀ k ∈ ({4, 5} : Set ℕ),
      ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (H : SimpleGraph V),
        IsP2P3GemFree H ∧ H.cliqueNum = k ∧
          H.chromaticNumber = (⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ : ℕ∞) ∧
          ¬ InClassC H := by
  intro k hk
  have hk2 : 2 ≤ k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  exact ⟨Σ i : Fin 6, Fin (![k - 1, 1, k - 1, 1, 1, 1] i), inferInstance, inferInstance,
    gStarBlowup k, isP2P3GemFree_gStarBlowup hk2, cliqueNum_gStarBlowup hk2,
    chromaticNumber_gStarBlowup_eq_ceil hk, not_inClassC_gStarBlowup k⟩

/-- Existence of a finite nonempty `(P₂ + P₃, gem)`-free graph `H ∉ \mathcal{C}` with
`ω(H) ∈ {4, 5}` and `χ(H) = ⌈(5 ω(H) - 1) / 4⌉`. -/
theorem exists_p2p3GemFree_extremal_not_inClassC :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (H : SimpleGraph V),
      IsP2P3GemFree H ∧ H.cliqueNum ∈ ({4, 5} : Set ℕ) ∧
        H.chromaticNumber = (⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ : ℕ∞) ∧
        ¬ InClassC H := by
  have h4 : (4 : ℕ) ∈ ({4, 5} : Set ℕ) := by simp
  obtain ⟨V, hF, hN, H, hFree, hcl, hchi, hnotC⟩ :=
    forall_mem_four_five_exists_extremal_not_inClassC 4 h4
  exact ⟨V, hF, hN, H, hFree, hcl ▸ h4, hchi, hnotC⟩

end GStarBlowup

end Papers.arxiv_2405_17819
