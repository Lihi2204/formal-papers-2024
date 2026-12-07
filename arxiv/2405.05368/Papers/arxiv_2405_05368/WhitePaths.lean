module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2405_05368.LinkSplice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genus of Repeated Path Products and Hypercubes (White 1970)

Formalization of White's quadrilateral embedding theorem for repeated Cartesian products of paths
and the resulting orientable genus formula for hypercubes $Q_n$ for Marietta Galea and John Baptist
Gauci, *"The minimum orientable genus of the repeated Cartesian product of graphs"*
(`arXiv:2405.05368v2`, `GaleaGauci-final-arxiv.tex`):

1. **Base 3-path quadrilateral embedding**
   (`exists_isQuadRotation_three_vertexExact_tripleEvenPath`): explicit 6-slot quadrilateral
   rotation system on $P_{2a_1} \square P_{2a_2} \square P_{2a_3}$ ($1 \le a_1, a_2, a_3$) with
   three pairwise disjoint vertex-exact quadrilateral face sets `S₀, S₁, S₂`.
2. **Inductive path-factor step**
   (`exists_isQuadRotation_three_vertexExact_box_pathGraph`): given a finite bipartite graph $G$
   with a quadrilateral rotation system and three pairwise disjoint vertex-exact face sets, builds
   a quadrilateral rotation system and three pairwise disjoint vertex-exact face sets on
   $G \square P_m$ for every $m \ge 1$ (isomorphism for $m = 1$, and `linkSpliceRot` with
   alternating parity matchings and untouched end-fibers for $m \ge 2$).
3. **White's Proposition Item 1 and Hypercube Genus**:
   proves `hasQuadEmbedding_repPath` and `graphGenus_repPath` for
   $H_j = \Box_{\alpha=1}^j P_{m_\alpha}$ with $j \ge 3$, $m_\alpha \ge 1$, and $m_1, m_2, m_3$
   even, together with `hasQuadEmbedding_repEvenPath` and `graphGenus_repEvenPath` for
   $\Box_{\alpha=1}^j P_{2m_\alpha}$; defines `hypercube` ($Q_n = \Box_{\alpha=1}^n P_2$), bridges
   it to `SimpleGraph.hypercubeGraph` (`hypercubeIsoHypercubeGraph`) and `repCube n 1`
   (`repCubeOneIsoHypercube`), and derives `hasQuadEmbedding_hypercube`, `graphGenus_hypercube`,
   `graphGenus_hypercube_nat`, and `graphGenus_hypercubeGraph`.

## Main declarations

* `Papers.arxiv_2405_05368.exists_isQuadRotation_three_vertexExact_tripleEvenPath`: explicit
  quadrilateral rotation system with three disjoint vertex-exact face sets on
  `P_{2a₁} □ P_{2a₂} □ P_{2a₃}`.
* `Papers.arxiv_2405_05368.exists_isQuadRotation_three_vertexExact_box_pathGraph`: inductive
  path-factor lift preserving quadrilateral rotation systems and three disjoint vertex-exact face
  sets for every `1 ≤ m`.
* `Papers.arxiv_2405_05368.hasQuadEmbedding_repPath`,
  `Papers.arxiv_2405_05368.graphGenus_repPath`,
  `Papers.arxiv_2405_05368.hasQuadEmbedding_repEvenPath`,
  `Papers.arxiv_2405_05368.graphGenus_repEvenPath`: quadrilateral 2-cell embedding and
  orientable genus formulas for `repPath j m` and `repEvenPath j m`.
* `Papers.arxiv_2405_05368.hypercube`, `Papers.arxiv_2405_05368.hypercubeIsoHypercubeGraph`,
  `Papers.arxiv_2405_05368.repCubeOneIsoHypercube`,
  `Papers.arxiv_2405_05368.hasQuadEmbedding_hypercube`,
  `Papers.arxiv_2405_05368.graphGenus_hypercube`,
  `Papers.arxiv_2405_05368.graphGenus_hypercube_nat`,
  `Papers.arxiv_2405_05368.graphGenus_hypercubeGraph`: hypercube graph, identification with
  `SimpleGraph.hypercubeGraph n` and `repCube n 1`, quadrilateral embedding, and orientable genus
  formula for `2 ≤ n`.

## Source correspondence (`arXiv:2405.05368v2`, `GaleaGauci-final-arxiv.tex`)

* Section 1 Remark (ii)–(iii) (L174–176): `hypercube`, `hypercubeIsoHypercubeGraph`,
  `repCubeOneIsoHypercube`, `graphGenus_hypercube`, `graphGenus_hypercube_nat`,
  `graphGenus_hypercubeGraph`.
* Section 2 Proposition Item 1 (L218–221): `hasQuadEmbedding_repPath`, `graphGenus_repPath`,
  `hasQuadEmbedding_repEvenPath`, `graphGenus_repEvenPath`.

## Formalization Notes

* Section 2 Proposition (L219) writes $H_j = \text{\reppath{j}}$ ($\Box_{\alpha=1}^j P_{2m_\alpha}$,
  `repEvenPath`) in place of $\Box_{\alpha=1}^j P_{m_\alpha}$ (`repPath`, introduced on L184). The
  formula of Item 1 holds for `repPath j m` with $m_1, m_2, m_3$ even and $m_\alpha \ge 1$, while
  the true formula on `repEvenPath` is `graphGenus_repEvenPath`; the counterexample on
  `repEvenPath` at $j = 3, m = (2, 2, 2)$ is formalized in `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2405_05368

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Six-Slot Quadrilateral Rotation System on `P_{2a₁} □ P_{2a₂} □ P_{2a₃}` -/

section TripleEvenPath

private def pairFlip {a : ℕ} [NeZero a] (c : Fin (2 * a)) : Fin (2 * a) :=
  ⟨if c.val % 2 = 0 then c.val + 1 else c.val - 1,
    by have := NeZero.pos a; have := c.isLt; split_ifs <;> omega⟩

private def hasBridge {a : ℕ} (c : Fin (2 * a)) : Bool :=
  decide (0 < c.val ∧ c.val + 1 < 2 * a)

private def bridgeFlip {a : ℕ} (c : Fin (2 * a)) : Fin (2 * a) :=
  if _ : 0 < c.val ∧ c.val + 1 < 2 * a then
    ⟨if c.val % 2 = 1 then c.val + 1 else c.val - 1, by split_ifs <;> omega⟩
  else c

private lemma pairFlip_involutive {a : ℕ} [NeZero a] (c : Fin (2 * a)) :
    pairFlip (pairFlip c) = c := by
  apply Fin.ext; dsimp [pairFlip]; split_ifs <;> omega

private lemma pairFlip_ne {a : ℕ} [NeZero a] (c : Fin (2 * a)) : pairFlip c ≠ c := by
  intro h; have hv := congrArg Fin.val h; dsimp [pairFlip] at hv; split_ifs at hv <;> omega

private lemma pairFlip_parity {a : ℕ} [NeZero a] (c : Fin (2 * a)) :
    (pairFlip c).val % 2 ≠ c.val % 2 := by
  dsimp [pairFlip]; split_ifs <;> omega

private lemma pathGraph_adj_pairFlip {a : ℕ} [NeZero a] (c : Fin (2 * a)) :
    (pathGraph (2 * a)).Adj c (pairFlip c) := by
  rw [pathGraph_adj]; dsimp [pairFlip]; split_ifs <;> omega

private lemma hasBridge_bridgeFlip {a : ℕ} (c : Fin (2 * a)) :
    hasBridge (bridgeFlip c) = hasBridge c := by
  by_cases hc : 0 < c.val ∧ c.val + 1 < 2 * a
  · by_cases hp : c.val % 2 = 1 <;> simp [hasBridge, bridgeFlip, hc, hp] <;> omega
  · simp [hasBridge, bridgeFlip, hc]

private lemma bridgeFlip_involutive {a : ℕ} (c : Fin (2 * a)) :
    bridgeFlip (bridgeFlip c) = c := by
  apply Fin.ext
  by_cases hc : 0 < c.val ∧ c.val + 1 < 2 * a
  · by_cases hp : c.val % 2 = 1
    · have hc' : 0 < c.val + 1 ∧ (c.val + 1) + 1 < 2 * a := by omega
      simp [bridgeFlip, hc, hc', hp]; omega
    · have hc' : 0 < c.val - 1 ∧ (c.val - 1) + 1 < 2 * a := by omega
      simp [bridgeFlip, hc, hc', hp]; split_ifs <;> omega
  · simp [bridgeFlip, hc]

private lemma bridgeFlip_ne {a : ℕ} (c : Fin (2 * a)) (hc : hasBridge c = true) :
    bridgeFlip c ≠ c := by
  dsimp [hasBridge] at hc; rw [decide_eq_true_eq] at hc
  intro h; have hv := congrArg Fin.val h; simp [bridgeFlip, hc] at hv; split_ifs at hv <;> omega

private lemma bridgeFlip_ne_pairFlip {a : ℕ} [NeZero a] (c : Fin (2 * a))
    (hc : hasBridge c = true) : bridgeFlip c ≠ pairFlip c := by
  dsimp [hasBridge] at hc; rw [decide_eq_true_eq] at hc
  intro h; have hv := congrArg Fin.val h; simp [bridgeFlip, pairFlip, hc] at hv
  split_ifs at hv <;> omega

private lemma bridgeFlip_ne_pairFlip_rev {a : ℕ} [NeZero a] (c : Fin (2 * a))
    (hc : hasBridge c = true) : c ≠ pairFlip (bridgeFlip c) := fun h ↦
  bridgeFlip_ne_pairFlip c hc (((congrArg pairFlip h).trans (pairFlip_involutive _)).symm)

private lemma bridgeFlip_parity {a : ℕ} (c : Fin (2 * a)) (hc : hasBridge c = true) :
    (bridgeFlip c).val % 2 ≠ c.val % 2 := by
  dsimp [hasBridge] at hc; rw [decide_eq_true_eq] at hc
  simp [bridgeFlip, hc]; split_ifs <;> omega

private lemma pathGraph_adj_bridgeFlip {a : ℕ} (c : Fin (2 * a)) (hc : hasBridge c = true) :
    (pathGraph (2 * a)).Adj c (bridgeFlip c) := by
  dsimp [hasBridge] at hc; rw [decide_eq_true_eq] at hc
  rw [pathGraph_adj]; simp [bridgeFlip, hc]; split_ifs <;> omega

private lemma pathGraph_even_adj_cases {a : ℕ} [NeZero a] {c c' : Fin (2 * a)}
    (h : (pathGraph (2 * a)).Adj c c') :
    c' = pairFlip c ∨ (hasBridge c = true ∧ c' = bridgeFlip c) := by
  rw [pathGraph_adj] at h
  by_cases hp : c.val % 2 = 0
  · rcases h with h1 | h1
    · exact Or.inl (Fin.ext (by dsimp [pairFlip]; simp [hp]; omega))
    · have hc : 0 < c.val ∧ c.val + 1 < 2 * a := by have := c.isLt; omega
      exact Or.inr ⟨by simp [hasBridge, hc],
        Fin.ext (by simp [bridgeFlip, hc]; split_ifs <;> omega)⟩
  · rcases h with h1 | h1
    · have hc : 0 < c.val ∧ c.val + 1 < 2 * a := by have := c'.isLt; omega
      exact Or.inr ⟨by simp [hasBridge, hc],
        Fin.ext (by simp [bridgeFlip, hc]; split_ifs <;> omega)⟩
    · exact Or.inl (Fin.ext (by dsimp [pairFlip]; simp [hp]; omega))

private def isActive (hx hy hz : Bool) : Fin 6 → Bool
  | 0 => true | 1 => hz | 2 => true | 3 => hx | 4 => true | 5 => hy

private def nextActive (hx hy hz : Bool) : Fin 6 → Fin 6
  | 0 => if hz then 1 else 2 | 1 => 2
  | 2 => if hx then 3 else 4 | 3 => 4
  | 4 => if hy then 5 else 0 | 5 => 0

private def prevActive (hx hy hz : Bool) : Fin 6 → Fin 6
  | 0 => if hy then 5 else 4 | 1 => 0
  | 2 => if hz then 1 else 0 | 3 => 2
  | 4 => if hx then 3 else 2 | 5 => 4

private lemma isActive_nextActive : ∀ hx hy hz s,
    isActive hx hy hz s = true → isActive hx hy hz (nextActive hx hy hz s) = true := by decide
private lemma isActive_prevActive : ∀ hx hy hz s,
    isActive hx hy hz s = true → isActive hx hy hz (prevActive hx hy hz s) = true := by decide
private lemma prevActive_nextActive : ∀ hx hy hz s,
    isActive hx hy hz s = true → prevActive hx hy hz (nextActive hx hy hz s) = s := by decide
private lemma nextActive_prevActive : ∀ hx hy hz s,
    isActive hx hy hz s = true → nextActive hx hy hz (prevActive hx hy hz s) = s := by decide
private lemma nextActive_orbit : ∀ hx hy hz s₁ s₂,
    isActive hx hy hz s₁ = true → isActive hx hy hz s₂ = true →
    ∃ k : Fin 6, (nextActive hx hy hz)^[k.val] s₁ = s₂ := by decide
private lemma prevActive_orbit : ∀ hx hy hz s₁ s₂,
    isActive hx hy hz s₁ = true → isActive hx hy hz s₂ = true →
    ∃ k : Fin 6, (prevActive hx hy hz)^[k.val] s₁ = s₂ := by decide

private abbrev V3 (a₁ a₂ a₃ : ℕ) := (Fin (2 * a₁) × Fin (2 * a₂)) × Fin (2 * a₃)

private abbrev G3 (a₁ a₂ a₃ : ℕ) : SimpleGraph (V3 a₁ a₂ a₃) :=
  (pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)

private def vFlags {a₁ a₂ a₃ : ℕ} (v : V3 a₁ a₂ a₃) : Bool × Bool × Bool :=
  (hasBridge v.1.1, hasBridge v.1.2, hasBridge v.2)

private def vParity {a₁ a₂ a₃ : ℕ} (v : V3 a₁ a₂ a₃) : Bool :=
  decide ((v.1.1.val + v.1.2.val + v.2.val) % 2 = 0)

private def slotTarget {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (v : V3 a₁ a₂ a₃) : Fin 6 → V3 a₁ a₂ a₃
  | 0 => ((pairFlip v.1.1, v.1.2), v.2)   | 1 => ((v.1.1, v.1.2), bridgeFlip v.2)
  | 2 => ((v.1.1, pairFlip v.1.2), v.2)   | 3 => ((bridgeFlip v.1.1, v.1.2), v.2)
  | 4 => ((v.1.1, v.1.2), pairFlip v.2)   | 5 => ((v.1.1, bridgeFlip v.1.2), v.2)

private def slotDart {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (d : (G3 a₁ a₂ a₃).Dart) : Fin 6 :=
  if d.snd.1.1 ≠ d.fst.1.1 then if d.snd.1.1 = pairFlip d.fst.1.1 then 0 else 3
  else if d.snd.1.2 ≠ d.fst.1.2 then if d.snd.1.2 = pairFlip d.fst.1.2 then 2 else 5
  else if d.snd.2 = pairFlip d.fst.2 then 4 else 1

private lemma g3_adj_slotTarget {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    {v : V3 a₁ a₂ a₃} {s : Fin 6}
    (hs : isActive (vFlags v).1 (vFlags v).2.1 (vFlags v).2.2 s = true) :
    (G3 a₁ a₂ a₃).Adj v (slotTarget v s) := by
  fin_cases s
  · exact boxProd_adj_left.mpr (boxProd_adj_left.mpr (pathGraph_adj_pairFlip v.1.1))
  · exact boxProd_adj_right.mpr (pathGraph_adj_bridgeFlip v.2 hs)
  · exact boxProd_adj_left.mpr (boxProd_adj_right.mpr (pathGraph_adj_pairFlip v.1.2))
  · exact boxProd_adj_left.mpr (boxProd_adj_left.mpr (pathGraph_adj_bridgeFlip v.1.1 hs))
  · exact boxProd_adj_right.mpr (pathGraph_adj_pairFlip v.2)
  · exact boxProd_adj_left.mpr (boxProd_adj_right.mpr (pathGraph_adj_bridgeFlip v.1.2 hs))

private lemma slotTarget_slotDart_and_active {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (d : (G3 a₁ a₂ a₃).Dart) :
    slotTarget d.fst (slotDart d) = d.snd ∧
      isActive (vFlags d.fst).1 (vFlags d.fst).2.1 (vFlags d.fst).2.2 (slotDart d) = true := by
  rcases d with ⟨⟨⟨⟨x, y⟩, z⟩, ⟨⟨x', y'⟩, z'⟩⟩, hadj⟩
  dsimp only at hadj
  rcases boxProd_adj.mp hadj with ⟨hxy, hz_eq⟩ | ⟨hz, hxy_eq⟩
  · dsimp only at hz_eq; subst hz_eq
    rcases boxProd_adj.mp hxy with ⟨hx, hy_eq⟩ | ⟨hy, hx_eq⟩
    · dsimp only at hy_eq; subst hy_eq
      rcases pathGraph_even_adj_cases hx with rfl | ⟨hb, rfl⟩
      · simp [slotDart, slotTarget, pairFlip_ne, isActive]
      · simp [slotDart, slotTarget, bridgeFlip_ne _ hb, bridgeFlip_ne_pairFlip _ hb,
          isActive, vFlags, hb]
    · dsimp only at hx_eq; subst hx_eq
      rcases pathGraph_even_adj_cases hy with rfl | ⟨hb, rfl⟩
      · simp [slotDart, slotTarget, pairFlip_ne, isActive]
      · simp [slotDart, slotTarget, bridgeFlip_ne _ hb, bridgeFlip_ne_pairFlip _ hb,
          isActive, vFlags, hb]
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hxy_eq
    rcases pathGraph_even_adj_cases hz with rfl | ⟨hb, rfl⟩
    · simp [slotDart, slotTarget, isActive]
    · simp [slotDart, slotTarget, bridgeFlip_ne_pairFlip _ hb, isActive, vFlags, hb]

private lemma slotDart_mk {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (v : V3 a₁ a₂ a₃) (s : Fin 6)
    (hs : isActive (vFlags v).1 (vFlags v).2.1 (vFlags v).2.2 s = true) :
    slotDart ⟨(v, slotTarget v s), g3_adj_slotTarget hs⟩ = s := by
  fin_cases s <;> dsimp [slotDart, slotTarget]
  · simp [pairFlip_ne]
  · simp [bridgeFlip_ne_pairFlip _ hs]
  · simp [pairFlip_ne]
  · simp [bridgeFlip_ne _ hs, bridgeFlip_ne_pairFlip _ hs]
  · simp
  · simp [bridgeFlip_ne _ hs, bridgeFlip_ne_pairFlip _ hs]

private lemma slotDart_symm {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (d : (G3 a₁ a₂ a₃).Dart) : slotDart d.symm = slotDart d := by
  obtain ⟨hsnd, hact⟩ := slotTarget_slotDart_and_active d
  have hd : d = ⟨(d.fst, slotTarget d.fst (slotDart d)), g3_adj_slotTarget hact⟩ :=
    Dart.ext _ _ (Prod.ext rfl hsnd.symm)
  generalize hs : slotDart d = s at hact hd
  rw [hd]; fin_cases s <;> dsimp [Dart.symm, slotDart, slotTarget] at hact ⊢
  · simp [Ne.symm (pairFlip_ne _), pairFlip_involutive]
  · simp [bridgeFlip_ne_pairFlip_rev _ hact]
  · simp [Ne.symm (pairFlip_ne _), pairFlip_involutive]
  · simp [Ne.symm (bridgeFlip_ne _ hact), bridgeFlip_ne_pairFlip_rev _ hact]
  · simp [pairFlip_involutive]
  · simp [Ne.symm (bridgeFlip_ne _ hact), bridgeFlip_ne_pairFlip_rev _ hact]

private lemma vParity_slotTarget {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (v : V3 a₁ a₂ a₃) (s : Fin 6)
    (hs : isActive (vFlags v).1 (vFlags v).2.1 (vFlags v).2.2 s = true) :
    vParity (slotTarget v s) = !vParity v := by
  fin_cases s <;> dsimp [vParity, slotTarget] <;>
    [have := pairFlip_parity v.1.1; have := bridgeFlip_parity v.2 hs;
     have := pairFlip_parity v.1.2; have := bridgeFlip_parity v.1.1 hs;
     have := pairFlip_parity v.2; have := bridgeFlip_parity v.1.2 hs] <;>
    (by_cases h : (v.1.1.val + v.1.2.val + v.2.val) % 2 = 0 <;> simp [h] <;> omega)

private lemma nextActive_slotTarget {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (v : V3 a₁ a₂ a₃) (s : Fin 6) :
    nextActive (vFlags (slotTarget v s)).1 (vFlags (slotTarget v s)).2.1
        (vFlags (slotTarget v s)).2.2 s =
      nextActive (vFlags v).1 (vFlags v).2.1 (vFlags v).2.2 s := by
  fin_cases s <;> rfl

private lemma prevActive_slotTarget {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (v : V3 a₁ a₂ a₃) (s : Fin 6) :
    prevActive (vFlags (slotTarget v s)).1 (vFlags (slotTarget v s)).2.1
        (vFlags (slotTarget v s)).2.2 s =
      prevActive (vFlags v).1 (vFlags v).2.1 (vFlags v).2.2 s := by
  fin_cases s <;> rfl

private lemma nextActive_slotTarget_step {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (v : V3 a₁ a₂ a₃) (s : Fin 6) :
    let s₁ := nextActive (vFlags v).1 (vFlags v).2.1 (vFlags v).2.2 s
    let v' := slotTarget (slotTarget v s) s₁
    nextActive (vFlags v').1 (vFlags v').2.1 (vFlags v').2.2 s = s₁ := by
  fin_cases s <;> dsimp <;>
    cases hx : hasBridge v.1.1 <;> cases hy : hasBridge v.1.2 <;> cases hz : hasBridge v.2 <;>
    simp [nextActive, slotTarget, vFlags, hasBridge_bridgeFlip, hx, hy, hz]

private lemma prevActive_slotTarget_step {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (v : V3 a₁ a₂ a₃) (s : Fin 6) :
    let s₁ := nextActive (vFlags v).1 (vFlags v).2.1 (vFlags v).2.2 s
    let v' := slotTarget (slotTarget (slotTarget v s) s₁) s
    let v'' := slotTarget (slotTarget v s) s₁
    prevActive (vFlags v').1 (vFlags v').2.1 (vFlags v').2.2 s₁ =
      prevActive (vFlags v'').1 (vFlags v'').2.1 (vFlags v'').2.2 s₁ := by
  fin_cases s <;> dsimp <;>
    cases hx : hasBridge v.1.1 <;> cases hy : hasBridge v.1.2 <;> cases hz : hasBridge v.2 <;>
    simp [nextActive, prevActive, slotTarget, vFlags, hasBridge_bridgeFlip,
      pairFlip_involutive, bridgeFlip_involutive, hx, hy, hz]

private lemma slotTarget_cycle {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (v : V3 a₁ a₂ a₃) (s : Fin 6) :
    let s₁ := nextActive (vFlags v).1 (vFlags v).2.1 (vFlags v).2.2 s
    slotTarget (slotTarget (slotTarget (slotTarget v s) s₁) s) s₁ = v ∧
      slotTarget (slotTarget v s) s₁ ≠ v := by
  fin_cases s <;> dsimp
  · cases h : (vFlags v).2.2 <;>
      [refine ⟨by simp [nextActive, slotTarget, pairFlip_involutive],
        fun heq ↦ pairFlip_ne v.1.1 (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.1.1) heq)⟩;
       refine ⟨by simp [nextActive, slotTarget, pairFlip_involutive, bridgeFlip_involutive],
        fun heq ↦ bridgeFlip_ne v.2 (by simpa [vFlags] using h)
          (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.2) heq)⟩]
  · exact ⟨by simp [nextActive, slotTarget, pairFlip_involutive, bridgeFlip_involutive],
      fun heq ↦ pairFlip_ne v.1.2 (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.1.2) heq)⟩
  · cases h : (vFlags v).1 <;>
      [refine ⟨by simp [nextActive, slotTarget, pairFlip_involutive],
        fun heq ↦ pairFlip_ne v.1.2 (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.1.2) heq)⟩;
       refine ⟨by simp [nextActive, slotTarget, pairFlip_involutive, bridgeFlip_involutive],
        fun heq ↦ bridgeFlip_ne v.1.1 (by simpa [vFlags] using h)
          (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.1.1) heq)⟩]
  · exact ⟨by simp [nextActive, slotTarget, pairFlip_involutive, bridgeFlip_involutive],
      fun heq ↦ pairFlip_ne v.2 (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.2) heq)⟩
  · cases h : (vFlags v).2.1 <;>
      [refine ⟨by simp [nextActive, slotTarget, pairFlip_involutive],
        fun heq ↦ pairFlip_ne v.2 (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.2) heq)⟩;
       refine ⟨by simp [nextActive, slotTarget, pairFlip_involutive, bridgeFlip_involutive],
        fun heq ↦ bridgeFlip_ne v.1.2 (by simpa [vFlags] using h)
          (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.1.2) heq)⟩]
  · exact ⟨by simp [nextActive, slotTarget, pairFlip_involutive, bridgeFlip_involutive],
      fun heq ↦ pairFlip_ne v.1.1 (congrArg (fun x : V3 a₁ a₂ a₃ ↦ x.1.1) heq)⟩

private lemma g3Map_active {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (dir : Bool) (d : (G3 a₁ a₂ a₃).Dart) :
    let f := vFlags d.fst
    isActive f.1 f.2.1 f.2.2 (if vParity d.fst = dir then nextActive f.1 f.2.1 f.2.2 (slotDart d)
      else prevActive f.1 f.2.1 f.2.2 (slotDart d)) = true := by
  have hact := (slotTarget_slotDart_and_active d).2
  by_cases hpar : vParity d.fst = dir <;>
    simp [hpar, isActive_nextActive, isActive_prevActive, hact]

private def g3Map {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (dir : Bool) (d : (G3 a₁ a₂ a₃).Dart) : (G3 a₁ a₂ a₃).Dart :=
  let f := vFlags d.fst
  let s' := if vParity d.fst = dir then nextActive f.1 f.2.1 f.2.2 (slotDart d)
    else prevActive f.1 f.2.1 f.2.2 (slotDart d)
  ⟨(d.fst, slotTarget d.fst s'), g3_adj_slotTarget (g3Map_active dir d)⟩

private lemma slotDart_g3Map {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (dir : Bool) (d : (G3 a₁ a₂ a₃).Dart) :
    slotDart (g3Map dir d) =
      if vParity d.fst = dir then
        nextActive (vFlags d.fst).1 (vFlags d.fst).2.1 (vFlags d.fst).2.2 (slotDart d)
      else
        prevActive (vFlags d.fst).1 (vFlags d.fst).2.1 (vFlags d.fst).2.2 (slotDart d) :=
  slotDart_mk d.fst _ (g3Map_active dir d)

private def g3Rot {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] :
    Perm (G3 a₁ a₂ a₃).Dart where
  toFun := g3Map true
  invFun := g3Map false
  left_inv d := by
    apply Dart.ext _ _; refine Prod.ext rfl ?_
    have hact := (slotTarget_slotDart_and_active d).2
    change slotTarget (g3Map true d).fst _ = d.snd
    have hfst : (g3Map true d).fst = d.fst := rfl
    rw [slotDart_g3Map, hfst]
    cases vParity d.fst <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · rw [nextActive_prevActive _ _ _ _ hact]; exact (slotTarget_slotDart_and_active d).1
    · rw [prevActive_nextActive _ _ _ _ hact]; exact (slotTarget_slotDart_and_active d).1
  right_inv d := by
    apply Dart.ext _ _; refine Prod.ext rfl ?_
    have hact := (slotTarget_slotDart_and_active d).2
    change slotTarget (g3Map false d).fst _ = d.snd
    have hfst : (g3Map false d).fst = d.fst := rfl
    rw [slotDart_g3Map, hfst]
    cases vParity d.fst <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · rw [prevActive_nextActive _ _ _ _ hact]; exact (slotTarget_slotDart_and_active d).1
    · rw [nextActive_prevActive _ _ _ _ hact]; exact (slotTarget_slotDart_and_active d).1

private lemma g3Rot_pow_slotDart {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (k : ℕ) (d : (G3 a₁ a₂ a₃).Dart) :
    ((g3Rot ^ k) d).fst = d.fst ∧
      slotDart ((g3Rot ^ k) d) =
        (if vParity d.fst then nextActive (vFlags d.fst).1 (vFlags d.fst).2.1 (vFlags d.fst).2.2
         else prevActive (vFlags d.fst).1 (vFlags d.fst).2.1 (vFlags d.fst).2.2)^[k]
          (slotDart d) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    have hf : (g3Rot ((g3Rot ^ n) d)).fst = d.fst := ih.1
    refine ⟨hf, ?_⟩
    change slotDart (g3Map true ((g3Rot ^ n) d)) = _
    rw [slotDart_g3Map, ih.1, ih.2, Function.iterate_succ_apply']
    cases vParity d.fst <;> rfl

private lemma isGraphRotation_g3Rot {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] :
    IsGraphRotation (G3 a₁ a₂ a₃) g3Rot := by
  intro d₁ d₂; constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => rfl
    | succ _ ih => rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply]; exact ih
    | pred _ ih =>
      rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]; exact ih
  · intro hfst
    have ha₁ := (slotTarget_slotDart_and_active d₁).2
    have ha₂ := (slotTarget_slotDart_and_active d₂).2
    rw [← hfst] at ha₂
    cases hv : vParity d₁.fst
    · obtain ⟨k, hk⟩ := prevActive_orbit (vFlags d₁.fst).1 (vFlags d₁.fst).2.1
        (vFlags d₁.fst).2.2 (slotDart d₁) (slotDart d₂) ha₁ ha₂
      refine ⟨(k.val : ℤ), ?_⟩; rw [zpow_natCast]
      obtain ⟨hf, hs⟩ := g3Rot_pow_slotDart k.val d₁
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hs
      apply Dart.ext _ _; refine Prod.ext (hf.trans hfst) ?_
      rw [← (slotTarget_slotDart_and_active ((g3Rot ^ k.val) d₁)).1, hf, hfst, hs, hk]
      exact (slotTarget_slotDart_and_active d₂).1
    · obtain ⟨k, hk⟩ := nextActive_orbit (vFlags d₁.fst).1 (vFlags d₁.fst).2.1
        (vFlags d₁.fst).2.2 (slotDart d₁) (slotDart d₂) ha₁ ha₂
      refine ⟨(k.val : ℤ), ?_⟩; rw [zpow_natCast]
      obtain ⟨hf, hs⟩ := g3Rot_pow_slotDart k.val d₁
      simp only [hv, ↓reduceIte] at hs
      apply Dart.ext _ _; refine Prod.ext (hf.trans hfst) ?_
      rw [← (slotTarget_slotDart_and_active ((g3Rot ^ k.val) d₁)).1, hf, hfst, hs, hk]
      exact (slotTarget_slotDart_and_active d₂).1

private lemma facePerm_g3Rot {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (d : (G3 a₁ a₂ a₃).Dart) :
    (rotationFacePerm (G3 a₁ a₂ a₃) g3Rot d).fst = d.snd ∧
      slotDart (rotationFacePerm (G3 a₁ a₂ a₃) g3Rot d) =
        if vParity d.fst then nextActive (vFlags d.fst).1 (vFlags d.fst).2.1
            (vFlags d.fst).2.2 (slotDart d)
        else prevActive (vFlags d.fst).1 (vFlags d.fst).2.1 (vFlags d.fst).2.2 (slotDart d) := by
  have hact := (slotTarget_slotDart_and_active d).2
  have hsnd : d.snd = slotTarget d.fst (slotDart d) := (slotTarget_slotDart_and_active d).1.symm
  have hp : vParity d.snd = !vParity d.fst := by
    rw [hsnd]; exact vParity_slotTarget d.fst (slotDart d) hact
  rw [rotationFacePerm_apply]
  change (g3Map false d.symm).fst = d.snd ∧ slotDart (g3Map false d.symm) = _
  refine ⟨rfl, ?_⟩
  rw [slotDart_g3Map, show d.symm.fst = d.snd from rfl, slotDart_symm, hp, hsnd]
  cases hv : vParity d.fst <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte]
  · exact prevActive_slotTarget d.fst (slotDart d)
  · exact nextActive_slotTarget d.fst (slotDart d)

private lemma g3_fourFace_of_even {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    [DecidableRel (G3 a₁ a₂ a₃).Adj]
    {d₀ : (G3 a₁ a₂ a₃).Dart} (heven : vParity d₀.fst = true) :
    rotationFaceDegree (G3 a₁ a₂ a₃) g3Rot (rotationFaceOf (G3 a₁ a₂ a₃) g3Rot d₀) = 4 := by
  let φ := rotationFacePerm (G3 a₁ a₂ a₃) g3Rot
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, φ d₀ = d₁ := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂, φ d₁ = d₂ := ⟨_, rfl⟩
  obtain ⟨d₃, hd₃⟩ : ∃ d₃, φ d₂ = d₃ := ⟨_, rfl⟩
  let v₀ := d₀.fst; let s := slotDart d₀
  let s₁ := nextActive (vFlags v₀).1 (vFlags v₀).2.1 (vFlags v₀).2.2 s
  have hfp0 := facePerm_g3Rot d₀
  rw [hd₁] at hfp0
  have ha₀ : isActive (vFlags v₀).1 (vFlags v₀).2.1 (vFlags v₀).2.2 s = true :=
    (slotTarget_slotDart_and_active d₀).2
  have hd₁_fst : d₁.fst = slotTarget v₀ s :=
    hfp0.1.trans (slotTarget_slotDart_and_active d₀).1.symm
  have hd₁_slot : slotDart d₁ = s₁ := by simpa [v₀, s, s₁, heven] using hfp0.2
  have hp₁ : vParity d₁.fst = false := by
    rw [hd₁_fst, vParity_slotTarget v₀ s ha₀, heven]; rfl
  have ha₁ : isActive (vFlags d₁.fst).1 (vFlags d₁.fst).2.1 (vFlags d₁.fst).2.2 s₁ = true := by
    rw [← hd₁_slot]; exact (slotTarget_slotDart_and_active d₁).2
  have hs₁_prev : prevActive (vFlags d₁.fst).1 (vFlags d₁.fst).2.1 (vFlags d₁.fst).2.2 s₁ = s := by
    have hss : isActive (vFlags d₁.fst).1 (vFlags d₁.fst).2.1 (vFlags d₁.fst).2.2 s = true := by
      have := (slotTarget_slotDart_and_active d₀.symm).2
      rwa [show d₀.symm.fst = d₁.fst from hfp0.1.symm, slotDart_symm] at this
    rw [← show nextActive (vFlags d₁.fst).1 (vFlags d₁.fst).2.1 (vFlags d₁.fst).2.2 s = s₁ from
      hd₁_fst ▸ nextActive_slotTarget v₀ s]
    exact prevActive_nextActive _ _ _ s hss
  have hfp1 := facePerm_g3Rot d₁
  rw [hd₂] at hfp1
  have hd₂_fst : d₂.fst = slotTarget (slotTarget v₀ s) s₁ := by
    rw [hfp1.1, ← (slotTarget_slotDart_and_active d₁).1, hd₁_fst, hd₁_slot]
  have hd₂_slot : slotDart d₂ = s := by simpa [hp₁, hd₁_slot, hs₁_prev] using hfp1.2
  have hp₂ : vParity d₂.fst = true := by
    rw [hd₂_fst, vParity_slotTarget (slotTarget v₀ s) s₁ (hd₁_fst ▸ ha₁), ← hd₁_fst, hp₁]; rfl
  have ha₂ : isActive (vFlags d₂.fst).1 (vFlags d₂.fst).2.1 (vFlags d₂.fst).2.2 s = true := by
    rw [← hd₂_slot]; exact (slotTarget_slotDart_and_active d₂).2
  have hs₂_next : nextActive (vFlags d₂.fst).1 (vFlags d₂.fst).2.1 (vFlags d₂.fst).2.2 s = s₁ :=
    hd₂_fst ▸ nextActive_slotTarget_step v₀ s
  have hfp2 := facePerm_g3Rot d₂
  rw [hd₃] at hfp2
  have hd₃_fst : d₃.fst = slotTarget (slotTarget (slotTarget v₀ s) s₁) s := by
    rw [hfp2.1, ← (slotTarget_slotDart_and_active d₂).1, hd₂_fst, hd₂_slot]
  have hd₃_slot : slotDart d₃ = s₁ := by simpa [hp₂, hd₂_slot, hs₂_next] using hfp2.2
  have hp₃ : vParity d₃.fst = false := by
    rw [hd₃_fst, vParity_slotTarget _ s (hd₂_fst ▸ ha₂), ← hd₂_fst, hp₂]; rfl
  have hcyc := slotTarget_cycle v₀ s
  have hd₀_back : φ d₃ = d₀ := by
    have hfp3 := facePerm_g3Rot d₃
    have hfst4 : (φ d₃).fst = v₀ := by
      rw [hfp3.1, ← (slotTarget_slotDart_and_active d₃).1, hd₃_slot, hd₃_fst, hcyc.1]
    have hslot4 : slotDart (φ d₃) = s := by
      rw [hfp3.2]; simp only [hp₃, Bool.false_eq_true, ↓reduceIte, hd₃_slot]
      rw [hd₃_fst, prevActive_slotTarget_step v₀ s, ← hd₂_fst]
      rw [show nextActive (vFlags v₀).1 (vFlags v₀).2.1 (vFlags v₀).2.2 s =
        nextActive (vFlags d₂.fst).1 (vFlags d₂.fst).2.1 (vFlags d₂.fst).2.2 s from hs₂_next.symm]
      exact prevActive_nextActive _ _ _ s ha₂
    apply Dart.ext _ _; refine Prod.ext hfst4 ?_
    rw [← (slotTarget_slotDart_and_active (φ d₃)).1, hfst4, hslot4]
    exact (slotTarget_slotDart_and_active d₀).1
  have hne01 : d₀ ≠ d₁ := fun h ↦ by
    have := congrArg (fun x : (G3 a₁ a₂ a₃).Dart ↦ vParity x.fst) h
    rw [heven, hp₁] at this; cases this
  have hne02 : d₀ ≠ d₂ := fun h ↦
    hcyc.2 (hd₂_fst.symm.trans (congrArg (fun x : (G3 a₁ a₂ a₃).Dart ↦ x.fst) h).symm)
  have hne03 : d₀ ≠ d₃ := fun h ↦ by
    have := congrArg (fun x : (G3 a₁ a₂ a₃).Dart ↦ vParity x.fst) h
    rw [heven, hp₃] at this; cases this
  have hne12 : d₁ ≠ d₂ := fun h ↦ by
    have := congrArg (fun x : (G3 a₁ a₂ a₃).Dart ↦ vParity x.fst) h
    rw [hp₁, hp₂] at this; cases this
  have hne13 : d₁ ≠ d₃ := fun h ↦ hne02 (hd₂.symm.trans ((congrArg φ h).trans hd₀_back)).symm
  have hne23 : d₂ ≠ d₃ := fun h ↦ by
    have := congrArg (fun x : (G3 a₁ a₂ a₃).Dart ↦ vParity x.fst) h
    rw [hp₂, hp₃] at this; cases this
  exact (rotationFaceDarts_eq_of_four_cycle hd₁ hd₂ hd₃ hd₀_back
    hne01 hne02 hne03 hne12 hne13 hne23).2

private lemma isQuadRotation_g3Rot {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    [DecidableRel (G3 a₁ a₂ a₃).Adj] : IsQuadRotation (G3 a₁ a₂ a₃) g3Rot := by
  refine ⟨isGraphRotation_g3Rot, fun f ↦ ?_⟩
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective (G3 a₁ a₂ a₃) g3Rot f
  cases hp : vParity d.fst
  · have hd' : vParity (rotationFacePerm (G3 a₁ a₂ a₃) g3Rot d).fst = true := by
      rw [(facePerm_g3Rot d).1, (slotTarget_slotDart_and_active d).1.symm,
        vParity_slotTarget _ _ (slotTarget_slotDart_and_active d).2, hp]; rfl
    rw [← rotationFaceOf_facePerm (G3 a₁ a₂ a₃) g3Rot d]
    exact g3_fourFace_of_even hd'
  · exact g3_fourFace_of_even hp

private def dartSlotClass {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (d : (G3 a₁ a₂ a₃).Dart) : Fin 6 :=
  let f := vFlags d.fst
  if vParity d.fst then slotDart d else prevActive f.1 f.2.1 f.2.2 (slotDart d)

private lemma dartSlotClass_facePerm {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (d : (G3 a₁ a₂ a₃).Dart) :
    dartSlotClass (rotationFacePerm (G3 a₁ a₂ a₃) g3Rot d) = dartSlotClass d := by
  let d' := rotationFacePerm (G3 a₁ a₂ a₃) g3Rot d
  have hsnd : d'.fst = d.snd := (facePerm_g3Rot d).1
  have hact := (slotTarget_slotDart_and_active d).2
  have hact' : isActive (vFlags d'.fst).1 (vFlags d'.fst).2.1 (vFlags d'.fst).2.2
      (slotDart d) = true := by
    have := (slotTarget_slotDart_and_active d.symm).2
    rwa [show d.symm.fst = d'.fst from hsnd.symm, slotDart_symm] at this
  have hpar' : vParity d'.fst = !vParity d.fst := by
    rw [hsnd, (slotTarget_slotDart_and_active d).1.symm, vParity_slotTarget _ _ hact]
  have hslot' : slotDart d' =
      if vParity d.fst then nextActive (vFlags d'.fst).1 (vFlags d'.fst).2.1
          (vFlags d'.fst).2.2 (slotDart d)
      else prevActive (vFlags d'.fst).1 (vFlags d'.fst).2.1 (vFlags d'.fst).2.2 (slotDart d) := by
    rw [(facePerm_g3Rot d).2, hsnd, (slotTarget_slotDart_and_active d).1.symm]
    cases hv : vParity d.fst <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (prevActive_slotTarget d.fst (slotDart d)).symm
    · exact (nextActive_slotTarget d.fst (slotDart d)).symm
  dsimp only [dartSlotClass]; rw [hpar', hslot']
  cases hv : vParity d.fst <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte]
  · rw [hsnd, (slotTarget_slotDart_and_active d).1.symm]; exact prevActive_slotTarget _ _
  · exact prevActive_nextActive _ _ _ _ hact'

private noncomputable def g3FaceClass (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (c : Fin 6) : Finset (RotationFace (G3 a₁ a₂ a₃) g3Rot) :=
  by classical
     exact (Finset.univ.filter fun d : (G3 a₁ a₂ a₃).Dart ↦ dartSlotClass d = c).image
       (rotationFaceOf (G3 a₁ a₂ a₃) g3Rot)

private lemma mem_g3FaceClass_iff {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    (c : Fin 6) (d : (G3 a₁ a₂ a₃).Dart) :
    rotationFaceOf (G3 a₁ a₂ a₃) g3Rot d ∈ g3FaceClass a₁ a₂ a₃ c ↔ dartSlotClass d = c := by
  classical
  constructor
  · intro h; obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    obtain ⟨k, hk⟩ := (rotationFaceOf_eq_iff (G3 a₁ a₂ a₃) g3Rot).mp heq.symm
    have hpow : ∀ (z : ℤ) (x : (G3 a₁ a₂ a₃).Dart),
        dartSlotClass ((rotationFacePerm (G3 a₁ a₂ a₃) g3Rot ^ z) x) = dartSlotClass x := fun z ↦ by
      induction z using Int.induction_on with
      | zero => exact fun _ ↦ rfl
      | succ _ ih =>
        intro x; rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply,
          dartSlotClass_facePerm, ih]
      | pred n ih =>
        intro x; rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]
        have hinv : ∀ y, rotationFacePerm (G3 a₁ a₂ a₃) g3Rot
            ((rotationFacePerm (G3 a₁ a₂ a₃) g3Rot)⁻¹ y) = y := Equiv.apply_symm_apply _
        have := dartSlotClass_facePerm ((rotationFacePerm (G3 a₁ a₂ a₃) g3Rot)⁻¹
          ((rotationFacePerm (G3 a₁ a₂ a₃) g3Rot ^ (-(n : ℤ))) x))
        rw [hinv] at this; rw [← this, ih]
    rw [← hk, hpow k d] at hd'; exact hd'
  · intro h; exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private lemma vertexExactFaces_g3FaceClass {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃]
    {c : Fin 6} (hc : ∀ hx hy hz, isActive hx hy hz c = true) :
    VertexExactFaces (G3 a₁ a₂ a₃) g3Rot (g3FaceClass a₁ a₂ a₃ c) := by
  intro v; let f := vFlags v
  have hs₀ : isActive f.1 f.2.1 f.2.2
      (if vParity v then c else nextActive f.1 f.2.1 f.2.2 c) = true := by
    by_cases hv : vParity v = true <;>
      simp [hv, hc, isActive_nextActive f.1 f.2.1 f.2.2 c (hc f.1 f.2.1 f.2.2)]
  let d₀ : (G3 a₁ a₂ a₃).Dart :=
    ⟨(v, slotTarget v (if vParity v then c else nextActive f.1 f.2.1 f.2.2 c)),
      g3_adj_slotTarget hs₀⟩
  have hcl : dartSlotClass d₀ = c := by
    dsimp only [dartSlotClass, d₀, f]
    rw [slotDart_mk v _ (by simpa [f] using hs₀)]
    cases vParity v <;> simp [prevActive_nextActive, hc]
  refine ⟨d₀, ⟨rfl, (mem_g3FaceClass_iff c d₀).mpr hcl⟩, fun d ⟨hfst, hd⟩ ↦ ?_⟩
  have hdcl : dartSlotClass d = c := (mem_g3FaceClass_iff c d).mp hd
  have hslot : slotDart d = if vParity v then c else nextActive f.1 f.2.1 f.2.2 c := by
    dsimp only [dartSlotClass] at hdcl; rw [hfst] at hdcl
    dsimp only [f]; cases hv : vParity v
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hdcl ⊢
      have hact := (slotTarget_slotDart_and_active d).2; rw [hfst] at hact
      rw [← hdcl, nextActive_prevActive _ _ _ _ hact]
    · simp only [hv, ↓reduceIte] at hdcl ⊢; exact hdcl
  apply Dart.ext _ _; refine Prod.ext hfst ?_
  have h1 := (slotTarget_slotDart_and_active d).1
  rw [hfst, hslot] at h1; exact h1.symm

private lemma disjoint_g3FaceClass (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃]
    {c₁ c₂ : Fin 6} (hne : c₁ ≠ c₂) :
    Disjoint (g3FaceClass a₁ a₂ a₃ c₁) (g3FaceClass a₁ a₂ a₃ c₂) := by
  rw [Finset.disjoint_left]; intro f hf₁ hf₂
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective (G3 a₁ a₂ a₃) g3Rot f
  exact hne (((mem_g3FaceClass_iff c₁ d).mp hf₁).symm.trans ((mem_g3FaceClass_iff c₂ d).mp hf₂))

/-- Every triple Cartesian product of even-order paths $P_{2a_1} \square P_{2a_2} \square P_{2a_3}$
($1 \le a_1, a_2, a_3$) admits a quadrilateral rotation system together with three pairwise disjoint
vertex-exact quadrilateral face families. -/
theorem exists_isQuadRotation_three_vertexExact_tripleEvenPath
    (a₁ a₂ a₃ : ℕ) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (ha₃ : 1 ≤ a₃)
    [DecidableRel ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)).Adj] :
    ∃ ρ : Perm ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)).Dart,
      IsQuadRotation ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)) ρ ∧
      ∃ S₀ S₁ S₂ : Finset (RotationFace
          ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)) ρ),
        VertexExactFaces ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)) ρ S₀ ∧
        VertexExactFaces ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)) ρ S₁ ∧
        VertexExactFaces ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)) ρ S₂ ∧
        Disjoint S₀ S₁ ∧ Disjoint S₀ S₂ ∧ Disjoint S₁ S₂ := by
  have : NeZero a₁ := ⟨by omega⟩
  have : NeZero a₂ := ⟨by omega⟩
  have : NeZero a₃ := ⟨by omega⟩
  exact ⟨g3Rot, isQuadRotation_g3Rot,
    g3FaceClass a₁ a₂ a₃ 0, g3FaceClass a₁ a₂ a₃ 2, g3FaceClass a₁ a₂ a₃ 4,
    vertexExactFaces_g3FaceClass (fun _ _ _ ↦ rfl),
    vertexExactFaces_g3FaceClass (fun _ _ _ ↦ rfl),
    vertexExactFaces_g3FaceClass (fun _ _ _ ↦ rfl),
    disjoint_g3FaceClass a₁ a₂ a₃ (by decide), disjoint_g3FaceClass a₁ a₂ a₃ (by decide),
    disjoint_g3FaceClass a₁ a₂ a₃ (by decide)⟩

end TripleEvenPath

/-! ### 2. Inductive Path-Factor Lift on `G □ P_m` (`1 ≤ m`) -/

section PathFactorStep

private def boxPathOneIso {V : Type*} (G : SimpleGraph V) : G □ pathGraph 1 ≃g G where
  toFun p := p.1
  invFun v := (v, 0)
  left_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rw [boxProd_adj, iff_comm]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); · exact h
      · rw [pathGraph_adj] at h; omega
    · exact fun h ↦ Or.inl ⟨h, Subsingleton.elim _ _⟩

private noncomputable def copyDartEmb' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (col : W → Bool) (w : W) : G.Dart ↪ (G □ H).Dart :=
  ⟨fun x ↦ (boxProdDartEquiv G H).symm (Sum.inl (if col w then x.symm else x, w)), fun _ _ h ↦ by
    have h' := (Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective h))).1
    cases hcw : col w <;> simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h' <;>
      [exact h'; exact Dart.symm_involutive.injective h']⟩

private lemma copyDartEmb'_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (col : W → Bool) (w : W) (x : G.Dart) :
    copyDartEmb' col w x =
      (boxProdDartEquiv G H).symm (Sum.inl (if col w then x.symm else x, w)) := rfl

private lemma lsr_untouched_step' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (col : W → Bool) {ρ : Perm G.Dart} (lf : H.Dart → Finset (RotationFace G ρ))
    (hd : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂))
    (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e)) (w : W) (F₀ : RotationFace G ρ)
    (hF₀ : ∀ e : H.Dart, e.fst = w → F₀ ∉ lf e) (x : G.Dart)
    (hxf : rotationFaceOf G ρ x = F₀) :
    rotationFacePerm (G □ H) (linkSpliceRot ρ col lf hd hx) (copyDartEmb' col w x) =
      copyDartEmb' col w
        ((if col w then (rotationFacePerm G ρ)⁻¹ else rotationFacePerm G ρ) x) := by
  let σb := linkBasePerm ρ col; let anch := linkAnchor ρ col lf hd hx
  have hinv : ∀ z, (linkSpliceRot ρ col lf hd hx)⁻¹ ((boxProdDartEquiv G H).symm z) =
      (boxProdDartEquiv G H).symm ((multiSplicePerm σb anch).symm z) := fun z ↦ by
    rw [linkSpliceRot_def]; exact permCongr_inv_apply (boxProdDartEquiv G H).symm _ z
  cases hcw : col w
  · have hno : ∀ b : V × H.Dart, σb (anch b) ≠ (x.symm, w) := fun ⟨v, e⟩ heq ↦ by
      rw [linkBasePerm_apply, linkAnchor_apply] at heq
      have hew : e.fst = w := congrArg Prod.snd heq
      have hfst : ρ (linkDart lf hx v e) = x.symm := by
        simpa [hew, hcw] using congrArg Prod.fst heq
      have hld : linkDart lf hx v e = rotationFacePerm G ρ x := by
        rw [rotationFacePerm_apply, ← hfst]; simp
      apply hF₀ e hew; rw [← hxf, ← rotationFaceOf_facePerm G ρ x, ← hld]; exact linkDart_mem hx v e
    rw [rotationFacePerm_apply, copyDartEmb'_apply]
    simp only [hcw, Bool.false_eq_true, ↓reduceIte]
    rw [boxProdDartEquiv_symm_inl_symm, hinv, multiSplicePerm_symm_apply_inl σb anch hno]
    simp [copyDartEmb'_apply, σb, linkBasePerm_inv_apply, hcw, rotationFacePerm_apply]
  · have hno : ∀ b : V × H.Dart, σb (anch b) ≠ (x, w) := fun ⟨v, e⟩ heq ↦ by
      rw [linkBasePerm_apply, linkAnchor_apply] at heq
      have hew : e.fst = w := congrArg Prod.snd heq
      have hld : linkDart lf hx v e = x := by simpa [hew, hcw] using congrArg Prod.fst heq
      apply hF₀ e hew; rw [← hxf, ← hld]; exact linkDart_mem hx v e
    rw [rotationFacePerm_apply, copyDartEmb'_apply]
    simp only [hcw, ↓reduceIte]
    rw [boxProdDartEquiv_symm_inl_symm, Dart.symm_symm, hinv,
      multiSplicePerm_symm_apply_inl σb anch hno]
    have h := Equiv.apply_symm_apply (rotationFacePerm G ρ) x; rw [rotationFacePerm_apply] at h
    have h' : ((rotationFacePerm G ρ)⁻¹ x).symm = ρ x := by simpa using congrArg ρ h
    simp only [copyDartEmb'_apply, σb, linkBasePerm_inv_apply, hcw, ↓reduceIte]
    exact congrArg (fun d ↦ (boxProdDartEquiv G H).symm (Sum.inl (d, w))) h'.symm

private lemma disjoint_copyUntouchedFaces_same_w {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel (G □ H).Adj]
    (col : W → Bool) {ρ : Perm G.Dart} (lf : H.Dart → Finset (RotationFace G ρ))
    (hd : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂))
    (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e))
    {w : W} {S₁ S₂ : Finset (RotationFace G ρ)}
    (hS₁ : ∀ e : H.Dart, e.fst = w → Disjoint S₁ (lf e))
    (h12 : Disjoint S₁ S₂) :
    Disjoint (copyUntouchedFaces col ρ lf hd hx w S₁)
      (copyUntouchedFaces col ρ lf hd hx w S₂) := by
  rw [Finset.disjoint_left]; intro f hf₁ hf₂
  rw [copyUntouchedFaces_def] at hf₁ hf₂
  obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hf₁
  obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hf₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
  rw [← copyDartEmb'_apply col w d₁, ← copyDartEmb'_apply col w d₂] at heq
  have hchar := (face_degree_lift_of_step (copyDartEmb' col w) (rotationFaceOf G ρ d₁) (col w)
    (lsr_untouched_step' col lf hd hx w (rotationFaceOf G ρ d₁)
      fun e hew ↦ Finset.disjoint_left.mp (hS₁ e hew) hd₁) rfl).1
  obtain ⟨y, hy, hy₂⟩ := (hchar (copyDartEmb' col w d₂)).mp heq
  obtain rfl : y = d₂ := (copyDartEmb' col w).injective hy₂
  exact Finset.disjoint_left.mp h12 hd₁ (hy ▸ hd₂)

private lemma path_linkFaces_disjoint {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    {m : ℕ} {S₀ S₁ : Finset (RotationFace G ρ)} (h01 : Disjoint S₀ S₁)
    {e₁ e₂ : (pathGraph m).Dart} (hfst : e₁.fst = e₂.fst) (hne : e₁ ≠ e₂) :
    Disjoint (if (min e₁.fst.val e₁.snd.val) % 2 = 0 then S₀ else S₁)
      (if (min e₂.fst.val e₂.snd.val) % 2 = 0 then S₀ else S₁) := by
  have hsnd : e₁.snd.val ≠ e₂.snd.val := fun h ↦ hne (Dart.ext _ _ (Prod.ext hfst (Fin.ext h)))
  have h1 := pathGraph_adj.mp e₁.adj; have h2 := pathGraph_adj.mp e₂.adj
  rw [hfst] at h1
  have hpar : ¬ (((min e₁.fst.val e₁.snd.val) % 2 = 0) ↔
      ((min e₂.fst.val e₂.snd.val) % 2 = 0)) := by
    rw [hfst]; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      [omega; (rw [Nat.min_eq_left (by omega), Nat.min_eq_right (by omega)]; omega);
       (rw [Nat.min_eq_right (by omega), Nat.min_eq_left (by omega)]; omega); omega]
  by_cases ha : (min e₁.fst.val e₁.snd.val) % 2 = 0 <;>
    by_cases hb : (min e₂.fst.val e₂.snd.val) % 2 = 0 <;> simp only [ha, hb, ↓reduceIte]
  · exact (hpar (iff_of_true ha hb)).elim
  · exact h01
  · exact h01.symm
  · exact (hpar (iff_of_false ha hb)).elim

/-- If a finite bipartite graph $G$ admits a quadrilateral rotation system and three pairwise
disjoint vertex-exact face sets, then $G \square P_m$ admits a quadrilateral rotation system and
three pairwise disjoint vertex-exact face sets for every $m \ge 1$. -/
theorem exists_isQuadRotation_three_vertexExact_box_pathGraph
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cG : G.Coloring (Fin 2)) {ρ : Perm G.Dart} (hquad : IsQuadRotation G ρ)
    {S₀ S₁ S₂ : Finset (RotationFace G ρ)}
    (hS₀ : VertexExactFaces G ρ S₀) (hS₁ : VertexExactFaces G ρ S₁)
    (hS₂ : VertexExactFaces G ρ S₂)
    (h01 : Disjoint S₀ S₁) (h02 : Disjoint S₀ S₂) (h12 : Disjoint S₁ S₂)
    {m : ℕ} (hm : 1 ≤ m) [DecidableRel (G □ pathGraph m).Adj] :
    ∃ ρ' : Perm (G □ pathGraph m).Dart,
      IsQuadRotation (G □ pathGraph m) ρ' ∧
      ∃ T₀ T₁ T₂ : Finset (RotationFace (G □ pathGraph m) ρ'),
        VertexExactFaces (G □ pathGraph m) ρ' T₀ ∧
        VertexExactFaces (G □ pathGraph m) ρ' T₁ ∧
        VertexExactFaces (G □ pathGraph m) ρ' T₂ ∧
        Disjoint T₀ T₁ ∧ Disjoint T₀ T₂ ∧ Disjoint T₁ T₂ := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · let e : G ≃g G □ pathGraph 1 := (boxPathOneIso G).symm
    exact ⟨(isoDartEquiv e).permCongr ρ, isQuadRotation_iso e hquad,
      S₀.image (isoFaceEquiv e ρ), S₁.image (isoFaceEquiv e ρ), S₂.image (isoFaceEquiv e ρ),
      hS₀.iso e, hS₁.iso e, hS₂.iso e,
      (Finset.disjoint_image (isoFaceEquiv e ρ).injective).mpr h01,
      (Finset.disjoint_image (isoFaceEquiv e ρ).injective).mpr h02,
      (Finset.disjoint_image (isoFaceEquiv e ρ).injective).mpr h12⟩
  · let col : Fin m → Bool := fun w ↦ decide (w.val % 2 = 1)
    have hcol : ∀ {w₁ w₂ : Fin m}, (pathGraph m).Adj w₁ w₂ → col w₁ ≠ col w₂ := fun {w₁ w₂} h ↦ by
      rcases pathGraph_adj.mp h with h1 | h1 <;> dsimp [col] <;>
        by_cases p : w₁.val % 2 = 1 <;> simp [p] <;> omega
    let lf : (pathGraph m).Dart → Finset (RotationFace G ρ) :=
      fun e ↦ if (min e.fst.val e.snd.val) % 2 = 0 then S₀ else S₁
    have hsymm : ∀ e : (pathGraph m).Dart, lf e.symm = lf e := fun e ↦ by
      dsimp only [lf]; change (if (min e.snd.val e.fst.val) % 2 = 0 then S₀ else S₁) = _
      rw [Nat.min_comm]
    have hdisj : ∀ e₁ e₂ : (pathGraph m).Dart,
        e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂) :=
      fun _ _ hf hn ↦ path_linkFaces_disjoint h01 hf hn
    have hexact : ∀ e : (pathGraph m).Dart, VertexExactFaces G ρ (lf e) := fun e ↦ by
      dsimp only [lf]; split_ifs <;> [exact hS₀; exact hS₁]
    let ρ' := linkSpliceRot ρ col lf hdisj hexact
    have hquad' : IsQuadRotation (G □ pathGraph m) ρ' :=
      isQuadRotation_linkSpliceRot col hcol lf hsymm hdisj hexact hquad
    have hS₂_disj : ∀ (w : Fin m) (e : (pathGraph m).Dart),
        e.fst = w → Disjoint S₂ (lf e) := fun _ e _ ↦ by
      dsimp only [lf]; split_ifs <;> [exact h02.symm; exact h12.symm]
    let T₂ : Finset (RotationFace (G □ pathGraph m) ρ') :=
      (Finset.univ : Finset (Fin m)).biUnion fun w ↦
        copyUntouchedFaces col ρ lf hdisj hexact w S₂
    have hT₂ : VertexExactFaces (G □ pathGraph m) ρ' T₂ := by
      simpa [T₂, ρ'] using vertexExactFaces_biUnion_edgeHalf_copyUntouched col
        hquad.isGraphRotation hcol lf hsymm hdisj hexact ∅
        (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        cG (fun _ ↦ false) Finset.univ (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        (fun _ ↦ S₂) (fun _ _ ↦ hS₂) (fun w _ e he ↦ hS₂_disj w e he)
        (fun w ↦ Or.inr (Finset.mem_univ w))
    have hE_disj_of : ∀ {s : ℕ} (f : Fin s → (pathGraph m).Dart)
        (hf : ∀ k₁ k₂ : Fin s, k₁.val ≠ k₂.val →
          Disjoint ({(f k₁).fst, (f k₁).snd} : Finset (Fin m)) {(f k₂).fst, (f k₂).snd}),
        ∀ e₁ ∈ Finset.univ.image f, ∀ e₂ ∈ Finset.univ.image f, e₁ ≠ e₂ →
          Disjoint ({e₁.fst, e₁.snd} : Finset (Fin m)) {e₂.fst, e₂.snd} := by
      intro s f hf e₁ he₁ e₂ he₂ hne
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp he₂
      exact hf k₁ k₂ fun h ↦ hne (congrArg f (Fin.ext h))
    rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
    · have hs : 1 ≤ s := by omega
      let ep : Fin s → (pathGraph (2 * s)).Dart := fun k ↦
        ⟨(⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩), pathGraph_adj.mpr (Or.inl rfl)⟩
      let E : Finset (pathGraph (2 * s)).Dart := Finset.univ.image ep
      have hE_col : ∀ e ∈ E, col e.fst = false := fun e he ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he; simp [col, ep]
      have hE_disj := hE_disj_of ep fun k₁ k₂ hk ↦ by
        rw [Finset.disjoint_left]; intro w hw₁ hw₂
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ep] at hw₁ hw₂; omega
      have hcov : ∀ w : Fin (2 * s), (∃ e ∈ E, w = e.fst ∨ w = e.snd) ∨ w ∈ (∅ : Finset _) :=
        fun w ↦ Or.inl ⟨ep ⟨w.val / 2, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
          by by_cases hp : w.val % 2 = 0 <;>
               [left; right] <;> apply Fin.ext <;> dsimp [ep] <;> omega⟩
      let T₀ := E.attach.biUnion fun e ↦
        edgeHalfFaces col ρ lf hdisj hexact e.1 (hE_col e.1 e.2) cG false
      let T₁ := E.attach.biUnion fun e ↦
        edgeHalfFaces col ρ lf hdisj hexact e.1 (hE_col e.1 e.2) cG true
      have hT₀ : VertexExactFaces (G □ pathGraph (2 * s)) ρ' T₀ := by
        simpa [T₀, ρ'] using vertexExactFaces_biUnion_edgeHalf_copyUntouched col
          hquad.isGraphRotation hcol lf hsymm hdisj hexact E hE_col hE_disj cG (fun _ ↦ false) ∅
          (fun _ _ ↦ ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (fun _ ↦ S₀)
          (fun _ h ↦ (Finset.notMem_empty _ h).elim)
          (fun _ h ↦ (Finset.notMem_empty _ h).elim) hcov
      have hT₁ : VertexExactFaces (G □ pathGraph (2 * s)) ρ' T₁ := by
        simpa [T₁, ρ'] using vertexExactFaces_biUnion_edgeHalf_copyUntouched col
          hquad.isGraphRotation hcol lf hsymm hdisj hexact E hE_col hE_disj cG (fun _ ↦ true) ∅
          (fun _ _ ↦ ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (fun _ ↦ S₀)
          (fun _ h ↦ (Finset.notMem_empty _ h).elim)
          (fun _ h ↦ (Finset.notMem_empty _ h).elim) hcov
      have hT01 : Disjoint T₀ T₁ := by
        rw [Finset.disjoint_biUnion_left]; intro e₁ _; rw [Finset.disjoint_biUnion_right]
        intro e₂ _; by_cases heq : e₁.1 = e₂.1
        · obtain rfl : e₁ = e₂ := Subtype.ext heq
          exact disjoint_edgeHalfFaces_false_true col hquad.isGraphRotation hcol lf hsymm hdisj
            hexact (hE_col e₁.1 e₁.2) cG
        · exact disjoint_edgeHalfFaces_of_ne col hquad.isGraphRotation hcol lf hsymm hdisj hexact
            (hE_col e₁.1 e₁.2) (hE_col e₂.1 e₂.2) heq cG false true
      have hdisj_T2 : ∀ b, Disjoint (E.attach.biUnion fun e ↦
          edgeHalfFaces col ρ lf hdisj hexact e.1 (hE_col e.1 e.2) cG b) T₂ := fun b ↦ by
        rw [Finset.disjoint_biUnion_left]; intro e _; rw [Finset.disjoint_biUnion_right]; intro w _
        exact disjoint_edgeHalfFaces_copyUntouchedFaces col hquad.isGraphRotation hcol lf hsymm
          hdisj hexact (hE_col e.1 e.2) cG b (hS₂_disj w)
      exact ⟨ρ', hquad', T₀, T₁, T₂, hT₀, hT₁, hT₂, hT01, hdisj_T2 false, hdisj_T2 true⟩
    · have hs : 1 ≤ s := by omega
      let eEv : Fin s → (pathGraph (2 * s + 1)).Dart := fun k ↦
        ⟨(⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩), pathGraph_adj.mpr (Or.inl rfl)⟩
      let eOd : Fin s → (pathGraph (2 * s + 1)).Dart := fun k ↦
        ⟨(⟨2 * k.val + 2, by omega⟩, ⟨2 * k.val + 1, by omega⟩), pathGraph_adj.mpr (Or.inr rfl)⟩
      let E₀ := Finset.univ.image eEv; let E₁ := Finset.univ.image eOd
      let w₀ : Fin (2 * s + 1) := ⟨2 * s, by omega⟩; let w₁ : Fin (2 * s + 1) := ⟨0, by omega⟩
      have hE₀_col : ∀ e ∈ E₀, col e.fst = false := fun e he ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he; simp [col, eEv]
      have hE₁_col : ∀ e ∈ E₁, col e.fst = false := fun e he ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he; simp [col, eOd]
      have hE₀_disj := hE_disj_of eEv fun k₁ k₂ hk ↦ by
        rw [Finset.disjoint_left]; intro w hw₁ hw₂
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, eEv] at hw₁ hw₂; omega
      have hE₁_disj := hE_disj_of eOd fun k₁ k₂ hk ↦ by
        rw [Finset.disjoint_left]; intro w hw₁ hw₂
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, eOd] at hw₁ hw₂; omega
      have hEW₀ : ∀ e ∈ E₀, e.fst ∉ ({w₀} : Finset _) ∧ e.snd ∉ ({w₀} : Finset _) :=
        fun e he ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
          simp only [Finset.mem_singleton, Fin.ext_iff, eEv, w₀]; constructor <;> omega
      have hEW₁ : ∀ e ∈ E₁, e.fst ∉ ({w₁} : Finset _) ∧ e.snd ∉ ({w₁} : Finset _) :=
        fun e he ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
          simp only [Finset.mem_singleton, Fin.ext_iff, eOd, w₁]; constructor <;> omega
      have hS₀_disj : ∀ e : (pathGraph (2 * s + 1)).Dart, e.fst = w₀ → Disjoint S₀ (lf e) :=
        fun e he ↦ by
          have hadj := pathGraph_adj.mp e.adj; have := e.snd.isLt
          have hpar : (min e.fst.val e.snd.val) % 2 ≠ 0 := by
            rw [he] at hadj ⊢; dsimp only [w₀] at hadj ⊢; omega
          simp only [lf, hpar, ↓reduceIte]; exact h01
      have hS₁_disj : ∀ e : (pathGraph (2 * s + 1)).Dart, e.fst = w₁ → Disjoint S₁ (lf e) :=
        fun e he ↦ by
          have hpar : (min e.fst.val e.snd.val) % 2 = 0 := by rw [he]; simp [w₁]
          simp only [lf, hpar, ↓reduceIte]; exact h01.symm
      have hcov₀ : ∀ w : Fin (2 * s + 1),
          (∃ e ∈ E₀, w = e.fst ∨ w = e.snd) ∨ w ∈ ({w₀} : Finset _) := fun w ↦ by
        by_cases hw : w.val = 2 * s
        · exact Or.inr (Finset.mem_singleton.mpr (Fin.ext hw))
        · exact Or.inl ⟨eEv ⟨w.val / 2, by omega⟩,
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            by by_cases hp : w.val % 2 = 0 <;>
                 [left; right] <;> apply Fin.ext <;> dsimp [eEv] <;> omega⟩
      have hcov₁ : ∀ w : Fin (2 * s + 1),
          (∃ e ∈ E₁, w = e.fst ∨ w = e.snd) ∨ w ∈ ({w₁} : Finset _) := fun w ↦ by
        by_cases hw : w.val = 0
        · exact Or.inr (Finset.mem_singleton.mpr (Fin.ext hw))
        · exact Or.inl ⟨eOd ⟨(w.val - 1) / 2, by omega⟩,
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            by by_cases hp : w.val % 2 = 0 <;>
                 [left; right] <;> apply Fin.ext <;> dsimp [eOd] <;> omega⟩
      let facesE₀ := E₀.attach.biUnion fun e ↦
        edgeHalfFaces col ρ lf hdisj hexact e.1 (hE₀_col e.1 e.2) cG false
      let facesW₀ := ({w₀} : Finset _).biUnion fun w ↦
        copyUntouchedFaces col ρ lf hdisj hexact w S₀
      let facesE₁ := E₁.attach.biUnion fun e ↦
        edgeHalfFaces col ρ lf hdisj hexact e.1 (hE₁_col e.1 e.2) cG false
      let facesW₁ := ({w₁} : Finset _).biUnion fun w ↦
        copyUntouchedFaces col ρ lf hdisj hexact w S₁
      have hT₀ : VertexExactFaces (G □ pathGraph (2 * s + 1)) ρ' (facesE₀ ∪ facesW₀) :=
        vertexExactFaces_biUnion_edgeHalf_copyUntouched col hquad.isGraphRotation hcol lf hsymm
          hdisj hexact E₀ hE₀_col hE₀_disj cG (fun _ ↦ false) {w₀} hEW₀ (fun _ ↦ S₀)
          (fun _ _ ↦ hS₀) (fun w hw e he ↦ by
            rw [Finset.mem_singleton.mp hw] at he; exact hS₀_disj e he) hcov₀
      have hT₁ : VertexExactFaces (G □ pathGraph (2 * s + 1)) ρ' (facesE₁ ∪ facesW₁) :=
        vertexExactFaces_biUnion_edgeHalf_copyUntouched col hquad.isGraphRotation hcol lf hsymm
          hdisj hexact E₁ hE₁_col hE₁_disj cG (fun _ ↦ false) {w₁} hEW₁ (fun _ ↦ S₁)
          (fun _ _ ↦ hS₁) (fun w hw e he ↦ by
            rw [Finset.mem_singleton.mp hw] at he; exact hS₁_disj e he) hcov₁
      have hT01 : Disjoint (facesE₀ ∪ facesW₀) (facesE₁ ∪ facesW₁) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [Finset.disjoint_biUnion_left]; intro e₀ _; rw [Finset.disjoint_biUnion_right]
          intro e₁ _
          have hne : e₀.1 ≠ e₁.1 := fun heq ↦ by
            obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp e₀.2
            obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp e₁.2
            have hf := congrArg (fun e : (pathGraph (2 * s + 1)).Dart ↦ e.fst.val)
              (hk₀.trans (heq.trans hk₁.symm))
            have hs' := congrArg (fun e : (pathGraph (2 * s + 1)).Dart ↦ e.snd.val)
              (hk₀.trans (heq.trans hk₁.symm))
            dsimp only [eEv, eOd] at hf hs'; omega
          exact disjoint_edgeHalfFaces_of_ne col hquad.isGraphRotation hcol lf hsymm hdisj hexact
            (hE₀_col e₀.1 e₀.2) (hE₁_col e₁.1 e₁.2) hne cG false false
        · rw [Finset.disjoint_biUnion_left]; intro e₀ _; rw [Finset.disjoint_biUnion_right]
          intro w hw; rw [Finset.mem_singleton.mp hw]
          exact disjoint_edgeHalfFaces_copyUntouchedFaces col hquad.isGraphRotation hcol lf hsymm
            hdisj hexact (hE₀_col e₀.1 e₀.2) cG false hS₁_disj
        · rw [Finset.disjoint_biUnion_left]; intro w hw; rw [Finset.disjoint_biUnion_right]
          intro e₁ _; rw [Finset.mem_singleton.mp hw]
          exact (disjoint_edgeHalfFaces_copyUntouchedFaces col hquad.isGraphRotation hcol lf hsymm
            hdisj hexact (hE₁_col e₁.1 e₁.2) cG false hS₀_disj).symm
        · rw [Finset.disjoint_biUnion_left]; intro w hw; rw [Finset.disjoint_biUnion_right]
          intro w' hw'; rw [Finset.mem_singleton.mp hw, Finset.mem_singleton.mp hw']
          exact disjoint_copyUntouchedFaces_of_ne col ρ lf hdisj hexact
            (fun h ↦ by have := congrArg Fin.val h; dsimp [w₀, w₁] at this; omega) hS₀_disj
      have hdisj_T2 : ∀ (E' : Finset (pathGraph (2 * s + 1)).Dart)
          (hE' : ∀ e ∈ E', col e.fst = false) (w' : Fin (2 * s + 1))
          (S' : Finset (RotationFace G ρ))
          (hS' : ∀ e : (pathGraph (2 * s + 1)).Dart, e.fst = w' → Disjoint S' (lf e))
          (hS'2 : Disjoint S' S₂),
          Disjoint ((E'.attach.biUnion fun e ↦
              edgeHalfFaces col ρ lf hdisj hexact e.1 (hE' e.1 e.2) cG false) ∪
            ({w'} : Finset _).biUnion fun w ↦
              copyUntouchedFaces col ρ lf hdisj hexact w S') T₂ := by
        intro E' hE' w' S' hS' hS'2
        rw [Finset.disjoint_union_left]; constructor
        · rw [Finset.disjoint_biUnion_left]; intro e _; rw [Finset.disjoint_biUnion_right]
          intro w _; exact disjoint_edgeHalfFaces_copyUntouchedFaces col hquad.isGraphRotation hcol
            lf hsymm hdisj hexact (hE' e.1 e.2) cG false (hS₂_disj w)
        · rw [Finset.disjoint_biUnion_left]; intro w hw; rw [Finset.disjoint_biUnion_right]
          intro w₂ _; rw [Finset.mem_singleton.mp hw]
          by_cases hww : w' = w₂
          · subst hww; exact disjoint_copyUntouchedFaces_same_w col lf hdisj hexact hS' hS'2
          · exact disjoint_copyUntouchedFaces_of_ne col ρ lf hdisj hexact hww hS'
      exact ⟨ρ', hquad', facesE₀ ∪ facesW₀, facesE₁ ∪ facesW₁, T₂, hT₀, hT₁, hT₂,
        hT01, hdisj_T2 E₀ hE₀_col w₀ S₀ hS₀_disj h02, hdisj_T2 E₁ hE₁_col w₁ S₁ hS₁_disj h12⟩

end PathFactorStep

/-! ### 3. White's Repeated Path Formula and Hypercube Genus -/

section WhitePathsAndHypercube

private def tripleIsoFun {m : Fin 3 → ℕ} {a₁ a₂ a₃ : ℕ}
    (ha₁ : m 0 = 2 * a₁) (ha₂ : m 1 = 2 * a₂) (ha₃ : m 2 = 2 * a₃)
    (p : (Fin (2 * a₁) × Fin (2 * a₂)) × Fin (2 * a₃)) (k : Fin 3) : Fin (m k) :=
  if h0 : k = 0 then ⟨p.1.1.val, by subst h0; rw [ha₁]; exact p.1.1.isLt⟩
  else if h1 : k = 1 then ⟨p.1.2.val, by subst h1; rw [ha₂]; exact p.1.2.isLt⟩
  else ⟨p.2.val, by
    have h2 : k = 2 := by fin_cases k <;> simp_all
    subst h2; rw [ha₃]; exact p.2.isLt⟩

private def tripleEvenPathIsoRepPath3 {m : Fin 3 → ℕ} {a₁ a₂ a₃ : ℕ}
    (ha₁ : m 0 = 2 * a₁) (ha₂ : m 1 = 2 * a₂) (ha₃ : m 2 = 2 * a₃) :
    ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)) ≃g repPath 3 m where
  toFun := tripleIsoFun ha₁ ha₂ ha₃
  invFun f := ((⟨(f 0).val, ha₁ ▸ (f 0).isLt⟩, ⟨(f 1).val, ha₂ ▸ (f 1).isLt⟩),
    ⟨(f 2).val, ha₃ ▸ (f 2).isLt⟩)
  left_inv _ := Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) (Fin.ext rfl)
  right_inv f := funext fun k ↦ by fin_cases k <;> simp [tripleIsoFun]
  map_rel_iff' {p q} := by
    rw [boxProd_adj, boxProd_adj, repPath_adj]; constructor
    · rintro ⟨k, hadj, heq⟩
      fin_cases k
      · exact Or.inl ⟨Or.inl ⟨by simpa [tripleIsoFun, pathGraph_adj] using hadj,
          Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val (heq 1 (by decide)))⟩,
          Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val (heq 2 (by decide)))⟩
      · exact Or.inl ⟨Or.inr ⟨by simpa [tripleIsoFun, pathGraph_adj] using hadj,
          Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val (heq 0 (by decide)))⟩,
          Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val (heq 2 (by decide)))⟩
      · exact Or.inr ⟨by simpa [tripleIsoFun, pathGraph_adj] using hadj, Prod.ext
          (Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val (heq 0 (by decide))))
          (Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val (heq 1 (by decide))))⟩
    · rintro (⟨⟨h1, h2⟩ | ⟨h2, h1⟩, h3⟩ | ⟨h3, h12⟩)
      · refine ⟨0, by simpa [tripleIsoFun, pathGraph_adj] using h1, fun k hk ↦ ?_⟩
        fin_cases k
        · exact (hk rfl).elim
        · exact Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val h2)
        · exact Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val h3)
      · refine ⟨1, by simpa [tripleIsoFun, pathGraph_adj] using h2, fun k hk ↦ ?_⟩
        fin_cases k
        · exact Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val h1)
        · exact (hk rfl).elim
        · exact Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val h3)
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h12
        refine ⟨2, by simpa [tripleIsoFun, pathGraph_adj] using h3, fun k hk ↦ ?_⟩
        fin_cases k
        · exact Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val h1)
        · exact Fin.ext (by simpa [tripleIsoFun] using congrArg Fin.val h2)
        · exact (hk rfl).elim

private lemma exists_quad_three_repPath_aux (d : ℕ) (m : Fin (d + 3) → ℕ)
    (hm : ∀ k : Fin (d + 3), 1 ≤ m k)
    (h0 : Even (m ⟨0, by omega⟩)) (h1 : Even (m ⟨1, by omega⟩))
    (h2 : Even (m ⟨2, by omega⟩)) [DecidableRel (repPath (d + 3) m).Adj] :
    ∃ ρ : Perm (repPath (d + 3) m).Dart,
      IsQuadRotation (repPath (d + 3) m) ρ ∧
      ∃ S₀ S₁ S₂ : Finset (RotationFace (repPath (d + 3) m) ρ),
        VertexExactFaces (repPath (d + 3) m) ρ S₀ ∧
        VertexExactFaces (repPath (d + 3) m) ρ S₁ ∧
        VertexExactFaces (repPath (d + 3) m) ρ S₂ ∧
        Disjoint S₀ S₁ ∧ Disjoint S₀ S₂ ∧ Disjoint S₁ S₂ := by
  induction d with
  | zero =>
    obtain ⟨a₁, ha₁⟩ := even_iff_two_dvd.mp h0
    obtain ⟨a₂, ha₂⟩ := even_iff_two_dvd.mp h1
    obtain ⟨a₃, ha₃⟩ := even_iff_two_dvd.mp h2
    have hpos1 : 1 ≤ a₁ := by have := hm ⟨0, by omega⟩; omega
    have hpos2 : 1 ≤ a₂ := by have := hm ⟨1, by omega⟩; omega
    have hpos3 : 1 ≤ a₃ := by have := hm ⟨2, by omega⟩; omega
    let _ : DecidableRel ((pathGraph (2 * a₁) □ pathGraph (2 * a₂)) □ pathGraph (2 * a₃)).Adj :=
      Classical.decRel _
    obtain ⟨ρ₀, hquad₀, S₀, S₁, S₂, hS₀, hS₁, hS₂, h01, h02, h12⟩ :=
      exists_isQuadRotation_three_vertexExact_tripleEvenPath a₁ a₂ a₃ hpos1 hpos2 hpos3
    let e := tripleEvenPathIsoRepPath3 ha₁ ha₂ ha₃
    exact ⟨(isoDartEquiv e).permCongr ρ₀, isQuadRotation_iso e hquad₀,
      S₀.image (isoFaceEquiv e ρ₀), S₁.image (isoFaceEquiv e ρ₀), S₂.image (isoFaceEquiv e ρ₀),
      hS₀.iso e, hS₁.iso e, hS₂.iso e,
      (Finset.disjoint_image (isoFaceEquiv e ρ₀).injective).mpr h01,
      (Finset.disjoint_image (isoFaceEquiv e ρ₀).injective).mpr h02,
      (Finset.disjoint_image (isoFaceEquiv e ρ₀).injective).mpr h12⟩
  | succ k ih =>
    obtain ⟨ρ₁, hquad₁, S₀, S₁, S₂, hS₀, hS₁, hS₂, h01, h02, h12⟩ := ih (Fin.init m)
      (fun i ↦ hm i.castSucc) h0 h1 h2
    obtain ⟨cG⟩ := isBipartite_repPath (k + 3) (Fin.init m)
    let _ : DecidableRel (repPath (k + 3) (Fin.init m) □ pathGraph (m (Fin.last (k + 3)))).Adj :=
      Classical.decRel _
    obtain ⟨ρ₂, hquad₂, T₀, T₁, T₂, hT₀, hT₁, hT₂, hT01, hT02, hT12⟩ :=
      exists_isQuadRotation_three_vertexExact_box_pathGraph cG hquad₁ hS₀ hS₁ hS₂ h01 h02 h12
        (hm (Fin.last (k + 3)))
    let e := (repPathSuccIso (k + 3) m).symm
    exact ⟨(isoDartEquiv e).permCongr ρ₂, isQuadRotation_iso e hquad₂,
      T₀.image (isoFaceEquiv e ρ₂), T₁.image (isoFaceEquiv e ρ₂), T₂.image (isoFaceEquiv e ρ₂),
      hT₀.iso e, hT₁.iso e, hT₂.iso e,
      (Finset.disjoint_image (isoFaceEquiv e ρ₂).injective).mpr hT01,
      (Finset.disjoint_image (isoFaceEquiv e ρ₂).injective).mpr hT02,
      (Finset.disjoint_image (isoFaceEquiv e ρ₂).injective).mpr hT12⟩

/-- Every repeated Cartesian product of paths $\Box_{\alpha=1}^j P_{m_\alpha}$ with $j \ge 3$,
$m_\alpha \ge 1$, and $m_1, m_2, m_3$ even admits a quadrilateral 2-cell embedding. -/
theorem hasQuadEmbedding_repPath {j : ℕ} (hj : 3 ≤ j) (m : Fin j → ℕ)
    (hm_pos : ∀ k : Fin j, 1 ≤ m k)
    (h0 : Even (m ⟨0, by omega⟩)) (h1 : Even (m ⟨1, by omega⟩))
    (h2 : Even (m ⟨2, by omega⟩)) [DecidableRel (repPath j m).Adj] :
    HasQuadEmbedding (repPath j m) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 3 := ⟨j - 3, by omega⟩
  obtain ⟨ρ, hquad, _⟩ := exists_quad_three_repPath_aux d m hm_pos h0 h1 h2
  have hm0 : 2 ≤ m ⟨0, by omega⟩ := by
    obtain ⟨a, ha⟩ := even_iff_two_dvd.mp h0; have := hm_pos ⟨0, by omega⟩; omega
  let x₀ : ∀ k : Fin (d + 3), Fin (m k) := fun k ↦ ⟨0, hm_pos k⟩
  let y₀ : ∀ k : Fin (d + 3), Fin (m k) :=
    fun k ↦ if hk : k = ⟨0, by omega⟩ then ⟨1, by subst hk; exact hm0⟩ else ⟨0, hm_pos k⟩
  have hadj : (repPath (d + 3) m).Adj x₀ y₀ := by
    rw [repPath_adj]
    refine ⟨⟨0, by omega⟩, ?_, fun k hk ↦ by
      dsimp only [x₀, y₀]; split_ifs <;> [exact (hk ‹_›).elim; rfl]⟩
    rw [pathGraph_adj]; simp [x₀, y₀]
  exact ⟨connected_repPath hm_pos, ⟨⟨(x₀, y₀), hadj⟩⟩, ρ, hquad⟩

/-- For $j \ge 3$, $m_\alpha \ge 1$ for all $\alpha$, and $m_1, m_2, m_3$ even, the repeated
Cartesian product of paths $H_j = \Box_{\alpha=1}^j P_{m_\alpha}$ has orientable genus
$1 + \frac{1}{4}\left(\prod_{k=1}^j m_k\right)\left(j - 2 - \sum_{k=1}^j \frac{1}{m_k}\right)$. -/
theorem graphGenus_repPath {j : ℕ} (hj : 3 ≤ j) (m : Fin j → ℕ)
    (hm_pos : ∀ k : Fin j, 1 ≤ m k)
    (h0 : Even (m ⟨0, by omega⟩)) (h1 : Even (m ⟨1, by omega⟩))
    (h2 : Even (m ⟨2, by omega⟩)) :
    ((repPath j m).graphGenus : ℚ) =
      1 + (1 / 4 : ℚ) * (∏ k : Fin j, (m k : ℚ)) *
        ((j : ℚ) - 2 - ∑ k : Fin j, (1 : ℚ) / (m k : ℚ)) := by
  classical
  have hquad := hasQuadEmbedding_repPath hj m hm_pos h0 h1 h2
  have hgen := (graphGenus_eq_of_hasQuadEmbedding (isBipartite_repPath j m) hquad).2
  rw [hgen, card_edgeFinset_repPath_rat j m hm_pos, card_vert_repPath]
  push_cast
  ring

/-- Every repeated Cartesian product of even-order paths $\Box_{\alpha=1}^j P_{2m_\alpha}$ with
$j \ge 3$ and $m_\alpha \ge 1$ admits a quadrilateral 2-cell embedding. -/
theorem hasQuadEmbedding_repEvenPath {j : ℕ} (hj : 3 ≤ j) (m : Fin j → ℕ)
    (hm_pos : ∀ k : Fin j, 1 ≤ m k) [DecidableRel (repEvenPath j m).Adj] :
    HasQuadEmbedding (repEvenPath j m) := by
  convert hasQuadEmbedding_repPath hj (fun k ↦ 2 * m k)
    (fun k ↦ by have := hm_pos k; omega)
    (even_two_mul _) (even_two_mul _) (even_two_mul _)
  exact repEvenPath_def j m

/-- For $j \ge 3$ and $m_\alpha \ge 1$ for all $\alpha$, the repeated Cartesian product of
even-order paths $\Box_{\alpha=1}^j P_{2m_\alpha}$ has orientable genus
$1 + 2^{j-3}\left(\prod_{k=1}^j m_k\right)\left(2j - 4 - \sum_{k=1}^j \frac{1}{m_k}\right)$. -/
theorem graphGenus_repEvenPath {j : ℕ} (hj : 3 ≤ j) (m : Fin j → ℕ)
    (hm_pos : ∀ k : Fin j, 1 ≤ m k) :
    ((repEvenPath j m).graphGenus : ℚ) =
      1 + (2 : ℚ) ^ (j - 3) * (∏ k : Fin j, (m k : ℚ)) *
        (2 * (j : ℚ) - 4 - ∑ k : Fin j, (1 : ℚ) / (m k : ℚ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 3 := ⟨j - 3, by omega⟩
  have h := graphGenus_repPath hj (fun k ↦ 2 * m k)
    (fun k ↦ by have := hm_pos k; omega)
    (even_two_mul _) (even_two_mul _) (even_two_mul _)
  rw [repEvenPath_def, h]
  simp only [add_tsub_cancel_right]
  push_cast
  have hprod : (∏ k : Fin (d + 3), (2 : ℚ) * (m k : ℚ)) =
      (2 : ℚ) ^ d * 8 * ∏ k : Fin (d + 3), (m k : ℚ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_add]
    norm_num
  have hsum : (∑ k : Fin (d + 3), (1 : ℚ) / (2 * (m k : ℚ))) =
      (1 / 2 : ℚ) * ∑ k : Fin (d + 3), (1 : ℚ) / (m k : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod, hsum]
  ring

/-- The $n$-dimensional hypercube graph $Q_n = \Box_{\alpha=1}^n P_2$. -/
@[expose] def hypercube (n : ℕ) : SimpleGraph (Fin n → Fin 2) :=
  repPath n fun _ ↦ 2

/-- Definitional unfolding of `hypercube`. -/
theorem hypercube_def (n : ℕ) : hypercube n = repPath n (fun _ ↦ 2) := rfl

/-- Adjacency characterization for `hypercube n`. -/
@[simp] theorem hypercube_adj {n : ℕ} {x y : Fin n → Fin 2} :
    (hypercube n).Adj x y ↔
      ∃ α : Fin n, (pathGraph 2).Adj (x α) (y α) ∧ ∀ β : Fin n, β ≠ α → x β = y β :=
  Iff.rfl

/-- Decidable adjacency instance for `hypercube n`. -/
instance instDecidableRelHypercubeAdj (n : ℕ) : DecidableRel (hypercube n).Adj :=
  instDecidableRelRepPathAdj n fun _ ↦ 2

/-- Every hypercube `hypercube n` is bipartite. -/
theorem isBipartite_hypercube (n : ℕ) : (hypercube n).IsBipartite :=
  isBipartite_repPath n fun _ ↦ 2

/-- Every hypercube `hypercube n` is connected. -/
theorem connected_hypercube (n : ℕ) : (hypercube n).Connected :=
  connected_repPath fun _ ↦ by omega

/-- Graph isomorphism identifying the $1$-cube `repCube n 1` with the hypercube `hypercube n`. -/
def repCubeOneIsoHypercube (n : ℕ) : repCube n 1 ≃g hypercube n where
  toFun x α := match x α with | Sum.inl _ => 0 | Sum.inr _ => 1
  invFun y α := if y α = 0 then Sum.inl 0 else Sum.inr 0
  left_inv x := funext fun α ↦ by rcases hx : x α with i | j <;> simp [hx, Fin.eq_zero]
  right_inv y := funext fun α ↦ by
    by_cases h : y α = 0
    · simp [h]
    · simp only [h, ↓reduceIte]; exact Fin.ext (by omega)
  map_rel_iff' {x y} := by
    simp only [repCube_adj, hypercube_adj, completeBipartiteGraph_adj]
    refine exists_congr fun α ↦ and_congr ?_ (forall₂_congr fun β _ ↦ ?_)
    · rcases hx : x α with i | i <;> rcases hy : y α with j | j <;>
        simp [hx, hy, pathGraph_adj, Fin.eq_zero]
    · rcases hx : x β with i | i <;> rcases hy : y β with j | j <;> simp [hx, hy, Fin.eq_zero]

private def hypercubeTwoIsoCycle4 : hypercube 2 ≃g cycleGraph 4 where
  toFun x := match x 0, x 1 with
    | 0, 0 => 0 | 1, 0 => 1 | 1, 1 => 2 | 0, 1 => 3
  invFun i k := match i, k with
    | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 0
    | 2, 0 => 1 | 2, 1 => 1 | 3, 0 => 0 | 3, 1 => 1
  left_inv x := funext fun k ↦ by
    have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1 <;>
      fin_cases k <;> simp [h0, h1]
  right_inv i := by fin_cases i <;> decide
  map_rel_iff' {x y} := by
    have h4 : ∀ a b : Fin 2 → Fin 2, (hypercube 2).Adj a b ↔
        (cycleGraph 4).Adj
          (match a 0, a 1 with | 0, 0 => 0 | 1, 0 => 1 | 1, 1 => 2 | 0, 1 => 3)
          (match b 0, b 1 with | 0, 0 => 0 | 1, 0 => 1 | 1, 1 => 2 | 0, 1 => 3) := by
      decide
    exact (h4 x y).symm

private def c4Step (d : (cycleGraph 4).Dart) : (cycleGraph 4).Dart :=
  ⟨(d.fst, 2 * d.fst - d.snd), by rcases d with ⟨⟨u, v⟩, h⟩; revert u v h; decide⟩

private def c4Rot : Perm (cycleGraph 4).Dart where
  toFun := c4Step
  invFun := c4Step
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, _⟩; apply Dart.ext _ _; refine Prod.ext rfl ?_
    dsimp [c4Step]; revert u v; decide
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, _⟩; apply Dart.ext _ _; refine Prod.ext rfl ?_
    dsimp [c4Step]; revert u v; decide

private lemma isQuadRotation_c4Rot : IsQuadRotation (cycleGraph 4) c4Rot := by
  have hrot : IsGraphRotation (cycleGraph 4) c4Rot := by
    intro d₁ d₂; constructor
    · rintro ⟨k, rfl⟩
      induction k using Int.induction_on with
      | zero => rfl
      | succ _ ih => rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply]; exact ih
      | pred _ ih =>
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]; exact ih
    · intro hfst
      rcases d₁ with ⟨⟨u₁, v₁⟩, h1⟩; rcases d₂ with ⟨⟨u₂, v₂⟩, h2⟩
      obtain rfl : u₁ = u₂ := hfst
      have hcases : ∀ u a b : Fin 4,
          (cycleGraph 4).Adj u a → (cycleGraph 4).Adj u b → b = a ∨ b = 2 * u - a := by decide
      rcases hcases u₁ v₁ v₂ h1 h2 with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, by rw [zpow_one]; rfl⟩
  refine ⟨hrot, fun f ↦ ?_⟩
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective (cycleGraph 4) c4Rot f
  rcases d with ⟨⟨u, v⟩, hadj⟩
  let φ := rotationFacePerm (cycleGraph 4) c4Rot
  have hstep : ∀ (a b : Fin 4) (h : (cycleGraph 4).Adj a b),
      (φ ⟨(a, b), h⟩).toProd = (b, 2 * b - a) := fun a b h ↦ rfl
  have h4 : ∀ (a b : Fin 4), (cycleGraph 4).Adj a b →
      let p₀ := (a, b); let p₁ := (p₀.2, 2 * p₀.2 - p₀.1)
      let p₂ := (p₁.2, 2 * p₁.2 - p₁.1); let p₃ := (p₂.2, 2 * p₂.2 - p₂.1)
      (p₃.2, 2 * p₃.2 - p₃.1) = p₀ ∧ p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₀ ≠ p₃ ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by decide
  obtain ⟨h30p, h01, h02, h03, h12, h13, h23⟩ := h4 u v hadj
  let q₀ : (cycleGraph 4).Dart := ⟨(u, v), hadj⟩
  let q₁ := φ q₀; let q₂ := φ q₁; let q₃ := φ q₂
  have hp1 : q₁.toProd = (v, 2 * v - u) := hstep u v hadj
  have hp2 : q₂.toProd = (q₁.snd, 2 * q₁.snd - q₁.fst) := hstep q₁.fst q₁.snd q₁.adj
  have hp3 : q₃.toProd = (q₂.snd, 2 * q₂.snd - q₂.fst) := hstep q₂.fst q₂.snd q₂.adj
  have hp4 : (φ q₃).toProd = (q₃.snd, 2 * q₃.snd - q₃.fst) := hstep q₃.fst q₃.snd q₃.adj
  have hq01 : q₀ ≠ q₁ := fun h ↦ h01 (by simpa [q₀, hp1] using congrArg Dart.toProd h)
  have hq02 : q₀ ≠ q₂ := fun h ↦ h02 (by simpa [q₀, hp2, hp1] using congrArg Dart.toProd h)
  have hq03 : q₀ ≠ q₃ := fun h ↦ h03 (by simpa [q₀, hp3, hp2, hp1] using congrArg Dart.toProd h)
  have hq12 : q₁ ≠ q₂ := fun h ↦ h12 (by simpa [hp1, hp2] using congrArg Dart.toProd h)
  have hq13 : q₁ ≠ q₃ := fun h ↦ h13 (by simpa [hp1, hp3, hp2] using congrArg Dart.toProd h)
  have hq23 : q₂ ≠ q₃ := fun h ↦ h23 (by simpa [hp2, hp3, hp1] using congrArg Dart.toProd h)
  have h30 : φ q₃ = q₀ := Dart.ext _ _ (by simpa [q₀, hp4, hp3, hp2, hp1] using h30p)
  exact (rotationFaceDarts_eq_of_four_cycle rfl rfl rfl h30
    hq01 hq02 hq03 hq12 hq13 hq23).2

/-- Every hypercube $Q_n$ with $n \ge 2$ admits a quadrilateral 2-cell embedding. -/
theorem hasQuadEmbedding_hypercube {n : ℕ} (hn : 2 ≤ n) : HasQuadEmbedding (hypercube n) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · let e : cycleGraph 4 ≃g hypercube 2 := hypercubeTwoIsoCycle4.symm
    have hd : Nonempty (hypercube 2).Dart :=
      ⟨⟨(fun _ ↦ 0, fun k ↦ if k = 0 then 1 else 0), by
        rw [hypercube_adj]; exact ⟨0, by decide, fun k hk ↦ by simp [hk]⟩⟩⟩
    exact ⟨connected_hypercube 2, hd, (isoDartEquiv e).permCongr c4Rot,
      isQuadRotation_iso e isQuadRotation_c4Rot⟩
  · exact hasQuadEmbedding_repPath hn3 (fun _ ↦ 2) (fun _ ↦ by omega)
      even_two even_two even_two

/-- Every hypercube $Q_n$ with $n \ge 2$ has orientable genus
$1 + 2^{n - 3} (n - 4)$ in $\mathbb{Q}$. -/
theorem graphGenus_hypercube {n : ℕ} (hn : 2 ≤ n) :
    ((hypercube n).graphGenus : ℚ) = 1 + (2 : ℚ) ^ ((n : ℤ) - 3) * ((n : ℚ) - 4) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hgen : (hypercube 2).graphGenus = 0 := by
      rw [hypercubeTwoIsoCycle4.graphGenus_eq, graphGenus_cycleGraph]
    rw [hgen]; norm_num
  · have h := graphGenus_repPath hn3 (fun _ ↦ 2) (fun _ ↦ by omega) even_two even_two even_two
    rw [← hypercube_def] at h
    rw [h]
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hpow : (1 / 4 : ℚ) * (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ ((n : ℤ) - 3) := by
      rw [← zpow_natCast (2 : ℚ) n,
        show (n : ℤ) = 3 + ((n : ℤ) - 3) by ring, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      norm_num; ring
    push_cast; rw [hpow]; ring

/-- For $n = 2$, the hypercube $Q_2$ has orientable genus $0$. -/
theorem graphGenus_hypercube_two : (hypercube 2).graphGenus = 0 := by
  have h := graphGenus_hypercube (by omega : 2 ≤ 2)
  norm_num at h; exact_mod_cast h

/-- For $n = 3$, the hypercube $Q_3$ has orientable genus $0$. -/
theorem graphGenus_hypercube_three : (hypercube 3).graphGenus = 0 := by
  have h := graphGenus_hypercube (by omega : 2 ≤ 3)
  norm_num at h; exact_mod_cast h

/-- For $n \ge 4$, the hypercube $Q_n$ has orientable genus $1 + 2^{n - 3} (n - 4)$ in
$\mathbb{N}$. -/
theorem graphGenus_hypercube_nat {n : ℕ} (hn : 4 ≤ n) :
    (hypercube n).graphGenus = 1 + 2 ^ (n - 3) * (n - 4) := by
  have hq := graphGenus_hypercube (by omega : 2 ≤ n)
  have hcast : ((1 + 2 ^ (n - 3) * (n - 4) : ℕ) : ℚ) =
      1 + (2 : ℚ) ^ ((n : ℤ) - 3) * ((n : ℚ) - 4) := by
    push_cast
    rw [← zpow_natCast (2 : ℚ) (n - 3), Nat.cast_sub (by omega), Nat.cast_sub hn]
    norm_num
  exact_mod_cast hq.trans hcast.symm

/-- Every $1$-cube `repCube n 1` with $n \ge 2$ has orientable genus
$1 + 2^{n - 3} (n - 4)$ in $\mathbb{Q}$. -/
theorem graphGenus_repCube_one {n : ℕ} (hn : 2 ≤ n) :
    ((repCube n 1).graphGenus : ℚ) = 1 + (2 : ℚ) ^ ((n : ℤ) - 3) * ((n : ℚ) - 4) := by
  rw [(repCubeOneIsoHypercube n).graphGenus_eq, graphGenus_hypercube hn]

/-- Graph isomorphism identifying `hypercube n` (`repPath n (fun _ ↦ 2)`) with the canonical
`PaperLib` hypercube graph `SimpleGraph.hypercubeGraph n`. -/
def hypercubeIsoHypercubeGraph (n : ℕ) : hypercube n ≃g hypercubeGraph n where
  toFun x i := decide (x i = 1)
  invFun y i := if y i then 1 else 0
  left_inv x := by
    have h2 : ∀ a : Fin 2, (if decide (a = 1) then (1 : Fin 2) else 0) = a := by decide
    exact funext fun i ↦ h2 (x i)
  right_inv y := by
    have h2 : ∀ b : Bool, decide ((if b then (1 : Fin 2) else 0) = 1) = b := by decide
    exact funext fun i ↦ h2 (y i)
  map_rel_iff' {x y} := by
    simp only [hypercube_adj, hypercubeGraph_adj]
    refine exists_congr fun i ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
    · have h2 : ∀ a b : Fin 2, (pathGraph 2).Adj a b ↔ decide (a = 1) ≠ decide (b = 1) := by decide
      exact (h2 (x i) (y i)).symm
    · have h2 : ∀ a b : Fin 2, decide (a = 1) = decide (b = 1) ↔ a = b := by decide
      exact h2 (x j) (y j)

/-- For `2 ≤ n`, the canonical hypercube graph `SimpleGraph.hypercubeGraph n` has orientable genus
`1 + 2 ^ (n - 3) * (n - 4)` in `ℚ`. -/
theorem graphGenus_hypercubeGraph {n : ℕ} (hn : 2 ≤ n) :
    ((hypercubeGraph n).graphGenus : ℚ) = 1 + (2 : ℚ) ^ ((n : ℤ) - 3) * ((n : ℚ) - 4) := by
  rw [← (hypercubeIsoHypercubeGraph n).graphGenus_eq, graphGenus_hypercube hn]

/-- For `4 ≤ n`, the canonical hypercube graph `SimpleGraph.hypercubeGraph n` has orientable genus
`1 + 2 ^ (n - 3) * (n - 4)` in `ℕ`. -/
theorem graphGenus_hypercubeGraph_nat {n : ℕ} (hn : 4 ≤ n) :
    (hypercubeGraph n).graphGenus = 1 + 2 ^ (n - 3) * (n - 4) := by
  rw [← (hypercubeIsoHypercubeGraph n).graphGenus_eq, graphGenus_hypercube_nat hn]

end WhitePathsAndHypercube

end Papers.arxiv_2405_05368
