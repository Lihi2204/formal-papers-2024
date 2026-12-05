module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Guragain, Ravi Srivastava, "$k$-edge
   geodetic graphs", arXiv:2408.05519, https://arxiv.org/abs/2408.05519. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2408_05519.Defs

/-!
# Edge Geodeticity of Strong Graph Products (`arXiv:2408.05519`)

Formalization of the distance formulas, exact $[\min(p, q)]$-edge geodeticity, and generator
number upper bound for the strong graph product $G \boxtimes H$ from
`main.tex` (lines 175–182).

## Main declarations

* `edist_strongProd_eq_max`, `reachable_strongProd_iff`, `dist_strongProd_eq_max`: exact extended
  and finite graph distance in `G ⊠ H` as the coordinatewise maximum.
* `isEdgeGeodetic_strongProd`: if `G` and `H` are both $k$-edge geodetic, then `G ⊠ H` is
  $k$-edge geodetic.
* `isExactEdgeGeodetic_strongProd_min`: if `G` is $[p]$-edge geodetic and `H` is $[q]$-edge
  geodetic, then `G ⊠ H` is $[\min(p, q)]$-edge geodetic.
* `geodesicGenNum_le_card_edgeFinset`: general upper bound `geodesicGenNum G k ≤ G.edgeFinset.card`
  for finite $k$-edge geodetic graphs.
* `geodesicGenNum_strongProd_le` and `maxGeodesicGenNum_strongProd_le`: the generator upper bound
  $|\mathrm{gen}(G \boxtimes H)| \le |V(H)| \cdot |\mathrm{gen}(G)| + |V(G)| \cdot |E(H)| +
    2 |\mathrm{gen}(G)| \cdot |E(H)|$ when `p ≤ q`.

## Source correspondence

* `main.tex` (`arXiv:2408.05519`):
  * Lines 175–182 (Theorem on $G \boxtimes H$): `isExactEdgeGeodetic_strongProd_min`,
    `geodesicGenNum_strongProd_le`, `maxGeodesicGenNum_strongProd_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_05519

open SimpleGraph

/-! ### 1. Distances in the Strong Product -/

section Distance

variable {V W : Type*}

private def strongProdLeftEmb (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    G ↪g G ⊠ H where
  toFun u := (u, w)
  inj' := Prod.mk_left_injective w
  map_rel_iff' {_ _} := by
    rw [strongProd_adj_iff_three_cases]
    simp

private def strongProdRightEmb (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    H ↪g G ⊠ H where
  toFun w := (u, w)
  inj' := Prod.mk_right_injective u
  map_rel_iff' {_ _} := by
    rw [strongProd_adj_iff_three_cases]
    simp

private lemma strongProd_walk_proj_dist_le {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (p : (G ⊠ H).Walk x y) :
    G.edist x.1 y.1 ≤ p.length ∧ H.edist x.2 y.2 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [strongProd_adj] at hab
    rcases hab with ⟨-, hG_ab, hH_ab⟩
    have ha1 : G.edist a.1 b.1 ≤ 1 := by
      rcases hG_ab with heq | hadj
      · simp [heq]
      · have h : G.Adj a.1 b.1 := hadj
        exact (edist_le h.toWalk).trans (by simp)
    have ha2 : H.edist a.2 b.2 ≤ 1 := by
      rcases hH_ab with heq | hadj
      · simp [heq]
      · have h : H.Adj a.2 b.2 := hadj
        exact (edist_le h.toWalk).trans (by simp)
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · calc
        G.edist a.1 c.1 ≤ G.edist a.1 b.1 + G.edist b.1 c.1 := SimpleGraph.edist_triangle
        _ ≤ 1 + q.length := add_le_add ha1 ih.1
        _ = q.length + 1 := add_comm _ _
    · calc
        H.edist a.2 c.2 ≤ H.edist a.2 b.2 + H.edist b.2 c.2 := SimpleGraph.edist_triangle
        _ ≤ 1 + q.length := add_le_add ha2 ih.2
        _ = q.length + 1 := add_comm _ _

private lemma strongProdLeftEmb_apply (G : SimpleGraph V) (H : SimpleGraph W) (w : W) (u : V) :
    (strongProdLeftEmb G H w).toHom u = (u, w) := rfl

private lemma strongProdRightEmb_apply (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :
    (strongProdRightEmb G H u).toHom w = (u, w) := rfl

private def strongProdZipWalk {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u₁ u₂ : V} {v₁ v₂ : W}, G.Walk u₁ u₂ → H.Walk v₁ v₂ →
      (G ⊠ H).Walk (u₁, v₁) (u₂, v₂)
  | u₁, _, _, _, .nil, q => q.map (strongProdRightEmb G H u₁).toHom
  | _, _, v₁, _, .cons hu p', .nil =>
    (Walk.cons hu p').map (strongProdLeftEmb G H v₁).toHom
  | _, _, _, _, .cons hu p', .cons hv q' =>
    Walk.cons (strongProd_adj_iff_three_cases.mpr (.inr (.inr ⟨hu, hv⟩)))
      (strongProdZipWalk p' q')

private lemma length_strongProdZipWalk {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u₁ u₂ : V} {v₁ v₂ : W} (p : G.Walk u₁ u₂) (q : H.Walk v₁ v₂),
      (strongProdZipWalk p q).length = max p.length q.length
  | u₁, _, _, _, .nil, q => by
    have h := Walk.length_map (strongProdRightEmb G H u₁).toHom q
    change (Walk.map (strongProdRightEmb G H u₁).toHom q).length = max Walk.nil.length q.length
    rw [h]
    simp
  | _, _, v₁, _, .cons hu p', .nil => by
    have h := Walk.length_map (strongProdLeftEmb G H v₁).toHom (Walk.cons hu p')
    change (Walk.map (strongProdLeftEmb G H v₁).toHom (Walk.cons hu p')).length =
      max (Walk.cons hu p').length Walk.nil.length
    rw [h]
    simp
  | _, _, _, _, .cons _ p', .cons _ q' => by
    simp only [strongProdZipWalk, Walk.length_cons]
    rw [length_strongProdZipWalk p' q']
    omega

private lemma enat_cast_max (a b : ℕ) : ((max a b : ℕ) : ℕ∞) = max (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with h | h <;> simp [h, Nat.cast_le.mpr h]

/-- Exact extended distance in the strong product `G ⊠ H` as the maximum of factor extended
distances. -/
theorem edist_strongProd_eq_max {G : SimpleGraph V} {H : SimpleGraph W} (x y : V × W) :
    (G ⊠ H).edist x y = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by
  refine le_antisymm ?_ ?_
  · by_cases htop : G.edist x.1 y.1 = ⊤ ∨ H.edist x.2 y.2 = ⊤
    · rcases htop with h | h <;> simp [h]
    · push Not at htop
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop.1
      obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top htop.2
      calc
        (G ⊠ H).edist x y ≤ (strongProdZipWalk p q).length := edist_le _
        _ = ((max p.length q.length : ℕ) : ℕ∞) := by rw [length_strongProdZipWalk]
        _ = max (p.length : ℕ∞) (q.length : ℕ∞) := enat_cast_max p.length q.length
        _ = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by rw [hp, hq]
  · refine le_sInf ?_
    rintro d ⟨p, rfl⟩
    obtain ⟨h1, h2⟩ := strongProd_walk_proj_dist_le p
    exact max_le h1 h2

/-- Two vertices in `G ⊠ H` are reachable iff their coordinates are reachable in `G` and `H`. -/
theorem reachable_strongProd_iff {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (G ⊠ H).Reachable x y ↔ G.Reachable x.1 y.1 ∧ H.Reachable x.2 y.2 := by
  rw [← edist_ne_top_iff_reachable, edist_strongProd_eq_max, ← edist_ne_top_iff_reachable,
    ← edist_ne_top_iff_reachable]
  simp

/-- Exact finite graph distance in `G ⊠ H` when endpoints are reachable in both factors. -/
theorem dist_strongProd_eq_max {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (hG : G.Reachable x.1 y.1) (hH : H.Reachable x.2 y.2) :
    (G ⊠ H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) := by
  have hed := edist_strongProd_eq_max (G := G) (H := H) x y
  rw [← hG.coe_dist_eq_edist, ← hH.coe_dist_eq_edist,
    ← (reachable_strongProd_iff.mpr ⟨hG, hH⟩).coe_dist_eq_edist,
    ← enat_cast_max (G.dist x.1 y.1) (H.dist x.2 y.2)] at hed
  exact Nat.cast_injective hed

end Distance

/-! ### 2. Geodesic Walks and Exact Edge Geodeticity of `G ⊠ H` -/

section ExactStrongProd

variable {V W : Type*}

private lemma strongProd_leftWalk_isKGeodesic {G : SimpleGraph V} {H : SimpleGraph W}
    {u₁ u₂ : V} (p : G.Walk u₁ u₂) {k : ℕ} (hp : IsKGeodesic p k) (w : W) :
    IsKGeodesic (p.map (strongProdLeftEmb G H w).toHom) k := by
  rw [isKGeodesic_iff]
  refine ⟨?_, by simp [hp.length_eq, Walk.length_map]⟩
  rw [Walk.isGeodesic_iff, Walk.length_map, hp.length_eq, strongProdLeftEmb_apply,
    strongProdLeftEmb_apply, dist_strongProd_eq_max (x := (u₁, w)) (y := (u₂, w)) ⟨p⟩
      (Reachable.refl w), hp.dist_eq, SimpleGraph.dist_self]
  omega

private lemma strongProd_rightWalk_isKGeodesic {G : SimpleGraph V} {H : SimpleGraph W}
    (u : V) {v₁ v₂ : W} (q : H.Walk v₁ v₂) {k : ℕ} (hq : IsKGeodesic q k) :
    IsKGeodesic (q.map (strongProdRightEmb G H u).toHom) k := by
  rw [isKGeodesic_iff]
  refine ⟨?_, by simp [hq.length_eq, Walk.length_map]⟩
  rw [Walk.isGeodesic_iff, Walk.length_map, hq.length_eq, strongProdRightEmb_apply,
    strongProdRightEmb_apply, dist_strongProd_eq_max (x := (u, v₁)) (y := (u, v₂))
      (Reachable.refl u) ⟨q⟩, hq.dist_eq, SimpleGraph.dist_self]
  omega

private def strongProdZigZag {G : SimpleGraph V} {H : SimpleGraph W} {u₁ u₂ : V}
    (p : G.Walk u₁ u₂) {a b : W} (hab : H.Adj a b) :
    Σ endW : W, (G ⊠ H).Walk (u₁, a) (u₂, endW) :=
  match p with
  | .nil => ⟨a, Walk.nil⟩
  | .cons hu p' =>
    let rest := strongProdZigZag p' hab.symm
    ⟨rest.1, Walk.cons (strongProd_adj_iff_three_cases.mpr (.inr (.inr ⟨hu, hab⟩))) rest.2⟩

private lemma length_strongProdZigZag {G : SimpleGraph V} {H : SimpleGraph W} {u₁ u₂ : V}
    (p : G.Walk u₁ u₂) {a b : W} (hab : H.Adj a b) :
    (strongProdZigZag (H := H) p hab).2.length = p.length := by
  induction p generalizing a b with
  | nil => rfl
  | cons _ _ ih =>
    simp only [strongProdZigZag, Walk.length_cons]
    exact congrArg Nat.succ (ih hab.symm)

private lemma strongProdZigZag_fst_mem {G : SimpleGraph V} {H : SimpleGraph W} {u₁ u₂ : V}
    (p : G.Walk u₁ u₂) {a b : W} (hab : H.Adj a b) :
    (strongProdZigZag (H := H) p hab).1 = a ∨
    (strongProdZigZag (H := H) p hab).1 = b := by
  induction p generalizing a b with
  | nil => left; rfl
  | cons _ _ ih => exact (ih hab.symm).symm

private lemma strongProdZigZag_reachable {G : SimpleGraph V} {H : SimpleGraph W} {u₁ u₂ : V}
    (p : G.Walk u₁ u₂) {a b : W} (hab : H.Adj a b) :
    H.Reachable a (strongProdZigZag (H := H) p hab).1 := by
  induction p generalizing a b with
  | nil => exact Reachable.refl _
  | cons _ _ ih => exact hab.reachable.trans (ih hab.symm)

private lemma strongProdZigZag_isKGeodesic {G : SimpleGraph V} {H : SimpleGraph W} {u₁ u₂ : V}
    (p : G.Walk u₁ u₂) {k : ℕ} (hk : 1 ≤ k) (hp : IsKGeodesic p k)
    {a b : W} (hab : H.Adj a b) :
    IsKGeodesic (strongProdZigZag (H := H) p hab).2 k := by
  rw [isKGeodesic_iff]
  refine ⟨?_, (length_strongProdZigZag p hab).trans hp.length_eq⟩
  rw [Walk.isGeodesic_iff, length_strongProdZigZag p hab, hp.length_eq]
  have hreachH : H.Reachable a (strongProdZigZag (H := H) p hab).1 :=
    strongProdZigZag_reachable p hab
  have hdistH : H.dist a (strongProdZigZag (H := H) p hab).1 ≤ 1 := by
    rcases strongProdZigZag_fst_mem p hab with heq | heq
    · rw [heq, SimpleGraph.dist_self]; omega
    · rw [heq, dist_eq_one_iff_adj.mpr hab]
  rw [dist_strongProd_eq_max ⟨p⟩ hreachH, hp.dist_eq]
  dsimp only
  omega

private lemma strongProdZigZag_covers_both {G : SimpleGraph V} {H : SimpleGraph W}
    {u₁ u₂ : V} (p : G.Walk u₁ u₂) {a b : W} (hab : H.Adj a b)
    {x y : V} (hxy : s(x, y) ∈ p.edges) :
    s((x, a), (y, b)) ∈ (strongProdZigZag (H := H) p hab).2.edges ∨
    s((x, a), (y, b)) ∈ (strongProdZigZag (H := H) p hab.symm).2.edges := by
  induction p generalizing a b with
  | nil => simp at hxy
  | @cons u v _ _ _ ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hxy
    rcases hxy with heq | htail
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; simp [strongProdZigZag]
      · right; simp [strongProdZigZag, Sym2.eq_swap]
    · obtain h1 | h2 := ih hab htail
      · right; exact List.mem_cons_of_mem _ h1
      · left; exact List.mem_cons_of_mem _ h2

private lemma edgeSet_strongProd_eq_empty_of_factors {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.edgeSet = ∅) (hH : H.edgeSet = ∅) : (G ⊠ H).edgeSet = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with | _ x y =>
  have hxy : (G ⊠ H).Adj x y := (G ⊠ H).mem_edgeSet.mp he
  rcases strongProd_adj_iff_three_cases.mp hxy with ⟨_, hadj⟩ | ⟨_, hadj⟩ | ⟨hadj, _⟩
  · have : s(x.2, y.2) ∈ H.edgeSet := H.mem_edgeSet.mpr hadj
    simp [hH] at this
  · have : s(x.1, y.1) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
    simp [hG] at this
  · have : s(x.1, y.1) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
    simp [hG] at this

private lemma edgeSet_eq_empty_of_isEdgeGeodetic_zero {G : SimpleGraph V}
    (hG : IsEdgeGeodetic G 0) : G.edgeSet = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨_, _, p, hp, hep⟩ := (isEdgeGeodetic_iff G 0).mp hG e he
  have hnil : p.edges = [] := Walk.edges_eq_nil.mpr (Walk.length_eq_zero_iff.mp hp.length_eq)
  simp [hnil] at hep

/-- If both `G` and `H` are $k$-edge geodetic, then their strong product `G ⊠ H` is $k$-edge
geodetic. -/
theorem isEdgeGeodetic_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : IsEdgeGeodetic G k) (hH : IsEdgeGeodetic H k) :
    IsEdgeGeodetic (G ⊠ H) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isEdgeGeodetic_of_edgeSet_eq_empty
      (edgeSet_strongProd_eq_empty_of_factors
        (edgeSet_eq_empty_of_isEdgeGeodetic_zero hG)
        (edgeSet_eq_empty_of_isEdgeGeodetic_zero hH)) 0
  · rw [isEdgeGeodetic_iff] at hG hH ⊢
    intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : (G ⊠ H).Adj x y := (G ⊠ H).mem_edgeSet.mp he
    rcases strongProd_adj_iff_three_cases.mp hxy with
      ⟨hx1, hHadj⟩ | ⟨hx2, hGadj⟩ | ⟨hGadj, hHadj⟩
    · obtain ⟨_, _, q, hq, hed⟩ := hH s(x.2, y.2) (H.mem_edgeSet.mpr hHadj)
      refine ⟨_, _, _, strongProd_rightWalk_isKGeodesic x.1 q hq, ?_⟩
      rw [Walk.edges_map, List.mem_map]
      refine ⟨s(x.2, y.2), hed, ?_⟩
      change s((x.1, x.2), (x.1, y.2)) = s(x, y)
      rw [Prod.eta, ← Prod.eta y, hx1]
    · obtain ⟨_, _, p, hp, hed⟩ := hG s(x.1, y.1) (G.mem_edgeSet.mpr hGadj)
      refine ⟨_, _, _, strongProd_leftWalk_isKGeodesic p hp x.2, ?_⟩
      rw [Walk.edges_map, List.mem_map]
      refine ⟨s(x.1, y.1), hed, ?_⟩
      change s((x.1, x.2), (y.1, x.2)) = s(x, y)
      rw [Prod.eta, ← Prod.eta y, hx2]
    · obtain ⟨_, _, p, hp, hed⟩ := hG s(x.1, y.1) (G.mem_edgeSet.mpr hGadj)
      rcases strongProdZigZag_covers_both p hHadj hed with h1 | h2
      · exact ⟨_, _, _, strongProdZigZag_isKGeodesic p hk hp hHadj, h1⟩
      · exact ⟨_, _, _, strongProdZigZag_isKGeodesic p hk hp hHadj.symm, h2⟩

private def projLeftWalk [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {x y : V × W}, (G ⊠ H).Walk x y → G.Walk x.1 y.1
  | _, _, .nil => Walk.nil
  | x, _, @Walk.cons _ _ _ v _ hxy Q =>
    if heq : x.1 = v.1 then
      (projLeftWalk Q).copy heq.symm rfl
    else
      have hadj : G.Adj x.1 v.1 := (strongProd_adj.mp hxy).2.1.resolve_left heq
      Walk.cons hadj (projLeftWalk Q)

private lemma length_projLeftWalk_le [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {x y : V × W} (Q : (G ⊠ H).Walk x y), (projLeftWalk Q).length ≤ Q.length
  | _, _, .nil => le_rfl
  | x, _, @Walk.cons _ _ _ v _ hxy Q => by
    simp only [projLeftWalk]
    split_ifs
    · simpa [Walk.length_copy] using Nat.le_succ_of_le (length_projLeftWalk_le Q)
    · simpa [Walk.length_cons] using Nat.succ_le_succ (length_projLeftWalk_le Q)

private lemma mem_edges_projLeftWalk [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V} (hab : G.Adj a b) {w₀ : W} :
    ∀ {x y : V × W} (Q : (G ⊠ H).Walk x y),
      s((a, w₀), (b, w₀)) ∈ Q.edges → s(a, b) ∈ (projLeftWalk Q).edges
  | _, _, .nil, hQ => by simp at hQ
  | x, _, @Walk.cons _ _ _ v _ hxy Q', hQ => by
    simp only [Walk.edges_cons, List.mem_cons] at hQ
    simp only [projLeftWalk]
    rcases hQ with heq | htail
    · have hpair : (x = (a, w₀) ∧ v = (b, w₀)) ∨ (x = (b, w₀) ∧ v = (a, w₀)) := by
        simpa [Sym2.eq_iff] using heq.symm
      have hne : x.1 ≠ v.1 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab.ne
        · exact hab.ne.symm
      simp only [hne, ↓reduceDIte, Walk.edges_cons, List.mem_cons]
      left
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · split_ifs
      · rw [Walk.edges_copy]
        exact mem_edges_projLeftWalk hab Q' htail
      · rw [Walk.edges_cons, List.mem_cons]
        right
        exact mem_edges_projLeftWalk hab Q' htail

private lemma not_isEdgeGeodetic_succ_strongProd_of_left {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (w₀ : W) (hnot : ¬ IsEdgeGeodetic G (k + 1)) :
    ¬ IsEdgeGeodetic (G ⊠ H) (k + 1) := by
  classical
  rw [isEdgeGeodetic_iff] at hnot
  push Not at hnot
  obtain ⟨e, heG, he_no⟩ := hnot
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := G.mem_edgeSet.mp heG
  intro hstrong
  have he_sp : s((a, w₀), (b, w₀)) ∈ (G ⊠ H).edgeSet := by
    rw [mem_edgeSet, strongProd_adj_iff_three_cases]
    exact .inr (.inl ⟨rfl, hab⟩)
  obtain ⟨z₁, z₂, P, hP, hedP⟩ := (isEdgeGeodetic_iff _ _).mp hstrong _ he_sp
  have hlen : P.length = k + 1 := hP.length_eq
  have hedH_le : H.edist z₁.2 z₂.2 ≤ k := by
    have step : ∀ {x y : V × W} (Q : (G ⊠ H).Walk x y),
        s((a, w₀), (b, w₀)) ∈ Q.edges → H.edist x.2 y.2 + 1 ≤ (Q.length : ℕ∞) := by
      intro x y Q hQ
      induction Q with
      | nil => simp at hQ
      | @cons u v w huv Q' ih =>
        simp only [Walk.edges_cons, List.mem_cons] at hQ
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        rcases hQ with heq | htail
        · have hu2_eq_v2 : u.2 = v.2 := by
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2]
            · rw [← h1, ← h2]
          have hrest : H.edist v.2 w.2 ≤ Q'.length := (strongProd_walk_proj_dist_le Q').2
          calc
            H.edist u.2 w.2 + 1 ≤ (H.edist u.2 v.2 + H.edist v.2 w.2) + 1 :=
              add_le_add SimpleGraph.edist_triangle le_rfl
            _ = (0 + H.edist v.2 w.2) + 1 := by rw [hu2_eq_v2, SimpleGraph.edist_self]
            _ = H.edist v.2 w.2 + 1 := by rw [zero_add]
            _ ≤ (Q'.length : ℕ∞) + 1 := add_le_add hrest le_rfl
        · have ih' := ih htail
          have huv2 : H.edist u.2 v.2 ≤ 1 := by
            rw [strongProd_adj] at huv
            rcases huv with ⟨-, -, hH_uv⟩
            rcases hH_uv with h | h
            · simp [h]
            · have h' : H.Adj u.2 v.2 := h
              exact (edist_le h'.toWalk).trans (by simp)
          calc
            H.edist u.2 w.2 + 1 ≤ (H.edist u.2 v.2 + H.edist v.2 w.2) + 1 :=
              add_le_add SimpleGraph.edist_triangle le_rfl
            _ = H.edist u.2 v.2 + (H.edist v.2 w.2 + 1) := add_assoc _ _ _
            _ ≤ 1 + (Q'.length : ℕ∞) := add_le_add huv2 ih'
            _ = (Q'.length : ℕ∞) + 1 := add_comm _ _
    have hbound := step P hedP
    rw [hlen] at hbound
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp
      (by simpa [Nat.cast_add, Nat.cast_one] using hbound)
  have hedP_eq : (G ⊠ H).edist z₁ z₂ = ((k + 1 : ℕ) : ℕ∞) := by
    rw [← (Walk.isGeodesic_iff_edist P).mp hP.isGeodesic, hlen]
  rw [edist_strongProd_eq_max] at hedP_eq
  have hedH_lt : H.edist z₁.2 z₂.2 < ((k + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hedH_le (by exact_mod_cast Nat.lt_succ_self k)
  have hedG_eq : G.edist z₁.1 z₂.1 = ((k + 1 : ℕ) : ℕ∞) := by
    rcases le_total (G.edist z₁.1 z₂.1) (H.edist z₁.2 z₂.2) with hle | hle
    · rw [max_eq_right hle] at hedP_eq
      exact absurd hedP_eq hedH_lt.ne
    · rwa [max_eq_left hle] at hedP_eq
  let Q := projLeftWalk P
  have hQ_len_le : Q.length ≤ k + 1 := hlen ▸ length_projLeftWalk_le P
  have hQ_le_ed : ((k + 1 : ℕ) : ℕ∞) ≤ (Q.length : ℕ∞) := hedG_eq ▸ edist_le Q
  have hQ_len_ge : k + 1 ≤ Q.length := by exact_mod_cast hQ_le_ed
  have hQ_len : Q.length = k + 1 := le_antisymm hQ_len_le hQ_len_ge
  have hQ_geo : Q.IsGeodesic := by
    rw [Walk.isGeodesic_iff_edist, hQ_len, hedG_eq]
  exact he_no z₁.1 z₂.1 Q (isKGeodesic_iff.mpr ⟨hQ_geo, hQ_len⟩)
    (mem_edges_projLeftWalk hab P hedP)

private lemma isExactEdgeGeodetic_strongProd_of_le {A B : Type*}
    {GA : SimpleGraph A} {GB : SimpleGraph B} {a b : ℕ}
    (ha : IsExactEdgeGeodetic GA a) (hb : IsExactEdgeGeodetic GB b) (hab : a ≤ b) :
    IsExactEdgeGeodetic (GA ⊠ GB) a := by
  obtain ⟨e, _⟩ := hb.edgeSet_nonempty
  induction e using Sym2.ind with | _ w₀ _ =>
  rw [isExactEdgeGeodetic_iff]
  exact ⟨isEdgeGeodetic_strongProd ha.isEdgeGeodetic
    (hb.isEdgeGeodetic.mono ha.one_le hab),
    not_isEdgeGeodetic_succ_strongProd_of_left w₀ ha.not_isEdgeGeodetic_succ⟩

/-- If `G` is $[p]$-edge geodetic and `H` is $[q]$-edge geodetic, then their strong product
`G ⊠ H` is $[\min(p, q)]$-edge geodetic. -/
theorem isExactEdgeGeodetic_strongProd_min {G : SimpleGraph V} {H : SimpleGraph W} {p q : ℕ}
    (hp : IsExactEdgeGeodetic G p) (hq : IsExactEdgeGeodetic H q) :
    IsExactEdgeGeodetic (G ⊠ H) (min p q) := by
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq]
    exact isExactEdgeGeodetic_strongProd_of_le hp hq hpq
  · rw [min_eq_right hqp]
    exact (iso_isExactEdgeGeodetic_iff (Iso.strongProdComm (G := G) (H := H))).mpr
      (isExactEdgeGeodetic_strongProd_of_le hq hp hqp)

end ExactStrongProd

/-! ### 3. Generator Upper Bound for the Strong Product -/

section GeneratorBound

variable {V W : Type*}

/-- For any finite $k$-edge geodetic graph `G`, the $k$-geodesic generator number is at most the
number of edges of `G`. -/
theorem geodesicGenNum_le_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsEdgeGeodetic G k) :
    geodesicGenNum G k ≤ G.edgeFinset.card := by
  classical
  have hG' := (isEdgeGeodetic_iff G k).mp hG
  let f : Sym2 V → G.Subgraph := fun e ↦
    if he : e ∈ G.edgeSet then
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (hG' e he)))).toSubgraph
    else ⊥
  let S : Finset G.Subgraph := G.edgeFinset.image f
  have hS : IsKGeodesicEdgeCover G k (S : Set G.Subgraph) := by
    rw [isKGeodesicEdgeCover_iff]
    refine ⟨fun K hK ↦ ?_, fun e he ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hK
      obtain ⟨e, he_fin, rfl⟩ := hK
      have he_set : e ∈ G.edgeSet := mem_edgeFinset.mp he_fin
      simp only [f, he_set, ↓reduceDIte]
      rw [isKGeodesicSubgraph_iff]
      exact ⟨_, _, _,
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hG' e he_set)))).1,
        rfl⟩
    · refine ⟨f e, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (mem_edgeFinset.mpr he)), ?_⟩
      simp only [f, he, ↓reduceDIte, Walk.mem_edges_toSubgraph]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hG' e he)))).2
  exact (geodesicGenNum_le_of_isKGeodesicEdgeCover hS).trans Finset.card_image_le

/-- Generator number upper bound for `G ⊠ H` at `p` when both `G` and `H` are $p$-edge
geodetic: `geodesicGenNum (G ⊠ H) p ≤ |V(H)| * geodesicGenNum G p + |V(G)| * |E(H)| +
2 * geodesicGenNum G p * |E(H)|`. -/
theorem geodesicGenNum_strongProd_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {p : ℕ} (hG : IsEdgeGeodetic G p) (hH : IsEdgeGeodetic H p) :
    geodesicGenNum (G ⊠ H) p ≤
      Fintype.card W * geodesicGenNum G p + Fintype.card V * H.edgeFinset.card +
        2 * geodesicGenNum G p * H.edgeFinset.card := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · have hcov : IsKGeodesicEdgeCover (G ⊠ H) 0 ((∅ : Finset (G ⊠ H).Subgraph) : Set _) := by
      rw [isKGeodesicEdgeCover_iff]
      refine ⟨fun _ h ↦ by simp at h, fun e he ↦ ?_⟩
      have hempty := edgeSet_strongProd_eq_empty_of_factors
        (edgeSet_eq_empty_of_isEdgeGeodetic_zero hG)
        (edgeSet_eq_empty_of_isEdgeGeodetic_zero hH)
      simp [hempty] at he
    have h0 : geodesicGenNum (G ⊠ H) 0 ≤ 0 := by
      simpa using geodesicGenNum_le_of_isKGeodesicEdgeCover hcov
    omega
  · obtain ⟨SG, hSG_cov, hSG_card⟩ := hG.exists_finset_isKGeodesicEdgeCover
    obtain ⟨SH, hSH_cov, hSH_card⟩ := hH.exists_finset_isKGeodesicEdgeCover
    have hSG_cov' := (isKGeodesicEdgeCover_iff G p (SG : Set G.Subgraph)).mp hSG_cov
    have hSH_cov' := (isKGeodesicEdgeCover_iff H p (SH : Set H.Subgraph)).mp hSH_cov
    have hSG_walk : ∀ K : G.Subgraph, K ∈ SG →
        ∃ x : V × V, ∃ r : G.Walk x.1 x.2, IsKGeodesic r p ∧ r.toSubgraph = K := fun K hK ↦ by
      obtain ⟨u, v, r, hr, rfl⟩ := (isKGeodesicSubgraph_iff _ _ _).mp (hSG_cov'.1 K hK)
      exact ⟨(u, v), r, hr, rfl⟩
    let hout : ∀ x : Sym2 W, s(x.out.1, x.out.2) = x := fun x ↦ Quot.out_eq x
    let fLeft : G.Subgraph × W → (G ⊠ H).Subgraph := fun ⟨K, w⟩ ↦
      K.map (strongProdLeftEmb G H w).toHom
    let fRight : H.Subgraph × V → (G ⊠ H).Subgraph := fun ⟨L, u⟩ ↦
      L.map (strongProdRightEmb G H u).toHom
    let fDiag : G.Subgraph × Sym2 W × Bool → (G ⊠ H).Subgraph := fun ⟨K, e, b⟩ ↦
      if hK : K ∈ SG then
        if he : e ∈ H.edgeSet then
          let rG := Classical.choose (Classical.choose_spec (hSG_walk K hK))
          have hadj : H.Adj e.out.1 e.out.2 := by rw [← H.mem_edgeSet, hout e]; exact he
          if b then (strongProdZigZag rG hadj.symm).2.toSubgraph
          else (strongProdZigZag rG hadj).2.toSubgraph
        else ⊥
      else ⊥
    let SLeft : Finset (G ⊠ H).Subgraph := (SG ×ˢ (Finset.univ : Finset W)).image fLeft
    let SRight : Finset (G ⊠ H).Subgraph := (SH ×ˢ (Finset.univ : Finset V)).image fRight
    let SDiag : Finset (G ⊠ H).Subgraph :=
      (SG ×ˢ H.edgeFinset ×ˢ ({false, true} : Finset Bool)).image fDiag
    let S : Finset (G ⊠ H).Subgraph := SLeft ∪ SRight ∪ SDiag
    have hcov : IsKGeodesicEdgeCover (G ⊠ H) p (S : Set _) := by
      rw [isKGeodesicEdgeCover_iff]
      refine ⟨fun P hP ↦ ?_, fun e he ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hP
        rw [isKGeodesicSubgraph_iff]
        rcases hP with (hPL | hPR) | hPD
        · rw [Finset.mem_image] at hPL
          obtain ⟨⟨K, w⟩, hKW, rfl⟩ := hPL
          have hK : K ∈ SG := (Finset.mem_product.mp hKW).1
          obtain ⟨u₁, u₂, r, hr, rfl⟩ := (isKGeodesicSubgraph_iff _ _ _).mp (hSG_cov'.1 K hK)
          exact ⟨_, _, _, strongProd_leftWalk_isKGeodesic r hr w, Walk.toSubgraph_map _ r⟩
        · rw [Finset.mem_image] at hPR
          obtain ⟨⟨L, u⟩, hLU, rfl⟩ := hPR
          have hL : L ∈ SH := (Finset.mem_product.mp hLU).1
          obtain ⟨v₁, v₂, q, hq, rfl⟩ := (isKGeodesicSubgraph_iff _ _ _).mp (hSH_cov'.1 L hL)
          exact ⟨_, _, _, strongProd_rightWalk_isKGeodesic u q hq, Walk.toSubgraph_map _ q⟩
        · rw [Finset.mem_image] at hPD
          obtain ⟨⟨K, eH, b⟩, hKEB, rfl⟩ := hPD
          have hK : K ∈ SG := (Finset.mem_product.mp hKEB).1
          have heH : eH ∈ H.edgeSet :=
            mem_edgeFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hKEB).2).1
          simp only [fDiag, hK, heH, ↓reduceDIte]
          set rG := Classical.choose (Classical.choose_spec (hSG_walk K hK))
          have hrG : IsKGeodesic rG p :=
            (Classical.choose_spec (Classical.choose_spec (hSG_walk K hK))).1
          have hadj : H.Adj eH.out.1 eH.out.2 := by rw [← H.mem_edgeSet, hout eH]; exact heH
          cases b
          · exact ⟨_, _, _, strongProdZigZag_isKGeodesic rG hp1 hrG hadj, rfl⟩
          · exact ⟨_, _, _, strongProdZigZag_isKGeodesic rG hp1 hrG hadj.symm, rfl⟩
      · induction e using Sym2.ind with | _ x y =>
        have hxy : (G ⊠ H).Adj x y := (G ⊠ H).mem_edgeSet.mp he
        rcases strongProd_adj_iff_three_cases.mp hxy with
          ⟨hx1, hHadj⟩ | ⟨hx2, hGadj⟩ | ⟨hGadj, hHadj⟩
        · obtain ⟨L, hLSH, heL⟩ := hSH_cov'.2 s(x.2, y.2) (H.mem_edgeSet.mpr hHadj)
          have hLmem : L ∈ SH := Finset.mem_coe.mp hLSH
          refine ⟨fRight (L, x.1), ?_, ?_⟩
          · dsimp only [S, SRight]
            rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
            exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(L, x.1),
              Finset.mem_product.mpr ⟨hLmem, Finset.mem_univ x.1⟩, rfl⟩))
          · rw [Subgraph.edgeSet_map, Set.mem_image]
            refine ⟨s(x.2, y.2), heL, ?_⟩
            change s((x.1, x.2), (x.1, y.2)) = s(x, y)
            rw [Prod.eta, ← Prod.eta y, hx1]
        · obtain ⟨K, hKSG, heK⟩ := hSG_cov'.2 s(x.1, y.1) (G.mem_edgeSet.mpr hGadj)
          have hKmem : K ∈ SG := Finset.mem_coe.mp hKSG
          refine ⟨fLeft (K, x.2), ?_, ?_⟩
          · dsimp only [S, SLeft]
            rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
            exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(K, x.2),
              Finset.mem_product.mpr ⟨hKmem, Finset.mem_univ x.2⟩, rfl⟩))
          · rw [Subgraph.edgeSet_map, Set.mem_image]
            refine ⟨s(x.1, y.1), heK, ?_⟩
            change s((x.1, x.2), (y.1, x.2)) = s(x, y)
            rw [Prod.eta, ← Prod.eta y, hx2]
        · obtain ⟨K, hKSG, heK⟩ := hSG_cov'.2 s(x.1, y.1) (G.mem_edgeSet.mpr hGadj)
          have hKmem : K ∈ SG := Finset.mem_coe.mp hKSG
          let rG := Classical.choose (Classical.choose_spec (hSG_walk K hKmem))
          have hrG_sub : rG.toSubgraph = K :=
            (Classical.choose_spec (Classical.choose_spec (hSG_walk K hKmem))).2
          have he_rG : s(x.1, y.1) ∈ rG.edges := by
            rw [← Walk.mem_edges_toSubgraph, hrG_sub]
            exact heK
          let eH : Sym2 W := s(x.2, y.2)
          have heH_set : eH ∈ H.edgeSet := H.mem_edgeSet.mpr hHadj
          have heH_fin : eH ∈ H.edgeFinset := mem_edgeFinset.mpr heH_set
          have hadj : H.Adj eH.out.1 eH.out.2 := by rw [← H.mem_edgeSet, hout eH]; exact heH_set
          have hpair : (x.2 = eH.out.1 ∧ y.2 = eH.out.2) ∨
              (x.2 = eH.out.2 ∧ y.2 = eH.out.1) := Sym2.eq_iff.mp (hout eH).symm
          rcases hpair with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
          · have he_eq : s(x, y) = s((x.1, eH.out.1), (y.1, eH.out.2)) := by
              rw [← Prod.eta x, ← Prod.eta y, hx2, hy2]
            rcases strongProdZigZag_covers_both rG hadj he_rG with hcov1 | hcov2
            · refine ⟨fDiag (K, eH, false), ?_, ?_⟩
              · dsimp only [S, SDiag]
                rw [Finset.mem_coe, Finset.mem_union]
                exact Or.inr (Finset.mem_image.mpr ⟨(K, eH, false),
                  Finset.mem_product.mpr ⟨hKmem, Finset.mem_product.mpr ⟨heH_fin, by simp⟩⟩, rfl⟩)
              · dsimp only [fDiag]
                simp only [hKmem, heH_set, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                  Walk.mem_edges_toSubgraph]
                rw [he_eq]
                exact hcov1
            · refine ⟨fDiag (K, eH, true), ?_, ?_⟩
              · dsimp only [S, SDiag]
                rw [Finset.mem_coe, Finset.mem_union]
                exact Or.inr (Finset.mem_image.mpr ⟨(K, eH, true),
                  Finset.mem_product.mpr ⟨hKmem, Finset.mem_product.mpr ⟨heH_fin, by simp⟩⟩, rfl⟩)
              · dsimp only [fDiag]
                simp only [hKmem, heH_set, ↓reduceDIte, ↓reduceIte,
                  Walk.mem_edges_toSubgraph]
                rw [he_eq]
                exact hcov2
          · have he_eq : s(x, y) = s((y.1, eH.out.1), (x.1, eH.out.2)) := by
              rw [← Prod.eta x, ← Prod.eta y, hx2, hy2, Sym2.eq_swap]
            have he_rG' : s(y.1, x.1) ∈ rG.edges := by simpa [Sym2.eq_swap] using he_rG
            rcases strongProdZigZag_covers_both rG hadj he_rG' with hcov1 | hcov2
            · refine ⟨fDiag (K, eH, false), ?_, ?_⟩
              · dsimp only [S, SDiag]
                rw [Finset.mem_coe, Finset.mem_union]
                exact Or.inr (Finset.mem_image.mpr ⟨(K, eH, false),
                  Finset.mem_product.mpr ⟨hKmem, Finset.mem_product.mpr ⟨heH_fin, by simp⟩⟩, rfl⟩)
              · dsimp only [fDiag]
                simp only [hKmem, heH_set, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                  Walk.mem_edges_toSubgraph]
                rw [he_eq]
                exact hcov1
            · refine ⟨fDiag (K, eH, true), ?_, ?_⟩
              · dsimp only [S, SDiag]
                rw [Finset.mem_coe, Finset.mem_union]
                exact Or.inr (Finset.mem_image.mpr ⟨(K, eH, true),
                  Finset.mem_product.mpr ⟨hKmem, Finset.mem_product.mpr ⟨heH_fin, by simp⟩⟩, rfl⟩)
              · dsimp only [fDiag]
                simp only [hKmem, heH_set, ↓reduceDIte, ↓reduceIte,
                  Walk.mem_edges_toSubgraph]
                rw [he_eq]
                exact hcov2
    have hSH_le : SH.card ≤ H.edgeFinset.card :=
      hSH_card.symm ▸ geodesicGenNum_le_card_edgeFinset hH
    have hLeft_card : SLeft.card ≤ Fintype.card W * geodesicGenNum G p := by
      calc
        SLeft.card ≤ (SG ×ˢ (Finset.univ : Finset W)).card := Finset.card_image_le
        _ = SG.card * Fintype.card W := by rw [Finset.card_product, Finset.card_univ]
        _ = Fintype.card W * geodesicGenNum G p := by rw [hSG_card, mul_comm]
    have hRight_card : SRight.card ≤ Fintype.card V * H.edgeFinset.card := by
      calc
        SRight.card ≤ (SH ×ˢ (Finset.univ : Finset V)).card := Finset.card_image_le
        _ = SH.card * Fintype.card V := by rw [Finset.card_product, Finset.card_univ]
        _ = Fintype.card V * SH.card := mul_comm _ _
        _ ≤ Fintype.card V * H.edgeFinset.card := Nat.mul_le_mul_left _ hSH_le
    have hDiag_card : SDiag.card ≤ 2 * geodesicGenNum G p * H.edgeFinset.card := by
      calc
        SDiag.card ≤ (SG ×ˢ H.edgeFinset ×ˢ ({false, true} : Finset Bool)).card :=
          Finset.card_image_le
        _ = SG.card * (H.edgeFinset.card * ({false, true} : Finset Bool).card) := by
          rw [Finset.card_product, Finset.card_product]
        _ = 2 * geodesicGenNum G p * H.edgeFinset.card := by
          have hbool : ({false, true} : Finset Bool).card = 2 := by decide
          rw [hbool, hSG_card]
          ring
    calc
      geodesicGenNum (G ⊠ H) p ≤ S.card := geodesicGenNum_le_of_isKGeodesicEdgeCover hcov
      _ ≤ (SLeft ∪ SRight).card + SDiag.card := Finset.card_union_le _ _
      _ ≤ SLeft.card + SRight.card + SDiag.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ Fintype.card W * geodesicGenNum G p + Fintype.card V * H.edgeFinset.card +
          2 * geodesicGenNum G p * H.edgeFinset.card :=
        Nat.add_le_add (Nat.add_le_add hLeft_card hRight_card) hDiag_card

/-- Maximum geodesic generator upper bound for the strong product of finite $[p]$- and $[q]$-edge
geodetic graphs when `p ≤ q`:
`maxGeodesicGenNum (G ⊠ H) ≤ |V(H)| * maxGeodesicGenNum G + |V(G)| * |E(H)| +
2 * maxGeodesicGenNum G * |E(H)|`. -/
theorem maxGeodesicGenNum_strongProd_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {p q : ℕ} (hp : IsExactEdgeGeodetic G p) (hq : IsExactEdgeGeodetic H q) (hpq : p ≤ q) :
    maxGeodesicGenNum (G ⊠ H) ≤
      Fintype.card W * maxGeodesicGenNum G + Fintype.card V * H.edgeFinset.card +
        2 * maxGeodesicGenNum G * H.edgeFinset.card := by
  have hGH : IsExactEdgeGeodetic (G ⊠ H) p := by
    simpa [min_eq_left hpq] using isExactEdgeGeodetic_strongProd_min hp hq
  rw [hGH.maxGeodesicGenNum_eq, hp.maxGeodesicGenNum_eq]
  exact geodesicGenNum_strongProd_le hp.isEdgeGeodetic (hq.isEdgeGeodetic.mono hp.one_le hpq)

end GeneratorBound

end Papers.arxiv_2408_05519
