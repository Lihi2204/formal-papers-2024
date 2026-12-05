module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.DisconnectedComponentLifts

/-!
# Disconnected Haar Graph Isomorphism Criteria

This module formalizes the general abelian and Sylow-structured disconnected Haar graph
isomorphism reductions and ABCI criteria in Section 4 (Case 1) of Dobson and Robson ("On the BCI
Problem", arXiv:2411.07652v1) under standard Lean axioms, building on `DisconnectedComponentLifts`:

1. **General abelian disconnected ABCI-extension and diagram factorization**:
   `IsSubgroupHaarRelabeling`, `IsCase1RelabelingFamily`, `exists_isCase1RelabelingFamily`,
   `case1GeneralABCIExtension`, `disconnected_figure2_solving_map`, and
   `disconnected_general_isABCIExtensionHaarGraph` (with the finite counterexample
   `cor_4_25_fixed_relabeling_counterexample` on `Multiplicative (ZMod 9 × ZMod 3)` in
   `DisconnectedCounterexamples`).
2. **Elementary-abelian-or-cyclic Sylow disconnected ABCI-extension and ABCI-graph criteria**:
   `case1SylowABCIExtension`, `disconnected_sylow_isABCIExtensionHaarGraph`,
   `disconnected_sylow_isABCIGraph_of_shifted_component`, `disconnected_sylow_isABCIGraph`, and
   the non-cyclic shifted-coset witness `case1_zmod3_sq_shifted_coset_witness`.

## Main declarations

* `Papers.«arxiv-2411.07652».IsSubgroupHaarRelabeling`,
  `Papers.«arxiv-2411.07652».IsCase1RelabelingFamily`,
  `Papers.«arxiv-2411.07652».exists_isCase1RelabelingFamily`,
  `Papers.«arxiv-2411.07652».case1GeneralABCIExtension`,
  `Papers.«arxiv-2411.07652».disconnected_figure2_solving_map`,
  `Papers.«arxiv-2411.07652».disconnected_general_isABCIExtensionHaarGraph`
* `Papers.«arxiv-2411.07652».case1SylowABCIExtension`,
  `Papers.«arxiv-2411.07652».disconnected_sylow_isABCIExtensionHaarGraph`,
  `Papers.«arxiv-2411.07652».disconnected_sylow_isABCIGraph_of_shifted_component`,
  `Papers.«arxiv-2411.07652».disconnected_sylow_isABCIGraph`,
  `Papers.«arxiv-2411.07652».case1_zmod3_sq_shifted_coset_witness`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Corollary 4.25 (`\label{disconnected final}`) and Figure 2 (`\label{maps}`,
    L1094–1118): `IsSubgroupHaarRelabeling`, `IsCase1RelabelingFamily`,
    `exists_isCase1RelabelingFamily`, `case1GeneralABCIExtension`,
    `disconnected_figure2_solving_map`, `disconnected_general_isABCIExtensionHaarGraph`.
  * Section 4, Corollary 4.26 (`\label{disconnected cyclic and ea}`, L1122–1130):
    `case1SylowABCIExtension`, `disconnected_sylow_isABCIExtensionHaarGraph`.
  * Section 4, Corollary 4.28 (`\label{disconnected ABCI}`, L1140–1146):
    `disconnected_sylow_isABCIGraph_of_shifted_component`, `disconnected_sylow_isABCIGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### 1. Local Graph Isomorphism Helpers -/

section DisconnectedHelpers

private def isoOfPermMapGraphEq {V : Type*} {Γ₁ Γ₂ : SimpleGraph V} {φ : Equiv.Perm V}
    (h : permMapGraph φ Γ₁ = Γ₂) : Γ₁ ≃g Γ₂ where
  toEquiv := φ
  map_rel_iff' := by intro u v; rw [← h]; exact permMapGraph_adj_apply φ Γ₁ u v

private lemma reachable_map_iso_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (Φ : Γ₁ ≃g Γ₂) (x y : V₁) :
    Γ₂.Reachable (Φ x) (Φ y) ↔ Γ₁.Reachable x y := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun ⟨w⟩ ↦ ⟨w.map Φ.toHom⟩⟩
  have hw := w.map Φ.symm.toHom
  change Γ₁.Walk (Φ.symm (Φ x)) (Φ.symm (Φ y)) at hw
  rw [Φ.symm_apply_apply, Φ.symm_apply_apply] at hw
  exact ⟨hw⟩

private lemma connected_of_iso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (hconn : Γ₁.Connected) (Φ : Γ₁ ≃g Γ₂) : Γ₂.Connected := by
  have : Nonempty V₂ := ⟨Φ hconn.nonempty.some⟩
  exact ⟨fun u v ↦ by
    have hr := (reachable_map_iso_iff Φ (Φ.symm u) (Φ.symm v)).mpr
      (hconn.preconnected (Φ.symm u) (Φ.symm v))
    rwa [Φ.apply_symm_apply, Φ.apply_symm_apply] at hr⟩

private def connectedComponentMapIso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (Φ : Γ₁ ≃g Γ₂) (x : V₁) :
    (Γ₁.connectedComponentMk x).toSimpleGraph ≃g
      (Γ₂.connectedComponentMk (Φ x)).toSimpleGraph where
  toFun p :=
    ⟨Φ p.1, by
      change Γ₂.connectedComponentMk (Φ p.1) = Γ₂.connectedComponentMk (Φ x)
      rw [SimpleGraph.ConnectedComponent.eq, reachable_map_iso_iff]
      exact SimpleGraph.ConnectedComponent.eq.mp p.2⟩
  invFun q :=
    ⟨Φ.symm q.1, by
      change Γ₁.connectedComponentMk (Φ.symm q.1) = Γ₁.connectedComponentMk x
      rw [SimpleGraph.ConnectedComponent.eq, ← reachable_map_iso_iff Φ, Φ.apply_symm_apply]
      exact SimpleGraph.ConnectedComponent.eq.mp q.2⟩
  left_inv p := Subtype.ext (Φ.symm_apply_apply p.1)
  right_inv q := Subtype.ext (Φ.apply_symm_apply q.1)
  map_rel_iff' := Φ.map_rel_iff

private def graphWreathBotComponentIso {Q V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (q₀ : Q) (v₀ : V) :
    ((graphWreath (⊥ : SimpleGraph Q) Γ).connectedComponentMk (q₀, v₀)).toSimpleGraph ≃g Γ where
  toFun p := p.1.2
  invFun u :=
    ⟨(q₀, u), by
      change (graphWreath (⊥ : SimpleGraph Q) Γ).connectedComponentMk (q₀, u) =
        (graphWreath (⊥ : SimpleGraph Q) Γ).connectedComponentMk (q₀, v₀)
      rw [SimpleGraph.ConnectedComponent.eq, graphWreath_def, lexProd_bot_left_reachable_iff]
      exact ⟨rfl, hconn.preconnected u v₀⟩⟩
  left_inv p := by
    have hr := SimpleGraph.ConnectedComponent.eq.mp p.2
    have hq := (lexProd_bot_left_reachable_iff Γ p.1 (q₀, v₀)).mp hr |>.1
    exact Subtype.ext (Prod.ext hq.symm rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    intro p₁ p₂
    have hq₁ := (lexProd_bot_left_reachable_iff Γ p₁.1 (q₀, v₀)).mp
      (SimpleGraph.ConnectedComponent.eq.mp p₁.2) |>.1
    have hq₂ := (lexProd_bot_left_reachable_iff Γ p₂.1 (q₀, v₀)).mp
      (SimpleGraph.ConnectedComponent.eq.mp p₂.2) |>.1
    change Γ.Adj p₁.1.2 p₂.1.2 ↔ (graphWreath (⊥ : SimpleGraph Q) Γ).Adj p₁.1 p₂.1
    rw [graphWreath_adj, hq₁, hq₂]; simp

private noncomputable def graphWreathBotFiberIsoOfIso {Q₁ Q₂ V₁ V₂ : Type*} [Nonempty Q₁]
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (hconn₁ : Γ₁.Connected) (hconn₂ : Γ₂.Connected)
    (Ψ : graphWreath (⊥ : SimpleGraph Q₁) Γ₁ ≃g graphWreath (⊥ : SimpleGraph Q₂) Γ₂) :
    Γ₁ ≃g Γ₂ :=
  let q₁ : Q₁ := Classical.arbitrary Q₁
  let v₁ : V₁ := hconn₁.nonempty.some
  ((graphWreathBotComponentIso hconn₁ q₁ v₁).symm.trans
    (connectedComponentMapIso Ψ (q₁, v₁))).trans
      (graphWreathBotComponentIso hconn₂ (Ψ (q₁, v₁)).1 (Ψ (q₁, v₁)).2)

private theorem haarGraphSubsetComponentIso {G : Type*} [Group G] {S : Set G} {H : Subgroup G}
    (hSH : S ⊆ (H : Set G)) (hconn : (haarGraph H (Subtype.val ⁻¹' S)).Connected)
    (C : (haarGraph G S).ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g haarGraph H (Subtype.val ⁻¹' S)) := by
  refine C.ind fun v₀ ↦ ?_
  let isoW := pointedHaarGraphSubsetIsoWreath hSH
  exact ⟨(connectedComponentMapIso isoW v₀).trans
    (graphWreathBotComponentIso hconn (isoW v₀).1 (isoW v₀).2)⟩

end DisconnectedHelpers


/-! ### 3. General Abelian Disconnected ABCI-Extension and Diagram Factorization -/

section GeneralDisconnectedExtension

private lemma mul_singleton_mul_inv_singleton {G : Type*} [Group G] (T : Set G) (b : G) :
    (T * {b}) * {b⁻¹} = T := by
  ext x; simp only [Set.mem_mul, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨_, ⟨t, ht, _, rfl, rfl⟩, _, rfl, rfl⟩; simpa [mul_assoc] using ht,
    fun hx ↦ ⟨x * b, ⟨x, hx, b, rfl, rfl⟩, b⁻¹, rfl, mul_inv_cancel_right x b⟩⟩

private lemma nonempty_and_not_connected_of_haarGraph_iso {G : Type*} [Group G] {S T : Set G}
    (hS : S.Nonempty) (hdisc : ¬ (haarGraph G S).Connected)
    (hiso : Nonempty (haarGraph G S ≃g haarGraph G T)) :
    T.Nonempty ∧ ¬ (haarGraph G T).Connected := by
  rcases hiso with ⟨Φ⟩; rcases hS with ⟨s₀, hs₀⟩
  have hadjS : (haarGraph G S).Adj (0, 1) (1, s₀) := by
    rw [haarGraph_adj_zero_one, inv_one, one_mul]; exact hs₀
  let u₀ : ZMod 2 × G := Φ (0, 1)
  let v₀ : ZMod 2 × G := Φ (1, s₀)
  have hadjT : (haarGraph G T).Adj u₀ v₀ := Φ.map_rel_iff.mpr hadjS
  have hdiscT : ¬ (haarGraph G T).Connected := fun hconnT ↦
    hdisc (connected_of_iso hconnT Φ.symm)
  refine ⟨?_, hdiscT⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, haarGraph_empty] at hadjT; exact hadjT

private def haarGraphCongr {G : Type*} [Group G] {S₁ S₂ : Set G} (h : S₁ = S₂) :
    haarGraph G S₁ ≃g haarGraph G S₂ where
  toEquiv := Equiv.refl _
  map_rel_iff' := by subst h; intro _ _; rfl

private def haarGraphMulEquivIso {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (W : Set G₁) : haarGraph G₁ W ≃g haarGraph G₂ (e '' W) where
  toEquiv := Equiv.prodCongr (Equiv.refl (ZMod 2)) e.toEquiv
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · simp
    · change (haarGraph G₂ (e '' W)).Adj (0, e x) (1, e y) ↔ (haarGraph G₁ W).Adj (0, x) (1, y)
      rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one, ← map_inv, ← map_mul]
      exact ⟨by rintro ⟨w, hw, heq⟩; exact e.injective heq ▸ hw, fun h ↦ ⟨x⁻¹ * y, h, rfl⟩⟩
    · change (haarGraph G₂ (e '' W)).Adj (1, e x) (0, e y) ↔ (haarGraph G₁ W).Adj (1, x) (0, y)
      rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero, ← map_inv, ← map_mul]
      exact ⟨by rintro ⟨w, hw, heq⟩; exact e.injective heq ▸ hw, fun h ↦ ⟨y⁻¹ * x, h, rfl⟩⟩
    · simp

private lemma exists_haarGraph_permMapGraph_haarIsoSet_inv {G : Type*} [Group G]
    {ψ : Equiv.Perm (ZMod 2 × G)} (hψ : ψ ∈ haarIsoSet G) (U : Set G) :
    ∃ V : Set G, permMapGraph ψ⁻¹ (haarGraph G U) = haarGraph G V := by
  rcases hψ with ⟨i, α, g, rfl⟩
  have hinv : ((if i = 0 then 1 else haarSwap G) * haarLiftAutHom G α * haarRightUpper g)⁻¹ =
      (haarRightUpper g)⁻¹ * haarLiftAutHom G α⁻¹ * (if i = 0 then 1 else haarSwap G) := by
    have hτ : (if i = 0 then (1 : Equiv.Perm (ZMod 2 × G)) else haarSwap G)⁻¹ =
        if i = 0 then 1 else haarSwap G := by
      rcases zmodTwo_cases i with rfl | rfl <;> simp [one_ne_zero]
    rw [mul_inv_rev, mul_inv_rev, ← map_inv (haarLiftAutHom G), hτ, mul_assoc]
  rw [hinv, permMapGraph_mul, permMapGraph_mul]
  rcases zmodTwo_cases i with rfl | rfl
  · refine ⟨(⇑(α⁻¹) '' U) * {g}, ?_⟩
    have h0 : (if (0 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × G)) else haarSwap G) = 1 := by
      simp
    rw [h0, permMapGraph_one, permMapGraph_haarLiftAut, permMapGraph_haarRightUpper_inv]
  · refine ⟨(⇑(α⁻¹) '' U⁻¹) * {g}, ?_⟩
    have h1 : (if (1 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × G)) else haarSwap G) =
        haarSwap G := by simp [one_ne_zero]
    rw [h1, permMapGraph_haarSwap, permMapGraph_haarLiftAut, permMapGraph_haarRightUpper_inv]

private lemma exists_abelian_bipartition_haarIsoSet_of_mul {H : Type*} [CommGroup H]
    {S_H U_H : Set H} {ψ₀ t_H : Equiv.Perm (ZMod 2 × H)} (hψ₀ : ψ₀ ∈ haarIsoSet H)
    (hmap : permMapGraph (ψ₀ * t_H) (haarGraph H S_H) = haarGraph H U_H) :
    ∃ (V_H : Set H) (β : MulAut H) (h₀ : H),
      permMapGraph t_H (haarGraph H S_H) = haarGraph H V_H ∧
      permMapGraph (haarLiftAutHom H β * haarRightUpper h₀) (haarGraph H V_H) =
        haarGraph H U_H ∧
      haarLiftAutHom H β * haarRightUpper h₀ ∈ haarIsoSet H ∧
      (haarLiftAutHom H β * haarRightUpper h₀) (0, 1) = (0, 1) := by
  obtain ⟨V_H, hV_H⟩ := exists_haarGraph_permMapGraph_haarIsoSet_inv hψ₀ U_H
  have ht_map : permMapGraph t_H (haarGraph H S_H) = haarGraph H V_H := by
    have h := congrArg (permMapGraph ψ₀⁻¹) hmap
    rw [← permMapGraph_mul, ← mul_assoc, inv_mul_cancel, one_mul] at h
    exact h.trans hV_H
  have hψ_V : permMapGraph ψ₀ (haarGraph H V_H) = haarGraph H U_H := by
    rw [← ht_map, ← permMapGraph_mul]; exact hmap
  obtain ⟨β, h₀, hβh₀⟩ := (abelian_haarGraph_normalizer_iso_iff V_H U_H).mp
    ⟨ψ₀, haarIsoSet_subset_normalizer H hψ₀, hψ_V⟩
  refine ⟨V_H, β, h₀, ht_map, hβh₀, ⟨0, β, h₀, by simp⟩, ?_⟩
  change haarLiftAutHom H β (haarRightUpper h₀ (0, 1)) = (0, 1)
  rw [haarRightUpper_apply_zero, haarLiftAutHom_apply, map_one]

private lemma haarIsoSet_fst_eq_of_fix_zero_one {G : Type*} [Group G]
    {ψ : Equiv.Perm (ZMod 2 × G)} (hψ : ψ ∈ haarIsoSet G) (h01 : ψ (0, 1) = (0, 1))
    (p : ZMod 2 × G) : (ψ p).1 = p.1 := by
  rcases hψ with ⟨i, α, g, rfl⟩
  rcases zmodTwo_cases i with rfl | rfl
  · rcases p with ⟨j, x⟩; rcases zmodTwo_cases j with rfl | rfl <;> simp
  · have hne : ((if (1 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × G)) else haarSwap G) *
        haarLiftAutHom G α * haarRightUpper g) (0, 1) ≠ (0, 1) := by
      intro heq
      have hfst := congrArg Prod.fst heq
      simp only [one_ne_zero, ↓reduceIte, Equiv.Perm.mul_apply, haarRightUpper_apply_zero,
        haarLiftAutHom_apply, haarSwap_apply] at hfst
      exact one_ne_zero hfst
    exact False.elim (hne h01)

private lemma haarRightUpper_fst {G : Type*} [Group G] (g : G) (p : ZMod 2 × G) :
    (haarRightUpper g p).1 = p.1 := by
  rcases p with ⟨i, x⟩; rcases zmodTwo_cases i with rfl | rfl <;> simp

private lemma liftCosetComponentEquiv_symm_fst_of_fst {G : Type*} [Group G] {K H : Subgroup G}
    (α_Q : (G ⧸ K) ≃ (G ⧸ H)) {ω : ZMod 2 × K ≃ ZMod 2 × H}
    (hω : ∀ p : ZMod 2 × K, (ω p).1 = p.1) (q : ZMod 2 × G) :
    ((liftCosetComponentEquiv α_Q ω)⁻¹ q).1 = q.1 := by
  rw [liftCosetComponentEquiv_inv]
  change (ω.symm (q.1, (pointedCosetProdEquiv H q.2).2)).1 = q.1
  have h := hω (ω.symm (q.1, (pointedCosetProdEquiv H q.2).2))
  rw [ω.apply_symm_apply] at h
  exact h.symm

/-- A bijection `ω : ZMod 2 × K ≃ ZMod 2 × H` is a pointed **`K`-to-`H` Haar relabeling** from
`haarGraph K W_K` to `haarGraph H U_H` if `ω (0, 1) = (0, 1)`, `ω` preserves the bipartition
coordinate `(ω p).1 = p.1`, and `ω` underlies a graph isomorphism
`haarGraph K W_K ≃g haarGraph H U_H`. -/
def IsSubgroupHaarRelabeling {G : Type*} [Group G] (K H : Subgroup G)
    (W_K : Set K) (U_H : Set H) (ω : ZMod 2 × K ≃ ZMod 2 × H) : Prop :=
  ω (0, 1) = (0, 1) ∧ (∀ p : ZMod 2 × K, (ω p).1 = p.1) ∧
    ∃ e : haarGraph K W_K ≃g haarGraph H U_H, e.toEquiv = ω

/-- Equivalence unfolding of `IsSubgroupHaarRelabeling`. -/
lemma isSubgroupHaarRelabeling_def {G : Type*} [Group G] (K H : Subgroup G)
    (W_K : Set K) (U_H : Set H) (ω : ZMod 2 × K ≃ ZMod 2 × H) :
    IsSubgroupHaarRelabeling K H W_K U_H ω =
      (ω (0, 1) = (0, 1) ∧ (∀ p : ZMod 2 × K, (ω p).1 = p.1) ∧
        ∃ e : haarGraph K W_K ≃g haarGraph H U_H, e.toEquiv = ω) := rfl

/-- Every Sabidussi relabeling `IsHaarRelabeling W_K H_perm φ` of `haarGraph K W_K` with respect to
a semiregular subgroup `H_perm ≃* H` induces a pointed `K`-to-`H` Haar relabeling. -/
theorem IsHaarRelabeling.to_isSubgroupHaarRelabeling {G : Type*} [Group G] {K H : Subgroup G}
    {W_K : Set K} {H_perm : Subgroup (Equiv.Perm (ZMod 2 × K))}
    {φ : ZMod 2 × H_perm ≃ ZMod 2 × K} (hrel : IsHaarRelabeling W_K H_perm φ)
    (ι : H ≃* H_perm) :
    IsSubgroupHaarRelabeling K H W_K
      (ι.symm '' {g : H_perm | (haarGraph K W_K).Adj (0, 1) (g • (1, 1))})
      (φ.symm.trans (Equiv.prodCongr (Equiv.refl (ZMod 2)) ι.symm.toEquiv)) := by
  obtain ⟨e₀, he₀⟩ := hrel.toGraphIso
  have hφ01 : φ (0, 1) = (0, 1) := by rw [hrel.2.2.2.2.1 1, one_smul]
  have hφ_fst : ∀ q : ZMod 2 × H_perm, (φ q).1 = q.1 := by
    rintro ⟨i, g⟩
    rcases zmodTwo_cases i with rfl | rfl
    · have hmem : φ (0, g) ∈ MulAction.orbit H_perm (0, 1) := by
        rw [hrel.2.2.2.2.1 g]; exact ⟨g, rfl⟩
      rw [← hrel.2.2.1, mem_haarPart_iff] at hmem; exact hmem
    · have hmem : φ (1, g) ∈ MulAction.orbit H_perm (1, 1) := by
        rw [hrel.2.2.2.2.2 g]; exact ⟨g, rfl⟩
      rw [← hrel.2.2.2.1, mem_haarPart_iff] at hmem; exact hmem
  refine ⟨?_, ?_, e₀.symm.trans (haarGraphMulEquivIso ι.symm _), ?_⟩
  · change Equiv.prodCongr (Equiv.refl (ZMod 2)) ι.symm.toEquiv (φ.symm (0, 1)) = (0, 1)
    rw [(φ.symm_apply_eq).mpr hφ01.symm]; exact Prod.ext rfl (map_one ι.symm)
  · intro p
    have h := hφ_fst (φ.symm p)
    rw [φ.apply_symm_apply] at h
    exact h.symm
  · apply Equiv.ext; intro p
    have he_symm : e₀.symm p = φ.symm p := by change e₀.toEquiv.symm p = φ.symm p; rw [he₀]
    change haarGraphMulEquivIso ι.symm _ (e₀.symm p) = _; rw [he_symm]; rfl

/-- Predicate that `(α_Q, ω)` forms a pointed relabeling family for `(A, H, S'_H)`:
for every distinct subgroup `K ≠ H` of cardinality `Nat.card H`, `α_Q K hKH hcard : (A ⧸ K) ≃
(A ⧸ H)` maps the identity coset of `K` to the identity coset of `H`, and for every `W_K : Set K`
with `haarGraph K W_K ≃g haarGraph H S'_H`, `ω K hKH hcard W_K hiso : ZMod 2 × K ≃ ZMod 2 × H`
is a pointed `K`-to-`H` Haar relabeling from `haarGraph K W_K` to `haarGraph H U_H` for some
`U_H : Set H`. -/
def IsCase1RelabelingFamily (A : Type*) [CommGroup A] (H : Subgroup A) (S'_H : Set H)
    (α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H))
    (ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
      Nonempty (haarGraph K W_K ≃g haarGraph H S'_H) → ZMod 2 × K ≃ ZMod 2 × H) : Prop :=
  ∀ (K : Subgroup A) (hKH : K ≠ H) (hcard : Nat.card K = Nat.card H),
    α_Q K hKH hcard ((1 : A) : A ⧸ K) = ((1 : A) : A ⧸ H) ∧
      ∀ (W_K : Set K) (hiso : Nonempty (haarGraph K W_K ≃g haarGraph H S'_H)),
        ∃ U_H : Set H, IsSubgroupHaarRelabeling K H W_K U_H (ω K hKH hcard W_K hiso)

/-- Unfolding identity for `IsCase1RelabelingFamily`. -/
lemma isCase1RelabelingFamily_def (A : Type*) [CommGroup A] (H : Subgroup A) (S'_H : Set H)
    (α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H))
    (ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
      Nonempty (haarGraph K W_K ≃g haarGraph H S'_H) → ZMod 2 × K ≃ ZMod 2 × H) :
    IsCase1RelabelingFamily A H S'_H α_Q ω =
      ∀ (K : Subgroup A) (hKH : K ≠ H) (hcard : Nat.card K = Nat.card H),
        α_Q K hKH hcard ((1 : A) : A ⧸ K) = ((1 : A) : A ⧸ H) ∧
          ∀ (W_K : Set K) (hiso : Nonempty (haarGraph K W_K ≃g haarGraph H S'_H)),
            ∃ U_H : Set H, IsSubgroupHaarRelabeling K H W_K U_H (ω K hKH hcard W_K hiso) := rfl

/-- Explicit ABCI-extension for a disconnected Haar graph `haarGraph A S` of an abelian group `A`
with component subgroup `H : Subgroup A`, shifted component set `S'_H : Set H`, shift `a : A`,
fixed pointed relabeling family `(α_Q, ω)`, and component ABCI-extension `T_H`, separating the
`K = H` branch from `K ≠ H`. -/
def case1GeneralABCIExtension (A : Type*) [CommGroup A] (H : Subgroup A)
    (S'_H : Set H) (a : A)
    (α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H))
    (ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
      Nonempty (haarGraph K W_K ≃g haarGraph H S'_H) → ZMod 2 × K ≃ ZMod 2 × H)
    (T_H : Set (Equiv.Perm (ZMod 2 × H))) : Set (Equiv.Perm (ZMod 2 × A)) :=
  {1} ∪
    {σ | ∃ (b : A) (ψ_H t_H : Equiv.Perm (ZMod 2 × H)),
        ψ_H ∈ haarIsoSet H ∧ ψ_H (0, 1) = (0, 1) ∧ t_H ∈ T_H ∧
        σ = haarRightUpper b * liftComponentPermToHaar H (ψ_H * t_H) * (haarRightUpper a)⁻¹} ∪
    {σ | ∃ (b : A) (K : Subgroup A) (hKH : K ≠ H) (hcard : Nat.card K = Nat.card H)
        (W_K : Set K) (hiso : Nonempty (haarGraph K W_K ≃g haarGraph H S'_H))
        (ψ_H t_H : Equiv.Perm (ZMod 2 × H)),
        ψ_H ∈ haarIsoSet H ∧ ψ_H (0, 1) = (0, 1) ∧ t_H ∈ T_H ∧
        σ = haarRightUpper b *
          (liftCosetComponentEquiv (α_Q K hKH hcard) (ω K hKH hcard W_K hiso))⁻¹ *
          liftComponentPermToHaar H (ψ_H * t_H) * (haarRightUpper a)⁻¹}

/-- Unfolding identity for `case1GeneralABCIExtension`. -/
lemma case1GeneralABCIExtension_def (A : Type*) [CommGroup A] (H : Subgroup A)
    (S'_H : Set H) (a : A)
    (α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H))
    (ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
      Nonempty (haarGraph K W_K ≃g haarGraph H S'_H) → ZMod 2 × K ≃ ZMod 2 × H)
    (T_H : Set (Equiv.Perm (ZMod 2 × H))) :
    case1GeneralABCIExtension A H S'_H a α_Q ω T_H =
      ({1} ∪
        {σ | ∃ (b : A) (ψ_H t_H : Equiv.Perm (ZMod 2 × H)),
            ψ_H ∈ haarIsoSet H ∧ ψ_H (0, 1) = (0, 1) ∧ t_H ∈ T_H ∧
            σ = haarRightUpper b * liftComponentPermToHaar H (ψ_H * t_H) *
              (haarRightUpper a)⁻¹} ∪
        {σ | ∃ (b : A) (K : Subgroup A) (hKH : K ≠ H) (hcard : Nat.card K = Nat.card H)
            (W_K : Set K) (hiso : Nonempty (haarGraph K W_K ≃g haarGraph H S'_H))
            (ψ_H t_H : Equiv.Perm (ZMod 2 × H)),
            ψ_H ∈ haarIsoSet H ∧ ψ_H (0, 1) = (0, 1) ∧ t_H ∈ T_H ∧
            σ = haarRightUpper b *
              (liftCosetComponentEquiv (α_Q K hKH hcard) (ω K hKH hcard W_K hiso))⁻¹ *
              liftComponentPermToHaar H (ψ_H * t_H) * (haarRightUpper a)⁻¹}) := rfl

/-- Every element of `case1GeneralABCIExtension A H S'_H a α_Q ω T_H` that maps `(0, 1)` into
`haarPart A 0` fixes `(0, 1)`, assuming `IsCase1RelabelingFamily` and the `haarPart H 0`
normalization property on `T_H`. -/
theorem case1GeneralABCIExtension_mem_haarPart_zero_imp {A : Type*} [CommGroup A]
    (H : Subgroup A) (S'_H : Set H) (a : A)
    {α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H)}
    {ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
      Nonempty (haarGraph K W_K ≃g haarGraph H S'_H) → ZMod 2 × K ≃ ZMod 2 × H}
    (hFam : IsCase1RelabelingFamily A H S'_H α_Q ω)
    {T_H : Set (Equiv.Perm (ZMod 2 × H))}
    (hT_H : ∀ t ∈ T_H, t (0, 1) ∈ haarPart H 0 → t (0, 1) = (0, 1)) :
    ∀ σ ∈ case1GeneralABCIExtension A H S'_H a α_Q ω T_H,
      σ (0, 1) ∈ haarPart A 0 → σ (0, 1) = (0, 1) := by
  rintro σ ((rfl | ⟨b, ψ_H, t_H, hψ, hψ1, ht_H, rfl⟩) |
      ⟨b, K, hKH, hcard, W_K, hiso, ψ_H, t_H, hψ, hψ1, ht_H, rfl⟩) h0
  · rfl
  · have ha0 : ((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A)) (0, 1) = (0, 1) := by
      rw [haarRightUpper_inv, haarRightUpper_apply_zero]
    have hfst : ((ψ_H * t_H) (0, 1)).1 = 0 := by
      have hfst0 : ((haarRightUpper b * liftComponentPermToHaar H (ψ_H * t_H) *
          (haarRightUpper a)⁻¹) (0, 1)).1 = 0 := h0
      change (haarRightUpper b (liftComponentPermToHaar H (ψ_H * t_H)
        ((haarRightUpper a)⁻¹ (0, 1)))).1 = 0 at hfst0
      rw [ha0, haarRightUpper_fst, liftComponentPermToHaar_apply_zero_one] at hfst0
      exact hfst0
    have ht0 : t_H (0, 1) ∈ haarPart H 0 := by
      rw [mem_haarPart_iff, ← haarIsoSet_fst_eq_of_fix_zero_one hψ hψ1 (t_H (0, 1))]
      exact hfst
    have hcomp0 : (ψ_H * t_H) (0, 1) = (0, 1) := by
      change ψ_H (t_H (0, 1)) = (0, 1); rw [hT_H t_H ht_H ht0, hψ1]
    have hlift0 := liftComponentPermToHaar_fix_zero_one H hcomp0
    change haarRightUpper b (liftComponentPermToHaar H (ψ_H * t_H)
      ((haarRightUpper a)⁻¹ (0, 1))) = (0, 1)
    rw [ha0, hlift0, haarRightUpper_apply_zero]
  · obtain ⟨hα1, hω_all⟩ := hFam K hKH hcard
    obtain ⟨U_H, hω1, hω_fst, _⟩ := hω_all W_K hiso
    have ha0 : ((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A)) (0, 1) = (0, 1) := by
      rw [haarRightUpper_inv, haarRightUpper_apply_zero]
    have hfst : ((ψ_H * t_H) (0, 1)).1 = 0 := by
      have hfst0 : ((haarRightUpper b *
          (liftCosetComponentEquiv (α_Q K hKH hcard) (ω K hKH hcard W_K hiso))⁻¹ *
          liftComponentPermToHaar H (ψ_H * t_H) * (haarRightUpper a)⁻¹) (0, 1)).1 = 0 := h0
      change (haarRightUpper b ((liftCosetComponentEquiv (α_Q K hKH hcard)
        (ω K hKH hcard W_K hiso))⁻¹ (liftComponentPermToHaar H (ψ_H * t_H)
          ((haarRightUpper a)⁻¹ (0, 1))))).1 = 0 at hfst0
      rw [ha0, haarRightUpper_fst, liftCosetComponentEquiv_symm_fst_of_fst _ hω_fst,
        liftComponentPermToHaar_apply_zero_one] at hfst0
      exact hfst0
    have ht0 : t_H (0, 1) ∈ haarPart H 0 := by
      rw [mem_haarPart_iff, ← haarIsoSet_fst_eq_of_fix_zero_one hψ hψ1 (t_H (0, 1))]
      exact hfst
    have hcomp0 : (ψ_H * t_H) (0, 1) = (0, 1) := by
      change ψ_H (t_H (0, 1)) = (0, 1); rw [hT_H t_H ht_H ht0, hψ1]
    have hlift0 := liftComponentPermToHaar_fix_zero_one H hcomp0
    have hδ0 : ((liftCosetComponentEquiv (α_Q K hKH hcard)
        (ω K hKH hcard W_K hiso))⁻¹ : Equiv.Perm (ZMod 2 × A)) (0, 1) = (0, 1) := by
      rw [liftCosetComponentEquiv_inv]
      exact liftCosetComponentEquiv_fix_zero_one (((α_Q K hKH hcard).symm_apply_eq).mpr hα1.symm)
        (((ω K hKH hcard W_K hiso).symm_apply_eq).mpr hω1.symm)
    change haarRightUpper b ((liftCosetComponentEquiv (α_Q K hKH hcard)
      (ω K hKH hcard W_K hiso))⁻¹ (liftComponentPermToHaar H (ψ_H * t_H)
        ((haarRightUpper a)⁻¹ (0, 1)))) = (0, 1)
    rw [ha0, hlift0, hδ0, haarRightUpper_apply_zero]

private lemma haarGraph_adj_fst_ne {G : Type*} [Group G] {T : Set G} {p q : ZMod 2 × G}
    (hpq : (haarGraph G T).Adj p q) : p.1 ≠ q.1 := fun heq ↦ by
  rcases (haarGraph_isBipartiteWith G T).mem_of_adj hpq with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact zero_ne_one ((h0.symm.trans heq).trans h1)
  · exact one_ne_zero ((h1.symm.trans heq).trans h0)

private lemma connected_bipartite_iso_fst_const {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hconn : (haarGraph G₁ S₁).Connected)
    (f : haarGraph G₁ S₁ ≃g haarGraph G₂ S₂) :
    ∃ k : ZMod 2, ∀ p : ZMod 2 × G₁, (f p).1 = p.1 + k := by
  have hwalk : ∀ {p q : ZMod 2 × G₁}, (haarGraph G₁ S₁).Walk p q →
      (f q).1 - q.1 = (f p).1 - p.1 := by
    intro p q w; induction w with
    | nil => rfl
    | @cons u v q hvu _ ih =>
      rw [ih, zmodTwo_eq_add_one_of_ne (haarGraph_adj_fst_ne (f.map_rel_iff.mpr hvu)).symm,
        zmodTwo_eq_add_one_of_ne (haarGraph_adj_fst_ne hvu).symm]; ring
  refine ⟨(f (0, 1)).1, fun p ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected (0, 1) p
  have hw := hwalk w; simp only [sub_zero] at hw; exact eq_add_of_sub_eq' hw

private lemma exists_sabidussi_relabeling_of_component_iso {A : Type*} [CommGroup A]
    {H K : Subgroup A} {S'_H : Set H} {T'_K : Set K} (hconn : (haarGraph H S'_H).Connected)
    (f₀ : haarGraph H S'_H ≃g haarGraph K T'_K) :
    ∃ (U_H : Set H) (H_perm : Subgroup (Equiv.Perm (ZMod 2 × K)))
      (φ : ZMod 2 × H_perm ≃ ZMod 2 × K) (ω : ZMod 2 × K ≃ ZMod 2 × H)
      (e_ω : haarGraph K T'_K ≃g haarGraph H U_H),
      Nonempty (H ≃* H_perm) ∧ (haarGraph H U_H).Connected ∧
      Nonempty (haarGraph H S'_H ≃g haarGraph H U_H) ∧
      IsHaarRelabeling T'_K H_perm φ ∧ IsSubgroupHaarRelabeling K H T'_K U_H ω ∧
      e_ω.toEquiv = ω := by
  obtain ⟨k₀, hk₀⟩ := connected_bipartite_iso_fst_const hconn f₀
  let f₁ : haarGraph H S'_H ≃g haarGraph K T'_K :=
    if hk : k₀ = 0 then f₀ else (haarInvSwapAut H S'_H).trans f₀
  have hf₁_fst (p : ZMod 2 × H) : (f₁ p).1 = p.1 := by
    dsimp [f₁]; split_ifs with hk
    · rw [hk₀ p, hk, add_zero]
    · have hk1 : k₀ = 1 := by
        rcases zmodTwo_cases k₀ with rfl | rfl
        · exact False.elim (hk rfl)
        · rfl
      change (f₀ (haarInvSwapAut H S'_H p)).1 = p.1
      rw [hk₀, haarInvSwapAut_apply, hk1]; exact zmodTwo_add_one_add_one p.1
  let x₀ : H := (f₁.symm (0, 1)).2
  have hx₀ : f₁.symm (0, 1) = (0, x₀) :=
    Prod.ext ((hf₁_fst (f₁.symm (0, 1))).symm.trans (congrArg Prod.fst (f₁.apply_symm_apply _))) rfl
  let f₂ : haarGraph H S'_H ≃g haarGraph K T'_K := (haarLeftTransAut H S'_H x₀).trans f₁
  have hf₂_fst (p : ZMod 2 × H) : (f₂ p).1 = p.1 := hf₁_fst (haarLeftTransAut H S'_H x₀ p)
  have hf₂_01 : f₂ (0, 1) = (0, 1) := by
    change f₁ (0, x₀ * 1) = (0, 1); rw [mul_one, ← hx₀, f₁.apply_symm_apply]
  let h₁ : H := (f₂.symm (1, 1)).2
  have hh₁ : f₂.symm (1, 1) = (1, h₁) :=
    Prod.ext ((hf₂_fst (f₂.symm (1, 1))).symm.trans (congrArg Prod.fst (f₂.apply_symm_apply _))) rfl
  let U_H : Set H := S'_H * {h₁⁻¹}
  let shiftIso : haarGraph H S'_H ≃g haarGraph H U_H :=
    isoOfPermMapGraphEq (permMapGraph_haarRightUpper h₁ S'_H)
  let e : haarGraph H U_H ≃g haarGraph K T'_K := shiftIso.symm.trans f₂
  have he_fst (p : ZMod 2 × H) : (e p).1 = p.1 := by
    change (f₂ ((haarRightUpper h₁)⁻¹ p)).1 = p.1; rw [hf₂_fst, haarRightUpper_inv]
    rcases p with ⟨i, y⟩; rcases zmodTwo_cases i with rfl | rfl <;> simp
  have he_01 : e (0, 1) = (0, 1) := by
    change f₂ ((haarRightUpper h₁)⁻¹ (0, 1)) = (0, 1)
    rw [haarRightUpper_inv, haarRightUpper_apply_zero, hf₂_01]
  have he_11 : e (1, 1) = (1, 1) := by
    change f₂ ((haarRightUpper h₁)⁻¹ (1, 1)) = (1, 1)
    rw [haarRightUpper_inv, haarRightUpper_apply_one, one_mul, inv_inv, ← hh₁, f₂.apply_symm_apply]
  have he_symm_01 : e.symm (0, 1) = (0, 1) := e.injective (by rw [e.apply_symm_apply, he_01])
  have he_symm_11 : e.symm (1, 1) = (1, 1) := e.injective (by rw [e.apply_symm_apply, he_11])
  let emb : H →* Equiv.Perm (ZMod 2 × K) :=
    (Equiv.permCongrHom e.toEquiv).toMonoidHom.comp (haarLeftRegHom H)
  have hemb_apply (h : H) (q : ZMod 2 × K) : emb h q = e (haarLeftTrans h (e.symm q)) := rfl
  have hemb_inj : Function.Injective emb :=
    (Equiv.permCongrHom e.toEquiv).injective.comp (haarLeftRegHom_injective H)
  let H_perm : Subgroup (Equiv.Perm (ZMod 2 × K)) := emb.range
  let ι : H ≃* H_perm := MonoidHom.ofInjective hemb_inj
  have hι_01 (h : H) : (ι h : Equiv.Perm (ZMod 2 × K)) (0, 1) = e (0, h) := by
    change emb h (0, 1) = e (0, h); rw [hemb_apply, he_symm_01, haarLeftTrans_apply, mul_one]
  have hι_11 (h : H) : (ι h : Equiv.Perm (ZMod 2 × K)) (1, 1) = e (1, h) := by
    change emb h (1, 1) = e (1, h); rw [hemb_apply, he_symm_11, haarLeftTrans_apply, mul_one]
  let φ : ZMod 2 × H_perm ≃ ZMod 2 × K :=
    (Equiv.prodCongr (Equiv.refl (ZMod 2)) ι.symm.toEquiv).trans e.toEquiv
  have hrel : IsHaarRelabeling T'_K H_perm φ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨h, rfl⟩; rw [mem_graphAutPermSubgroup_iff]
      exact ⟨(e.symm.trans (haarLeftTransAut H U_H h)).trans e, rfl⟩
    · rintro ⟨_, h, rfl⟩ q hfix
      apply Subtype.ext; change emb h = 1
      have hq : e (haarLeftTrans h (e.symm q)) = q := hfix
      have hlt := e.injective (hq.trans (e.apply_symm_apply q).symm)
      have hsnd := congrArg (fun p : ZMod 2 × H ↦ p.2 * ((e.symm q).2)⁻¹) hlt
      have hh1 : h = 1 := by simpa [haarLeftTrans_apply] using hsnd
      subst hh1; exact map_one emb
    · ext q; simp only [mem_haarPart_iff, MulAction.mem_orbit_iff, Subtype.exists]
      refine ⟨fun hq0 ↦ ?_, ?_⟩
      · have hsymm0 : (e.symm q).1 = 0 :=
          (he_fst (e.symm q)).symm.trans ((congrArg Prod.fst (e.apply_symm_apply q)).trans hq0)
        have hqe : (0, (e.symm q).2) = e.symm q := Prod.ext hsymm0.symm rfl
        refine ⟨emb (e.symm q).2, ⟨(e.symm q).2, rfl⟩, ?_⟩
        change (ι (e.symm q).2 : Equiv.Perm (ZMod 2 × K)) (0, 1) = q
        rw [hι_01, hqe, e.apply_symm_apply]
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        change ((ι h : Equiv.Perm (ZMod 2 × K)) (0, 1)).1 = 0; rw [hι_01, he_fst]
    · ext q; simp only [mem_haarPart_iff, MulAction.mem_orbit_iff, Subtype.exists]
      refine ⟨fun hq1 ↦ ?_, ?_⟩
      · have hsymm1 : (e.symm q).1 = 1 :=
          (he_fst (e.symm q)).symm.trans ((congrArg Prod.fst (e.apply_symm_apply q)).trans hq1)
        have hqe : (1, (e.symm q).2) = e.symm q := Prod.ext hsymm1.symm rfl
        refine ⟨emb (e.symm q).2, ⟨(e.symm q).2, rfl⟩, ?_⟩
        change (ι (e.symm q).2 : Equiv.Perm (ZMod 2 × K)) (1, 1) = q
        rw [hι_11, hqe, e.apply_symm_apply]
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        change ((ι h : Equiv.Perm (ZMod 2 × K)) (1, 1)).1 = 1; rw [hι_11, he_fst]
    · intro g; obtain ⟨h, rfl⟩ := ι.surjective g
      change e (0, ι.symm (ι h)) = (ι h : Equiv.Perm (ZMod 2 × K)) (0, 1)
      rw [ι.symm_apply_apply, hι_01]
    · intro g; obtain ⟨h, rfl⟩ := ι.surjective g
      change e (1, ι.symm (ι h)) = (ι h : Equiv.Perm (ZMod 2 × K)) (1, 1)
      rw [ι.symm_apply_apply, hι_11]
  let ω : ZMod 2 × K ≃ ZMod 2 × H :=
    φ.symm.trans (Equiv.prodCongr (Equiv.refl (ZMod 2)) ι.symm.toEquiv)
  have hω_eq : e.symm.toEquiv = ω := by
    apply Equiv.ext; intro q
    change e.symm q = Equiv.prodCongr (Equiv.refl (ZMod 2)) ι.symm.toEquiv
      (Equiv.prodCongr (Equiv.refl (ZMod 2)) ι.toEquiv (e.symm q))
    rcases e.symm q with ⟨i, h⟩; exact Prod.ext rfl (ι.symm_apply_apply h).symm
  have hω_rel : IsSubgroupHaarRelabeling K H T'_K U_H ω :=
    ⟨by rw [← hω_eq]; exact he_symm_01,
      fun p ↦ by
        rw [← hω_eq]
        exact (he_fst (e.symm p)).symm.trans (congrArg Prod.fst (e.apply_symm_apply p)),
      e.symm, hω_eq⟩
  exact ⟨U_H, H_perm, φ, ω, e.symm, ⟨ι⟩, connected_of_iso hconn shiftIso, ⟨shiftIso⟩, hrel,
    hω_rel, hω_eq⟩

/-- Existence of a pointed relabeling family `(α_Q, ω)` whenever `haarGraph H S'_H` is
connected. -/
theorem exists_isCase1RelabelingFamily {A : Type*} [CommGroup A] [Finite A]
    {H : Subgroup A} {S'_H : Set H} (hconn : (haarGraph H S'_H).Connected) :
    ∃ (α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H))
      (ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
        Nonempty (haarGraph K W_K ≃g haarGraph H S'_H) → ZMod 2 × K ≃ ZMod 2 × H),
      IsCase1RelabelingFamily A H S'_H α_Q ω := by
  classical
  have hex_α : ∀ (K : Subgroup A) (_ : K ≠ H) (hcard : Nat.card K = Nat.card H),
      ∃ α_Q : (A ⧸ K) ≃ (A ⧸ H), α_Q ((1 : A) : A ⧸ K) = ((1 : A) : A ⧸ H) := by
    intro K _ hcard
    have hcardQ : Nat.card (A ⧸ K) = Nat.card (A ⧸ H) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
      have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [hcard] at h1; exact Nat.mul_right_cancel Nat.card_pos (h1.symm.trans h2)
    let _ := Fintype.ofFinite (A ⧸ K); let _ := Fintype.ofFinite (A ⧸ H)
    let eQ : (A ⧸ K) ≃ (A ⧸ H) :=
      Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcardQ)
    exact ⟨eQ.trans (Equiv.swap (eQ ((1 : A) : A ⧸ K)) ((1 : A) : A ⧸ H)),
      Equiv.swap_apply_left _ _⟩
  have hex_ω : ∀ (K : Subgroup A) (_ : K ≠ H) (_ : Nat.card K = Nat.card H)
      (W_K : Set K) (_ : Nonempty (haarGraph K W_K ≃g haarGraph H S'_H)),
      ∃ ω : ZMod 2 × K ≃ ZMod 2 × H, ∃ U_H : Set H, IsSubgroupHaarRelabeling K H W_K U_H ω := by
    intro K _ _ W_K hiso
    obtain ⟨U_H, _, _, ω, _, _, _, _, _, hω_rel, _⟩ :=
      exists_sabidussi_relabeling_of_component_iso hconn (Classical.choice hiso).symm
    exact ⟨ω, U_H, hω_rel⟩
  refine ⟨fun K hKH hcard ↦ Classical.choose (hex_α K hKH hcard),
    fun K hKH hcard W_K hiso ↦ Classical.choose (hex_ω K hKH hcard W_K hiso),
    fun K hKH hcard ↦ ⟨(Classical.choose_spec (hex_α K hKH hcard)),
      fun W_K hiso ↦ Classical.choose_spec (hex_ω K hKH hcard W_K hiso)⟩⟩

private lemma exists_shifted_component_iso_of_haarGraph_iso {A : Type*} [CommGroup A]
    {S T : Set A} (hS : S.Nonempty) (hdisc : ¬ (haarGraph A S).Connected) {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) {H : Subgroup A}
    (hH : H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹))
    (hiso : Nonempty (haarGraph A S ≃g haarGraph A T)) :
    ∃ (b : A) (K : Subgroup A),
      Nonempty (haarGraph H (Subtype.val ⁻¹' (S * {a})) ≃g
        haarGraph K (Subtype.val ⁻¹' (T * {b}))) ∧
      (haarGraph A T).Reachable (0, 1) (1, b⁻¹) ∧
      K = Subgroup.closure ((T * {b}) * (T * {b})⁻¹) ∧
      S * {a} ⊆ (H : Set A) ∧ T * {b} ⊆ (K : Set A) ∧
      H < ⊤ ∧ K < ⊤ ∧ Nat.card K = Nat.card H ∧
      (haarGraph H (Subtype.val ⁻¹' (S * {a}))).Connected ∧
      (haarGraph K (Subtype.val ⁻¹' (T * {b}))).Connected ∧
      Nonempty (haarGraph A (S * {a}) ≃g haarGraph A T) := by
  subst hH
  obtain ⟨⟨t₀, ht₀⟩, hdiscT⟩ := nonempty_and_not_connected_of_haarGraph_iso hS hdisc hiso
  let b : A := t₀⁻¹
  have hb : (haarGraph A T).Reachable (0, 1) (1, b⁻¹) := by
    refine SimpleGraph.Adj.reachable ?_
    rw [haarGraph_adj_zero_one, inv_one, one_mul, inv_inv]; exact ht₀
  obtain ⟨⟨hS'_sub, _, hH_lt⟩, _, hconn_H, _⟩ :=
    haarGraph_disconnected_wreath_components hS hdisc ha
  obtain ⟨⟨hT'_sub, _, hK_lt⟩, _, hconn_K, _⟩ :=
    haarGraph_disconnected_wreath_components ⟨t₀, ht₀⟩ hdiscT hb
  rcases hiso with ⟨Φ⟩
  let Φ_S' : haarGraph A (S * {a}) ≃g haarGraph A S :=
    (isoOfPermMapGraphEq (permMapGraph_haarRightUpper_inv a S)).symm
  let Φ_T' : haarGraph A T ≃g haarGraph A (T * {b}) :=
    isoOfPermMapGraphEq (permMapGraph_haarRightUpper_inv b T)
  let f₀ := graphWreathBotFiberIsoOfIso hconn_H hconn_K
    (((pointedHaarGraphSubsetIsoWreath hS'_sub).symm.trans ((Φ_S'.trans Φ).trans Φ_T')).trans
      (pointedHaarGraphSubsetIsoWreath hT'_sub))
  have hcard_KH : Nat.card (Subgroup.closure ((T * {b}) * (T * {b})⁻¹)) =
      Nat.card (Subgroup.closure ((S * {a}) * (S * {a})⁻¹)) := by
    have hp := Nat.card_congr f₀.symm.toEquiv
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at hp
    exact Nat.mul_left_cancel two_pos hp
  exact ⟨b, _, ⟨f₀⟩, hb, rfl, hS'_sub, hT'_sub, hH_lt, hK_lt, hcard_KH, hconn_H, hconn_K,
    ⟨Φ_S'.trans Φ⟩⟩

/-- Commutative diagram factorization for disconnected Haar graphs of abelian groups: given
disconnected `haarGraph A S` with nonempty `S`, `(haarGraph A S).Reachable (0, 1) (1, a⁻¹)`,
`H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹)`, a relabeling family `(α_Q, ω)` satisfying
`IsCase1RelabelingFamily A H (Subtype.val ⁻¹' (S * {a})) α_Q ω`, and an ABCI-extension `T_H` for
`haarGraph H (Subtype.val ⁻¹' (S * {a}))`, every isomorphic `haarGraph A T` is reached either via
the `K = H` lifted component map or via the `K ≠ H` relabeled coset lift in
`case1GeneralABCIExtension A H (Subtype.val ⁻¹' (S * {a})) a α_Q ω T_H`. -/
theorem disconnected_figure2_solving_map {A : Type*} [CommGroup A] {S : Set A}
    (hS : S.Nonempty) (hdisc : ¬ (haarGraph A S).Connected) {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) {H : Subgroup A}
    (hH : H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹))
    {α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H)}
    {ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
      Nonempty (haarGraph K W_K ≃g haarGraph H (Subtype.val ⁻¹' (S * {a}))) →
      ZMod 2 × K ≃ ZMod 2 × H}
    (hFam : IsCase1RelabelingFamily A H (Subtype.val ⁻¹' (S * {a})) α_Q ω)
    {T_H : Set (Equiv.Perm (ZMod 2 × H))}
    (hExt_H : IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' (S * {a})) T_H)
    {T : Set A} (hiso : Nonempty (haarGraph A S ≃g haarGraph A T)) :
    ∃ (b : A) (K : Subgroup A),
      (haarGraph A T).Reachable (0, 1) (1, b⁻¹) ∧
      K = Subgroup.closure ((T * {b}) * (T * {b})⁻¹) ∧
      H < ⊤ ∧ K < ⊤ ∧ Nat.card K = Nat.card H ∧
      ∃ (U : Set A) (ψ_H t_H : Equiv.Perm (ZMod 2 × H)),
        U ⊆ (H : Set A) ∧ ψ_H ∈ haarIsoSet H ∧ ψ_H (0, 1) = (0, 1) ∧ t_H ∈ T_H ∧
        permMapGraph (liftComponentPermToHaar H (ψ_H * t_H)) (haarGraph A (S * {a})) =
          haarGraph A U ∧
        ((K = H ∧ U = T * {b} ∧
          permMapGraph (haarRightUpper b * liftComponentPermToHaar H (ψ_H * t_H) *
            (haarRightUpper a)⁻¹) (haarGraph A S) = haarGraph A T) ∨
         ∃ (hKH : K ≠ H) (hcard : Nat.card K = Nat.card H)
            (hiso_WS : Nonempty (haarGraph K (Subtype.val ⁻¹' (T * {b})) ≃g
              haarGraph H (Subtype.val ⁻¹' (S * {a})))),
          permMapGraph (liftCosetComponentEquiv (α_Q K hKH hcard)
            (ω K hKH hcard (Subtype.val ⁻¹' (T * {b})) hiso_WS)) (haarGraph A (T * {b})) =
            haarGraph A U ∧
          permMapGraph (haarRightUpper b * (liftCosetComponentEquiv (α_Q K hKH hcard)
            (ω K hKH hcard (Subtype.val ⁻¹' (T * {b})) hiso_WS))⁻¹ *
            liftComponentPermToHaar H (ψ_H * t_H) * (haarRightUpper a)⁻¹)
            (haarGraph A S) = haarGraph A T) := by
  let S'_H : Set H := Subtype.val ⁻¹' (S * {a})
  obtain ⟨b, K, ⟨f₀⟩, hb, hK_eq, hS'_sub, hT'_sub, hH_lt, hK_lt, hcard_KH, _, _, _⟩ :=
    exists_shifted_component_iso_of_haarGraph_iso hS hdisc ha hH hiso
  by_cases hKH : K = H
  · let U : Set A := T * {b}
    let U_H : Set H := Subtype.val ⁻¹' U
    have hT'_sub' : U ⊆ (H : Set A) := hKH ▸ hT'_sub
    let e_KH : K ≃* H := MulEquiv.subgroupCongr hKH
    have hU_pre_eq : e_KH '' (Subtype.val ⁻¹' U) = U_H := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, e_KH]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
        fun hy ↦ ⟨⟨y.1, hKH ▸ y.2⟩, hy, rfl⟩⟩
    have hiso_SU : Nonempty (haarGraph H S'_H ≃g haarGraph H U_H) :=
      ⟨f₀.trans ((haarGraphMulEquivIso e_KH (Subtype.val ⁻¹' U)).trans (haarGraphCongr hU_pre_eq))⟩
    obtain ⟨_, ⟨ψ₀, hψ₀, t_H, ht_H, rfl⟩, hs₀_map⟩ :=
      hExt_H.exists_iso_mul_smul_eq.1 (haarGraph H U_H) ⟨U_H, rfl⟩
        (isHaarObject_haarGraph H U_H) ((arePermIso_simpleGraph_iff _ _).mpr hiso_SU)
    rw [perm_smul_simpleGraph] at hs₀_map
    obtain ⟨V_H, β, h₀, ht_map, hβh₀, hψ_H_mem, hψ_H_01⟩ :=
      exists_abelian_bipartition_haarIsoSet_of_mul hψ₀ hs₀_map
    let ψ_H : Equiv.Perm (ZMod 2 × H) := haarLiftAutHom H β * haarRightUpper h₀
    have hcomp_map : permMapGraph (ψ_H * t_H) (haarGraph H S'_H) = haarGraph H U_H := by
      rw [permMapGraph_mul, ht_map, hβh₀]
    have hlift_map := permMapGraph_liftComponentPermToHaar hS'_sub hT'_sub' hcomp_map
    refine ⟨b, K, hb, hK_eq, hH_lt, hK_lt, hcard_KH, U, ψ_H, t_H, hT'_sub', hψ_H_mem, hψ_H_01,
      ht_H, hlift_map, Or.inl ⟨hKH, rfl, ?_⟩⟩
    rw [permMapGraph_mul, permMapGraph_haarRightUpper_inv, permMapGraph_mul, hlift_map,
      permMapGraph_haarRightUpper, mul_singleton_mul_inv_singleton]
  · let W_K : Set K := Subtype.val ⁻¹' (T * {b})
    have hiso_WS : Nonempty (haarGraph K W_K ≃g haarGraph H S'_H) := ⟨f₀.symm⟩
    obtain ⟨_, hω_all⟩ := hFam K hKH hcard_KH
    obtain ⟨U_H, _, _, e_ω, he_ω⟩ := hω_all W_K hiso_WS
    let U : Set A := Subtype.val '' U_H
    have hU_sub : U ⊆ (H : Set A) := by rintro _ ⟨u, _, rfl⟩; exact u.2
    have hU_pre : Subtype.val ⁻¹' U = U_H := Set.preimage_image_eq U_H Subtype.val_injective
    let e_ω' := e_ω.trans (haarGraphCongr hU_pre.symm)
    let δ := liftCosetComponentEquiv (α_Q K hKH hcard_KH) (ω K hKH hcard_KH W_K hiso_WS)
    have hδ_map : permMapGraph δ (haarGraph A (T * {b})) = haarGraph A U :=
      permMapGraph_liftCosetComponentEquiv (α_Q K hKH hcard_KH) hT'_sub hU_sub e_ω' he_ω
    have hiso_SU : Nonempty (haarGraph H S'_H ≃g haarGraph H U_H) := ⟨f₀.trans e_ω⟩
    obtain ⟨_, ⟨ψ₀, hψ₀, t_H, ht_H, rfl⟩, hs₀_map⟩ :=
      hExt_H.exists_iso_mul_smul_eq.1 (haarGraph H U_H) ⟨U_H, rfl⟩
        (isHaarObject_haarGraph H U_H) ((arePermIso_simpleGraph_iff _ _).mpr hiso_SU)
    rw [perm_smul_simpleGraph] at hs₀_map
    obtain ⟨V_H, β, h₀, ht_map, hβh₀, hψ_H_mem, hψ_H_01⟩ :=
      exists_abelian_bipartition_haarIsoSet_of_mul hψ₀ hs₀_map
    let ψ_H : Equiv.Perm (ZMod 2 × H) := haarLiftAutHom H β * haarRightUpper h₀
    have hcomp_map : permMapGraph (ψ_H * t_H) (haarGraph H S'_H) =
        haarGraph H (Subtype.val ⁻¹' U) := by rw [permMapGraph_mul, ht_map, hβh₀, hU_pre]
    have hlift_map := permMapGraph_liftComponentPermToHaar hS'_sub hU_sub hcomp_map
    have hδ_inv_map : permMapGraph δ⁻¹ (haarGraph A U) = haarGraph A (T * {b}) := by
      rw [← hδ_map, ← permMapGraph_mul, inv_mul_cancel, permMapGraph_one]
    refine ⟨b, K, hb, hK_eq, hH_lt, hK_lt, hcard_KH, U, ψ_H, t_H, hU_sub, hψ_H_mem, hψ_H_01,
      ht_H, hlift_map, Or.inr ⟨hKH, hcard_KH, hiso_WS, hδ_map, ?_⟩⟩
    rw [permMapGraph_mul, permMapGraph_haarRightUpper_inv, permMapGraph_mul, permMapGraph_mul,
      hlift_map, hδ_inv_map, permMapGraph_haarRightUpper, mul_singleton_mul_inv_singleton]

/-- General disconnected ABCI-extension criterion for abelian groups: if `haarGraph A S` is
disconnected with nonempty `S`, `(haarGraph A S).Reachable (0, 1) (1, a⁻¹)`,
`H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹)`, `(α_Q, ω)` satisfies
`IsCase1RelabelingFamily A H (Subtype.val ⁻¹' (S * {a})) α_Q ω`, and `T_H` is an ABCI-extension for
`haarGraph H (Subtype.val ⁻¹' (S * {a}))`, then
`case1GeneralABCIExtension A H (Subtype.val ⁻¹' (S * {a})) a α_Q ω T_H` is an ABCI-extension for
`haarGraph A S` and its left-normalized `haarIsoSet A`-product is a Haar-graph solving set for
`haarGraph A S`. -/
theorem disconnected_general_isABCIExtensionHaarGraph {A : Type*} [CommGroup A]
    {S : Set A} (hS : S.Nonempty) (hdisc : ¬ (haarGraph A S).Connected) {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) {H : Subgroup A}
    (hH : H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹))
    {α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H)}
    {ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
      Nonempty (haarGraph K W_K ≃g haarGraph H (Subtype.val ⁻¹' (S * {a}))) →
      ZMod 2 × K ≃ ZMod 2 × H}
    (hFam : IsCase1RelabelingFamily A H (Subtype.val ⁻¹' (S * {a})) α_Q ω)
    {T_H : Set (Equiv.Perm (ZMod 2 × H))}
    (hExt_H : IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' (S * {a})) T_H) :
    let Ext_A := case1GeneralABCIExtension A H (Subtype.val ⁻¹' (S * {a})) a α_Q ω T_H
    IsABCIExtensionHaarGraph A S Ext_A ∧
      IsHaarGraphSolvingSet A S
        {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
          s ∈ haarIsoSet A * Ext_A} := by
  let S'_H : Set H := Subtype.val ⁻¹' (S * {a})
  let Ext_A := case1GeneralABCIExtension A H S'_H a α_Q ω T_H
  have h1Ext : (1 : Equiv.Perm (ZMod 2 × A)) ∈ Ext_A := Or.inl (Or.inl rfl)
  have hnormExt := case1GeneralABCIExtension_mem_haarPart_zero_imp H S'_H a hFam hExt_H.2.1
  have hExtA : IsABCIExtensionHaarGraph A S Ext_A := by
    refine ⟨h1Ext, hnormExt, fun φ hφK _ ↦ ?_⟩
    rcases hφK with ⟨T, hT_eq⟩
    rw [perm_smul_simpleGraph] at hT_eq
    have hiso : Nonempty (haarGraph A S ≃g haarGraph A T) := ⟨isoOfPermMapGraphEq hT_eq.symm⟩
    obtain ⟨b, K, _, _, _, _, _, _, ψ_H, t_H, _, hψ_H_mem, hψ_H_01, ht_H, _, hbranch⟩ :=
      disconnected_figure2_solving_map hS hdisc ha hH hFam hExt_H hiso
    have hex_σ : ∃ σ ∈ Ext_A, permMapGraph σ (haarGraph A S) = haarGraph A T := by
      rcases hbranch with ⟨_, _, hmap⟩ | ⟨hKH, hcard, hiso_WS, _, hmap⟩
      · let σ := haarRightUpper b * liftComponentPermToHaar H (ψ_H * t_H) * (haarRightUpper a)⁻¹
        refine ⟨σ, Or.inl (Or.inr ⟨b, ψ_H, t_H, hψ_H_mem, hψ_H_01, ht_H, rfl⟩), hmap⟩
      · let σ := haarRightUpper b * (liftCosetComponentEquiv (α_Q K hKH hcard)
            (ω K hKH hcard (Subtype.val ⁻¹' (T * {b})) hiso_WS))⁻¹ *
            liftComponentPermToHaar H (ψ_H * t_H) * (haarRightUpper a)⁻¹
        have hmem : σ ∈ Ext_A := by
          dsimp only [Ext_A, case1GeneralABCIExtension]
          refine Or.inr ⟨b, K, hKH, hcard, Subtype.val ⁻¹' (T * {b}), hiso_WS, ψ_H, t_H,
            hψ_H_mem, hψ_H_01, ht_H, ?_⟩
          dsimp only [σ]
        exact ⟨σ, hmem, hmap⟩
    obtain ⟨σ, hσ_mem, hσ_map⟩ := hex_σ
    let v : Equiv.Perm (ZMod 2 × A) := φ⁻¹ * σ
    have hv_aut : v ∈ objAutSubgroup (haarGraph A S) := by
      rw [mem_objAutSubgroup_iff, show v = φ⁻¹ * σ from rfl, mul_smul, perm_smul_simpleGraph,
        perm_smul_simpleGraph, hσ_map, hT_eq, ← permMapGraph_mul, inv_mul_cancel, permMapGraph_one]
    refine ⟨v, hv_aut, σ, hσ_mem, ?_⟩
    have hφv : φ * v = σ := by dsimp [v]; group
    rw [hφv]
  exact ⟨hExtA, hExtA.isHaarSolvingSetObj_leftNormalized_iso_mul⟩

end GeneralDisconnectedExtension

/-! ### 4. Disconnected ABCI-Extension and ABCI-Graph Criteria under Sylow Structure -/

section SylowDisconnectedExtensionAndABCI

private lemma mem_map_conj_inv_iff {M : Type*} [Group M] (H : Subgroup M) (c x : M) :
    x ∈ H.map (MulAut.conj c⁻¹).toMonoidHom ↔ c * x * c⁻¹ ∈ H := by
  rw [Subgroup.mem_map]
  refine ⟨by rintro ⟨n, hn, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hn, fun hx ↦
    ⟨c * x * c⁻¹, hx, by change c⁻¹ * (c * x * c⁻¹) * (c⁻¹)⁻¹ = x; group⟩⟩

private lemma map_conj_inv_eq_iff_mul_inv_mem_normalizer {M : Type*} [Group M] (H : Subgroup M)
    (a b : M) :
    H.map (MulAut.conj a⁻¹).toMonoidHom = H.map (MulAut.conj b⁻¹).toMonoidHom ↔
      a * b⁻¹ ∈ Subgroup.normalizer (H : Set M) := by
  rw [SetLike.ext_iff, Subgroup.mem_normalizer_iff]
  simp_rw [mem_map_conj_inv_iff]
  refine ⟨fun h n ↦ ?_, fun h x ↦ ?_⟩
  · have hn := h (b⁻¹ * n * b)
    have hlhs : a * (b⁻¹ * n * b) * a⁻¹ = (a * b⁻¹) * n * (a * b⁻¹)⁻¹ := by group
    have hrhs : b * (b⁻¹ * n * b) * b⁻¹ = n := by group
    rw [hlhs, hrhs] at hn; exact hn.symm
  · have hx := h (b * x * b⁻¹)
    have hrhs : (a * b⁻¹) * (b * x * b⁻¹) * (a * b⁻¹)⁻¹ = a * x * a⁻¹ := by group
    rw [hrhs] at hx; exact hx.symm

/-- Explicit ABCI-extension `{1} ∪ ((1_{A/H} × T_H) * \bar{a}⁻¹)` for a disconnected Haar graph
`haarGraph A S` of an abelian group `A` whose Sylow subgroups are elementary abelian or cyclic,
with shift `a : A` and component subgroup `H : Subgroup A`. -/
noncomputable def case1SylowABCIExtension (A : Type*) [CommGroup A] (H : Subgroup A) (a : A)
    (T_H : Set (Equiv.Perm (ZMod 2 × H))) : Set (Equiv.Perm (ZMod 2 × A)) :=
  {1} ∪ {σ | ∃ t ∈ T_H, σ = liftComponentPermToHaar H t * (haarRightUpper a)⁻¹}

/-- Definitional unfolding of `case1SylowABCIExtension`. -/
lemma case1SylowABCIExtension_def (A : Type*) [CommGroup A] (H : Subgroup A) (a : A)
    (T_H : Set (Equiv.Perm (ZMod 2 × H))) :
    case1SylowABCIExtension A H a T_H =
      ({1} ∪ {σ | ∃ t ∈ T_H, σ = liftComponentPermToHaar H t * (haarRightUpper a)⁻¹}) := rfl

/-- Disconnected ABCI-extension reduction for finite abelian groups whose Sylow subgroups are
elementary abelian or cyclic: if `haarGraph A S` is disconnected with nonempty `S`,
`(haarGraph A S).Reachable (0, 1) (1, a⁻¹)`, `H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹)`, and
`T_H` is an ABCI-extension for `haarGraph H (Subtype.val ⁻¹' (S * {a}))`, then
`case1SylowABCIExtension A H a T_H` is an ABCI-extension for `haarGraph A S` and its
left-normalized `haarIsoSet A`-product is a Haar-graph solving set for `haarGraph A S`. -/
theorem disconnected_sylow_isABCIExtensionHaarGraph {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {S : Set A} (hS : S.Nonempty)
    (hdisc : ¬ (haarGraph A S).Connected) {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) {H : Subgroup A}
    (hH : H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹))
    {T_H : Set (Equiv.Perm (ZMod 2 × H))}
    (hExt_H : IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' (S * {a})) T_H) :
    IsABCIExtensionHaarGraph A S (case1SylowABCIExtension A H a T_H) ∧
      IsHaarGraphSolvingSet A S
        {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
          s ∈ haarIsoSet A * case1SylowABCIExtension A H a T_H} := by
  let S'_H : Set H := Subtype.val ⁻¹' (S * {a})
  let Ext_A := case1SylowABCIExtension A H a T_H
  have h1Ext : (1 : Equiv.Perm (ZMod 2 × A)) ∈ Ext_A := Or.inl rfl
  have hnormExt : ∀ σ ∈ Ext_A, σ (0, 1) ∈ haarPart A 0 → σ (0, 1) = (0, 1) := by
    rintro σ (rfl | ⟨t, ht, rfl⟩) h0
    · rfl
    · change liftComponentPermToHaar H t ((haarRightUpper a)⁻¹ (0, 1)) ∈ haarPart A 0 at h0
      rw [haarRightUpper_inv, haarRightUpper_apply_zero] at h0
      change liftComponentPermToHaar H t ((haarRightUpper a)⁻¹ (0, 1)) = (0, 1)
      rw [haarRightUpper_inv, haarRightUpper_apply_zero]
      exact liftComponentPermToHaar_mem_haarPart_zero_imp H (hExt_H.2.1 t ht) h0
  have hExtA : IsABCIExtensionHaarGraph A S Ext_A := by
    refine ⟨h1Ext, hnormExt, fun φ hφK _ ↦ ?_⟩
    rcases hφK with ⟨T, hT_eq⟩
    rw [perm_smul_simpleGraph] at hT_eq
    have hiso : Nonempty (haarGraph A S ≃g haarGraph A T) := ⟨isoOfPermMapGraphEq hT_eq.symm⟩
    obtain ⟨b, K, _, _, _, hS'_sub, hT'_sub, _, _, hcard_KH, hconn_H, hconn_K, ⟨Φ_S'T⟩⟩ :=
      exists_shifted_component_iso_of_haarGraph_iso hS hdisc ha hH hiso
    obtain ⟨α, hαK⟩ := exists_mulAut_map_eq_of_card_eq hA hcard_KH.symm
    let U : Set A := α '' (T * {b})
    have hU_sub : U ⊆ (H : Set A) := by
      rintro _ ⟨x, hx, rfl⟩; rw [← hαK]; exact ⟨x, hT'_sub hx, rfl⟩
    let e_KH : K ≃* H :=
      (K.equivMapOfInjective α.toMonoidHom α.injective).trans (MulEquiv.subgroupCongr hαK)
    have hU_pre_eq : Subtype.val ⁻¹' U = e_KH '' (Subtype.val ⁻¹' (T * {b})) := by
      ext y; simp only [Set.mem_preimage, U, Set.mem_image]
      exact ⟨fun ⟨x, hxT', hxy⟩ ↦ ⟨⟨x, hT'_sub hxT'⟩, hxT', Subtype.ext hxy⟩,
        fun ⟨x, hxT', heq⟩ ↦ heq ▸ ⟨x.1, hxT', rfl⟩⟩
    have hconn_U : (haarGraph H (Subtype.val ⁻¹' U)).Connected := by
      rw [hU_pre_eq]; exact connected_of_iso hconn_K (haarGraphMulEquivIso e_KH _)
    have hmap_TU : permMapGraph (haarLiftAutHom A α * (haarRightUpper b)⁻¹) (haarGraph A T) =
        haarGraph A U := by
      rw [permMapGraph_mul, permMapGraph_haarRightUpper_inv, permMapGraph_haarLiftAut]
    have hiso_S'U : Nonempty (haarGraph A (S * {a}) ≃g haarGraph A U) :=
      ⟨Φ_S'T.trans (isoOfPermMapGraphEq hmap_TU)⟩
    have hSol_H := hExt_H.isHaarSolvingSetObj_leftNormalized_iso_mul
    obtain ⟨hiso_HU, _, _, _⟩ :=
      disconnected_aligned_iso_by_component_solvingSet hS'_sub hconn_H hU_sub hconn_U hSol_H
        hiso_S'U
    obtain ⟨_, ⟨ψ₀, hψ₀, t_H, ht_H, rfl⟩, hs₀_H⟩ :=
      hExt_H.exists_iso_mul_smul_eq.1 (haarGraph H (Subtype.val ⁻¹' U)) ⟨_, rfl⟩
        (isHaarObject_haarGraph H _) ((arePermIso_simpleGraph_iff _ _).mpr hiso_HU)
    rw [perm_smul_simpleGraph] at hs₀_H
    obtain ⟨V_H, β, h₀, ht_map, hβh₀, _, _⟩ :=
      exists_abelian_bipartition_haarIsoSet_of_mul hψ₀ hs₀_H
    obtain ⟨α_β, _, hα_β_ext⟩ :=
      (isHomogeneousGroup_of_isElementaryAbelianOrCyclicSylow hA).exists_mulAut_extend_aut H β
    let V : Set A := Subtype.val '' V_H
    have hV_sub : V ⊆ (H : Set A) := by rintro _ ⟨v, _, rfl⟩; exact v.2
    have hV_pre : Subtype.val ⁻¹' V = V_H := Set.preimage_image_eq V_H Subtype.val_injective
    have hlift_t : permMapGraph (liftComponentPermToHaar H t_H) (haarGraph A (S * {a})) =
        haarGraph A V :=
      permMapGraph_liftComponentPermToHaar hS'_sub hV_sub (hV_pre.symm ▸ ht_map)
    have hβ_set : β '' (V_H * {h₀⁻¹}) = Subtype.val ⁻¹' U := by
      rw [permMapGraph_mul, permMapGraph_haarRightUpper, permMapGraph_haarLiftAut,
        haarGraph_eq_iff] at hβh₀
      exact hβh₀
    have hVU_set : α_β '' (V * {(h₀ : A)⁻¹}) = U := by
      ext y; simp only [Set.mem_image, Set.mem_mul, Set.mem_singleton_iff, V]
      constructor
      · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, _, rfl, rfl⟩, rfl⟩
        have hval : (v : A) * (h₀ : A)⁻¹ = ((v * h₀⁻¹ : H) : A) := rfl
        rw [hval, hα_β_ext (v * h₀⁻¹)]
        exact (hβ_set ▸ ⟨v * h₀⁻¹, ⟨v, hv, h₀⁻¹, rfl, rfl⟩, rfl⟩ :
          β (v * h₀⁻¹) ∈ Subtype.val ⁻¹' U)
      · intro hyU
        have hy_pre : (⟨y, hU_sub hyU⟩ : H) ∈ β '' (V_H * {h₀⁻¹}) := hβ_set.symm ▸ hyU
        rcases hy_pre with ⟨_, ⟨v, hv, _, rfl, rfl⟩, hβeq⟩
        refine ⟨(v : A) * (h₀ : A)⁻¹, ⟨(v : A), ⟨v, hv, rfl⟩, (h₀ : A)⁻¹, rfl, rfl⟩, ?_⟩
        have hval : (v : A) * (h₀ : A)⁻¹ = ((v * h₀⁻¹ : H) : A) := rfl
        rw [hval, hα_β_ext (v * h₀⁻¹), hβeq]
    have hmap_VU :
        permMapGraph (haarLiftAutHom A α_β * haarRightUpper (h₀ : A)) (haarGraph A V) =
          haarGraph A U := by
      rw [permMapGraph_mul, permMapGraph_haarRightUpper, permMapGraph_haarLiftAut, hVU_set]
    have hmap_UT :
        permMapGraph (haarRightUpper b * haarLiftAutHom A α⁻¹) (haarGraph A U) =
          haarGraph A T := by
      have hinv : (haarLiftAutHom A α * (haarRightUpper b)⁻¹)⁻¹ =
          haarRightUpper b * haarLiftAutHom A α⁻¹ := by rw [mul_inv_rev, inv_inv, map_inv]
      rw [← hmap_TU, ← hinv, ← permMapGraph_mul, inv_mul_cancel, permMapGraph_one]
    let γ : MulAut A := α⁻¹ * α_β
    let g_A : A := γ⁻¹ b * (h₀ : A)
    let Ψ_iso : Equiv.Perm (ZMod 2 × A) := haarLiftAutHom A γ * haarRightUpper g_A
    have hΨ_eq : Ψ_iso =
        (haarRightUpper b * haarLiftAutHom A α⁻¹) *
          (haarLiftAutHom A α_β * haarRightUpper (h₀ : A)) := by
      have hcomm : haarLiftAutHom A γ * haarRightUpper (γ⁻¹ b) =
          haarRightUpper b * haarLiftAutHom A γ := by
        rw [haarLiftAut_mul_haarRightUpper, MulAut.apply_inv_self]
      calc
        Ψ_iso = (haarLiftAutHom A γ * haarRightUpper (γ⁻¹ b)) * haarRightUpper (h₀ : A) := by
          dsimp [Ψ_iso, g_A]; rw [haarRightUpper_mul, mul_assoc]
        _ = (haarRightUpper b * haarLiftAutHom A α⁻¹) *
              (haarLiftAutHom A α_β * haarRightUpper (h₀ : A)) := by
          rw [hcomm]; dsimp [γ]; rw [map_mul]; group
    let σ : Equiv.Perm (ZMod 2 × A) := liftComponentPermToHaar H t_H * (haarRightUpper a)⁻¹
    have hmap_ST : permMapGraph (Ψ_iso * σ) (haarGraph A S) = haarGraph A T := by
      calc
        permMapGraph (Ψ_iso * σ) (haarGraph A S)
            = permMapGraph Ψ_iso (permMapGraph σ (haarGraph A S)) :=
          permMapGraph_mul Ψ_iso σ (haarGraph A S)
        _ = permMapGraph Ψ_iso (haarGraph A V) :=
          congrArg (permMapGraph Ψ_iso) (by
            rw [show σ = liftComponentPermToHaar H t_H * (haarRightUpper a)⁻¹ from rfl,
              permMapGraph_mul, permMapGraph_haarRightUpper_inv, hlift_t])
        _ = haarGraph A T := by
          rw [hΨ_eq, permMapGraph_mul, hmap_VU, hmap_UT]
    let v : Equiv.Perm (ZMod 2 × A) := φ⁻¹ * (Ψ_iso * σ)
    have hv_aut : v ∈ objAutSubgroup (haarGraph A S) := by
      rw [mem_objAutSubgroup_iff, show v = φ⁻¹ * (Ψ_iso * σ) from rfl, mul_smul,
        perm_smul_simpleGraph, perm_smul_simpleGraph, hmap_ST, hT_eq, ← permMapGraph_mul,
        inv_mul_cancel, permMapGraph_one]
    refine ⟨v, hv_aut, σ, Or.inr ⟨t_H, ht_H, rfl⟩, ?_⟩
    rw [map_conj_inv_eq_iff_mul_inv_mem_normalizer]
    have hmul_eq : (φ * v) * σ⁻¹ = Ψ_iso := by dsimp [v]; group
    rw [hmul_eq]
    exact haarIsoSet_subset_normalizer A ⟨0, γ, g_A, by simp [Ψ_iso]⟩
  exact ⟨hExtA, hExtA.isHaarSolvingSetObj_leftNormalized_iso_mul⟩

/-- For any group `G`, the empty Haar graph `haarGraph G ∅` is an ABCI-graph of `G`. -/
theorem isABCIGraph_empty (G : Type*) [Group G] : IsABCIGraph G (∅ : Set G) := by
  intro T
  refine ⟨?_, fun ⟨ψ, _, hmap⟩ ↦ hmap ▸ ⟨isoPermMapGraph ψ (haarGraph G ∅)⟩⟩
  rintro ⟨Φ⟩
  have hT_emp : T = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
    have hadj : (haarGraph G T).Adj (0, 1) (1, x) := by
      rw [haarGraph_adj_zero_one, inv_one, one_mul]; exact hx
    let u₀ : ZMod 2 × G := Φ.symm (0, 1)
    let v₀ : ZMod 2 × G := Φ.symm (1, x)
    have hadj0 : (haarGraph G (∅ : Set G)).Adj u₀ v₀ := Φ.symm.map_rel_iff.mpr hadj
    rw [haarGraph_empty] at hadj0; exact hadj0
  subst hT_emp; exact ⟨1, one_mem_haarIsoSet G, permMapGraph_one _⟩

/-- On any group `G`, `IsABCIGraph G` is invariant across isomorphic Haar graphs of `G`. -/
theorem IsABCIGraph.of_iso {G : Type*} [Group G] {S₁ S₂ : Set G} (h₁ : IsABCIGraph G S₁)
    (hiso : Nonempty (haarGraph G S₁ ≃g haarGraph G S₂)) :
    IsABCIGraph G S₂ := by
  obtain ⟨ψ₀, hψ₀, hmap₀⟩ := (h₁ S₂).mp hiso
  have hnorm₀ := haarIsoSet_subset_normalizer G hψ₀
  intro T
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨ψ, _, hmap⟩ ↦ hmap ▸ ⟨isoPermMapGraph ψ (haarGraph G S₂)⟩⟩
  obtain ⟨ψ₁, hψ₁, hmap₁⟩ := (h₁ T).mp ⟨hiso.some.trans Φ⟩
  have hnorm₁ := haarIsoSet_subset_normalizer G hψ₁
  have hprod_map : permMapGraph (ψ₁ * ψ₀⁻¹) (haarGraph G S₂) = haarGraph G T := by
    rw [← hmap₀, ← permMapGraph_mul, mul_assoc, inv_mul_cancel, mul_one, hmap₁]
  exact (exists_normalizer_smul_eq_iff_haarIsoSet (isHaarObject_haarGraph G S₂)).mp
    ⟨ψ₁ * ψ₀⁻¹, mul_mem hnorm₁ (inv_mem hnorm₀), hprod_map⟩

/-- Transport of `IsABCIGraph` along a group isomorphism `e : G₁ ≃* G₂`. -/
theorem IsABCIGraph.map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {W : Set G₁} (hW : IsABCIGraph G₁ W) :
    IsABCIGraph G₂ (e '' W) := by
  intro T₂
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨ψ, _, hmap⟩ ↦ hmap ▸ ⟨isoPermMapGraph ψ (haarGraph G₂ (e '' W))⟩⟩
  let T₁ : Set G₁ := e.symm '' T₂
  have heT₁ : e '' T₁ = T₂ := by
    ext y; simp only [T₁, Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  have hiso₁ : Nonempty (haarGraph G₁ W ≃g haarGraph G₁ T₁) :=
    ⟨((haarGraphMulEquivIso e W).trans Φ).trans
      ((haarGraphMulEquivIso e T₁).trans (haarGraphCongr heT₁)).symm⟩
  obtain ⟨_, ⟨i, γ₁, g₁, rfl⟩, hmap₁⟩ := (hW T₁).mp hiso₁
  let γ₂ : MulAut G₂ := e.symm.trans (γ₁.trans e)
  let g₂ : G₂ := e g₁
  have himg_shift (U : Set G₁) :
      γ₂ '' ((e '' U) * {g₂⁻¹}) = e '' (γ₁ '' (U * {g₁⁻¹})) := by
    ext y
    simp only [Set.mem_image, Set.mem_mul, Set.mem_singleton_iff, γ₂, g₂, MulEquiv.trans_apply]
    exact ⟨by rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, _, rfl, rfl⟩, rfl⟩
              refine ⟨γ₁ (u * g₁⁻¹), ⟨u * g₁⁻¹, ⟨u, hu, g₁⁻¹, rfl, rfl⟩, rfl⟩, ?_⟩
              rw [← map_inv, ← map_mul, e.symm_apply_apply],
      by rintro ⟨_, ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩, rfl⟩
         refine ⟨e u * (e g₁)⁻¹, ⟨e u, ⟨u, hu, rfl⟩, (e g₁)⁻¹, rfl, rfl⟩, ?_⟩
         rw [← map_inv, ← map_mul, e.symm_apply_apply]⟩
  refine ⟨(if i = 0 then 1 else haarSwap G₂) * haarLiftAutHom G₂ γ₂ * haarRightUpper g₂,
    ⟨i, γ₂, g₂, rfl⟩, ?_⟩
  rcases zmodTwo_cases i with rfl | rfl
  · simp only [↓reduceIte, one_mul, permMapGraph_mul, permMapGraph_haarRightUpper,
      permMapGraph_haarLiftAut] at hmap₁ ⊢
    rw [haarGraph_eq_iff, himg_shift, haarGraph_eq_iff.mp hmap₁, heT₁]
  · simp only [one_ne_zero, ↓reduceIte, permMapGraph_mul, permMapGraph_haarRightUpper,
      permMapGraph_haarLiftAut, permMapGraph_haarSwap] at hmap₁ ⊢
    have hinv_img (V : Set G₁) : (e '' V)⁻¹ = e '' V⁻¹ := by
      ext y; simp only [Set.mem_inv, Set.mem_image]
      exact ⟨by rintro ⟨x, hx, hxy⟩; exact ⟨x⁻¹, by simpa using hx, by rw [map_inv, hxy, inv_inv]⟩,
        by rintro ⟨x, hx, rfl⟩; exact ⟨x⁻¹, by simpa using hx, map_inv e x⟩⟩
    rw [haarGraph_eq_iff, himg_shift, hinv_img, haarGraph_eq_iff.mp hmap₁, heT₁]

/-- Shifted-component ABCI criterion for disconnected Haar graphs of finite abelian groups whose
Sylow subgroups are elementary abelian or cyclic: if `haarGraph A S` is disconnected with nonempty
`S`, `(haarGraph A S).Reachable (0, 1) (1, a⁻¹)`, `H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹)`,
and the shifted component Haar graph `haarGraph H (Subtype.val ⁻¹' (S * {a}))` is an ABCI-graph of
`H`, then `haarGraph A S` is an ABCI-graph of `A`. (See `cor_4_28_homocyclic_counterexample` in
`SylowAbelian.lean` for why homocyclicity alone is insufficient.) -/
theorem disconnected_sylow_isABCIGraph_of_shifted_component {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {S : Set A} (hS : S.Nonempty)
    (hdisc : ¬ (haarGraph A S).Connected) {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) {H : Subgroup A}
    (hH : H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹))
    (hABCI_H : IsABCIGraph H (Subtype.val ⁻¹' (S * {a}))) :
    IsABCIGraph A S := by
  let S'_H : Set H := Subtype.val ⁻¹' (S * {a})
  have hmul1 : haarIsoSet H * ({1} : Set (Equiv.Perm (ZMod 2 × H))) = haarIsoSet H := by
    ext x; simp
  have hSol_H : IsHaarGraphSolvingSet H S'_H (haarIsoSet H * ({1} : Set _)) := by
    rw [hmul1]; exact (isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet H S'_H).mp hABCI_H
  have hExt_H : IsABCIExtensionHaarGraph H S'_H {1} :=
    (isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph H S'_H (Set.mem_singleton 1)
      (by rintro _ rfl; rfl)).mp hSol_H
  obtain ⟨hExt_A, _⟩ := disconnected_sylow_isABCIExtensionHaarGraph hA hS hdisc ha hH hExt_H
  have h1A : (1 : Equiv.Perm (ZMod 2 × A)) ∈ case1SylowABCIExtension A H a {1} := Or.inl rfl
  have hfixA : ∀ σ ∈ case1SylowABCIExtension A H a {1}, σ (0, 1) = (0, 1) := by
    rintro σ (rfl | ⟨t, ht, rfl⟩)
    · rfl
    · rw [Set.mem_singleton_iff] at ht; subst ht
      change liftComponentPermToHaar H 1 ((haarRightUpper a)⁻¹ (0, 1)) = (0, 1)
      rw [liftComponentPermToHaar_one, Equiv.Perm.one_apply, haarRightUpper_inv,
        haarRightUpper_apply_zero]
  have hSol_A : IsHaarGraphSolvingSet A S (haarIsoSet A * case1SylowABCIExtension A H a {1}) :=
    (isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph A S h1A hfixA).mpr hExt_A
  have hsub_iso : haarIsoSet A * case1SylowABCIExtension A H a {1} = haarIsoSet A := by
    apply Set.Subset.antisymm
    · rintro _ ⟨ψ, ⟨i, α, g, rfl⟩, σ, hσ, rfl⟩
      rcases hσ with rfl | ⟨t, ht, rfl⟩
      · exact ⟨i, α, g, by simp⟩
      · rw [Set.mem_singleton_iff] at ht; subst ht
        refine ⟨i, α, g * a⁻¹, ?_⟩
        change (if i = 0 then 1 else haarSwap A) * haarLiftAutHom A α * haarRightUpper g *
            (liftComponentPermToHaar H 1 * (haarRightUpper a)⁻¹) =
          (if i = 0 then 1 else haarSwap A) * haarLiftAutHom A α * haarRightUpper (g * a⁻¹)
        rw [liftComponentPermToHaar_one, one_mul, haarRightUpper_inv, haarRightUpper_mul]
        group
    · exact fun ψ hψ ↦ ⟨ψ, hψ, 1, Or.inl rfl, mul_one ψ⟩
  rw [hsub_iso] at hSol_A
  exact (isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet A S).mpr hSol_A

/-- Component-isomorphism ABCI criterion for disconnected Haar graphs of finite abelian groups
whose Sylow subgroups are elementary abelian or cyclic: if `haarGraph A S` is disconnected and
either `S = ∅` or some connected component of `haarGraph A S` is isomorphic as a simple graph to an
ABCI-graph `haarGraph K W` of a subgroup `K ≤ A`, then `haarGraph A S` is an ABCI-graph of `A`.
(See `cor_4_28_homocyclic_counterexample` in `SylowAbelian.lean` for the homocyclic counterexample
on `Multiplicative (ZMod 9 × ZMod 9)`.) -/
theorem disconnected_sylow_isABCIGraph {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {S : Set A}
    (hdisc : ¬ (haarGraph A S).Connected)
    (hcomp : S = ∅ ∨ ∃ (K : Subgroup A) (W : Set K) (C : (haarGraph A S).ConnectedComponent),
      IsABCIGraph K W ∧ Nonempty (C.toSimpleGraph ≃g haarGraph K W)) :
    IsABCIGraph A S := by
  by_cases hS : S.Nonempty
  · rcases hcomp with rfl | ⟨K, W, C, hABCI_KW, ⟨iso_CK⟩⟩
    · exact False.elim (Set.not_nonempty_empty hS)
    · obtain ⟨s₀, hs₀⟩ := hS
      let a : A := s₀⁻¹
      have ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹) := by
        refine SimpleGraph.Adj.reachable ?_
        rw [haarGraph_adj_zero_one, inv_one, one_mul, inv_inv]; exact hs₀
      let S' := S * {a}
      let H : Subgroup A := Subgroup.closure (S' * S'⁻¹)
      let S'_H : Set H := Subtype.val ⁻¹' S'
      obtain ⟨⟨hS'_sub, _, _⟩, _, hconn_H, _⟩ :=
        haarGraph_disconnected_wreath_components ⟨s₀, hs₀⟩ hdisc ha
      have hiso_CH : Nonempty (C.toSimpleGraph ≃g haarGraph H S'_H) := by
        refine C.ind fun v₀ ↦ ?_
        let Φ_shift : haarGraph A S ≃g haarGraph A S' :=
          isoOfPermMapGraphEq (permMapGraph_haarRightUpper_inv a S)
        obtain ⟨iso_S'⟩ := haarGraphSubsetComponentIso hS'_sub hconn_H
          ((haarGraph A S').connectedComponentMk (Φ_shift v₀))
        exact ⟨(connectedComponentMapIso Φ_shift v₀).trans iso_S'⟩
      let iso_KH : haarGraph K W ≃g haarGraph H S'_H := iso_CK.symm.trans hiso_CH.some
      have hcard_HK : Nat.card H = Nat.card K := by
        have hp := Nat.card_congr iso_KH.symm.toEquiv
        rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at hp
        exact Nat.mul_left_cancel two_pos hp
      obtain ⟨α, hαK⟩ := exists_mulAut_map_eq_of_card_eq hA hcard_HK
      let e_KH : K ≃* H :=
        (K.equivMapOfInjective α.toMonoidHom α.injective).trans (MulEquiv.subgroupCongr hαK)
      have hABCI_eW : IsABCIGraph H (e_KH '' W) := hABCI_KW.map_mulEquiv e_KH
      have hiso_eW_S' : Nonempty (haarGraph H (e_KH '' W) ≃g haarGraph H S'_H) :=
        ⟨(haarGraphMulEquivIso e_KH W).symm.trans iso_KH⟩
      exact disconnected_sylow_isABCIGraph_of_shifted_component hA ⟨s₀, hs₀⟩ hdisc ha rfl
        (hABCI_eW.of_iso hiso_eW_S')
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS; exact isABCIGraph_empty A

/-- Intended-domain witness on the non-cyclic elementary abelian `3`-group
`A = Multiplicative (ZMod 3 × ZMod 3)` (`|A| = 9`) with a non-subgroup shifted coset
`S = (H₁ : Set A) * {a⁻¹}` (`(1 : A) ∉ S`), certifying joint satisfiability of the hypotheses of
`disconnected_sylow_isABCIExtensionHaarGraph` and `disconnected_sylow_isABCIGraph` and concluding
`IsABCIGraph A S`. -/
theorem case1_zmod3_sq_shifted_coset_witness :
    let A := Multiplicative (ZMod 3 × ZMod 3)
    let H₁ : Subgroup A :=
      { carrier := {x : A | (Multiplicative.toAdd x).2 = 0}
        one_mem' := rfl
        mul_mem' := fun {x y} hx hy ↦ by
          change (Multiplicative.toAdd x + Multiplicative.toAdd y).2 = 0
          rw [Prod.snd_add, hx, hy, add_zero]
        inv_mem' := fun {x} hx ↦ by
          change (-Multiplicative.toAdd x).2 = 0
          rw [Prod.snd_neg, hx, neg_zero] }
    let a : A := Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3))
    let S : Set A := (H₁ : Set A) * {a⁻¹}
    ¬ IsCyclic A ∧ IsElementaryAbelianOrCyclicSylow A ∧ S.Nonempty ∧ (1 : A) ∉ S ∧
      ¬ (haarGraph A S).Connected ∧ (haarGraph A S).Reachable (0, 1) (1, a⁻¹) ∧
      Subgroup.closure ((S * {a}) * (S * {a})⁻¹) = H₁ ∧ IsABCIGraph A S := by
  intro A H₁ a S
  have hexp3 (x : A) : x ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    change 3 • Multiplicative.toAdd x = (0 : ZMod 3 × ZMod 3)
    ext <;> simp [nsmul_eq_mul, (by decide : (3 : ZMod 3) = 0)]
  have hcardA : Nat.card A = 9 := by
    change Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hnot_cyc : ¬ IsCyclic A := by
    intro hcyc; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
    have hord : orderOf g = 9 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardA]
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one (hexp3 g)
    rw [hord] at hdvd; exact absurd hdvd (by decide)
  have hSylow : IsElementaryAbelianOrCyclicSylow A := by
    rw [isElementaryAbelianOrCyclicSylow_comm_iff]
    intro p hpFact P
    by_cases hp3 : p = 3
    · subst hp3; exact Or.inr fun x ↦ Subtype.ext (hexp3 x.1)
    · left
      obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
      have hdvd9 : p ^ k ∣ 3 ^ 2 := by
        change p ^ k ∣ 9; rw [← hk, ← hcardA]; exact (P : Subgroup A).card_subgroup_dvd_card
      have hk0 : k = 0 := by
        by_contra hkne
        have hp_dvd : p ∣ 3 ^ 2 := (dvd_pow_self p hkne).trans hdvd9
        rcases (Nat.dvd_prime Nat.prime_three).mp (hpFact.out.dvd_of_dvd_pow hp_dvd) with hp1 | hp3'
        · exact hpFact.out.ne_one hp1
        · exact hp3 hp3'
      have hcard1 : Nat.card P = 1 := by rw [hk, hk0, pow_zero]
      have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hcard1.le
      infer_instance
  have hS_ne : S.Nonempty := ⟨1 * a⁻¹, ⟨1, H₁.one_mem, a⁻¹, rfl, rfl⟩⟩
  have h1_not_S : (1 : A) ∉ S := by
    rintro ⟨h, hh, _, rfl, hmul⟩
    have hmem : a ∈ H₁ := (eq_of_mul_inv_eq_one hmul).symm ▸ hh
    exact (by decide : (1 : ZMod 3) ≠ 0) hmem
  have hSa_eq : S * {a} = (H₁ : Set A) := by
    dsimp [S]; have h := mul_singleton_mul_inv_singleton (H₁ : Set A) a⁻¹; rwa [inv_inv] at h
  have hH₁_lt : H₁ < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hm : a ∈ H₁ := by rw [htop]; trivial
    exact (by decide : (1 : ZMod 3) ≠ 0) hm
  have hdisc : ¬ (haarGraph A S).Connected := by
    intro hconn; apply haarGraph_subgroup_not_connected_of_lt_top hH₁_lt; rw [← hSa_eq]
    exact connected_of_iso hconn (isoOfPermMapGraphEq (permMapGraph_haarRightUpper_inv a S))
  have ha_reach : (haarGraph A S).Reachable (0, 1) (1, a⁻¹) := by
    refine SimpleGraph.Adj.reachable ?_
    rw [haarGraph_adj_zero_one, inv_one, one_mul]; exact ⟨1, H₁.one_mem, a⁻¹, rfl, one_mul a⁻¹⟩
  have hcl_eq : Subgroup.closure ((S * {a}) * (S * {a})⁻¹) = H₁ := by
    obtain ⟨⟨_, hcl_S', _⟩, _, _, _⟩ :=
      haarGraph_disconnected_wreath_components hS_ne hdisc ha_reach
    rw [hcl_S', hSa_eq, Subgroup.closure_eq]
  have hABCI_H₁ : IsABCIGraph H₁ (Subtype.val ⁻¹' (S * {a})) := by
    have hpre : (Subtype.val ⁻¹' (S * {a}) : Set H₁) = Set.univ := by ext x; simp [hSa_eq]
    rw [hpre]; exact isABCIGraph_univ H₁
  exact ⟨hnot_cyc, hSylow, hS_ne, h1_not_S, hdisc, ha_reach, hcl_eq,
    disconnected_sylow_isABCIGraph_of_shifted_component hSylow hS_ne hdisc ha_reach hcl_eq.symm
      hABCI_H₁⟩

end SylowDisconnectedExtensionAndABCI

end Papers.arxiv_2411_07652
