module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   Accumulate", arXiv:2405.08239, https://arxiv.org/abs/2405.08239, DOI:
   https://doi.org/10.1093/imrn/rnae289. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Blowup

/-!
# Hypergraph Ladders, Extended Ladders, and Zycles

Canonical definitions and basic embedding, homomorphism, and $k$-partiteness properties of the
$k$-uniform ladders $L^{(k)}_\ell$, single-apex-extended ladders $L^{(k)}_\ell(m)$, and
$k$-uniform zycles $Z^{(k)}_\ell$ introduced in Section 3 of David Conlon and Bjarne Schülke,
*Hypergraphs Accumulate* (`arXiv:2405.08239`).

## Main declarations

- `Papers.arxiv_2405_08239.ladderRung`, `ladder`, `mem_edges_ladder_iff`,
  `ladder_embeds_succ`, `ladder_embeds_of_le`, `isPartite_ladder_one`, `not_isPartite_ladder_two`,
  `ladder_embeds_uniformBlowup_complete`
- `Papers.arxiv_2405_08239.extLadder`, `extLadderIsoBlowupVertex`, `extLadder_embeds_iff`
- `Papers.arxiv_2405_08239.zycleRung`, `zycle`, `mem_edges_zycle_iff`,
  `zycle_isHom_of_dvd`, `ladder_isHom_zycle`, `zycleFamily`,
  `not_embeds_zycle_of_isFree_zycleFamily`

## Source correspondence

- `main.tex` (Section 3, lines 584–599, 643–651): definitions of
  $L^{(k)}_\ell$, $L^{(k)}_\ell(m)$, and $Z^{(k)}_\ell$; $k$-partiteness of $L^{(k)}_1$ vs.\
  non-$k$-partiteness of $L^{(k)}_2$; embedding of $L^{(k)}_\ell$ into a blow-up of
  $K^{(k)}_{2(k - 1) + 1}$; cycling homomorphism $Z^{(k)}_d \to Z^{(k)}_m$ for $m \mid d$; and
  homomorphism $L^{(k)}_\ell \to Z^{(k)}_m$.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2405_08239

/-! ### 1. $k$-uniform ladders $L^{(k)}_\ell$ -/

section Ladders

/-- Vertex type `(Fin ℓ × Fin (k - 1)) ⊕ Unit` of the $k$-uniform ladder $L^{(k)}_\ell$, where
`Sum.inl (i, j)` represents $v_{i, j}$ and `Sum.inr ()` represents the apex vertex $t$. -/
abbrev LadderVertex (k ℓ : ℕ) : Type := (Fin ℓ × Fin (k - 1)) ⊕ Unit

/-- The $i$-th rung `{Sum.inl (i, j) | j : Fin (k - 1)}` of size `k - 1` inside
`LadderVertex k ℓ`. -/
def ladderRung (k ℓ : ℕ) (i : Fin ℓ) : Finset (LadderVertex k ℓ) :=
  (univ : Finset (Fin (k - 1))).image fun j ↦ Sum.inl (i, j)

/-- Definitional unfolding of `ladderRung k ℓ i`. -/
lemma ladderRung_def (k ℓ : ℕ) (i : Fin ℓ) :
    ladderRung k ℓ i = (univ : Finset (Fin (k - 1))).image fun j ↦ Sum.inl (i, j) := by rfl

@[simp, grind =] lemma mem_ladderRung_iff {k ℓ : ℕ} {i : Fin ℓ} {x : LadderVertex k ℓ} :
    x ∈ ladderRung k ℓ i ↔ ∃ j : Fin (k - 1), Sum.inl (i, j) = x := by
  simp [ladderRung_def]

@[simp, grind =] lemma card_ladderRung (k ℓ : ℕ) (i : Fin ℓ) :
    #(ladderRung k ℓ i) = k - 1 := by
  rw [ladderRung_def, card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2,
    card_univ, Fintype.card_fin]

private lemma notMem_ladderRung_of_ne {k ℓ : ℕ} {i i' : Fin ℓ} (hii' : i ≠ i')
    (j : Fin (k - 1)) : Sum.inl (i', j) ∉ ladderRung k ℓ i := by
  rw [mem_ladderRung_iff]; rintro ⟨j', hEq⟩
  exact hii' (Prod.mk.inj (Sum.inl.inj hEq)).1

private lemma inr_notMem_ladderRung (k ℓ : ℕ) (i : Fin ℓ) :
    Sum.inr () ∉ ladderRung k ℓ i := by
  rw [mem_ladderRung_iff]; rintro ⟨_, hEq⟩; exact Sum.inl_ne_inr hEq

/-- The raw finset of hyperedges of the $k$-uniform ladder $L^{(k)}_\ell$. -/
def ladderEdges (k ℓ : ℕ) : Finset (Finset (LadderVertex k ℓ)) :=
  (univ.biUnion fun i : Fin ℓ ↦
    if h : i.1 + 1 < ℓ then
      (univ : Finset (Fin (k - 1))).image fun j ↦
        insert (Sum.inl (⟨i.1 + 1, h⟩, j)) (ladderRung k ℓ i)
    else ∅) ∪
  (if hℓ : 0 < ℓ then
    {insert (Sum.inr ()) (ladderRung k ℓ ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩)}
  else ∅)

private lemma ladderEdges_card {k ℓ : ℕ} (hk : 1 ≤ k) {e : Finset (LadderVertex k ℓ)}
    (he : e ∈ ladderEdges k ℓ) : #e = k := by
  rw [ladderEdges, mem_union, mem_biUnion] at he
  rcases he with ⟨i, -, hi⟩ | htop
  · split_ifs at hi with h
    · rcases mem_image.mp hi with ⟨j, -, rfl⟩
      have hnot : Sum.inl (⟨i.1 + 1, h⟩, j) ∉ ladderRung k ℓ i :=
        notMem_ladderRung_of_ne (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega) j
      rw [card_insert_of_notMem hnot, card_ladderRung]; omega
    · simp at hi
  · split_ifs at htop with hℓ
    · rw [mem_singleton.mp htop, card_insert_of_notMem (inr_notMem_ladderRung _ _ _),
        card_ladderRung]; omega
    · simp at htop

/-- The **$k$-uniform ladder of length $\ell$**, $L^{(k)}_\ell$ (`1 ≤ k`). -/
def ladder {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) : UniformHypergraph k (LadderVertex k ℓ) where
  edges := ladderEdges k ℓ
  edge_card _ he := ladderEdges_card hk he

/-- Definitional unfolding of `(ladder hk ℓ).edges`. -/
lemma edges_ladder_def {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    (ladder hk ℓ).edges = ladderEdges k ℓ := by rfl

/-- Membership characterization for hyperedges of `ladder hk ℓ`. -/
@[simp, grind =] lemma mem_edges_ladder_iff {k ℓ : ℕ} (hk : 1 ≤ k)
    {e : Finset (LadderVertex k ℓ)} :
    e ∈ (ladder hk ℓ).edges ↔
      (∃ (i : Fin ℓ) (h : i.1 + 1 < ℓ) (j : Fin (k - 1)),
        insert (Sum.inl (⟨i.1 + 1, h⟩, j)) (ladderRung k ℓ i) = e) ∨
      (∃ hℓ : 0 < ℓ,
        insert (Sum.inr ()) (ladderRung k ℓ ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩) = e) := by
  rw [edges_ladder_def, ladderEdges, mem_union, mem_biUnion]
  refine ⟨fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ?_) (fun htop ↦ ?_),
    fun h ↦ h.elim (fun ⟨i, hi, j, hEq⟩ ↦ Or.inl ⟨i, mem_univ i, ?_⟩)
      (fun ⟨hℓ, hEq⟩ ↦ Or.inr ?_)⟩
  · split_ifs at hi with hlt
    · rcases mem_image.mp hi with ⟨j, -, rfl⟩; exact Or.inl ⟨i, hlt, j, rfl⟩
    · simp at hi
  · split_ifs at htop with hℓ
    · exact Or.inr ⟨hℓ, (mem_singleton.mp htop).symm⟩
    · simp at htop
  · subst hEq; simp [hi]
  · subst hEq; simp [hℓ]

/-- `ladder hk ℓ` embeds into `ladder hk (ℓ + 1)` by sending the old apex `Sum.inr ()` to
`Sum.inl (⟨ℓ, Nat.lt_succ_self ℓ⟩, ⟨0, by omega⟩)` (`2 ≤ k`). -/
theorem ladder_embeds_succ {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    (ladder (by omega : 1 ≤ k) ℓ).Embeds (ladder (by omega : 1 ≤ k) (ℓ + 1)) := by
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  let f : LadderVertex k ℓ → LadderVertex k (ℓ + 1) :=
    Sum.elim (fun p ↦ Sum.inl (p.1.castSucc, p.2))
      (fun _ ↦ Sum.inl (⟨ℓ, Nat.lt_succ_self ℓ⟩, j₀))
  have hfinj : Function.Injective f := by
    rintro (⟨i₁, j₁⟩ | ⟨⟩) (⟨i₂, j₂⟩ | ⟨⟩) hEq
    · have hp := Prod.mk.inj (Sum.inl.inj hEq)
      exact congrArg Sum.inl (Prod.ext (Fin.castSucc_injective ℓ hp.1) hp.2)
    · have hval := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1
      dsimp at hval; omega
    · have hval := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1
      dsimp at hval; omega
    · rfl
  have hrung : ∀ i : Fin ℓ, (ladderRung k ℓ i).image f = ladderRung k (ℓ + 1) i.castSucc := by
    intro i; rw [ladderRung_def, ladderRung_def, image_image]; rfl
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases (mem_edges_ladder_iff (by omega)).mp he with ⟨i, hlt, j, rfl⟩ | ⟨hℓ, rfl⟩
  · rw [image_insert, hrung i]
    exact (mem_edges_ladder_iff (by omega)).mpr (Or.inl ⟨i.castSucc, by dsimp; omega, j, rfl⟩)
  · have hℓ0 : 0 < ℓ := hℓ
    rw [image_insert, hrung]
    have hi_eq : (⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩ : Fin ℓ).castSucc =
        (⟨ℓ - 1, by omega⟩ : Fin (ℓ + 1)) := Fin.ext rfl
    have hsucc_eq : (⟨(ℓ - 1) + 1, by omega⟩ : Fin (ℓ + 1)) =
        (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) := Fin.ext (show (ℓ - 1) + 1 = ℓ by omega)
    refine (mem_edges_ladder_iff (by omega)).mpr
      (Or.inl ⟨⟨ℓ - 1, by omega⟩, by dsimp; omega, j₀, ?_⟩)
    rw [hi_eq, hsucc_eq]; rfl

/-- Monotonicity of ladder embeddings in length (`2 ≤ k`, `ℓ₁ ≤ ℓ₂`). -/
theorem ladder_embeds_of_le {k ℓ₁ ℓ₂ : ℕ} (hk : 2 ≤ k) (hℓ : ℓ₁ ≤ ℓ₂) :
    (ladder (by omega : 1 ≤ k) ℓ₁).Embeds (ladder (by omega : 1 ≤ k) ℓ₂) := by
  induction hℓ with
  | refl =>
      exact embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦
        by simpa using he⟩⟩
  | @step m _ ih =>
      rcases embeds_iff.mp ih with ⟨f₁, hf₁⟩
      rcases embeds_iff.mp (ladder_embeds_succ hk m) with ⟨f₂, hf₂⟩
      exact embeds_iff.mpr ⟨f₂ ∘ f₁, isEmbed_iff.mpr
        ⟨(isEmbed_iff.mp hf₂).1.comp (isEmbed_iff.mp hf₁).1,
         (isEmbed_iff.mp hf₂).2.comp (isEmbed_iff.mp hf₁).2⟩⟩

/-- The length-`1` ladder $L^{(k)}_1$ (`1 ≤ k`) is $k$-partite. -/
theorem isPartite_ladder_one {k : ℕ} (hk : 1 ≤ k) : (ladder hk 1).IsPartite := by
  let c : LadderVertex k 1 → Fin k :=
    Sum.elim (fun p ↦ ⟨p.2.1, by omega⟩) (fun _ ↦ ⟨k - 1, by omega⟩)
  refine isPartite_iff.mpr ⟨c, fun e he x hx y hy hEq ↦ ?_⟩
  rcases (mem_edges_ladder_iff hk).mp he with ⟨i, _, _, _⟩ | ⟨_, rfl⟩
  · have := i.2; omega
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxR <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyR
    · rfl
    · rcases mem_ladderRung_iff.mp hyR with ⟨j, rfl⟩
      have hv := congrArg Fin.val hEq; dsimp [c] at hv; omega
    · rcases mem_ladderRung_iff.mp hxR with ⟨j, rfl⟩
      have hv := congrArg Fin.val hEq; dsimp [c] at hv; omega
    · rcases mem_ladderRung_iff.mp hxR with ⟨j₁, rfl⟩
      rcases mem_ladderRung_iff.mp hyR with ⟨j₂, rfl⟩
      have hv := congrArg Fin.val hEq; dsimp [c] at hv
      have hj : j₁ = j₂ := Fin.ext hv
      subst hj; rfl

/-- For `3 ≤ k`, the length-`2` ladder $L^{(k)}_2$ is not $k$-partite. -/
theorem not_isPartite_ladder_two {k : ℕ} (hk : 3 ≤ k) :
    ¬ (ladder (by omega : 1 ≤ k) 2).IsPartite := by
  intro hp
  rcases isPartite_iff.mp hp with ⟨c, hc⟩
  let v₀ (j : Fin (k - 1)) : LadderVertex k 2 := Sum.inl (⟨0, by omega⟩, j)
  let v₁ (j : Fin (k - 1)) : LadderVertex k 2 := Sum.inl (⟨1, by omega⟩, j)
  let t : LadderVertex k 2 := Sum.inr ()
  have he_low : ∀ j : Fin (k - 1),
      insert (v₁ j) (ladderRung k 2 ⟨0, by omega⟩) ∈ (ladder (by omega : 1 ≤ k) 2).edges :=
    fun j ↦ (mem_edges_ladder_iff (by omega)).mpr
      (Or.inl ⟨⟨0, by omega⟩, show (⟨0, by omega⟩ : Fin 2).1 + 1 < 2 by dsimp; omega, j, rfl⟩)
  have he_top : insert t (ladderRung k 2 ⟨1, by omega⟩) ∈ (ladder (by omega : 1 ≤ k) 2).edges :=
    (mem_edges_ladder_iff (by omega)).mpr (Or.inr ⟨by omega, rfl⟩)
  have hcol_v₁ : ∀ j₁ j₂ : Fin (k - 1), c (v₁ j₁) = c (v₁ j₂) := by
    intro j₁ j₂
    let S₀ : Finset (Fin k) := (univ : Finset (Fin (k - 1))).image fun j ↦ c (v₀ j)
    have hS₀_card : #S₀ = k - 1 := by
      rw [card_image_of_injective _ fun a b hEq ↦ by
        have hv := hc _ (he_low ⟨0, by omega⟩)
          (mem_insert_of_mem (mem_ladderRung_iff.mpr ⟨a, rfl⟩))
          (mem_insert_of_mem (mem_ladderRung_iff.mpr ⟨b, rfl⟩)) hEq
        exact (Prod.mk.inj (Sum.inl.inj hv)).2, card_univ, Fintype.card_fin]
    have hnot_S₀ : ∀ j : Fin (k - 1), c (v₁ j) ∉ S₀ := fun j hjS ↦ by
      rcases mem_image.mp hjS with ⟨j', -, hj'⟩
      have hv := hc _ (he_low j) (mem_insert_self _ _)
        (mem_insert_of_mem (mem_ladderRung_iff.mpr ⟨j', rfl⟩)) hj'.symm
      have hi01 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hv)).1
      dsimp [v₁, v₀] at hi01; norm_num at hi01
    have hcompl_card : #(univ \ S₀ : Finset (Fin k)) = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS₀_card]; omega
    rcases card_eq_one.mp hcompl_card with ⟨col₀, hcol₀⟩
    have hm1 : c (v₁ j₁) ∈ ({col₀} : Finset (Fin k)) :=
      hcol₀ ▸ mem_sdiff.mpr ⟨mem_univ _, hnot_S₀ j₁⟩
    have hm2 : c (v₁ j₂) ∈ ({col₀} : Finset (Fin k)) :=
      hcol₀ ▸ mem_sdiff.mpr ⟨mem_univ _, hnot_S₀ j₂⟩
    exact (mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm
  have hv1_eq := hc _ he_top
    (mem_insert_of_mem (mem_ladderRung_iff.mpr ⟨⟨0, by omega⟩, rfl⟩))
    (mem_insert_of_mem (mem_ladderRung_iff.mpr ⟨⟨1, by omega⟩, rfl⟩))
    (hcol_v₁ ⟨0, by omega⟩ ⟨1, by omega⟩)
  have h01 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hv1_eq)).2
  dsimp [v₁] at h01; omega

/-- Every ladder $L^{(k)}_\ell$ (`2 ≤ k`) embeds into the `(ℓ + 1)`-blow-up of the complete
$k$-graph $K^{(k)}_{2(k - 1) + 1}$. -/
theorem ladder_embeds_uniformBlowup_complete {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    (ladder (by omega : 1 ≤ k) ℓ).Embeds
      ((complete k (Fin (2 * (k - 1) + 1))).uniformBlowup (ℓ + 1)) := by
  let f : LadderVertex k ℓ → Fin (2 * (k - 1) + 1) × Fin (ℓ + 1) :=
    Sum.elim
      (fun p ↦ (⟨(p.1.1 % 2) * (k - 1) + p.2.1, by
        have hmod : p.1.1 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
        nlinarith [p.2.2]⟩, ⟨p.1.1, by omega⟩))
      (fun _ ↦ (⟨2 * (k - 1), Nat.lt_succ_self _⟩, ⟨ℓ, Nat.lt_succ_self ℓ⟩))
  have hfinj : Function.Injective f := by
    rintro (⟨i₁, j₁⟩ | ⟨⟩) (⟨i₂, j₂⟩ | ⟨⟩) hEq
    · have hp := Prod.mk.inj hEq
      have hsnd := congrArg Fin.val hp.2
      dsimp [f] at hsnd
      have hi : i₁ = i₂ := Fin.ext hsnd
      subst hi
      have hfst := congrArg Fin.val hp.1
      change (i₁.1 % 2) * (k - 1) + j₁.1 = (i₁.1 % 2) * (k - 1) + j₂.1 at hfst
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (Nat.add_left_cancel hfst)))
    · have hsnd := congrArg Fin.val (Prod.mk.inj hEq).2
      dsimp [f] at hsnd; omega
    · have hsnd := congrArg Fin.val (Prod.mk.inj hEq).2
      dsimp [f] at hsnd; omega
    · rfl
  have hfst_inj_rung : ∀ (i : Fin ℓ) (x : LadderVertex k ℓ),
      x ∉ ladderRung k ℓ i →
      (∀ u ∈ ladderRung k ℓ i, (f x).1 ≠ (f u).1) →
      #(insert x (ladderRung k ℓ i)) = k →
      ((insert x (ladderRung k ℓ i)).image f) ∈
        ((complete k (Fin (2 * (k - 1) + 1))).uniformBlowup (ℓ + 1)).edges := by
    intro i x hxR hsep hcard
    refine mem_edges_uniformBlowup_iff.mpr ⟨by rw [card_image_of_injective _ hfinj, hcard],
      mem_edges_complete.mpr ?_⟩
    rw [image_image]
    have hinjOn : Set.InjOn (Prod.fst ∘ f)
        ((insert x (ladderRung k ℓ i) : Finset (LadderVertex k ℓ)) : Set (LadderVertex k ℓ)) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu₁) with rfl | hu₁R <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu₂) with rfl | hu₂R
      · rfl
      · exact absurd hEq (hsep u₂ hu₂R)
      · exact absurd hEq.symm (hsep u₁ hu₁R)
      · rcases mem_ladderRung_iff.mp hu₁R with ⟨j₁, rfl⟩
        rcases mem_ladderRung_iff.mp hu₂R with ⟨j₂, rfl⟩
        have hv := congrArg Fin.val hEq
        change (i.1 % 2) * (k - 1) + j₁.1 = (i.1 % 2) * (k - 1) + j₂.1 at hv
        have hj : j₁ = j₂ := Fin.ext (Nat.add_left_cancel hv)
        subst hj; rfl
    rw [card_image_of_injOn hinjOn, hcard]
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases (mem_edges_ladder_iff (by omega)).mp he with ⟨i, hlt, j, rfl⟩ | ⟨hℓ₀, rfl⟩
  · refine hfst_inj_rung i _
      (notMem_ladderRung_of_ne (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega) j)
      (fun u hu hEq ↦ ?_) ((ladder (by omega : 1 ≤ k) ℓ).edge_card _ he)
    rcases mem_ladderRung_iff.mp hu with ⟨j', rfl⟩
    have hv := congrArg Fin.val hEq
    change ((i.1 + 1) % 2) * (k - 1) + j.1 = (i.1 % 2) * (k - 1) + j'.1 at hv
    have hparity : (i.1 + 1) % 2 ≠ i.1 % 2 := by omega
    have hmod_le1 : (i.1 + 1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hmod_le2 : i.1 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hq : (i.1 + 1) % 2 = i.1 % 2 := by nlinarith [j.2, j'.2]
    exact hparity hq
  · refine hfst_inj_rung ⟨ℓ - 1, Nat.sub_lt hℓ₀ Nat.zero_lt_one⟩ _
      (inr_notMem_ladderRung _ _ _) (fun u hu hEq ↦ ?_)
      ((ladder (by omega : 1 ≤ k) ℓ).edge_card _ he)
    rcases mem_ladderRung_iff.mp hu with ⟨j', rfl⟩
    have hv := congrArg Fin.val hEq
    change 2 * (k - 1) = ((ℓ - 1) % 2) * (k - 1) + j'.1 at hv
    have hmod_le : (ℓ - 1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    nlinarith [j'.2]

end Ladders

/-! ### 2. Extended ladders $L^{(k)}_\ell(m)$ -/

section ExtendedLadders

/-- Vertex type `(Fin ℓ × Fin (k - 1)) ⊕ Fin m` of the extended ladder $L^{(k)}_\ell(m)$,
obtained from $L^{(k)}_\ell$ by blowing up the apex vertex `Sum.inr ()` into $m$ clones. -/
abbrev ExtLadderVertex (k ℓ m : ℕ) : Type := (Fin ℓ × Fin (k - 1)) ⊕ Fin m

/-- Equivalence identifying non-apex vertices `{u : LadderVertex k ℓ // u ≠ Sum.inr ()}` with
`Fin ℓ × Fin (k - 1)`. -/
def ladderBaseEquiv (k ℓ : ℕ) :
    {u : LadderVertex k ℓ // u ≠ Sum.inr ()} ≃ (Fin ℓ × Fin (k - 1)) where
  toFun x := match hx : x.1 with
    | Sum.inl p => p
    | Sum.inr () => absurd hx x.2
  invFun p := ⟨Sum.inl p, Sum.inl_ne_inr⟩
  left_inv x := by
    rcases x with ⟨(p | ⟨⟩), hx⟩
    · rfl
    · exact absurd rfl hx
  right_inv _ := rfl

/-- The **$m$-apex-extended $k$-uniform ladder** $L^{(k)}_\ell(m)$, defined as the
single-vertex $m$-blow-up of $L^{(k)}_\ell$ at its apex `Sum.inr ()`. -/
def extLadder {k : ℕ} (hk : 1 ≤ k) (ℓ m : ℕ) : UniformHypergraph k (ExtLadderVertex k ℓ m) :=
  ((ladder hk ℓ).blowupVertex (Sum.inr ()) m).mapEquiv
    (Equiv.sumCongr (ladderBaseEquiv k ℓ) (Equiv.refl (Fin m)))

/-- Definitional unfolding of `extLadder hk ℓ m`. -/
lemma extLadder_def {k : ℕ} (hk : 1 ≤ k) (ℓ m : ℕ) :
    extLadder hk ℓ m =
      ((ladder hk ℓ).blowupVertex (Sum.inr ()) m).mapEquiv
        (Equiv.sumCongr (ladderBaseEquiv k ℓ) (Equiv.refl (Fin m))) := by rfl

/-- Canonical isomorphism between `extLadder hk ℓ m` and
`(ladder hk ℓ).blowupVertex (Sum.inr ()) m`. -/
def extLadderIsoBlowupVertex {k : ℕ} (hk : 1 ≤ k) (ℓ m : ℕ) :
    (extLadder hk ℓ m).Iso ((ladder hk ℓ).blowupVertex (Sum.inr ()) m) :=
  (((ladder hk ℓ).blowupVertex (Sum.inr ()) m).isoMapEquiv
    (Equiv.sumCongr (ladderBaseEquiv k ℓ) (Equiv.refl (Fin m)))).symm

@[simp, grind =] lemma extLadderIsoBlowupVertex_symm_inl {k : ℕ} (hk : 1 ≤ k) (ℓ m : ℕ)
    (p : Fin ℓ × Fin (k - 1)) :
    (extLadderIsoBlowupVertex hk ℓ m).symm (Sum.inl ⟨Sum.inl p, Sum.inl_ne_inr⟩) = Sum.inl p := by
  change (((ladder hk ℓ).blowupVertex (Sum.inr ()) m).isoMapEquiv
    ((ladderBaseEquiv k ℓ).sumCongr (Equiv.refl (Fin m)))).symm.symm _ = _
  rw [Iso.symm_symm]
  exact isoMapEquiv_apply _ _ _

@[simp, grind =] lemma extLadderIsoBlowupVertex_symm_inr {k : ℕ} (hk : 1 ≤ k) (ℓ m : ℕ)
    (a : Fin m) :
    (extLadderIsoBlowupVertex hk ℓ m).symm (Sum.inr a) = Sum.inr a := by
  change (((ladder hk ℓ).blowupVertex (Sum.inr ()) m).isoMapEquiv
    ((ladderBaseEquiv k ℓ).sumCongr (Equiv.refl (Fin m)))).symm.symm _ = _
  rw [Iso.symm_symm]
  exact isoMapEquiv_apply _ _ _

/-- Embeddability of `extLadder hk ℓ m` into `H` is equivalent to embeddability of
`(ladder hk ℓ).blowupVertex (Sum.inr ()) m` into `H`. -/
theorem extLadder_embeds_iff {k ℓ m : ℕ} (hk : 1 ≤ k) {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} :
    (extLadder hk ℓ m).Embeds H ↔ ((ladder hk ℓ).blowupVertex (Sum.inr ()) m).Embeds H := by
  let φ := extLadderIsoBlowupVertex hk ℓ m
  refine ⟨fun hemb ↦ ?_, fun hemb ↦ ?_⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact embeds_iff.mpr ⟨f ∘ φ.symm, isEmbed_iff.mpr
      ⟨(isEmbed_iff.mp hf).1.comp (EquivLike.injective φ.symm),
       (isEmbed_iff.mp hf).2.comp (isEmbed_iff.mp φ.symm.isInducedEmbed.isEmbed).2⟩⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact embeds_iff.mpr ⟨f ∘ φ, isEmbed_iff.mpr
      ⟨(isEmbed_iff.mp hf).1.comp (EquivLike.injective φ),
       (isEmbed_iff.mp hf).2.comp (isEmbed_iff.mp φ.isInducedEmbed.isEmbed).2⟩⟩

end ExtendedLadders

/-! ### 3. $k$-uniform zycles $Z^{(k)}_\ell$ -/

section Zycles

/-- Vertex type `Fin ℓ × Fin (k - 1)` of the $k$-uniform zycle $Z^{(k)}_\ell$. -/
abbrev ZycleVertex (k ℓ : ℕ) : Type := Fin ℓ × Fin (k - 1)

/-- Cyclic successor `(i + 1) mod ℓ` on `Fin ℓ` (`2 ≤ ℓ`). -/
def zycleNext {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩

/-- Value of `zycleNext hℓ i`. -/
@[simp] lemma val_zycleNext {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) :
    (zycleNext hℓ i).1 = (i.1 + 1) % ℓ := by rfl

private lemma zycleNext_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : zycleNext hℓ i ≠ i := by
  intro hEq
  have hv := congrArg Fin.val hEq
  change (i.1 + 1) % ℓ = i.1 at hv
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · change i.1 + 1 = ℓ at heq; rw [heq, Nat.mod_self] at hv; omega

/-- The $i$-th rung `{(i, j) | j : Fin (k - 1)}` of size `k - 1` inside `ZycleVertex k ℓ`. -/
def zycleRung (k ℓ : ℕ) (i : Fin ℓ) : Finset (ZycleVertex k ℓ) :=
  (univ : Finset (Fin (k - 1))).image fun j ↦ (i, j)

/-- Definitional unfolding of `zycleRung k ℓ i`. -/
lemma zycleRung_def (k ℓ : ℕ) (i : Fin ℓ) :
    zycleRung k ℓ i = (univ : Finset (Fin (k - 1))).image fun j ↦ (i, j) := by rfl

@[simp, grind =] lemma mem_zycleRung_iff {k ℓ : ℕ} {i : Fin ℓ} {x : ZycleVertex k ℓ} :
    x ∈ zycleRung k ℓ i ↔ ∃ j : Fin (k - 1), (i, j) = x := by
  simp [zycleRung_def]

@[simp, grind =] lemma card_zycleRung (k ℓ : ℕ) (i : Fin ℓ) :
    #(zycleRung k ℓ i) = k - 1 := by
  rw [zycleRung_def, card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
    card_univ, Fintype.card_fin]

/-- The **$k$-uniform zycle of length $\ell$**, $Z^{(k)}_\ell$ (`1 ≤ k`, `2 ≤ ℓ`). -/
def zycle {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) : UniformHypergraph k (ZycleVertex k ℓ) where
  edges :=
    (univ : Finset (Fin ℓ)).biUnion fun i ↦
      (univ : Finset (Fin (k - 1))).image fun j ↦ insert (zycleNext hℓ i, j) (zycleRung k ℓ i)
  edge_card e he := by
    rcases mem_biUnion.mp he with ⟨i, -, hi⟩
    rcases mem_image.mp hi with ⟨j, -, rfl⟩
    have hnot : (zycleNext hℓ i, j) ∉ zycleRung k ℓ i := by
      rw [mem_zycleRung_iff]; rintro ⟨_, hEq⟩
      exact zycleNext_ne_self hℓ i (Prod.mk.inj hEq).1.symm
    rw [card_insert_of_notMem hnot, card_zycleRung]; omega

/-- Membership characterization for hyperedges of `zycle hk hℓ`. -/
@[simp, grind =] lemma mem_edges_zycle_iff {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    {e : Finset (ZycleVertex k ℓ)} :
    e ∈ (zycle hk hℓ).edges ↔
      ∃ (i : Fin ℓ) (j : Fin (k - 1)), insert (zycleNext hℓ i, j) (zycleRung k ℓ i) = e := by
  simp [zycle]

/-- Cycling through a zycle $Z^{(k)}_m$ ($m \ge 2$) $d / m$ times defines a homomorphism
$Z^{(k)}_d \to Z^{(k)}_m$ whenever $m \mid d$. -/
theorem zycle_isHom_of_dvd {k m d : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hd : 2 ≤ d) (hmd : m ∣ d) :
    (zycle hk hd).IsHom (zycle hk hm)
      (fun p ↦ (⟨p.1.1 % m, Nat.mod_lt _ (by omega)⟩, p.2)) := by
  let φ : ZycleVertex k d → ZycleVertex k m :=
    fun p ↦ (⟨p.1.1 % m, Nat.mod_lt _ (by omega)⟩, p.2)
  refine isHom_iff.mpr fun e he ↦ ?_
  rcases (mem_edges_zycle_iff hk hd).mp he with ⟨i, j, rfl⟩
  rw [image_insert]
  have hrung : (zycleRung k d i).image φ =
      zycleRung k m ⟨i.1 % m, Nat.mod_lt _ (by omega)⟩ := by
    rw [zycleRung_def, zycleRung_def, image_image]; rfl
  rw [hrung]
  have hnext : φ (zycleNext hd i, j) =
      (zycleNext hm ⟨i.1 % m, Nat.mod_lt _ (by omega)⟩, j) := by
    refine Prod.ext (Fin.ext ?_) rfl
    change ((i.1 + 1) % d) % m = (i.1 % m + 1) % m
    rw [Nat.mod_mod_of_dvd _ hmd, Nat.mod_add_mod]
  change insert (φ (zycleNext hd i, j)) _ ∈ _
  rw [hnext]
  exact (mem_edges_zycle_iff hk hm).mpr ⟨⟨i.1 % m, Nat.mod_lt _ (by omega)⟩, j, rfl⟩

/-- Every $k$-uniform ladder $L^{(k)}_\ell$ (`2 ≤ k`) admits a homomorphism into every $k$-uniform
zycle $Z^{(k)}_m$ (`2 ≤ m`). -/
theorem ladder_isHom_zycle {k ℓ m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ∃ φ : LadderVertex k ℓ → ZycleVertex k m,
      (ladder (by omega : 1 ≤ k) ℓ).IsHom (zycle (by omega : 1 ≤ k) hm) φ := by
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  let φ : LadderVertex k ℓ → ZycleVertex k m :=
    Sum.elim (fun p ↦ (⟨p.1.1 % m, Nat.mod_lt _ (by omega)⟩, p.2))
      (fun _ ↦ (⟨ℓ % m, Nat.mod_lt _ (by omega)⟩, j₀))
  refine ⟨φ, isHom_iff.mpr fun e he ↦ ?_⟩
  have hrung : ∀ i : Fin ℓ, (ladderRung k ℓ i).image φ =
      zycleRung k m ⟨i.1 % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i; rw [ladderRung_def, zycleRung_def, image_image]; rfl
  rcases (mem_edges_ladder_iff (by omega)).mp he with ⟨i, _, j, rfl⟩ | ⟨hℓ, rfl⟩
  · rw [image_insert, hrung i]
    have hnext : φ (Sum.inl (⟨i.1 + 1, ‹_›⟩, j)) =
        (zycleNext hm ⟨i.1 % m, Nat.mod_lt _ (by omega)⟩, j) := by
      refine Prod.ext (Fin.ext ?_) rfl
      change (i.1 + 1) % m = (i.1 % m + 1) % m
      rw [Nat.mod_add_mod]
    change insert (φ (Sum.inl (⟨i.1 + 1, ‹_›⟩, j))) _ ∈ _
    rw [hnext]
    exact (mem_edges_zycle_iff (by omega) hm).mpr ⟨⟨i.1 % m, Nat.mod_lt _ (by omega)⟩, j, rfl⟩
  · rw [image_insert, hrung]
    have hnext : φ (Sum.inr ()) =
        (zycleNext hm ⟨(ℓ - 1) % m, Nat.mod_lt _ (by omega)⟩, j₀) := by
      refine Prod.ext (Fin.ext ?_) rfl
      change ℓ % m = ((ℓ - 1) % m + 1) % m
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hℓ]
    change insert (φ (Sum.inr ())) _ ∈ _
    rw [hnext]
    exact (mem_edges_zycle_iff (by omega) hm).mpr
      ⟨⟨(ℓ - 1) % m, Nat.mod_lt _ (by omega)⟩, j₀, rfl⟩

/-- The family of all $k$-uniform zycles $Z^{(k)}_\ell$ ($\ell \ge 2$) represented on canonical
`Fin m` vertex types. -/
def zycleFamily {k : ℕ} (hk : 1 ≤ k) : Set (Σ m : ℕ, UniformHypergraph k (Fin m)) :=
  {G | ∃ (ℓ : ℕ) (hℓ : 2 ≤ ℓ), G ∈ singletonFamily (zycle hk hℓ)}

/-- Definitional unfolding of `zycleFamily hk`. -/
lemma zycleFamily_def {k : ℕ} (hk : 1 ≤ k) :
    zycleFamily hk = {G | ∃ (ℓ : ℕ) (hℓ : 2 ≤ ℓ), G ∈ singletonFamily (zycle hk hℓ)} := by rfl

/-- If `H` is `(zycleFamily hk)`-free, then no `zycle hk hℓ` (`2 ≤ ℓ`) embeds into `H`. -/
theorem not_embeds_zycle_of_isFree_zycleFamily {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    {V : Type*} [DecidableEq V] {H : UniformHypergraph k V}
    (hfree : H.IsFree (zycleFamily hk)) : ¬ (zycle hk hℓ).Embeds H := by
  let ψ : ZycleVertex k ℓ ≃ Fin (Fintype.card (ZycleVertex k ℓ)) :=
    Fintype.equivFin (ZycleVertex k ℓ)
  let φ := ((zycle hk hℓ).isoMapEquiv ψ).symm
  intro hemb
  refine (isFree_iff.mp hfree) ⟨Fintype.card (ZycleVertex k ℓ), (zycle hk hℓ).mapEquiv ψ⟩
    ⟨ℓ, hℓ, ?_⟩ ?_
  · rw [singletonFamily_def]; exact ⟨rfl, isIso_iff.mpr ⟨(zycle hk hℓ).isoMapEquiv ψ⟩⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact embeds_iff.mpr ⟨f ∘ φ, isEmbed_iff.mpr
      ⟨(isEmbed_iff.mp hf).1.comp (EquivLike.injective φ),
       (isEmbed_iff.mp hf).2.comp (isEmbed_iff.mp φ.isInducedEmbed.isEmbed).2⟩⟩

end Zycles

end Papers.arxiv_2405_08239
