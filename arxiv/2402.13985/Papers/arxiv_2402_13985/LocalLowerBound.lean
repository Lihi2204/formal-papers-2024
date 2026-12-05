module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.Preliminaries

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear Diameter Lower Bound for Exact MTET in the `LOCAL` Model

This module formalizes Section 2.2 (*A Linear Lower Bound in the `LOCAL` Model*) of *On
Distributed Computation of the Minimum Triangle Edge Transversal* (`arXiv:2402.13985`), proving
Theorem 1 (`thm:trianglesLOCALexact`): any deterministic or randomized distributed algorithm in
the `LOCAL` model computing an exact MTET requires `Ω(D)` rounds, where `D` is the graph diameter.

## Main definitions

* `Papers.arxiv_2402_13985.localLBGraph1`, `Papers.arxiv_2402_13985.localLBGraph2`: the two
  `(2 * m + 4)`-vertex lower-bound graphs `G'_1` and `G_2` on `Bool × Fin (m + 2)`.
* `Papers.arxiv_2402_13985.localLBEquiv`: the reversing vertex bijection `φ` mapping interior
  vertices `v_i ↦ v'_{m - i}` and `u_i ↦ u'_{m + 1 - i}`, exchanging diagonal and vertical edges.

## Main results

* `Papers.arxiv_2402_13985.LocalProtocol.state_eq_of_localIso`: general `r`-hop local
  indistinguishability lemma for synchronous `LOCAL` protocols with unique IDs.
* `Papers.arxiv_2402_13985.localLBGraph1_unique_mtet`: `G'_1` has the same unique MTET of
  size `m` as the `(2 * m)`-line of triangles.
* `Papers.arxiv_2402_13985.localLBGraph1_diam_eq`,
  `Papers.arxiv_2402_13985.localLBGraph2_diam_eq`: exact diameters `D_1 = m + 1` and
  `D_2 = m + 2`.
* `Papers.arxiv_2402_13985.local_mtet_lower_bound` and
  `Papers.arxiv_2402_13985.rand_local_mtet_lower_bound` (Theorem 1, `thm:trianglesLOCALexact`):
  deterministic and randomized `Ω(D)` round lower bounds in the `LOCAL` model.

## References

* Keren Censor-Hillel and Majd Khoury, *On Distributed Computation of the Minimum Triangle Edge
  Transversal*, `arXiv:2402.13985`, 2024, Section 2.2 (Theorem 1).
-/

public section

namespace Papers.arxiv_2402_13985

open SimpleGraph

/-! ### General `r`-hop local indistinguishability -/

section LocalIndistinguishability

/-- If `φ : V₁ → V₂` preserves unique IDs, local inputs, and neighborhoods across nested regions
`U : ℕ → Set V₁` (with `G₁`-neighbors of `U (k + 1)` lying in `U k`), then every synchronous
`LOCAL` protocol reaches identical states at `u ∈ U r` and `φ u` after `r` rounds. -/
theorem LocalProtocol.state_eq_of_localIso {V₁ V₂ ID Input State Msg Out : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg Out)
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {id₁ : V₁ → ID} {id₂ : V₂ → ID} (hid₁ : Function.Injective id₁)
    (hid₂ : Function.Injective id₂)
    {inp₁ : V₁ → Input} {inp₂ : V₂ → Input}
    {φ : V₁ → V₂} {U : ℕ → Set V₁}
    (hid_eq : ∀ u, id₁ u = id₂ (φ u))
    (hinp_eq : ∀ u ∈ U 0, inp₁ u = inp₂ (φ u))
    (hmono : ∀ k, U (k + 1) ⊆ U k)
    (hstep : ∀ k u, u ∈ U (k + 1) → ∀ w, G₁.Adj u w → w ∈ U k)
    (hadj_fwd : ∀ u ∈ U 0, ∀ w, G₁.Adj u w → G₂.Adj (φ u) (φ w))
    (hadj_bwd : ∀ u ∈ U 0, ∀ w', G₂.Adj (φ u) w' → ∃ w, G₁.Adj u w ∧ φ w = w')
    (r : ℕ) :
    ∀ u ∈ U r, P.state G₁ id₁ inp₁ r u = P.state G₂ id₂ inp₂ r (φ u) := by
  classical
  have hU0 : ∀ k, U k ⊆ U 0 := by
    intro k
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih => exact (hmono k).trans ih
  induction r with
  | zero =>
    intro u hu
    simp only [LocalProtocol.state_zero, hid_eq u, hinp_eq u hu]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hadj, rfl⟩
      exact ⟨φ w, hadj_fwd u hu w hadj, (hid_eq w).symm⟩
    · rintro ⟨w', hadj', rfl⟩
      obtain ⟨w, hadj, rfl⟩ := hadj_bwd u hu w' hadj'
      exact ⟨w, hadj, hid_eq w⟩
  | succ r ih =>
    intro u hu
    have hu0 : u ∈ U 0 := hU0 (r + 1) hu
    have hur : u ∈ U r := hmono r hu
    rw [LocalProtocol.state_succ, LocalProtocol.state_succ, ih u hur]
    congr 1
    funext senderId
    by_cases h1 : ∃ w : V₁, G₁.Adj u w ∧ id₁ w = senderId
    · obtain ⟨w, hadj, rfl⟩ := h1
      have hadj₂ : G₂.Adj (φ u) (φ w) := hadj_fwd u hu0 w hadj
      rw [P.incoming_eq_some_of_adj G₁ hid₁ r _ hadj, hid_eq w,
        P.incoming_eq_some_of_adj G₂ hid₂ r _ hadj₂,
        ih w (hstep r u hu w hadj), hid_eq u]
    · have h2 : ¬ ∃ w' : V₂, G₂.Adj (φ u) w' ∧ id₂ w' = senderId := by
        rintro ⟨w', hadj', hidw'⟩
        obtain ⟨w, hadj, rfl⟩ := hadj_bwd u hu0 w' hadj'
        exact h1 ⟨w, hadj, (hid_eq w).trans hidw'⟩
      rw [P.incoming_eq_none_of_not_exists G₁ id₁ r _ u senderId h1,
        P.incoming_eq_none_of_not_exists G₂ id₂ r _ (φ u) senderId h2]

end LocalIndistinguishability

/-! ### The two lower-bound graphs `G'_1` and `G_2` -/

section Graphs

/-- Graph `G'_1` on `2 * m + 4` vertices `Bool × Fin (m + 2)` (Section 2.2):
the `(2 * m)`-line of triangles sits on indices `0 ≤ i ≤ m`, and the two extra vertices
`w₁ = (false, m + 1)` and `w₂ = (true, m + 1)` are each connected to `v_{m - 1} = (false, m - 1)`
and `u_m = (true, m)`. -/
@[expose] def localLBGraph1 (m : ℕ) : SimpleGraph (Bool × Fin (m + 2)) where
  Adj x y :=
    (x.2.val ≤ m ∧ y.2.val ≤ m ∧
      match x.1, y.1 with
      | false, false => x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val
      | true, true => x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val
      | false, true => x.2.val = y.2.val ∨ x.2.val + 1 = y.2.val
      | true, false => y.2.val = x.2.val ∨ y.2.val + 1 = x.2.val) ∨
    (1 ≤ m ∧ x.2.val = m + 1 ∧
      ((y.1 = false ∧ y.2.val = m - 1) ∨ (y.1 = true ∧ y.2.val = m))) ∨
    (1 ≤ m ∧ y.2.val = m + 1 ∧
      ((x.1 = false ∧ x.2.val = m - 1) ∨ (x.1 = true ∧ x.2.val = m)))
  symm := ⟨by
    rintro ⟨bx, ix⟩ ⟨by_, iy⟩ h
    rcases h with ⟨hxm, hym, hadj⟩ | h | h
    · left
      refine ⟨hym, hxm, ?_⟩
      cases bx <;> cases by_ <;> simpa [or_comm] using hadj
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    rintro ⟨b, i⟩ h
    rcases h with ⟨_, _, hadj⟩ | ⟨_, hi, h'⟩ | ⟨_, hi, h'⟩
    · cases b <;> simp at hadj
    · rcases h' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · rcases h' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩

instance instDecidableAdjLocalLBGraph1 (m : ℕ) : DecidableRel (localLBGraph1 m).Adj := by
  intro x y
  rcases x with ⟨bx, ix⟩
  rcases y with ⟨by_, iy⟩
  cases bx <;> cases by_ <;> dsimp [localLBGraph1] <;> infer_instance

/-- Graph `G_2` on `2 * m + 4` vertices `Bool × Fin (m + 2)`: the `(2 * (m + 1))`-line of triangles
`triangleLine (m + 1)`. -/
@[expose] def localLBGraph2 (m : ℕ) : SimpleGraph (Bool × Fin (m + 2)) :=
  triangleLine (m + 1)

instance instDecidableAdjLocalLBGraph2 (m : ℕ) : DecidableRel (localLBGraph2 m).Adj :=
  instDecidableAdjTriangleLine (m + 1)

/-- Canonical embedding of `triangleLine m` into `localLBGraph1 m`. -/
@[expose] def embedLineVertex (m : ℕ) : Bool × Fin (m + 1) → Bool × Fin (m + 2)
  | (b, i) => (b, ⟨i.val, by omega⟩)

private lemma embedLineVertex_injective (m : ℕ) : Function.Injective (embedLineVertex m) := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  simp only [embedLineVertex, Prod.mk.injEq, Fin.ext_iff] at h
  exact Prod.ext h.1 (Fin.ext h.2)

/-- The canonical MTET of `localLBGraph1 m`: the embedded diagonal set of `triangleLine m`. -/
@[expose] def localLBGraph1OptSet (m : ℕ) : Finset (Sym2 (Bool × Fin (m + 2))) :=
  (triangleLineOptSet m).image (Sym2.map (embedLineVertex m))

/-- `G'_1` has the exact same unique MTET of cardinality `m` as `triangleLine m` (for `m ≥ 1`). -/
theorem localLBGraph1_unique_mtet {m : ℕ} (hm : 1 ≤ m) :
    (∀ S : Finset (Sym2 (Bool × Fin (m + 2))),
      IsMinTriangleEdgeTransversal (localLBGraph1 m) S ↔ S = localLBGraph1OptSet m) ∧
    mtetNum (localLBGraph1 m) = m := by
  classical
  have hopt_card : (localLBGraph1OptSet m).card = m := by
    rw [localLBGraph1OptSet, Finset.card_image_of_injective _
      (Sym2.map.injective (embedLineVertex_injective m)), card_triangleLineOptSet m]
  -- Helper: adjacency of embedded vertices in G'_1 matches triangleLine m
  have hadj_embed : ∀ u v : Bool × Fin (m + 1),
      (localLBGraph1 m).Adj (embedLineVertex m u) (embedLineVertex m v) ↔
        (triangleLine m).Adj u v := by
    rintro ⟨bu, iu⟩ ⟨bv, iv⟩
    have hiu : iu.val ≤ m := by omega
    have hiv : iv.val ≤ m := by omega
    constructor
    · intro h
      rcases h with ⟨_, _, h'⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩
      · cases bu <;> cases bv <;> exact h'
      · simp [embedLineVertex] at h'; omega
      · simp [embedLineVertex] at h'; omega
    · intro h
      left
      refine ⟨hiu, hiv, ?_⟩
      cases bu <;> cases bv <;> exact h
  -- Step 1: localLBGraph1OptSet m is a TET of localLBGraph1 m
  have hopt_tet : IsTriangleEdgeTransversal (localLBGraph1 m) (localLBGraph1OptSet m) := by
    rw [isTriangleEdgeTransversal_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        exact (hadj_embed u v).mpr ((triangleLineOptSet_isTET m).subset_edgeSet s(u, v) he')
    · intro t ht
      by_cases hex : ∃ x ∈ t, x.2.val = m + 1
      · -- Triangle contains w₁ or w₂; its other two vertices MUST be (false, m-1) and (true, m)
        obtain ⟨x, hxt, hxval⟩ := hex
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.2
        have hother : ∀ y ∈ ({a, b, c} : Finset (Bool × Fin (m + 2))), y ≠ x →
            (y.1 = false ∧ y.2.val = m - 1) ∨ (y.1 = true ∧ y.2.val = m) := by
          intro y hy hyx
          have hadj := ht.1 hxt hy hyx.symm
          rcases hadj with ⟨hxm, _, _⟩ | ⟨_, _, hy'⟩ | ⟨_, hym, hx'⟩
          · omega
          · exact hy'
          · rcases hx' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        have hvm1 : ((false : Bool), ⟨m - 1, by omega⟩) ∈ ({a, b, c} : Finset _) ∧
            ((true : Bool), ⟨m, by omega⟩) ∈ ({a, b, c} : Finset _) := by
          -- There are 2 distinct elements in {a, b, c} \ {x}, each must be one of the 2 targets
          have hcard2 : (({a, b, c} : Finset _).erase x).card = 2 := by
            rw [Finset.card_erase_of_mem hxt, ht.2]
          obtain ⟨y₁, y₂, hy₁₂, hpair⟩ := Finset.card_eq_two.mp hcard2
          have hy₁m : y₁ ∈ ({a, b, c} : Finset _).erase x := hpair ▸ Finset.mem_insert_self y₁ {y₂}
          have hy₂m : y₂ ∈ ({a, b, c} : Finset _).erase x :=
            hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
          have h1 := hother y₁ (Finset.mem_erase.mp hy₁m).2 (Finset.mem_erase.mp hy₁m).1
          have h2 := hother y₂ (Finset.mem_erase.mp hy₂m).2 (Finset.mem_erase.mp hy₂m).1
          have h1eq : ∀ z : Bool × Fin (m + 2),
              ((z.1 = false ∧ z.2.val = m - 1) → z = (false, ⟨m - 1, by omega⟩)) ∧
              ((z.1 = true ∧ z.2.val = m) → z = (true, ⟨m, by omega⟩)) := by
            rintro ⟨bz, iz⟩
            exact ⟨fun ⟨hb, hi⟩ => Prod.ext hb (Fin.ext hi),
              fun ⟨hb, hi⟩ => Prod.ext hb (Fin.ext hi)⟩
          rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
          · exfalso; exact hy₁₂ (((h1eq y₁).1 h1a).trans ((h1eq y₂).1 h2a).symm)
          · exact ⟨((h1eq y₁).1 h1a) ▸ (Finset.mem_erase.mp hy₁m).2,
              ((h1eq y₂).2 h2b) ▸ (Finset.mem_erase.mp hy₂m).2⟩
          · exact ⟨((h1eq y₂).1 h2a) ▸ (Finset.mem_erase.mp hy₂m).2,
              ((h1eq y₁).2 h1b) ▸ (Finset.mem_erase.mp hy₁m).2⟩
          · exfalso; exact hy₁₂ (((h1eq y₁).2 h1b).trans ((h1eq y₂).2 h2b).symm)
        let e₀ := Sym2.map (embedLineVertex m)
          s(((false : Bool), (⟨m - 1, by omega⟩ : Fin (m + 1))),
            ((true : Bool), (⟨m, by omega⟩ : Fin (m + 1))))
        refine ⟨e₀, Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr
          ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩, rfl⟩, ?_⟩
        · congr 1
          exact Prod.ext rfl (Fin.ext (by dsimp; omega))
        · change EdgeCoversTriangle
            s(((false : Bool), (⟨m - 1, by omega⟩ : Fin (m + 2))),
              ((true : Bool), (⟨m, by omega⟩ : Fin (m + 2)))) {a, b, c}
          exact edgeCoversTriangle_mk_iff.mpr hvm1
      · push Not at hex
        let t₀ : Finset (Bool × Fin (m + 1)) :=
          Finset.univ.filter fun u => embedLineVertex m u ∈ t
        have hmap : t₀.image (embedLineVertex m) = t := by
          ext ⟨b, i⟩
          simp only [Finset.mem_image, t₀, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, heq⟩; exact heq ▸ hu
          · intro hmem
            have hi : i.val ≤ m := by
              have hne := hex (b, i) hmem
              dsimp only at hne
              have hlt := i.isLt
              omega
            exact ⟨(b, ⟨i.val, by omega⟩), hmem, rfl⟩
        have ht₀_card : t₀.card = 3 := by
          rw [← Finset.card_image_of_injective t₀ (embedLineVertex_injective m), hmap, ht.2]
        have ht₀ : (triangleLine m).IsNClique 3 t₀ := by
          refine ⟨fun u hu v hv huv => ?_, ht₀_card⟩
          have hu' : embedLineVertex m u ∈ t := (Finset.mem_filter.mp hu).2
          have hv' : embedLineVertex m v ∈ t := (Finset.mem_filter.mp hv).2
          exact (hadj_embed u v).mp (ht.1 hu' hv' ((embedLineVertex_injective m).ne huv))
        obtain ⟨e', he'S, he'cov⟩ := (triangleLineOptSet_isTET m).covers ht₀
        refine ⟨Sym2.map (embedLineVertex m) e',
          Finset.mem_image.mpr ⟨e', he'S, rfl⟩, ?_⟩
        induction e' using Sym2.ind with
        | _ u v =>
          have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp he'cov
          exact edgeCoversTriangle_mk_iff.mpr
            ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
  -- Step 2: Every TET S of G'_1 restricts to a TET S₀ of triangleLine m with S₀.card ≤ S.card
  have hrestrict : ∀ S : Finset (Sym2 (Bool × Fin (m + 2))),
      IsTriangleEdgeTransversal (localLBGraph1 m) S →
      let S₀ := Finset.univ.filter fun e' : Sym2 (Bool × Fin (m + 1)) =>
        Sym2.map (embedLineVertex m) e' ∈ S
      IsTriangleEdgeTransversal (triangleLine m) S₀ ∧
        S₀.image (Sym2.map (embedLineVertex m)) ⊆ S ∧ S₀.card ≤ S.card := by
    intro S hS
    let S₀ := Finset.univ.filter fun e' : Sym2 (Bool × Fin (m + 1)) =>
      Sym2.map (embedLineVertex m) e' ∈ S
    have hsub : S₀.image (Sym2.map (embedLineVertex m)) ⊆ S := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact (Finset.mem_filter.mp he').2
    have hcard_le : S₀.card ≤ S.card := by
      calc S₀.card = (S₀.image (Sym2.map (embedLineVertex m))).card :=
            (Finset.card_image_of_injective S₀
              (Sym2.map.injective (embedLineVertex_injective m))).symm
        _ ≤ S.card := Finset.card_le_card hsub
    refine ⟨?_, hsub, hcard_le⟩
    rw [isTriangleEdgeTransversal_iff]
    refine ⟨?_, ?_⟩
    · intro e' he'
      induction e' using Sym2.ind with
      | _ u v =>
        exact (hadj_embed u v).mp (hS.subset_edgeSet _ (Finset.mem_filter.mp he').2)
    · intro t₀ ht₀
      let t := t₀.image (embedLineVertex m)
      have ht : (localLBGraph1 m).IsNClique 3 t := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
          exact (hadj_embed u v).mpr (ht₀.1 hu hv (fun h => hxy (congrArg _ h)))
        · rw [Finset.card_image_of_injective t₀ (embedLineVertex_injective m), ht₀.2]
      obtain ⟨e, heS, hecov⟩ := hS.covers ht
      induction e using Sym2.ind with
      | _ x y =>
        have ⟨hx, hy⟩ := edgeCoversTriangle_mk_iff.mp hecov
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        exact ⟨s(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩,
          edgeCoversTriangle_mk_iff.mpr ⟨hu, hv⟩⟩
  have hmtet : mtetNum (localLBGraph1 m) = m := by
    apply le_antisymm
    · calc mtetNum (localLBGraph1 m) ≤ (localLBGraph1OptSet m).card := mtetNum_le_card hopt_tet
        _ = m := hopt_card
    · obtain ⟨S, hS, hcard⟩ := exists_isMinTriangleEdgeTransversal (localLBGraph1 m)
      obtain ⟨hS₀_tet, _, hle⟩ := hrestrict S hS.isTET
      have hmle : m ≤ _ := (triangleLine_unique_mtet m).2 ▸ mtetNum_le_card hS₀_tet
      omega
  refine ⟨fun S => ?_, hmtet⟩
  rw [isMinTriangleEdgeTransversal_iff_card_eq, hmtet]
  constructor
  · rintro ⟨hS, hcard⟩
    obtain ⟨hS₀_tet, hsub, hle⟩ := hrestrict S hS
    have hmle : m ≤ _ := (triangleLine_unique_mtet m).2 ▸ mtetNum_le_card hS₀_tet
    have hS₀_card : (Finset.univ.filter fun e' : Sym2 (Bool × Fin (m + 1)) =>
        Sym2.map (embedLineVertex m) e' ∈ S).card = m := by omega
    have hS₀_mtet : IsMinTriangleEdgeTransversal (triangleLine m)
        (Finset.univ.filter fun e' : Sym2 (Bool × Fin (m + 1)) =>
          Sym2.map (embedLineVertex m) e' ∈ S) :=
      isMinTriangleEdgeTransversal_iff_card_eq.mpr
        ⟨hS₀_tet, hS₀_card.trans (triangleLine_unique_mtet m).2.symm⟩
    have hS₀_eq := ((triangleLine_unique_mtet m).1 _).mp hS₀_mtet
    have hsub' : localLBGraph1OptSet m ⊆ S := by
      rw [localLBGraph1OptSet, ← hS₀_eq]
      exact hsub
    exact (Finset.eq_of_subset_of_card_le hsub' (by rw [hcard, hopt_card])).symm
  · rintro rfl
    exact ⟨hopt_tet, hopt_card⟩

/-- Extended-distance upper bound in `triangleLine k`: every pair of vertices has
`edist ≤ k + 1`. -/
theorem triangleLine_edist_le (k : ℕ) (x y : Bool × Fin (k + 1)) :
    (triangleLine k).edist x y ≤ (k + 1 : ℕ) := by
  have hstep_false : ∀ (i j : Fin (k + 1)), i.val ≤ j.val →
      (triangleLine k).edist (false, i) (false, j) ≤ (j.val - i.val : ℕ) := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing i j with
    | zero =>
      have hij' : i = j := Fin.ext (by omega)
      subst hij'; simp
    | succ d ih =>
      let i' : Fin (k + 1) := ⟨i.val + 1, by omega⟩
      have hadj : (triangleLine k).Adj (false, i) (false, i') := by simp [i']
      have hdist := ih i' j (by dsimp [i']; omega) (by dsimp [i']; omega)
      calc (triangleLine k).edist (false, i) (false, j)
          ≤ (triangleLine k).edist (false, i) (false, i') +
            (triangleLine k).edist (false, i') (false, j) := (triangleLine k).edist_triangle
        _ ≤ 1 + ((j.val - i'.val : ℕ) : ℕ∞) := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; gcongr
        _ = ((j.val - i.val : ℕ) : ℕ∞) := by
            have : 1 + (j.val - i'.val) = j.val - i.val := by dsimp [i']; omega
            exact_mod_cast this
  have hstep_true : ∀ (i j : Fin (k + 1)), i.val ≤ j.val →
      (triangleLine k).edist (true, i) (true, j) ≤ (j.val - i.val : ℕ) := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing i j with
    | zero =>
      have hij' : i = j := Fin.ext (by omega)
      subst hij'; simp
    | succ d ih =>
      let i' : Fin (k + 1) := ⟨i.val + 1, by omega⟩
      have hadj : (triangleLine k).Adj (true, i) (true, i') := by simp [i']
      have hdist := ih i' j (by dsimp [i']; omega) (by dsimp [i']; omega)
      calc (triangleLine k).edist (true, i) (true, j)
          ≤ (triangleLine k).edist (true, i) (true, i') +
            (triangleLine k).edist (true, i') (true, j) := (triangleLine k).edist_triangle
        _ ≤ 1 + ((j.val - i'.val : ℕ) : ℕ∞) := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; gcongr
        _ = ((j.val - i.val : ℕ) : ℕ∞) := by
            have : 1 + (j.val - i'.val) = j.val - i.val := by dsimp [i']; omega
            exact_mod_cast this
  have hfalse : ∀ (i j : Fin (k + 1)),
      (triangleLine k).edist (false, i) (false, j) ≤ (k : ℕ) := by
    intro i j
    by_cases h : i.val ≤ j.val
    · exact (hstep_false i j h).trans (by exact_mod_cast (by omega : j.val - i.val ≤ k))
    · rw [SimpleGraph.edist_comm]
      exact (hstep_false j i (by omega)).trans (by exact_mod_cast (by omega : i.val - j.val ≤ k))
  rcases x with ⟨bx, ix⟩; rcases y with ⟨by_, iy⟩
  cases bx <;> cases by_
  · exact (hfalse ix iy).trans (by exact_mod_cast (by omega : k ≤ k + 1))
  · have hadj : (triangleLine k).Adj (false, iy) (true, iy) := by simp
    calc (triangleLine k).edist (false, ix) (true, iy)
        ≤ (triangleLine k).edist (false, ix) (false, iy) +
          (triangleLine k).edist (false, iy) (true, iy) := (triangleLine k).edist_triangle
      _ ≤ (k : ℕ∞) + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          have h1 := hfalse ix iy; gcongr
      _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast
  · have hadj : (triangleLine k).Adj (true, ix) (false, ix) := by simp
    calc (triangleLine k).edist (true, ix) (false, iy)
        ≤ (triangleLine k).edist (true, ix) (false, ix) +
          (triangleLine k).edist (false, ix) (false, iy) := (triangleLine k).edist_triangle
      _ ≤ 1 + (k : ℕ∞) := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          have h1 := hfalse ix iy; gcongr
      _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  · by_cases h : ix.val ≤ iy.val
    · exact (hstep_true ix iy h).trans (by exact_mod_cast (by omega : iy.val - ix.val ≤ k + 1))
    · rw [SimpleGraph.edist_comm]
      exact (hstep_true iy ix (by omega)).trans
        (by exact_mod_cast (by omega : ix.val - iy.val ≤ k + 1))

/-- Diameter upper bound of `localLBGraph2 m`: `diam (localLBGraph2 m) ≤ m + 2`. -/
theorem localLBGraph2_diam_le (m : ℕ) : (localLBGraph2 m).diam ≤ m + 2 := by
  have hed : (localLBGraph2 m).ediam ≤ (m + 2 : ℕ) := by
    rw [SimpleGraph.ediam]
    exact iSup_le fun x => iSup_le fun y => triangleLine_edist_le (m + 1) x y
  rw [SimpleGraph.diam]
  exact ENat.toNat_le_of_le_natCast hed

/-- Diameter upper bound of `localLBGraph1 m` (for `m ≥ 1`): `diam (localLBGraph1 m) ≤ m + 1`. -/
theorem localLBGraph1_diam_le {m : ℕ} (hm : 1 ≤ m) : (localLBGraph1 m).diam ≤ m + 1 := by
  let hhom : (triangleLine m) →g (localLBGraph1 m) :=
    ⟨embedLineVertex m, fun {u v} h => by
      rcases u with ⟨bu, iu⟩; rcases v with ⟨bv, iv⟩
      left; refine ⟨by dsimp [embedLineVertex]; omega, by dsimp [embedLineVertex]; omega, ?_⟩
      cases bu <;> cases bv <;> exact h⟩
  have hstep_false : ∀ (i j : Fin (m + 2)), i.val ≤ j.val → j.val ≤ m →
      (localLBGraph1 m).edist (false, i) (false, j) ≤ (j.val - i.val : ℕ) := by
    intro i j hij hjm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing i j with
    | zero =>
      have hij' : i = j := Fin.ext (by omega)
      subst hij'; simp
    | succ d ih =>
      let i' : Fin (m + 2) := ⟨i.val + 1, by omega⟩
      have hadj : (localLBGraph1 m).Adj (false, i) (false, i') :=
        Or.inl ⟨by dsimp; omega, by dsimp [i']; omega, Or.inl rfl⟩
      have hdist := ih i' j (by dsimp [i']; omega) hjm (by dsimp [i']; omega)
      calc (localLBGraph1 m).edist (false, i) (false, j)
          ≤ (localLBGraph1 m).edist (false, i) (false, i') +
            (localLBGraph1 m).edist (false, i') (false, j) := (localLBGraph1 m).edist_triangle
        _ ≤ 1 + ((j.val - i'.val : ℕ) : ℕ∞) := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; gcongr
        _ = ((j.val - i.val : ℕ) : ℕ∞) := by
            have : 1 + (j.val - i'.val) = j.val - i.val := by dsimp [i']; omega
            exact_mod_cast this
  have hstep_true : ∀ (i j : Fin (m + 2)), i.val ≤ j.val → j.val ≤ m →
      (localLBGraph1 m).edist (true, i) (true, j) ≤ (j.val - i.val : ℕ) := by
    intro i j hij hjm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing i j with
    | zero =>
      have hij' : i = j := Fin.ext (by omega)
      subst hij'; simp
    | succ d ih =>
      let i' : Fin (m + 2) := ⟨i.val + 1, by omega⟩
      have hadj : (localLBGraph1 m).Adj (true, i) (true, i') :=
        Or.inl ⟨by dsimp; omega, by dsimp [i']; omega, Or.inl rfl⟩
      have hdist := ih i' j (by dsimp [i']; omega) hjm (by dsimp [i']; omega)
      calc (localLBGraph1 m).edist (true, i) (true, j)
          ≤ (localLBGraph1 m).edist (true, i) (true, i') +
            (localLBGraph1 m).edist (true, i') (true, j) := (localLBGraph1 m).edist_triangle
        _ ≤ 1 + ((j.val - i'.val : ℕ) : ℕ∞) := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; gcongr
        _ = ((j.val - i.val : ℕ) : ℕ∞) := by
            have : 1 + (j.val - i'.val) = j.val - i.val := by dsimp [i']; omega
            exact_mod_cast this
  have hed_w : ∀ (bx : Bool) (ix : Fin (m + 2)) (by_ : Bool) (iy : Fin (m + 2)),
      ix.val ≤ m → iy.val = m + 1 →
      (localLBGraph1 m).edist (bx, ix) (by_, iy) ≤ (m + 1 : ℕ) := by
    intro bx ix by_ iy hxm hiy
    have hadj_f : (localLBGraph1 m).Adj (false, ⟨m - 1, by omega⟩) (by_, iy) :=
      Or.inr (Or.inr ⟨hm, hiy, Or.inl ⟨rfl, rfl⟩⟩)
    have hadj_t : (localLBGraph1 m).Adj (true, ⟨m, by omega⟩) (by_, iy) :=
      Or.inr (Or.inr ⟨hm, hiy, Or.inr ⟨rfl, rfl⟩⟩)
    cases bx
    · by_cases h : ix.val ≤ m - 1
      · calc (localLBGraph1 m).edist (false, ix) (by_, iy)
            ≤ (localLBGraph1 m).edist (false, ix) (false, ⟨m - 1, by omega⟩) +
              (localLBGraph1 m).edist (false, ⟨m - 1, by omega⟩) (by_, iy) :=
                (localLBGraph1 m).edist_triangle
          _ ≤ ((m - 1 - ix.val : ℕ) : ℕ∞) + 1 := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj_f]
              have h1 := hstep_false ix ⟨m - 1, by omega⟩ h (by dsimp; omega)
              exact add_le_add_left h1 1
          _ ≤ ((m + 1 : ℕ) : ℕ∞) := by
              have : (m - 1 - ix.val) + 1 ≤ m + 1 := by omega
              exact_mod_cast this
      · have hixm : ix.val = m := by omega
        have hadj_x : (localLBGraph1 m).Adj (false, ix) (true, ⟨m, by omega⟩) :=
          Or.inl ⟨hxm, le_rfl, Or.inl hixm⟩
        calc (localLBGraph1 m).edist (false, ix) (by_, iy)
            ≤ (localLBGraph1 m).edist (false, ix) (true, ⟨m, by omega⟩) +
              (localLBGraph1 m).edist (true, ⟨m, by omega⟩) (by_, iy) :=
                (localLBGraph1 m).edist_triangle
          _ = 1 + 1 := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj_x,
                SimpleGraph.edist_eq_one_iff_adj.mpr hadj_t]
          _ ≤ ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 ≤ m + 1)
    · calc (localLBGraph1 m).edist (true, ix) (by_, iy)
          ≤ (localLBGraph1 m).edist (true, ix) (true, ⟨m, by omega⟩) +
            (localLBGraph1 m).edist (true, ⟨m, by omega⟩) (by_, iy) :=
              (localLBGraph1 m).edist_triangle
        _ ≤ ((m - ix.val : ℕ) : ℕ∞) + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj_t]
            have h1 := hstep_true ix ⟨m, by omega⟩ hxm le_rfl
            exact add_le_add_left h1 1
        _ ≤ ((m + 1 : ℕ) : ℕ∞) := by
            have : (m - ix.val) + 1 ≤ m + 1 := by omega
            exact_mod_cast this
  have hed : (localLBGraph1 m).ediam ≤ (m + 1 : ℕ) := by
    rw [SimpleGraph.ediam]
    refine iSup_le fun ⟨bx, ix⟩ => iSup_le fun ⟨by_, iy⟩ => ?_
    by_cases hxm : ix.val ≤ m <;> by_cases hym : iy.val ≤ m
    · let x₀ : Bool × Fin (m + 1) := (bx, ⟨ix.val, by omega⟩)
      let y₀ : Bool × Fin (m + 1) := (by_, ⟨iy.val, by omega⟩)
      have hx₀ : hhom x₀ = (bx, ix) := by
        change embedLineVertex m x₀ = (bx, ix)
        exact Prod.ext rfl (Fin.ext rfl)
      have hy₀ : hhom y₀ = (by_, iy) := by
        change embedLineVertex m y₀ = (by_, iy)
        exact Prod.ext rfl (Fin.ext rfl)
      rw [← hx₀, ← hy₀]
      exact (hhom.edist_le x₀ y₀).trans (triangleLine_edist_le m x₀ y₀)
    · exact hed_w bx ix by_ iy hxm (by have := iy.isLt; omega)
    · rw [SimpleGraph.edist_comm]
      exact hed_w by_ iy bx ix hym (by have := ix.isLt; omega)
    · have hix : ix.val = m + 1 := by have := ix.isLt; omega
      have hiy : iy.val = m + 1 := by have := iy.isLt; omega
      have h1 : (localLBGraph1 m).Adj (bx, ix) (true, ⟨m, by omega⟩) :=
        Or.inr (Or.inl ⟨hm, hix, Or.inr ⟨rfl, rfl⟩⟩)
      have h2 : (localLBGraph1 m).Adj (true, ⟨m, by omega⟩) (by_, iy) :=
        Or.inr (Or.inr ⟨hm, hiy, Or.inr ⟨rfl, rfl⟩⟩)
      calc (localLBGraph1 m).edist (bx, ix) (by_, iy)
          ≤ (localLBGraph1 m).edist (bx, ix) (true, ⟨m, by omega⟩) +
            (localLBGraph1 m).edist (true, ⟨m, by omega⟩) (by_, iy) :=
              (localLBGraph1 m).edist_triangle
        _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr h1,
              SimpleGraph.edist_eq_one_iff_adj.mpr h2]
        _ ≤ ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 ≤ m + 1)
  rw [SimpleGraph.diam]
  exact ENat.toNat_le_of_le_natCast hed

end Graphs

/-! ### The reversing bijection and Theorem 1 (`thm:trianglesLOCALexact`) -/

section LowerBound

/-- The reversing bijection `φ : Bool × Fin (m + 2) ≃ Bool × Fin (m + 2)` sending
`v_i = (false, i) ↦ v'_{m - i}` and `u_i = (true, i) ↦ u'_{m + 1 - i}` for `0 ≤ i ≤ m`, and
`w₁ ↦ v'_{m + 1}`, `w₂ ↦ u'_0`. -/
@[expose] def localLBEquiv (m : ℕ) : Bool × Fin (m + 2) ≃ Bool × Fin (m + 2) where
  toFun
    | (false, i) => if h : i.val ≤ m then (false, ⟨m - i.val, by omega⟩) else (false, i)
    | (true, i) => if h : i.val ≤ m then (true, ⟨m + 1 - i.val, by omega⟩)
        else (true, ⟨0, by omega⟩)
  invFun
    | (false, i) => if h : i.val ≤ m then (false, ⟨m - i.val, by omega⟩) else (false, i)
    | (true, i) => if h : 1 ≤ i.val then (true, ⟨m + 1 - i.val, by omega⟩)
        else (true, ⟨m + 1, by omega⟩)
  left_inv := by
    rintro ⟨b, i⟩
    have hi := i.isLt
    cases b <;> dsimp only
    · by_cases h1 : i.val ≤ m
      · simp only [h1, ↓reduceDIte]
        have h2 : m - i.val ≤ m := by omega
        simp only [h2, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · simp only [h1, ↓reduceDIte]
    · by_cases h1 : i.val ≤ m
      · simp only [h1, ↓reduceDIte]
        have h2 : 1 ≤ m + 1 - i.val := by omega
        simp only [h2, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · simp only [h1, ↓reduceDIte]
        have h2 : ¬ (1 ≤ (0 : ℕ)) := by omega
        simp only [h2, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro ⟨b, i⟩
    have hi := i.isLt
    cases b <;> dsimp only
    · by_cases h1 : i.val ≤ m
      · simp only [h1, ↓reduceDIte]
        have h2 : m - i.val ≤ m := by omega
        simp only [h2, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · simp only [h1, ↓reduceDIte]
    · by_cases h1 : 1 ≤ i.val
      · simp only [h1, ↓reduceDIte]
        have h2 : m + 1 - i.val ≤ m := by omega
        simp only [h2, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · simp only [h1, ↓reduceDIte]
        have h2 : ¬ (m + 1 ≤ m) := by omega
        simp only [h2, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))

private lemma localLBEquiv_adj_interior {m : ℕ} {u : Bool × Fin (m + 2)}
    (hlo : 1 ≤ u.2.val) (hhi : u.2.val + 2 ≤ m) :
    (∀ w, (localLBGraph1 m).Adj u w →
      (localLBGraph2 m).Adj (localLBEquiv m u) (localLBEquiv m w)) ∧
    (∀ w', (localLBGraph2 m).Adj (localLBEquiv m u) w' →
      ∃ w, (localLBGraph1 m).Adj u w ∧ localLBEquiv m w = w') := by
  rcases u with ⟨bu, iu⟩
  dsimp at hlo hhi
  have hiu_le : iu.val ≤ m := by omega
  constructor
  · rintro ⟨bw, iw⟩ hadj
    rcases hadj with ⟨_, hiw_le, hadj'⟩ | ⟨_, h1, _⟩ | ⟨_, _, h3⟩
    · dsimp only at hiw_le hadj'
      cases bu <;> cases bw <;>
        simp only [localLBEquiv, Equiv.coe_fn_mk, hiu_le, hiw_le, ↓reduceDIte, localLBGraph2,
          triangleLine_adj_false_false, triangleLine_adj_true_true,
          triangleLine_adj_false_true, triangleLine_adj_true_false] at hadj' ⊢ <;> omega
    · exfalso; dsimp only at h1; omega
    · exfalso; dsimp only at h3; rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · rintro ⟨bw', iw'⟩ hadj'
    refine ⟨(localLBEquiv m).symm (bw', iw'), ?_, (localLBEquiv m).apply_symm_apply _⟩
    cases bu <;> cases bw' <;>
      simp only [localLBEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hiu_le, ↓reduceDIte,
        localLBGraph2, triangleLine_adj_false_false, triangleLine_adj_true_true,
        triangleLine_adj_false_true, triangleLine_adj_true_false] at hadj' ⊢
    · have hiw' : iw'.val ≤ m := by omega
      simp only [hiw', ↓reduceDIte]
      left; refine ⟨hiu_le, by dsimp; omega, ?_⟩; simp; omega
    · have hiw' : 1 ≤ iw'.val := by omega
      simp only [hiw', ↓reduceDIte]
      left; refine ⟨hiu_le, by dsimp; omega, ?_⟩; simp; omega
    · have hiw' : iw'.val ≤ m := by omega
      simp only [hiw', ↓reduceDIte]
      left; refine ⟨hiu_le, by dsimp; omega, ?_⟩; simp; omega
    · have hiw' : 1 ≤ iw'.val := by omega
      simp only [hiw', ↓reduceDIte]
      left; refine ⟨hiu_le, by dsimp; omega, ?_⟩; simp; omega

private lemma localLB_indistinguishable {ID Input State Msg : Type*} [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg (ID → Bool))
    {m r : ℕ} (hm : 2 * r + 6 ≤ m)
    {id₁ : Bool × Fin (m + 2) → ID} (hid₁ : Function.Injective id₁)
    (constInp : Input) :
    let φ := localLBEquiv m
    let id₂ : Bool × Fin (m + 2) → ID := id₁ ∘ φ.symm
    let c : ℕ := m / 2
    let vc : Bool × Fin (m + 2) := (false, ⟨c, by omega⟩)
    let uc1 : Bool × Fin (m + 2) := (true, ⟨c + 1, by omega⟩)
    P.run (localLBGraph1 m) id₁ (fun _ => constInp) r vc =
      P.run (localLBGraph2 m) id₂ (fun _ => constInp) r (φ vc) ∧
    P.run (localLBGraph1 m) id₁ (fun _ => constInp) r uc1 =
      P.run (localLBGraph2 m) id₂ (fun _ => constInp) r (φ uc1) := by
  intro φ id₂ c vc uc1
  have hid₂ : Function.Injective id₂ := hid₁.comp φ.symm.injective
  let U : ℕ → Set (Bool × Fin (m + 2)) :=
    fun k => {u | 1 + k ≤ u.2.val ∧ u.2.val + 2 + k ≤ m}
  have hstate := LocalProtocol.state_eq_of_localIso P hid₁ hid₂
    (G₁ := localLBGraph1 m) (G₂ := localLBGraph2 m)
    (inp₁ := fun _ => constInp) (inp₂ := fun _ => constInp)
    (φ := φ) (U := U)
    (fun u => by simp [id₂, φ])
    (fun _ _ => rfl)
    (fun k u ⟨h1, h2⟩ => ⟨by omega, by omega⟩)
    (fun k u ⟨h1, h2⟩ w hadj => by
      rcases u with ⟨bu, iu⟩; rcases w with ⟨bw, iw⟩
      rcases hadj with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
      · cases bu <;> cases bw <;> dsimp [U] at h1 h2 h ⊢ <;> omega
      · dsimp only at h; dsimp [U] at h2; omega
      · dsimp only at h; dsimp [U] at h2; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    (fun u ⟨h1, h2⟩ => (localLBEquiv_adj_interior (by omega) (by omega)).1)
    (fun u ⟨h1, h2⟩ => (localLBEquiv_adj_interior (by omega) (by omega)).2)
    r
  have hvc : vc ∈ U r := by dsimp [U, vc, c]; omega
  have huc1 : uc1 ∈ U r := by dsimp [U, uc1, c]; omega
  exact ⟨congrArg P.output (hstate vc hvc), congrArg P.output (hstate uc1 huc1)⟩

/-- Core deterministic contradiction: no single deterministic `LOCAL` protocol running in `r`
rounds with `2 * r + 6 ≤ m` can output an MTET on both `G'_1` and `G_2`. -/
theorem local_mtet_lower_bound {ID Input State Msg : Type*} [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg (ID → Bool))
    {m r : ℕ} (hm : 2 * r + 6 ≤ m)
    {id₁ : Bool × Fin (m + 2) → ID} (hid₁ : Function.Injective id₁)
    (constInp : Input) :
    ¬ (IsMinTriangleEdgeTransversal (localLBGraph1 m)
          (selectedEdges (localLBGraph1 m) id₁
            (P.run (localLBGraph1 m) id₁ (fun _ => constInp) r)) ∧
       IsMinTriangleEdgeTransversal (localLBGraph2 m)
          (selectedEdges (localLBGraph2 m) (id₁ ∘ (localLBEquiv m).symm)
            (P.run (localLBGraph2 m) (id₁ ∘ (localLBEquiv m).symm) (fun _ => constInp) r))) := by
  rintro ⟨hmtet₁, hmtet₂⟩
  have hS₁ : selectedEdges (localLBGraph1 m) id₁
      (P.run (localLBGraph1 m) id₁ (fun _ => constInp) r) = localLBGraph1OptSet m :=
    ((localLBGraph1_unique_mtet (by omega)).1 _).mp hmtet₁
  have hS₂ : selectedEdges (localLBGraph2 m) (id₁ ∘ (localLBEquiv m).symm)
      (P.run (localLBGraph2 m) (id₁ ∘ (localLBEquiv m).symm) (fun _ => constInp) r) =
      triangleLineOptSet (m + 1) :=
    ((triangleLine_unique_mtet (m + 1)).1 _).mp hmtet₂
  let c : ℕ := m / 2
  let vc : Bool × Fin (m + 2) := (false, ⟨c, by omega⟩)
  let uc1 : Bool × Fin (m + 2) := (true, ⟨c + 1, by omega⟩)
  have hmem₁ : s(vc, uc1) ∈ localLBGraph1OptSet m := by
    refine Finset.mem_image.mpr
      ⟨s(((false : Bool), ⟨c, by omega⟩), ((true : Bool), ⟨c + 1, by omega⟩)),
        Finset.mem_image.mpr ⟨⟨c, by omega⟩, Finset.mem_univ _, rfl⟩, rfl⟩
  rw [← hS₁, mk_mem_selectedEdges_iff] at hmem₁
  obtain ⟨hadj₁, hmark⟩ := hmem₁
  obtain ⟨hr1, hr2⟩ := localLB_indistinguishable P hm hid₁ constInp
  let φ := localLBEquiv m
  let id₂ := id₁ ∘ φ.symm
  have hid_vc : id₂ (φ vc) = id₁ vc := by simp [id₂, φ]
  have hid_uc1 : id₂ (φ uc1) = id₁ uc1 := by simp [id₂, φ]
  have hmark₂ : P.run (localLBGraph2 m) id₂ (fun _ => constInp) r (φ vc) (id₂ (φ uc1)) = true ∨
      P.run (localLBGraph2 m) id₂ (fun _ => constInp) r (φ uc1) (id₂ (φ vc)) = true := by
    rw [← hr1, ← hr2, hid_vc, hid_uc1]
    exact hmark
  have hadj₂ : (localLBGraph2 m).Adj (φ vc) (φ uc1) :=
    (localLBEquiv_adj_interior (u := vc) (by dsimp [vc, c]; omega) (by dsimp [vc, c]; omega)).1
      uc1 hadj₁
  have hmem₂ : s(φ vc, φ uc1) ∈ triangleLineOptSet (m + 1) := by
    rw [← hS₂, mk_mem_selectedEdges_iff]
    exact ⟨hadj₂, hmark₂⟩
  -- Compute φ vc = (false, m - c) and φ uc1 = (true, m - c), which is a vertical edge, NOT in S₂!
  rcases Finset.mem_image.mp hmem₂ with ⟨i, _, hi⟩
  have hφvc : φ vc = (false, ⟨m - c, by omega⟩) := by
    have : c ≤ m := by omega
    simp [φ, localLBEquiv, vc, this]
  have hφuc1 : φ uc1 = (true, ⟨m - c, by omega⟩) := by
    have : c + 1 ≤ m := by omega
    simp only [φ, localLBEquiv, Equiv.coe_fn_mk, uc1, this, ↓reduceDIte]
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  rw [hφvc, hφuc1] at hi
  simp only [Sym2.eq_iff, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and,
    or_false, true_and, Fin.ext_iff] at hi
  omega

/-- **Theorem 1 (`thm:trianglesLOCALexact`), randomized strengthening**: no randomized `LOCAL`
protocol running in `r` rounds (`2 * r + 6 ≤ m`, i.e., `r < D / 2 - O(1)`) can compute an MTET
with error strictly less than `1 / 2` on all graphs of diameter `D` and `n` vertices. -/
theorem rand_local_mtet_lower_bound {ID Input State Msg : Type*} [DecidableEq ID]
    (μ : RandLocalProtocol ID Input State Msg (ID → Bool))
    {m r : ℕ} (hm : 2 * r + 6 ≤ m)
    {id₁ : Bool × Fin (m + 2) → ID} (hid₁ : Function.Injective id₁)
    (constInp : Input) :
    let ok₁ : Set (LocalProtocol ID Input State Msg (ID → Bool)) :=
      {P | IsMinTriangleEdgeTransversal (localLBGraph1 m)
        (selectedEdges (localLBGraph1 m) id₁ (P.run (localLBGraph1 m) id₁ (fun _ => constInp) r))}
    let ok₂ : Set (LocalProtocol ID Input State Msg (ID → Bool)) :=
      {P | IsMinTriangleEdgeTransversal (localLBGraph2 m)
        (selectedEdges (localLBGraph2 m) (id₁ ∘ (localLBEquiv m).symm)
          (P.run (localLBGraph2 m) (id₁ ∘ (localLBEquiv m).symm) (fun _ => constInp) r))}
    μ.toOuterMeasure ok₁ + μ.toOuterMeasure ok₂ ≤ 1 := by
  intro ok₁ ok₂
  have hdisj : Disjoint ok₁ ok₂ :=
    Set.disjoint_left.mpr fun P h1 h2 => local_mtet_lower_bound P hm hid₁ constInp ⟨h1, h2⟩
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  calc ∑' P, (ok₁.indicator (fun p => μ p) P + ok₂.indicator (fun p => μ p) P)
      ≤ ∑' P, μ P := by
        refine tsum_le_tsum (Pi.le_def.mpr fun P => ?_)
        by_cases h1 : P ∈ ok₁
        · have h2 : P ∉ ok₂ := Set.disjoint_left.mp hdisj h1
          simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
        · by_cases h2 : P ∈ ok₂
          · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
          · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    _ = 1 := μ.tsum_coe

end LowerBound

end Papers.arxiv_2402_13985
