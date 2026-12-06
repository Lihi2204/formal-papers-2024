module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.Defs
public import Papers.arxiv_2410_12083.OnePlanarCollar

import Papers.arxiv_2410_12083.OnePlanarThreeConn
import Papers.arxiv_2410_12083.OnePlanarAugment
import Papers.arxiv_2410_12083.OnePlanarStellate
import Papers.arxiv_2410_12083.OnePlanarMap

/-!
# Right-Angle Crossing Cubic Bézier Drawings of 1-Planar Graphs (Theorem 1)

Completes the proof of **Theorem 1 (`\label{thm:planarmain}`, `main.tex` L330–337 / L621)** of
`arXiv:2410.12083`: every finite `1`-planar graph admits a regular `1`-planar right-angle-crossing
(RAC) drawing using a single cubic Bézier curve per edge (and hence with uniformly bounded
curvature), together with an unconditional non-vacuity witness on `K₅`.
-/

public section

open SimpleGraph Complex Set EuclideanGeometry
open scoped Real InnerProductSpace EuclideanSpace unitInterval

namespace Papers.arxiv_2410_12083

universe u

/-! ### 1. Recursive Collared Drawing Theorem for `OnePlanarMap` -/

/-- **Recursive Collared Drawing Theorem (`arXiv:2410.12083`, Section 3)**: every `OnePlanarMap V X`
with `3 ≤ Nat.card V` and an uncrossed real outer edge `(u_out, v_out)` admits a `CollaredDrawing`
inside any positively oriented triangle `Δ(A, B, C)`. -/
theorem exists_collaredDrawing_of_onePlanarMap {V X : Type u} [Finite V] [Finite X]
    (K : OnePlanarMap V X) (u_out v_out : V) (hout : K.G.Adj (Sum.inl u_out) (Sum.inl v_out))
    (hcard3 : 3 ≤ Nat.card V)
    {A B C : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < planarCross (B - A) (C - A)) :
    Nonempty (CollaredDrawing K u_out v_out A B C) := by
  -- Nested strong induction on `(Nat.card X, Nat.card V, missingRealEdges K)`.
  suffices hrec : ∀ (nX nV nM : ℕ),
      ∀ {W Y : Type u} [Finite W] [Finite Y] (K₀ : OnePlanarMap W Y)
        (u₀ v₀ : W), K₀.G.Adj (Sum.inl u₀) (Sum.inl v₀) →
        3 ≤ Nat.card W → Nat.card Y = nX → Nat.card W = nV → missingRealEdges K₀ = nM →
        ∀ {P Q R : EuclideanSpace ℝ (Fin 2)}, 0 < planarCross (Q - P) (R - P) →
          Nonempty (CollaredDrawing K₀ u₀ v₀ P Q R) from
    hrec (Nat.card X) (Nat.card V) (missingRealEdges K) K u_out v_out hout hcard3 rfl rfl rfl hpos
  intro nX
  induction nX using Nat.strong_induction_on with
  | _ nX ihX =>
    intro nV
    induction nV using Nat.strong_induction_on with
    | _ nV ihV =>
      intro nM
      induction nM using Nat.strong_induction_on with
      | _ nM ihM =>
        intro W Y _ _ K₀ u₀ v₀ hout₀ hcard₃ hnX hnV hnM P Q R hpos₀
        rcases onePlanarMap_cases K₀ u₀ v₀ hout₀ hcard₃ with
          ⟨hV3, _⟩ |
          ⟨Y', hfinY', K', hX_lt, hunc, hreal⟩ |
          ⟨K', hM_lt, hunc, hreal⟩ |
          ⟨V₁, X₁, V₂, X₂, h1, h2, h3, h4, ι₁, ι₂, K₁, K₂, a, b,
            hι₁, hι₂, h3_1, h3_2, hV1_lt, hV2_lt, hX1_le, hX2_le, hunion, hinter,
            ⟨u₁, v₁, hu1, hv1, hout1⟩, ⟨a₁, b₁, ha1, hb1, hab1⟩, ⟨a₂, b₂, ha2, hb2, hab2⟩,
            hcov_unc, hcov_real⟩ |
          ⟨h3_conn, hkite3, hnodup_unc, hnodup_cross⟩
        · exact collaredDrawing_of_card_three K₀ u₀ v₀ hout₀ hV3 hpos₀
        · obtain ⟨CD'⟩ := ihX (Nat.card Y') (hnX ▸ hX_lt) (Nat.card W) (missingRealEdges K')
            K' u₀ v₀ (hunc u₀ v₀ hout₀) hcard₃ rfl rfl rfl hpos₀
          exact ⟨CD'.mono hunc hreal⟩
        · obtain ⟨CD'⟩ := ihM (missingRealEdges K') (hnM ▸ hM_lt) K' u₀ v₀ (hunc u₀ v₀ hout₀)
            hcard₃ hnX hnV rfl hpos₀
          exact ⟨CD'.mono hunc hreal⟩
        · have hsub1 : Nonempty (CollaredDrawing K₁ u₁ v₁ P Q R) := by
            by_cases hlt : Nat.card X₁ < nX
            · exact ihX (Nat.card X₁) hlt (Nat.card V₁) (missingRealEdges K₁)
                K₁ u₁ v₁ hout1 h3_1 rfl rfl rfl hpos₀
            · exact ihV (Nat.card V₁) (hnV ▸ hV1_lt) (missingRealEdges K₁)
                K₁ u₁ v₁ hout1 h3_1 (by omega) rfl rfl hpos₀
          obtain ⟨CD₁⟩ := hsub1
          let P_a := CD₁.D.pos a₁
          let P_b := CD₁.D.pos b₁
          let Q_col := CD₁.collarApex s(a₁, b₁)
          have hnd : planarCross (P_b - P_a) (Q_col - P_a) ≠ 0 := CD₁.collar_nondeg hab1
          have hrec2 : ∀ {P' Q' R' : EuclideanSpace ℝ (Fin 2)} (x y : V₂),
              K₂.G.Adj (Sum.inl x) (Sum.inl y) → 0 < planarCross (Q' - P') (R' - P') →
              Nonempty (CollaredDrawing K₂ x y P' Q' R') := fun {P' Q' R'} x y hxy hp' ↦ by
            by_cases hlt : Nat.card X₂ < nX
            · exact ihX (Nat.card X₂) hlt (Nat.card V₂) (missingRealEdges K₂)
                K₂ x y hxy h3_2 rfl rfl rfl hp'
            · exact ihV (Nat.card V₂) (hnV ▸ hV2_lt) (missingRealEdges K₂)
                K₂ x y hxy h3_2 (by omega) rfl rfl hp'
          rcases lt_or_gt_of_ne hnd with hneg | hpos_col
          · have hpos_sw : 0 < planarCross (P_a - P_b) (Q_col - P_b) := by
              have : planarCross (P_a - P_b) (Q_col - P_b) =
                  -planarCross (P_b - P_a) (Q_col - P_a) := by
                simp only [planarCross_def, PiLp.sub_apply]; ring
              linarith
            obtain ⟨hcr', hsub', hopen'⟩ := collar_triangle_shrink hpos_sw
            let Q' := (1 / 4 : ℝ) • P_b + (1 / 4 : ℝ) • P_a + (1 / 2 : ℝ) • Q_col
            have hsub'' : closedTriangle P_a P_b Q' ⊆ closedTriangle P_a P_b Q_col := by
              rw [closedTriangle_swap P_a P_b Q', closedTriangle_swap P_a P_b Q_col]; exact hsub'
            have hopen'' : ∀ p ∈ closedTriangle P_a P_b Q', p ∉ segment ℝ P_a P_b →
                p ∈ openTriangle P_a P_b Q_col := fun p hp hns ↦ by
              rw [openTriangle_swap]
              exact hopen' p (closedTriangle_swap P_a P_b Q' ▸ hp)
                (fun h ↦ hns (segment_symm ℝ P_b P_a ▸ h))
            exact glue_collaredDrawing (K := K₀) (u_out := u₀) (v_out := v₀) (a := a) (b := b)
              hι₁ hι₂ hunion hinter hu1 hv1 ha1 hb1 hab1 ha2 hb2 hab2 hcov_unc hcov_real
              CD₁ Q' hsub'' hopen'' (Or.inr (hrec2 b₂ a₂ hab2.symm hcr'))
          · obtain ⟨hcr', hsub', hopen'⟩ := collar_triangle_shrink hpos_col
            let Q' := (1 / 4 : ℝ) • P_a + (1 / 4 : ℝ) • P_b + (1 / 2 : ℝ) • Q_col
            exact glue_collaredDrawing (K := K₀) (u_out := u₀) (v_out := v₀) (a := a) (b := b)
              hι₁ hι₂ hunion hinter hu1 hv1 ha1 hb1 hab1 ha2 hb2 hab2 hcov_unc hcov_real
              CD₁ Q' hsub' hopen' (Or.inl (hrec2 a₂ b₂ hab2 hcr'))
        · exact collaredDrawing_of_threeConnected K₀ u₀ v₀ hout₀ h3_conn hkite3
            hnodup_unc hnodup_cross hpos₀

/-! ### 2. Connected Components and Induced Subgraph Helpers -/

section ConnectedAndComponents

/-- Any simple topological drawing of a finite graph has finitely many crossing incidences. -/
private lemma finite_crossing_set {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    {q : Sym2 (Sym2 V) × ℂ |
      ∃ a b c d, ∃ (h1 : G.Adj a b) (h2 : G.Adj c d),
        q.1 = s(s(a, b), s(c, d)) ∧ s(a, b) ≠ s(c, d) ∧
        q.2 ∈ (γ h1 '' Ioo (0 : I) 1) ∩ (γ h2 '' Ioo (0 : I) 1)}.Finite := by
  classical
  have hsub : {q : Sym2 (Sym2 V) × ℂ |
      ∃ a b c d, ∃ (h1 : G.Adj a b) (h2 : G.Adj c d),
        q.1 = s(s(a, b), s(c, d)) ∧ s(a, b) ≠ s(c, d) ∧
        q.2 ∈ (γ h1 '' Ioo (0 : I) 1) ∩ (γ h2 '' Ioo (0 : I) 1)} ⊆
      ⋃ p₁ : V × V, ⋃ p₂ : V × V,
        if hc : G.Adj p₁.1 p₁.2 ∧ G.Adj p₂.1 p₂.2 ∧ s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) then
          ({s(s(p₁.1, p₁.2), s(p₂.1, p₂.2))} : Set (Sym2 (Sym2 V))) ×ˢ
            ((γ hc.1 '' Ioo (0 : I) 1) ∩ (γ hc.2.1 '' Ioo (0 : I) 1))
        else ∅ := by
    rintro ⟨p, z⟩ ⟨a, b, c, d, h1, h2, rfl, hne, hz⟩
    refine Set.mem_iUnion.mpr ⟨(a, b), Set.mem_iUnion.mpr ⟨(c, d), ?_⟩⟩
    have hc : G.Adj a b ∧ G.Adj c d ∧ s(a, b) ≠ s(c, d) := ⟨h1, h2, hne⟩
    dsimp only; rw [dite_eq_left hc]
    exact ⟨rfl, hz⟩
  refine (Set.finite_iUnion fun p₁ ↦ Set.finite_iUnion fun p₂ ↦ ?_).subset hsub
  split_ifs with hc
  · exact (Set.finite_singleton _).prod (Set.finite_coe_iff.mp (hD.2.1 hc.1 hc.2.1 hc.2.2))
  · exact Set.finite_empty

/-- Restriction of a `1`-planar drawing to any induced subgraph `G.induce S` is `1`-planar. -/
private lemma isKPlanar_induce {V : Type u} [Finite V] {G : SimpleGraph V}
    (h1p : G.IsKPlanar 1) (S : Set V) : (G.induce S).IsKPlanar 1 := by
  classical
  obtain ⟨ν, γ, hD1⟩ := isKPlanar_iff.mp h1p
  obtain ⟨hD, hbound⟩ := isKPlanarDrawing_iff.mp hD1
  have hD' : (G.induce S).IsSimpleDrawing (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) := hD.induce S
  rw [isKPlanar_iff]
  refine ⟨ν ∘ Subtype.val, fun _ _ h ↦ γ h, isKPlanarDrawing_iff.mpr ⟨hD', fun e he ↦ ?_⟩⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x.1 y.1 := he
    have hb := hbound s(x.1, y.1) hxy
    rw [edgeCrossingCount_def] at hb ⊢
    let f : Sym2 (Sym2 S) × ℂ → Sym2 (Sym2 V) × ℂ :=
      fun q ↦ (q.1.map (Sym2.map Subtype.val), q.2)
    have hf_inj : Function.Injective f := by
      intro p q hEq
      have h1 : p.1.map (Sym2.map Subtype.val) = q.1.map (Sym2.map Subtype.val) := by
        simpa [f] using congrArg Prod.fst hEq
      have h2 : p.2 = q.2 := by simpa [f] using congrArg Prod.snd hEq
      exact Prod.ext ((Sym2.map.injective (Sym2.map.injective Subtype.val_injective)) h1) h2
    have hfin_G : {q : Sym2 (Sym2 V) × ℂ |
        (∃ a b c d, ∃ (h1 : G.Adj a b) (h2 : G.Adj c d),
          q.1 = s(s(a, b), s(c, d)) ∧ s(a, b) ≠ s(c, d) ∧
          q.2 ∈ (γ h1 '' Ioo (0 : I) 1) ∩ (γ h2 '' Ioo (0 : I) 1)) ∧
        s(x.1, y.1) ∈ q.1}.Finite :=
      (finite_crossing_set hD).subset fun _ h ↦ h.1
    have hsub_img : f '' {q : Sym2 (Sym2 S) × ℂ |
        (∃ a b c d, ∃ (h1 : (G.induce S).Adj a b) (h2 : (G.induce S).Adj c d),
          q.1 = s(s(a, b), s(c, d)) ∧ s(a, b) ≠ s(c, d) ∧
          q.2 ∈ (γ h1 '' Ioo (0 : I) 1) ∩ (γ h2 '' Ioo (0 : I) 1)) ∧
        s(x, y) ∈ q.1} ⊆
        {q : Sym2 (Sym2 V) × ℂ |
        (∃ a b c d, ∃ (h1 : G.Adj a b) (h2 : G.Adj c d),
          q.1 = s(s(a, b), s(c, d)) ∧ s(a, b) ≠ s(c, d) ∧
          q.2 ∈ (γ h1 '' Ioo (0 : I) 1) ∩ (γ h2 '' Ioo (0 : I) 1)) ∧
        s(x.1, y.1) ∈ q.1} := by
      rintro _ ⟨⟨p, z⟩, ⟨⟨a, b, c, d, h1, h2, rfl, hne, hz⟩, hmem⟩, rfl⟩
      have hne' : s(a.1, b.1) ≠ s(c.1, d.1) := fun hEq ↦ hne (by
        rcases Sym2.eq_iff.mp hEq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [Subtype.ext h1', Subtype.ext h2']
        · rw [Subtype.ext h1', Subtype.ext h2', Sym2.eq_swap])
      refine ⟨⟨a.1, b.1, c.1, d.1, h1, h2, by simp [f], hne', hz⟩, ?_⟩
      change s(x.1, y.1) ∈ s(s(a.1, b.1), s(c.1, d.1))
      rw [Sym2.mem_iff] at hmem ⊢
      rcases hmem with hEq | hEq <;> [left; right] <;> exact congrArg (Sym2.map Subtype.val) hEq
    rw [← Set.ncard_image_of_injective _ hf_inj]
    exact (Set.ncard_le_ncard hsub_img hfin_G).trans hb

/-- Any `Planarized1Planar G` of a connected graph `G` has connected planarization `P.G_x`. -/
private lemma planarized_connected_of_connected {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) (P : Planarized1Planar G) : P.G_x.Connected := by
  have _ : Nonempty V := hconn.nonempty
  have hreach_inl : ∀ u v : V, P.G_x.Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨w⟩ := hconn u v
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      have hstep : P.G_x.Reachable (Sum.inl a) (Sum.inl b) := by
        rcases P.covers hab with hunc | ⟨x, h1 | h2⟩
        · exact hunc.reachable
        · have ha : P.G_x.Adj (Sum.inr x) (Sum.inl a) := by
            rw [P.adj_inr_iff]
            rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
          have hb : P.G_x.Adj (Sum.inr x) (Sum.inl b) := by
            rw [P.adj_inr_iff]
            rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
          exact ha.symm.reachable.trans hb.reachable
        · have ha : P.G_x.Adj (Sum.inr x) (Sum.inl a) := by
            rw [P.adj_inr_iff]
            rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
          have hb : P.G_x.Adj (Sum.inr x) (Sum.inl b) := by
            rw [P.adj_inr_iff]
            rcases Sym2.eq_iff.mp h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
          exact ha.symm.reachable.trans hb.reachable
      exact hstep.trans ih
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  cases z₁ with
  | inl u =>
    cases z₂ with
    | inl v => exact hreach_inl u v
    | inr y =>
      have hy : P.G_x.Adj (Sum.inr y) (Sum.inl (P.pair y).1.1) :=
        (P.adj_inr_iff y _).mpr (Or.inl rfl)
      exact (hreach_inl u (P.pair y).1.1).trans hy.symm.reachable
  | inr x =>
    have hx : P.G_x.Adj (Sum.inr x) (Sum.inl (P.pair x).1.1) :=
      (P.adj_inr_iff x _).mpr (Or.inl rfl)
    cases z₂ with
    | inl v => exact hx.reachable.trans (hreach_inl (P.pair x).1.1 v)
    | inr y =>
      have hy : P.G_x.Adj (Sum.inr y) (Sum.inl (P.pair y).1.1) :=
        (P.adj_inr_iff y _).mpr (Or.inl rfl)
      exact hx.reachable.trans ((hreach_inl (P.pair x).1.1 (P.pair y).1.1).trans hy.symm.reachable)

/-- Any connected finite `1`-planar graph admits a regular `1`-planar RAC cubic Bézier drawing
contained inside any positively oriented triangle `Δ(A, B, C)`. -/
private lemma exists_rac_bezier_of_connected_in_triangle {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (h1p : G.IsKPlanar 1)
    {A B C : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < planarCross (B - A) (C - A)) :
    ∃ D : CubicBezierDrawing G,
      D.IsOnePlanar ∧ D.IsRAC ∧ D.IsRegular ∧
      (∀ v : V, D.pos v ∈ closedTriangle A B C) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v), ∀ t ∈ Icc (0 : ℝ) 1,
        (D.edgeCurve h).eval t ∈ closedTriangle A B C) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hAB : A ≠ B := fun h ↦ by rw [h, sub_self, planarCross_zero_left] at hpos; linarith
  by_cases hcard3 : 3 ≤ Fintype.card V
  · -- `|V| ≥ 3`: un-cross via strong induction on `Fintype.card P.X` to get a `OnePlanarMap`!
    obtain ⟨P₀⟩ := exists_planarized_of_isKPlanar_one (G := G) h1p
    have hex_K : ∃ (X : Type u) (_ : Finite X) (K : OnePlanarMap V X), G ≤ K.realGraph := by
      suffices ∀ n : ℕ, ∀ (P : Planarized1Planar G), Fintype.card P.X = n →
          ∃ (X : Type u) (_ : Finite X) (K : OnePlanarMap V X), G ≤ K.realGraph from
        this (Fintype.card P₀.X) P₀ rfl
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro P hn
        have hconnP : P.G_x.Connected := planarized_connected_of_connected hconn P
        rcases planarized_to_onePlanarMap_or_fewer_crossings P hconnP hcard3 with
          ⟨K, hGK⟩ | ⟨P', hlt⟩
        · exact ⟨P.X, inferInstance, K, hGK⟩
        · exact ih (Fintype.card P'.X) (hn ▸ hlt) P' rfl
    obtain ⟨X, _, K, hGK⟩ := hex_K
    have hcard3' : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
    obtain ⟨K', u_out, v_out, hout, hKK'⟩ := exists_onePlanarMap_with_realEdge K hcard3'
    obtain ⟨CD⟩ := exists_collaredDrawing_of_onePlanarMap K' u_out v_out hout hcard3' hpos
    have hle : G ≤ K'.realGraph := hGK.trans hKK'
    exact ⟨CD.D.mono hle, CD.onePlanar.mono hle, CD.rac.mono hle, CD.regular.mono hle,
      CD.pos_mem, fun u v h t ht ↦ CD.curve_mem (hle h) t ht⟩
  · -- Small connected base cases (`|V| = 1` or `|V| = 2`): straight-line drawing on `{A, B}`!
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    obtain ⟨v₀⟩ := hconn.nonempty
    let pos : V → EuclideanSpace ℝ (Fin 2) := fun v ↦ if v = v₀ then A else B
    have hpos_inj : Function.Injective pos := by
      intro x y hEq
      by_cases hx : x = v₀ <;> by_cases hy : y = v₀
      · exact hx.trans hy.symm
      · simp only [pos, hx, hy, ↓reduceIte] at hEq; exact (hAB hEq).elim
      · simp only [pos, hx, hy, ↓reduceIte] at hEq; exact (hAB hEq.symm).elim
      · by_contra hxy
        have hcard3' : 3 ≤ Fintype.card V := by
          have h3 : ({v₀, x, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
            simp [Ne.symm hx, Ne.symm hy]
          have := Finset.card_le_univ ({v₀, x, y} : Finset V)
          rw [h3] at this; exact this
        omega
    have hpos_mem : ∀ v : V, pos v ∈ closedTriangle A B C := fun v ↦ by
      dsimp only [pos]; split_ifs
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
    have hno_two_edges : ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) = s(u', v') := by
      intro u v u' v' h1 h2
      have hcard2 : ∀ w : V, w = u ∨ w = v := fun w ↦ by
        by_contra hnot; push Not at hnot
        have h3 : ({w, u, v} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair h1.ne]
          simp [hnot.1, hnot.2]
        have := Finset.card_le_univ ({w, u, v} : Finset V)
        rw [h3] at this; omega
      rcases hcard2 u' with rfl | rfl <;> rcases hcard2 v' with rfl | rfl
      · exact (h2.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (h2.ne rfl).elim
    let D : CubicBezierDrawing G :=
      { pos := pos
        edgeCurve := fun u v _ ↦ CubicBezier.line (pos u) (pos v)
        p0_eq := fun _ _ _ ↦ rfl
        p3_eq := fun _ _ _ ↦ rfl
        symm_curve := fun u v _ ↦ by
          exact (CubicBezier.line_reverse _ _).symm }
    have h1pD : D.IsOnePlanar := isOnePlanar_of_at_most_one_crossing D hpos_inj
      (fun u v h ↦ CubicBezier.isSimple_line (hpos_inj.ne h.ne))
      (fun u v h w t ht hEq ↦ by
        have hw : w = u ∨ w = v := by
          by_contra hnot; push Not at hnot
          have h3 : ({w, u, v} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair h.ne]
            simp [hnot.1, hnot.2]
          have := Finset.card_le_univ ({w, u, v} : Finset V)
          rw [h3] at this; omega
        change (CubicBezier.line (pos u) (pos v)).eval t = pos w at hEq
        rcases hw with hw | hw
        · rw [hw] at hEq
          have h0 := CubicBezier.isSimple_line (hpos_inj.ne h.ne) ⟨ht.1.le, ht.2.le⟩
            ⟨le_rfl, zero_le_one⟩ (hEq.trans (CubicBezier.eval_zero
              (CubicBezier.line (pos u) (pos v))).symm)
          linarith [ht.1]
        · rw [hw] at hEq
          have h1 := CubicBezier.isSimple_line (hpos_inj.ne h.ne) ⟨ht.1.le, ht.2.le⟩
            ⟨zero_le_one, le_rfl⟩ (hEq.trans (CubicBezier.eval_one
              (CubicBezier.line (pos u) (pos v))).symm)
          linarith [ht.2])
      (fun _ _ _ _ h h' hne ↦ (hne (hno_two_edges h h')).elim)
      (fun _ _ _ _ h h' hne ↦ (hne (hno_two_edges h h')).elim)
      (fun _ _ _ _ _ _ h h₁ _ hne ↦ (hne (hno_two_edges h h₁)).elim)
    refine ⟨D, h1pD, fun _ _ _ _ h h' hne ↦ (hne (hno_two_edges h h')).elim,
      fun u v h ↦ CubicBezier.isRegular_line (hpos_inj.ne h.ne), hpos_mem, fun u v _ t ht ↦ ?_⟩
    change (CubicBezier.line (pos u) (pos v)).eval t ∈ closedTriangle A B C
    rw [CubicBezier.eval_line]
    exact (convex_convexHull ℝ _) (hpos_mem u) (hpos_mem v) (sub_nonneg.mpr ht.2) ht.1 (by ring)

end ConnectedAndComponents

/-! ### 3. Headline Theorem 1 (`\label{thm:planarmain}`) and `K₅` Non-Vacuity Witness -/

/-- **Theorem 1 (`\label{thm:planarmain}`, `main.tex` L330–337 / L621)**: every finite `1`-planar
simple graph `G` admits a regular `1`-planar right-angle-crossing (RAC) drawing using a single
cubic Bézier curve per edge, and consequently with uniformly bounded curvature. -/
theorem onePlanar_has_cubicBezier_rac_drawing {V : Type u} [Finite V]
    (G : SimpleGraph V) (h1p : G.IsKPlanar 1) :
    ∃ D : CubicBezierDrawing G,
      D.IsOnePlanar ∧ D.IsRAC ∧ D.IsRegular ∧ ∃ K : ℝ, D.HasCurvatureBound K := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Place each connected component `c : G.ConnectedComponent` inside its own disjoint triangle
  -- `Δ((2k, 0), (2k + 1, 0), (2k, 1))`, where `k = idx c`.
  let idx : G.ConnectedComponent → ℕ := fun c ↦ (Fintype.equivFin G.ConnectedComponent c).val
  have hidx_inj : Function.Injective idx := fun c₁ c₂ hEq ↦
    (Fintype.equivFin G.ConnectedComponent).injective (Fin.ext hEq)
  let A_of (k : ℕ) : EuclideanSpace ℝ (Fin 2) := mkPt (2 * (k : ℝ)) 0
  let B_of (k : ℕ) : EuclideanSpace ℝ (Fin 2) := mkPt (2 * (k : ℝ) + 1) 0
  let C_of (k : ℕ) : EuclideanSpace ℝ (Fin 2) := mkPt (2 * (k : ℝ)) 1
  have hpos_tri : ∀ k : ℕ, 0 < planarCross (B_of k - A_of k) (C_of k - A_of k) := fun k ↦ by
    simp only [planarCross_def, A_of, B_of, C_of, PiLp.sub_apply, mkPt_zero, mkPt_one]; ring_nf
    norm_num
  have htri_x : ∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)),
      p ∈ closedTriangle (A_of k) (B_of k) (C_of k) →
      2 * (k : ℝ) ≤ p 0 ∧ p 0 ≤ 2 * (k : ℝ) + 1 := by
    intro k p hp
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := mem_closedTriangle_iff.mp hp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A_of, B_of, C_of, mkPt_zero]
    constructor <;> nlinarith
  have htri_disj : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ →
      Disjoint (closedTriangle (A_of k₁) (B_of k₁) (C_of k₁))
        (closedTriangle (A_of k₂) (B_of k₂) (C_of k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have h1 := htri_x k₁ p hp1
    have h2 := htri_x k₂ p hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      linarith
  -- For each component `c`, construct a regular 1-planar RAC drawing of `G.induce c.supp`.
  have hcomp_draw : ∀ c : G.ConnectedComponent,
      ∃ D_c : CubicBezierDrawing (G.induce c.supp),
        D_c.IsOnePlanar ∧ D_c.IsRAC ∧ D_c.IsRegular ∧
        (∀ v : c.supp, D_c.pos v ∈ closedTriangle (A_of (idx c)) (B_of (idx c)) (C_of (idx c))) ∧
        (∀ ⦃u v : c.supp⦄ (h : (G.induce c.supp).Adj u v), ∀ t ∈ Icc (0 : ℝ) 1,
          (D_c.edgeCurve h).eval t ∈
            closedTriangle (A_of (idx c)) (B_of (idx c)) (C_of (idx c))) := by
    intro c
    have hconn_c : (G.induce c.supp).Connected := by
      obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
      have _ : Nonempty c.supp := ⟨⟨v₀, hv₀⟩⟩
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      have hreach : G.Reachable x y := ConnectedComponent.exact (hx.trans hy.symm)
      obtain ⟨w⟩ := hreach
      have hlift : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ c.supp),
          (G.induce c.supp).Reachable ⟨a, ha⟩
            ⟨b, by
              rw [ConnectedComponent.mem_supp_iff] at ha ⊢
              exact (ConnectedComponent.sound ⟨p⟩).symm.trans ha⟩ := by
        intro a b p ha
        induction p with
        | nil => exact Reachable.refl _
        | @cons x₁ x₂ x₃ hx12 p' ih =>
          have hx2 : x₂ ∈ c.supp := by
            rw [ConnectedComponent.mem_supp_iff] at ha ⊢
            exact (ConnectedComponent.sound hx12.reachable).symm.trans ha
          exact (show (G.induce c.supp).Adj ⟨x₁, ha⟩ ⟨x₂, hx2⟩ from hx12).reachable.trans (ih hx2)
      exact hlift w hx
    exact exists_rac_bezier_of_connected_in_triangle hconn_c (isKPlanar_induce h1p c.supp)
      (hpos_tri (idx c))
  let Dc (c : G.ConnectedComponent) : CubicBezierDrawing (G.induce c.supp) :=
    (hcomp_draw c).choose
  have hDc_spec (c : G.ConnectedComponent) := (hcomp_draw c).choose_spec
  -- Assemble the union `CubicBezierDrawing G` across all connected components!
  let cc (v : V) : G.ConnectedComponent := G.connectedComponentMk v
  have hmem_cc (v : V) : v ∈ (cc v).supp := rfl
  have hcc_eq_of_adj : ∀ {u v : V}, G.Adj u v → cc u = cc v := fun h ↦
    ConnectedComponent.sound h.reachable
  let edgeC (c : G.ConnectedComponent) {u v : V} (hu : u ∈ c.supp) (hv : v ∈ c.supp)
      (h : G.Adj u v) : CubicBezier :=
    (Dc c).edgeCurve (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) h
  have hposC_eq : ∀ {c₁ c₂ : G.ConnectedComponent}, c₁ = c₂ →
      ∀ {v : V} (h1 : v ∈ c₁.supp) (h2 : v ∈ c₂.supp),
        (Dc c₁).pos ⟨v, h1⟩ = (Dc c₂).pos ⟨v, h2⟩ := by
    rintro c _ rfl _ _ _; rfl
  have hedgeC_eq : ∀ {c₁ c₂ : G.ConnectedComponent}, c₁ = c₂ →
      ∀ {u v : V} (hu1 : u ∈ c₁.supp) (hv1 : v ∈ c₁.supp)
        (hu2 : u ∈ c₂.supp) (hv2 : v ∈ c₂.supp) (h : G.Adj u v),
        edgeC c₁ hu1 hv1 h = edgeC c₂ hu2 hv2 h := by
    rintro c _ rfl _ _ _ _ _ _ _; rfl
  let D : CubicBezierDrawing G :=
    { pos := fun v ↦ (Dc (cc v)).pos ⟨v, hmem_cc v⟩
      edgeCurve := fun u v h ↦ edgeC (cc u) (hmem_cc u) (hcc_eq_of_adj h).symm h
      p0_eq := fun u v h ↦
        (Dc (cc u)).p0_eq (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩) h
      p3_eq := fun u v h ↦
        ((Dc (cc u)).p3_eq (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩) h).trans
          (hposC_eq (hcc_eq_of_adj h) _ _)
      symm_curve := fun u v h ↦
        (hedgeC_eq (hcc_eq_of_adj h).symm _ _ _ _ h.symm).trans
          ((Dc (cc u)).symm_curve (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩) h) }
  -- Helper: extract `IsOnePlanar` facts for each component drawing `Dc c`!
  have hDc_facts : ∀ c : G.ConnectedComponent,
      Function.Injective (Dc c).pos ∧
      (∀ ⦃u v : c.supp⦄ (h : (G.induce c.supp).Adj u v), ((Dc c).edgeCurve h).IsSimple) ∧
      (∀ ⦃u v : c.supp⦄ (h : (G.induce c.supp).Adj u v) (w : c.supp) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
        ((Dc c).edgeCurve h).eval t ≠ (Dc c).pos w) ∧
      (∀ ⦃u v u' v' : c.supp⦄ (h : (G.induce c.supp).Adj u v) (h' : (G.induce c.supp).Adj u' v'),
        s(u, v) ≠ s(u', v') → (∃ w, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
          ((Dc c).edgeCurve h).eval t₁ ≠ ((Dc c).edgeCurve h').eval t₂) ∧
      (∀ ⦃u v u' v' : c.supp⦄ (h : (G.induce c.supp).Adj u v) (h' : (G.induce c.supp).Adj u' v'),
        s(u, v) ≠ s(u', v') →
        ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1,
          ((Dc c).edgeCurve h).eval t₁ = ((Dc c).edgeCurve h').eval t₂ →
          ((Dc c).edgeCurve h).eval s₁ = ((Dc c).edgeCurve h').eval s₂ →
          ((Dc c).edgeCurve h).eval t₁ = ((Dc c).edgeCurve h).eval s₁) ∧
      (∀ ⦃u v u₁ v₁ u₂ v₂ : c.supp⦄ (h : (G.induce c.supp).Adj u v)
        (h₁ : (G.induce c.supp).Adj u₁ v₁) (h₂ : (G.induce c.supp).Adj u₂ v₂),
        s(u, v) ≠ s(u₁, v₁) → s(u, v) ≠ s(u₂, v₂) →
        (∃ t ∈ Ioo (0 : ℝ) 1, ∃ t₁ ∈ Ioo (0 : ℝ) 1,
          ((Dc c).edgeCurve h).eval t = ((Dc c).edgeCurve h₁).eval t₁) →
        (∃ s ∈ Ioo (0 : ℝ) 1, ∃ t₂ ∈ Ioo (0 : ℝ) 1,
          ((Dc c).edgeCurve h).eval s = ((Dc c).edgeCurve h₂).eval t₂) →
        s(u₁, v₁) = s(u₂, v₂)) := by
    intro c
    have h1pc := (hDc_spec c).1
    rw [CubicBezierDrawing.isOnePlanar_iff, SimpleGraph.isKPlanarDrawing_iff] at h1pc
    have hg := h1pc.1.isGoodDrawing
    refine ⟨fun x y h ↦ hg.injective_vertex (congrArg planarToComplex h),
      fun u v h t₁ ht₁ t₂ ht₂ hEq ↦ congrArg Subtype.val
        (hg.injective_arc h (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) (congrArg planarToComplex hEq)),
      fun u v h w t ht hEq ↦ (isGoodDrawing_iff.mp hg).2.2.2.1 h w
        (by rw [toPath_image_Ioo]; exact ⟨_, ⟨t, ht, rfl⟩, congrArg planarToComplex hEq⟩),
      fun u v u' v' h h' hne hsh t₁ ht₁ t₂ ht₂ hEq ↦ Set.disjoint_left.mp
        ((isGoodDrawing_iff.mp hg).2.2.2.2 h h' hne hsh)
        (by rw [toPath_image_Ioo]; exact ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩)
        (by rw [toPath_image_Ioo]; exact ⟨_, ⟨t₂, ht₂, rfl⟩, congrArg planarToComplex hEq.symm⟩),
      fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2 ↦ ?_,
      fun u v u₁ v₁ u₂ v₂ h h₁ h₂ hne1 hne2 ⟨t, ht, t₁, ht₁, hEq1⟩ ⟨s, hs, t₂, ht₂, hEq2⟩ ↦ ?_⟩
    · have hle1 := h1pc.2 s(u, v) (show s(u, v) ∈ (G.induce c.supp).edgeSet from h)
      rw [SimpleGraph.edgeCrossingCount_def] at hle1
      have hfin : {q : Sym2 (Sym2 c.supp) × ℂ |
          (∃ a b c' d, ∃ (h1 : (G.induce c.supp).Adj a b) (h2 : (G.induce c.supp).Adj c' d),
            q.1 = s(s(a, b), s(c', d)) ∧ s(a, b) ≠ s(c', d) ∧
            q.2 ∈ ((Dc c).toPath h1 '' Ioo (0 : I) 1) ∩ ((Dc c).toPath h2 '' Ioo (0 : I) 1)) ∧
          s(u, v) ∈ q.1}.Finite :=
        (finite_crossing_set h1pc.1).subset fun _ hq ↦ hq.1
      by_contra hneq
      let q₁ : Sym2 (Sym2 c.supp) × ℂ :=
        (s(s(u, v), s(u', v')), planarToComplex (((Dc c).edgeCurve h).eval t₁))
      let q₂ : Sym2 (Sym2 c.supp) × ℂ :=
        (s(s(u, v), s(u', v')), planarToComplex (((Dc c).edgeCurve h).eval s₁))
      have hne_q : q₁ ≠ q₂ := fun h0 ↦
        hneq (planarToComplex_injective (congrArg Prod.snd h0))
      have hsub : ({q₁, q₂} : Set (Sym2 (Sym2 c.supp) × ℂ)) ⊆ {q : Sym2 (Sym2 c.supp) × ℂ |
          (∃ a b c' d, ∃ (h1 : (G.induce c.supp).Adj a b) (h2 : (G.induce c.supp).Adj c' d),
            q.1 = s(s(a, b), s(c', d)) ∧ s(a, b) ≠ s(c', d) ∧
            q.2 ∈ ((Dc c).toPath h1 '' Ioo (0 : I) 1) ∩ ((Dc c).toPath h2 '' Ioo (0 : I) 1)) ∧
          s(u, v) ∈ q.1} := by
        rintro q (rfl | rfl)
        · exact ⟨⟨u, v, u', v', h, h', rfl, hne,
            by rw [toPath_image_Ioo]; exact ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩,
            by rw [toPath_image_Ioo]
               exact ⟨_, ⟨t₂, ht₂, rfl⟩, congrArg planarToComplex hEq1.symm⟩⟩,
            by simp [q₁]⟩
        · exact ⟨⟨u, v, u', v', h, h', rfl, hne,
            by rw [toPath_image_Ioo]; exact ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩,
            by rw [toPath_image_Ioo]
               exact ⟨_, ⟨s₂, hs₂, rfl⟩, congrArg planarToComplex hEq2.symm⟩⟩,
            by simp [q₂]⟩
      have hle : 2 ≤ _ := (Set.ncard_pair hne_q) ▸ Set.ncard_le_ncard hsub hfin
      exact absurd (hle.trans hle1) (by decide)
    · have hle1 := h1pc.2 s(u, v) (show s(u, v) ∈ (G.induce c.supp).edgeSet from h)
      rw [SimpleGraph.edgeCrossingCount_def] at hle1
      have hfin : {q : Sym2 (Sym2 c.supp) × ℂ |
          (∃ a b c' d, ∃ (h1 : (G.induce c.supp).Adj a b) (h2 : (G.induce c.supp).Adj c' d),
            q.1 = s(s(a, b), s(c', d)) ∧ s(a, b) ≠ s(c', d) ∧
            q.2 ∈ ((Dc c).toPath h1 '' Ioo (0 : I) 1) ∩ ((Dc c).toPath h2 '' Ioo (0 : I) 1)) ∧
          s(u, v) ∈ q.1}.Finite :=
        (finite_crossing_set h1pc.1).subset fun _ hq ↦ hq.1
      by_contra hneq
      let q₁ : Sym2 (Sym2 c.supp) × ℂ :=
        (s(s(u, v), s(u₁, v₁)), planarToComplex (((Dc c).edgeCurve h).eval t))
      let q₂ : Sym2 (Sym2 c.supp) × ℂ :=
        (s(s(u, v), s(u₂, v₂)), planarToComplex (((Dc c).edgeCurve h).eval s))
      have hne_q : q₁ ≠ q₂ := fun h0 ↦ by
        rcases Sym2.eq_iff.mp (congrArg Prod.fst h0) with ⟨_, h⟩ | ⟨h, _⟩
        · exact hneq h
        · exact hne2 h
      have hsub : ({q₁, q₂} : Set (Sym2 (Sym2 c.supp) × ℂ)) ⊆ {q : Sym2 (Sym2 c.supp) × ℂ |
          (∃ a b c' d, ∃ (h1 : (G.induce c.supp).Adj a b) (h2 : (G.induce c.supp).Adj c' d),
            q.1 = s(s(a, b), s(c', d)) ∧ s(a, b) ≠ s(c', d) ∧
            q.2 ∈ ((Dc c).toPath h1 '' Ioo (0 : I) 1) ∩ ((Dc c).toPath h2 '' Ioo (0 : I) 1)) ∧
          s(u, v) ∈ q.1} := by
        rintro q (rfl | rfl)
        · exact ⟨⟨u, v, u₁, v₁, h, h₁, rfl, hne1,
            by rw [toPath_image_Ioo]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩,
            by rw [toPath_image_Ioo]
               exact ⟨_, ⟨t₁, ht₁, rfl⟩, congrArg planarToComplex hEq1.symm⟩⟩,
            by simp [q₁]⟩
        · exact ⟨⟨u, v, u₂, v₂, h, h₂, rfl, hne2,
            by rw [toPath_image_Ioo]; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩,
            by rw [toPath_image_Ioo]
               exact ⟨_, ⟨t₂, ht₂, rfl⟩, congrArg planarToComplex hEq2.symm⟩⟩,
            by simp [q₂]⟩
      have hle : 2 ≤ _ := (Set.ncard_pair hne_q) ▸ Set.ncard_le_ncard hsub hfin
      exact absurd (hle.trans hle1) (by decide)
  have hsub_ne : ∀ {c : G.ConnectedComponent} {u v u' v' : V}
      (hu : u ∈ c.supp) (hv : v ∈ c.supp) (hu' : u' ∈ c.supp) (hv' : v' ∈ c.supp),
      s(u, v) ≠ s(u', v') →
      s((⟨u, hu⟩ : c.supp), ⟨v, hv⟩) ≠ s(⟨u', hu'⟩, ⟨v', hv'⟩) := by
    intro c u v u' v' hu hv hu' hv' hne h0
    apply hne
    rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : u = u' := congrArg Subtype.val h1
      have h2' : v = v' := congrArg Subtype.val h2
      rw [h1', h2']
    · have h1' : u = v' := congrArg Subtype.val h1
      have h2' : v = u' := congrArg Subtype.val h2
      rw [h1', h2', Sym2.eq_swap]
  have hcurve_tri : ∀ {u v : V} (h : G.Adj u v) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (D.edgeCurve h).eval t ∈
        closedTriangle (A_of (idx (cc u))) (B_of (idx (cc u))) (C_of (idx (cc u))) :=
    fun {u v} h t ht ↦
      (hDc_spec (cc u)).2.2.2.2 (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩) h t ht
  have hpos_inj : Function.Injective D.pos := by
    intro u v hEq
    by_cases hc : cc u = cc v
    · have h1 : (Dc (cc u)).pos ⟨u, hmem_cc u⟩ = (Dc (cc u)).pos ⟨v, hc.symm⟩ :=
        hEq.trans (hposC_eq hc.symm _ _)
      exact congrArg Subtype.val ((hDc_facts (cc u)).1 h1)
    · exact (Set.disjoint_left.mp (htri_disj (hidx_inj.ne hc))
        ((hDc_spec (cc u)).2.2.2.1 ⟨u, hmem_cc u⟩)
        (hEq ▸ (hDc_spec (cc v)).2.2.2.1 ⟨v, hmem_cc v⟩)).elim
  have hreg : D.IsRegular := fun u v h ↦
    (hDc_spec (cc u)).2.2.1 (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩) h
  have hrac : D.IsRAC := fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ hEq ↦ by
    by_cases hc : cc u = cc u'
    · have hceq := hedgeC_eq hc.symm (hmem_cc u') (hcc_eq_of_adj h').symm hc.symm
        ((hcc_eq_of_adj h').symm.trans hc.symm) h'
      change CubicBezier.CrossAtRightAngle (edgeC (cc u) _ _ h) (edgeC (cc u') _ _ h') t₁ t₂
      change (edgeC (cc u) _ _ h).eval t₁ = (edgeC (cc u') _ _ h').eval t₂ at hEq
      rw [hceq] at hEq ⊢
      exact (hDc_spec (cc u)).2.1 (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩)
        (u' := ⟨u', hc.symm⟩) (v' := ⟨v', (hcc_eq_of_adj h').symm.trans hc.symm⟩)
        h h' (hsub_ne _ _ _ _ hne) t₁ ht₁ t₂ ht₂ hEq
    · exact (Set.disjoint_left.mp (htri_disj (hidx_inj.ne hc))
        (hcurve_tri h t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
        (hEq ▸ hcurve_tri h' t₂ ⟨ht₂.1.le, ht₂.2.le⟩)).elim
  have h1pD : D.IsOnePlanar := isOnePlanar_of_at_most_one_crossing D hpos_inj
    (fun u v h ↦ (hDc_facts (cc u)).2.1 (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩) h)
    (fun u v h w t ht hEq ↦ by
      by_cases hc : cc u = cc w
      · have hp := hposC_eq hc.symm (hmem_cc w) hc.symm
        exact (hDc_facts (cc u)).2.2.1 (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩) h
          ⟨w, hc.symm⟩ t ht (hEq.trans hp)
      · exact Set.disjoint_left.mp (htri_disj (hidx_inj.ne hc))
          (hcurve_tri h t ⟨ht.1.le, ht.2.le⟩)
          (hEq ▸ (hDc_spec (cc w)).2.2.2.1 ⟨w, hmem_cc w⟩))
    (fun u v u' v' h h' hne hsh t₁ ht₁ t₂ ht₂ hEq ↦ by
      by_cases hc : cc u = cc u'
      · have hceq := hedgeC_eq hc.symm (hmem_cc u') (hcc_eq_of_adj h').symm hc.symm
          ((hcc_eq_of_adj h').symm.trans hc.symm) h'
        change (edgeC (cc u) _ _ h).eval t₁ = (edgeC (cc u') _ _ h').eval t₂ at hEq
        rw [hceq] at hEq
        have hsh' : ∃ w : (cc u).supp,
            w ∈ s((⟨u, hmem_cc u⟩ : (cc u).supp), ⟨v, (hcc_eq_of_adj h).symm⟩) ∧
            w ∈ s(⟨u', hc.symm⟩, ⟨v', (hcc_eq_of_adj h').symm.trans hc.symm⟩) := by
          obtain ⟨w, hw1, hw2⟩ := hsh
          rcases Sym2.mem_iff.mp hw1 with hw1 | hw1 <;> rcases Sym2.mem_iff.mp hw2 with hw2 | hw2
          · exact ⟨⟨u, hmem_cc u⟩, Sym2.mem_mk_left _ _,
              Sym2.mem_iff.mpr (Or.inl (Subtype.ext (hw1.symm.trans hw2)))⟩
          · exact ⟨⟨u, hmem_cc u⟩, Sym2.mem_mk_left _ _,
              Sym2.mem_iff.mpr (Or.inr (Subtype.ext (hw1.symm.trans hw2)))⟩
          · exact ⟨⟨v, (hcc_eq_of_adj h).symm⟩, Sym2.mem_mk_right _ _,
              Sym2.mem_iff.mpr (Or.inl (Subtype.ext (hw1.symm.trans hw2)))⟩
          · exact ⟨⟨v, (hcc_eq_of_adj h).symm⟩, Sym2.mem_mk_right _ _,
              Sym2.mem_iff.mpr (Or.inr (Subtype.ext (hw1.symm.trans hw2)))⟩
        exact (hDc_facts (cc u)).2.2.2.1 (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩)
          (u' := ⟨u', hc.symm⟩) (v' := ⟨v', (hcc_eq_of_adj h').symm.trans hc.symm⟩)
          h h' (hsub_ne _ _ _ _ hne) hsh' t₁ ht₁ t₂ ht₂ hEq
      · exact Set.disjoint_left.mp (htri_disj (hidx_inj.ne hc))
          (hcurve_tri h t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
          (hEq ▸ hcurve_tri h' t₂ ⟨ht₂.1.le, ht₂.2.le⟩))
    (fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2 ↦ by
      by_cases hc : cc u = cc u'
      · have hceq := hedgeC_eq hc.symm (hmem_cc u') (hcc_eq_of_adj h').symm hc.symm
          ((hcc_eq_of_adj h').symm.trans hc.symm) h'
        change (edgeC (cc u) _ _ h).eval t₁ = (edgeC (cc u') _ _ h').eval t₂ at hEq1
        change (edgeC (cc u) _ _ h).eval s₁ = (edgeC (cc u') _ _ h').eval s₂ at hEq2
        rw [hceq] at hEq1 hEq2
        exact (hDc_facts (cc u)).2.2.2.2.1 (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩)
          (u' := ⟨u', hc.symm⟩) (v' := ⟨v', (hcc_eq_of_adj h').symm.trans hc.symm⟩)
          h h' (hsub_ne _ _ _ _ hne) t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2
      · exact (Set.disjoint_left.mp (htri_disj (hidx_inj.ne hc))
          (hcurve_tri h t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
          (hEq1 ▸ hcurve_tri h' t₂ ⟨ht₂.1.le, ht₂.2.le⟩)).elim)
    (fun u v u₁ v₁ u₂ v₂ h h₁ h₂ hne1 hne2 ⟨t, ht, t₁, ht₁, hEq1⟩ ⟨s, hs, t₂, ht₂, hEq2⟩ ↦ by
      have hc1 : cc u = cc u₁ := by
        by_contra hc
        exact Set.disjoint_left.mp (htri_disj (hidx_inj.ne hc))
          (hcurve_tri h t ⟨ht.1.le, ht.2.le⟩)
          (hEq1 ▸ hcurve_tri h₁ t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
      have hc2 : cc u = cc u₂ := by
        by_contra hc
        exact Set.disjoint_left.mp (htri_disj (hidx_inj.ne hc))
          (hcurve_tri h s ⟨hs.1.le, hs.2.le⟩)
          (hEq2 ▸ hcurve_tri h₂ t₂ ⟨ht₂.1.le, ht₂.2.le⟩)
      have hceq1 := hedgeC_eq hc1.symm (hmem_cc u₁) (hcc_eq_of_adj h₁).symm hc1.symm
        ((hcc_eq_of_adj h₁).symm.trans hc1.symm) h₁
      have hceq2 := hedgeC_eq hc2.symm (hmem_cc u₂) (hcc_eq_of_adj h₂).symm hc2.symm
        ((hcc_eq_of_adj h₂).symm.trans hc2.symm) h₂
      change (edgeC (cc u) _ _ h).eval t = (edgeC (cc u₁) _ _ h₁).eval t₁ at hEq1
      change (edgeC (cc u) _ _ h).eval s = (edgeC (cc u₂) _ _ h₂).eval t₂ at hEq2
      rw [hceq1] at hEq1; rw [hceq2] at hEq2
      have hEq := (hDc_facts (cc u)).2.2.2.2.2
        (u := ⟨u, hmem_cc u⟩) (v := ⟨v, (hcc_eq_of_adj h).symm⟩)
        (u₁ := ⟨u₁, hc1.symm⟩) (v₁ := ⟨v₁, (hcc_eq_of_adj h₁).symm.trans hc1.symm⟩)
        (u₂ := ⟨u₂, hc2.symm⟩) (v₂ := ⟨v₂, (hcc_eq_of_adj h₂).symm.trans hc2.symm⟩)
        h h₁ h₂ (hsub_ne _ _ _ _ hne1) (hsub_ne _ _ _ _ hne2)
        ⟨t, ht, t₁, ht₁, hEq1⟩ ⟨s, hs, t₂, ht₂, hEq2⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : u₁ = u₂ := congrArg Subtype.val h1
        have h2' : v₁ = v₂ := congrArg Subtype.val h2
        rw [h1', h2']
      · have h1' : u₁ = v₂ := congrArg Subtype.val h1
        have h2' : v₁ = u₂ := congrArg Subtype.val h2
        rw [h1', h2', Sym2.eq_swap])
  exact ⟨D, h1pD, hrac, hreg, hreg.exists_curvature_bound⟩

/-- **Unconditional Non-Vacuity Witness for Theorem 1**: `K₅` is non-planar yet `1`-planar
(`isKPlanar_completeGraph_fin5_one`), and therefore admits a regular `1`-planar RAC cubic Bézier
drawing with uniformly bounded curvature. -/
theorem onePlanar_rac_k5_witness :
    ∃ D : CubicBezierDrawing (completeGraph (Fin 5)),
      D.IsOnePlanar ∧ D.IsRAC ∧ D.IsRegular ∧ ∃ K : ℝ, D.HasCurvatureBound K :=
  onePlanar_has_cubicBezier_rac_drawing (completeGraph (Fin 5))
    SimpleGraph.isKPlanar_completeGraph_fin5_one

end Papers.arxiv_2410_12083
