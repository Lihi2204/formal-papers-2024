module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11614.Defs

import Mathlib.Order.Prod.Lex.Basic
import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Existence of Plane Bichromatic and Properly Colored Spanning Trees

This module formalizes Lemma 1 (`\label{exsitence-lemma}`, `main.tex:223-227`) of Akitaya,
Biniaz, Demaine, Kleist, Stock, and Tóth, *Minimum Plane Bichromatic Spanning Trees*
(`arXiv:2409.11614`), together with its multi-color generalization (`main.tex:414-417`):

* `exists_planeProperSpanningTree`: every finite planar point set in general position with at
  least two colors admits a plane properly colored spanning tree, constructed via radial cones
  centered at a lexicographically extreme point.
* `exists_planeBichromaticSpanningTree`: specialization to red/blue bichromatic point sets
  (`main.tex:223-226`).
-/

public section

open SimpleGraph Set

namespace Papers.arxiv_2409_11614

/-! ### Private Order, Separation, and Acyclicity Helpers -/

private lemma planarCross_linear_bounds {w u v p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ u v) (c : ℝ)
    (hu : EuclideanGeometry.planarCross w u ≤ c)
    (hv : EuclideanGeometry.planarCross w v ≤ c)
    (hstrict : EuclideanGeometry.planarCross w u < c ∨ EuclideanGeometry.planarCross w v < c) :
    EuclideanGeometry.planarCross w p < c := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  rw [EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_smul_right]
  rcases hstrict with hlt | hlt
  · have h1 : a * EuclideanGeometry.planarCross w u < a * c := mul_lt_mul_of_pos_left hlt ha
    have h2 : b * EuclideanGeometry.planarCross w v ≤ b * c := mul_le_mul_of_nonneg_left hv hb.le
    linarith [show a * c + b * c = c by linear_combination c * hab]
  · have h1 : a * EuclideanGeometry.planarCross w u ≤ a * c := mul_le_mul_of_nonneg_left hu ha.le
    have h2 : b * EuclideanGeometry.planarCross w v < b * c := mul_lt_mul_of_pos_left hlt hb
    linarith [show a * c + b * c = c by linear_combination c * hab]

private lemma planarCross_linear_ge {w u v p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ u v) (c : ℝ)
    (hu : c ≤ EuclideanGeometry.planarCross w u)
    (hv : c ≤ EuclideanGeometry.planarCross w v) :
    c ≤ EuclideanGeometry.planarCross w p := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  rw [EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_smul_right]
  have h1 : a * c ≤ a * EuclideanGeometry.planarCross w u := mul_le_mul_of_nonneg_left hu ha.le
  have h2 : b * c ≤ b * EuclideanGeometry.planarCross w v := mul_le_mul_of_nonneg_left hv hb.le
  linarith [show a * c + b * c = c by linear_combination c * hab]

private lemma planarCross_neg_left (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross (-u) v = -EuclideanGeometry.planarCross u v := by
  simp only [EuclideanGeometry.planarCross_def, PiLp.neg_apply]
  ring

private lemma not_edgesCross_of_planarCross_sep {V : Type*}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {w : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    {u₁ v₁ u₂ v₂ : V}
    (h₁u : EuclideanGeometry.planarCross w (pos u₁) ≤ c)
    (h₁v : EuclideanGeometry.planarCross w (pos v₁) ≤ c)
    (h₁s : EuclideanGeometry.planarCross w (pos u₁) < c ∨
      EuclideanGeometry.planarCross w (pos v₁) < c)
    (h₂u : c ≤ EuclideanGeometry.planarCross w (pos u₂))
    (h₂v : c ≤ EuclideanGeometry.planarCross w (pos v₂)) :
    ¬ EdgesCross pos s(u₁, v₁) s(u₂, v₂) := by
  intro hcr
  obtain ⟨_, p, hp₁, hp₂⟩ := edgesCross_iff.mp hcr
  rw [edgeOpenSegment_mk] at hp₁ hp₂
  have hlt := planarCross_linear_bounds hp₁ c h₁u h₁v h₁s
  have hge := planarCross_linear_ge hp₂ c h₂u h₂v
  linarith

private lemma finset_exists_max_of_strictOrder {α : Type*} (r : α → α → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (htrich : ∀ a b, a ≠ b → r a b ∨ r b a)
    {s : Finset α} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≠ m → r x m := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, by simp, fun x hx hne ↦ (hne (Finset.mem_singleton.mp hx)).elim⟩
    · obtain ⟨m, hm, hmax⟩ := ih ht
      have ham : a ≠ m := fun heq ↦ ha (heq ▸ hm)
      rcases htrich a m ham with hlt | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hlt
        · exact hmax x hxt hxm
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx hxa ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact (hxa rfl).elim
        · by_cases hxm : x = m
          · exact hxm ▸ hgt
          · exact htrans x m a (hmax x hxt hxm) hgt

private lemma finset_exists_min_of_strictOrder {α : Type*} (r : α → α → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (htrich : ∀ a b, a ≠ b → r a b ∨ r b a)
    {s : Finset α} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≠ m → r m x :=
  finset_exists_max_of_strictOrder (fun a b ↦ r b a)
    (fun _ _ _ h₁ h₂ ↦ htrans _ _ _ h₂ h₁)
    (fun a b h ↦ (htrich a b h).symm) hs

private lemma isAcyclic_of_depth_parent {V : Type*} {G : SimpleGraph V}
    (depth : V → ℕ) (parent : V → V)
    (hstep : ∀ u v, G.Adj u v →
      (v = parent u ∧ depth v < depth u) ∨ (u = parent v ∧ depth u < depth v)) :
    G.IsAcyclic := by
  classical
  intro w c hc
  have hne : c.support.toFinset.Nonempty := ⟨w, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image depth hne
  have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
  let c' := c.rotate m hm_supp
  have hc' : c'.IsCycle := hc.rotate hm_supp
  have hsupp_sub : ∀ x ∈ c'.support, depth x ≤ depth m := by
    intro x hx
    have hx' : x ∈ c.support := by
      have hcons : c'.support = m :: c'.support.tail := by
        cases hc'_eq : c' with
        | nil => exact (hc'.ne_nil hc'_eq).elim
        | cons _ _ => rfl
      rw [hcons] at hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hm_supp
      · exact List.mem_of_mem_tail ((SimpleGraph.Walk.support_rotate c m hm_supp).mem_iff.mp htail)
    exact hm_max x (List.mem_toFinset.mpr hx')
  have hadj_snd : G.Adj m c'.snd := c'.adj_snd hc'.not_nil
  have hadj_pen : G.Adj m c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
  have hsnd_mem : c'.snd ∈ c'.support := by
    cases hc'_eq : c' with
    | nil => exact (hc'.ne_nil hc'_eq).elim
    | cons _ p => simp [SimpleGraph.Walk.start_mem_support]
  have hpen_mem : c'.penultimate ∈ c'.support :=
    SimpleGraph.Walk.getVert_mem_support c' (c'.length - 1)
  have hsnd_le : depth c'.snd ≤ depth m := hsupp_sub _ hsnd_mem
  have hpen_le : depth c'.penultimate ≤ depth m := hsupp_sub _ hpen_mem
  have hsnd_eq : c'.snd = parent m := by
    rcases hstep m c'.snd hadj_snd with ⟨h, _⟩ | ⟨_, hlt⟩
    · exact h
    · omega
  have hpen_eq : c'.penultimate = parent m := by
    rcases hstep m c'.penultimate hadj_pen with ⟨h, _⟩ | ⟨_, hlt⟩
    · exact h
    · omega
  exact hc'.snd_ne_penultimate (hsnd_eq.trans hpen_eq.symm)

private def lexCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ ×ₗ ℝ :=
  toLex (p 0, p 1)

private lemma lexCoord_injective : Function.Injective lexCoord := by
  intro p q h
  have h01 : (p 0, p 1) = (q 0, q 1) := ofLex.injective (congrArg ofLex h)
  ext i
  fin_cases i
  · exact (Prod.mk.inj h01).1
  · exact (Prod.mk.inj h01).2

private lemma lexCoord_lt_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    lexCoord p < lexCoord q ↔ p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1) :=
  Prod.Lex.lt_iff

private lemma radial_trans {u v w : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < u 0 ∨ (u 0 = 0 ∧ 0 < u 1))
    (hv : 0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1))
    (hw : 0 < w 0 ∨ (w 0 = 0 ∧ 0 < w 1))
    (huv : 0 < EuclideanGeometry.planarCross u v)
    (hvw : 0 < EuclideanGeometry.planarCross v w) :
    0 < EuclideanGeometry.planarCross u w := by
  have hv0 : 0 < v 0 := by
    rcases hv with h | ⟨h0, h1⟩
    · exact h
    · have hw0 : 0 ≤ w 0 := hw.elim le_of_lt (fun h ↦ h.1.ge)
      have hcr : EuclideanGeometry.planarCross v w = -v 1 * w 0 := by
        simp only [EuclideanGeometry.planarCross_def, h0]; ring
      nlinarith
  have hu0 : 0 < u 0 := by
    rcases hu with h | ⟨h0, h1⟩
    · exact h
    · have hcr : EuclideanGeometry.planarCross u v = -u 1 * v 0 := by
        simp only [EuclideanGeometry.planarCross_def, h0]; ring
      nlinarith
  have hw0 : 0 ≤ w 0 := hw.elim le_of_lt (fun h ↦ h.1.ge)
  have hid : v 0 * EuclideanGeometry.planarCross u w =
      w 0 * EuclideanGeometry.planarCross u v + u 0 * EuclideanGeometry.planarCross v w := by
    simp only [EuclideanGeometry.planarCross_def]; ring
  nlinarith

/-! ### Lemma 1 (`exsitence-lemma`) -/

/-- **Lemma 1 (`\label{exsitence-lemma}`, `main.tex:223-227`, multi-color generalization)**:
Every finite planar point set in general position containing at least two distinct colors admits a
plane properly colored spanning tree. -/
theorem exists_planeProperSpanningTree {V κ : Type*} [Finite V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasTwoColors c) :
    ∃ T : SimpleGraph V, IsPlaneProperSpanningTree pos c T := by
  classical
  have := Fintype.ofFinite V
  have : Nonempty V := hcol.nonempty
  obtain ⟨p₀, _, hp₀_min⟩ := Finset.univ.exists_min_image (fun v ↦ lexCoord (pos v))
    Finset.univ_nonempty
  have hhalf : ∀ v : V, v ≠ p₀ →
      0 < (pos v - pos p₀) 0 ∨ ((pos v - pos p₀) 0 = 0 ∧ 0 < (pos v - pos p₀) 1) := by
    intro v hv
    have hle : lexCoord (pos p₀) ≤ lexCoord (pos v) := hp₀_min v (Finset.mem_univ v)
    have hne : lexCoord (pos p₀) ≠ lexCoord (pos v) := fun heq ↦
      hv ((inGeneralPosition_injective hp) (lexCoord_injective heq)).symm
    have hlt := lexCoord_lt_iff.mp (lt_of_le_of_ne hle hne)
    simp only [PiLp.sub_apply]
    rcases hlt with h0 | ⟨h0, h1⟩
    · exact Or.inl (sub_pos.mpr h0)
    · exact Or.inr ⟨sub_eq_zero.mpr h0.symm, sub_pos.mpr h1⟩
  let radLt (v w : V) : Prop :=
    0 < EuclideanGeometry.planarCross (pos v - pos p₀) (pos w - pos p₀)
  have hrad_asymm : ∀ v w, radLt v w → ¬ radLt w v := by
    intro v w h1 h2
    have hanti := EuclideanGeometry.planarCross_antisymm (pos v - pos p₀) (pos w - pos p₀)
    linarith
  have hrad_trans : ∀ {a b d : V}, a ≠ p₀ → b ≠ p₀ → d ≠ p₀ →
      radLt a b → radLt b d → radLt a d := fun ha hb hd h1 h2 ↦
    radial_trans (hhalf _ ha) (hhalf _ hb) (hhalf _ hd) h1 h2
  have hrad_trich : ∀ {a b : V}, a ≠ p₀ → b ≠ p₀ → a ≠ b → radLt a b ∨ radLt b a := by
    intro a b ha hb hab
    have hnc := inGeneralPosition_not_collinear hp ha.symm hb.symm hab
    have hne0 := (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear
      (pos p₀) (pos a) (pos b)).mpr hnc
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · right
      dsimp [radLt]
      rw [EuclideanGeometry.planarCross_antisymm]
      linarith
    · exact Or.inl hgt
  let B : Finset V := Finset.univ.filter (fun v ↦ c v ≠ c p₀)
  have hB_nonempty : B.Nonempty := by
    obtain ⟨u, v, huv⟩ := hasTwoColors_iff.mp hcol
    by_cases hu : c u = c p₀
    · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun hv ↦ huv (hu.trans hv.symm)⟩⟩
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hB_ne_p₀ : ∀ b ∈ B, b ≠ p₀ := fun b hb heq ↦ by
    subst heq; simp [B] at hb
  have hB_min_ex : ∃ bmin ∈ B, ∀ b ∈ B, b ≠ bmin → radLt bmin b := by
    let fB : {x : V // x ∈ B} ↪ {v : V // v ≠ p₀} :=
      ⟨fun x ↦ ⟨x.1, hB_ne_p₀ x.1 x.2⟩,
        fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hsub := finset_exists_min_of_strictOrder
      (r := fun x y : {v : V // v ≠ p₀} ↦ radLt x.1 y.1)
      (fun a b d h1 h2 ↦ hrad_trans a.2 b.2 d.2 h1 h2)
      (fun a b hab ↦ hrad_trich a.2 b.2 (fun h ↦ hab (Subtype.ext h)))
      (s := B.attach.map fB)
      (by
        obtain ⟨b, hb⟩ := hB_nonempty
        exact ⟨fB ⟨b, hb⟩, Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩⟩)
    obtain ⟨⟨bmin, _⟩, hmem, hmin⟩ := hsub
    obtain ⟨⟨b0, hb0⟩, _, heq⟩ := Finset.mem_map.mp hmem
    have hb0_eq : b0 = bmin := congrArg Subtype.val heq
    have hbmin_B : bmin ∈ B := hb0_eq ▸ hb0
    refine ⟨bmin, hbmin_B, fun b hb hne ↦ ?_⟩
    exact hmin (fB ⟨b, hb⟩)
      (Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)
      (fun h ↦ hne (congrArg Subtype.val h))
  obtain ⟨bmin, hbmin_B, hbmin_lt⟩ := hB_min_ex
  have hanchor : ∀ r : V, r ≠ p₀ → c r = c p₀ →
      ∃ b ∈ B, (radLt b r ∧ ∀ b' ∈ B, radLt b' r → b' ≠ b → radLt b' b) ∨
        (b = bmin ∧ ∀ b' ∈ B, ¬ radLt b' r) := by
    intro r hr _
    let below := B.filter (fun b ↦ radLt b r)
    by_cases hne : below.Nonempty
    · let fBel : {x : V // x ∈ below} ↪ {v : V // v ≠ p₀} :=
        ⟨fun x ↦ ⟨x.1, hB_ne_p₀ x.1 (Finset.mem_filter.mp x.2).1⟩,
          fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hmax := finset_exists_max_of_strictOrder
        (r := fun x y : {v : V // v ≠ p₀} ↦ radLt x.1 y.1)
        (fun a b d h1 h2 ↦ hrad_trans a.2 b.2 d.2 h1 h2)
        (fun a b hab ↦ hrad_trich a.2 b.2 (fun h ↦ hab (Subtype.ext h)))
        (s := below.attach.map fBel)
        (by
          obtain ⟨b, hb⟩ := hne
          exact ⟨fBel ⟨b, hb⟩, Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩⟩)
      obtain ⟨⟨b, _⟩, hmem, hmax_b⟩ := hmax
      obtain ⟨⟨b0, hb0⟩, _, heq⟩ := Finset.mem_map.mp hmem
      have hb0_eq : b0 = b := congrArg Subtype.val heq
      have hb_bel : b ∈ below := hb0_eq ▸ hb0
      obtain ⟨hb_B, hb_lt⟩ := Finset.mem_filter.mp hb_bel
      refine ⟨b, hb_B, Or.inl ⟨hb_lt, fun b' hb'B hb'r hb'ne ↦ ?_⟩⟩
      have hb'_bel : b' ∈ below := Finset.mem_filter.mpr ⟨hb'B, hb'r⟩
      exact hmax_b (fBel ⟨b', hb'_bel⟩)
        (Finset.mem_map.mpr ⟨⟨b', hb'_bel⟩, Finset.mem_attach _ _, rfl⟩)
        (fun h ↦ hb'ne (congrArg Subtype.val h))
    · refine ⟨bmin, hbmin_B, Or.inr ⟨rfl, fun b' hb'B hlt ↦ ?_⟩⟩
      exact hne ⟨b', Finset.mem_filter.mpr ⟨hb'B, hlt⟩⟩
  let parent : V → V := fun v ↦
    if hv : v = p₀ then p₀
    else if hc : c v = c p₀ then (hanchor v hv hc).choose
    else p₀
  have hparent_same : ∀ v (hv : v ≠ p₀) (hc : c v = c p₀),
      parent v = (hanchor v hv hc).choose := fun v hv hc ↦ by
    dsimp only [parent]
    rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_left_of_eq_true (eq_true hc)]
  have hparent_B : ∀ v, v ≠ p₀ → c v = c p₀ → parent v ∈ B := fun v hv hc ↦ by
    rw [hparent_same v hv hc]
    exact (hanchor v hv hc).choose_spec.1
  have hparent_spec : ∀ v (hv : v ≠ p₀) (hc : c v = c p₀),
      (radLt (parent v) v ∧ ∀ b' ∈ B, radLt b' v → b' ≠ parent v → radLt b' (parent v)) ∨
        (parent v = bmin ∧ ∀ b' ∈ B, ¬ radLt b' v) := fun v hv hc ↦ by
    rw [hparent_same v hv hc]
    exact (hanchor v hv hc).choose_spec.2
  have hparent_other : ∀ v, v ≠ p₀ → c v ≠ c p₀ → parent v = p₀ := fun v hv hc ↦ by
    dsimp only [parent]
    rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hc)]
  have hparent_rad_lt : ∀ v (hv : v ≠ p₀) (hc : c v = c p₀) b, b ∈ B → radLt (parent v) b →
      radLt v b := by
    intro v hv hc b hb hlt
    have hvne : v ≠ b := fun heq ↦ (Finset.mem_filter.mp hb).2 (heq ▸ hc)
    rcases hrad_trich hv (hB_ne_p₀ b hb) hvne with hvb | hbv
    · exact hvb
    · rcases hparent_spec v hv hc with ⟨_, hmax⟩ | ⟨_, hnone⟩
      · have hne : b ≠ parent v := fun heq ↦ hrad_asymm _ _ hlt (heq ▸ hlt)
        exact (hrad_asymm _ _ hlt (hmax b hb hbv hne)).elim
      · exact (hnone b hb hbv).elim
  have hparent_rad_gt : ∀ v (hv : v ≠ p₀) (hc : c v = c p₀) b, b ∈ B → radLt b (parent v) →
      radLt (parent v) v := by
    intro v hv hc b hb hlt
    rcases hparent_spec v hv hc with ⟨h, _⟩ | ⟨heq, _⟩
    · exact h
    · rw [heq] at hlt
      have hne : b ≠ bmin := fun h ↦ hrad_asymm _ _ hlt (h ▸ hlt)
      exact (hrad_asymm _ _ hlt (hbmin_lt b hb hne)).elim
  let depth : V → ℕ := fun v ↦
    if v = p₀ then 0 else if c v = c p₀ then 2 else 1
  let T : SimpleGraph V :=
    { Adj := fun u v ↦ (u ≠ p₀ ∧ v = parent u) ∨ (v ≠ p₀ ∧ u = parent v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
        · by_cases hc : c u = c p₀
          · exact (Finset.mem_filter.mp (hparent_B u hu hc)).2 (heq ▸ hc)
          · exact hu (heq.trans (hparent_other u hu hc))
        · by_cases hc : c u = c p₀
          · exact (Finset.mem_filter.mp (hparent_B u hu hc)).2 (heq ▸ hc)
          · exact hu (heq.trans (hparent_other u hu hc))⟩ }
  have hdepth_lt : ∀ v, v ≠ p₀ → depth (parent v) < depth v := by
    intro v hv
    by_cases hc : c v = c p₀
    · have hB := hparent_B v hv hc
      have hpne : parent v ≠ p₀ := hB_ne_p₀ _ hB
      have hpc : c (parent v) ≠ c p₀ := (Finset.mem_filter.mp hB).2
      simp [depth, hv, hc, hpne, hpc]
    · rw [hparent_other v hv hc]
      simp [depth, hv, hc]
  have hT_acyc : T.IsAcyclic :=
    isAcyclic_of_depth_parent depth parent fun u v hadj ↦ by
      rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact Or.inl ⟨rfl, hdepth_lt u hu⟩
      · exact Or.inr ⟨rfl, hdepth_lt v hv⟩
  have hT_conn : T.Connected := by
    have hto_p₀ : ∀ v : V, T.Reachable v p₀ := by
      intro v
      by_cases hv : v = p₀
      · subst hv; exact SimpleGraph.Reachable.refl _
      · by_cases hc : c v = c p₀
        · have hB := hparent_B v hv hc
          have hpne : parent v ≠ p₀ := hB_ne_p₀ _ hB
          have hpc : c (parent v) ≠ c p₀ := (Finset.mem_filter.mp hB).2
          have h1 : T.Adj v (parent v) := Or.inl ⟨hv, rfl⟩
          have h2 : T.Adj (parent v) p₀ := Or.inl ⟨hpne, (hparent_other _ hpne hpc).symm⟩
          exact h1.reachable.trans h2.reachable
        · have h1 : T.Adj v p₀ := Or.inl ⟨hv, (hparent_other v hv hc).symm⟩
          exact h1.reachable
    exact ⟨fun u v ↦ (hto_p₀ u).trans (hto_p₀ v).symm⟩
  have hT_proper : IsProperlyColored c T := by
    rw [isProperlyColored_iff]
    intro u v hadj
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · by_cases hc : c u = c p₀
      · exact fun heq ↦ (Finset.mem_filter.mp (hparent_B u hu hc)).2 (heq.symm.trans hc)
      · rw [hparent_other u hu hc]; exact hc
    · by_cases hc : c v = c p₀
      · exact fun heq ↦ (Finset.mem_filter.mp (hparent_B v hv hc)).2 (heq.trans hc)
      · rw [hparent_other v hv hc]; exact Ne.symm hc
  have hedge_form : ∀ e ∈ T.edgeSet,
      (∃ b ∈ B, e = s(p₀, b)) ∨ (∃ r, ∃ (_ : r ≠ p₀) (_ : c r = c p₀), e = s(r, parent r)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : T.Adj u v := he
      rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · by_cases hc : c u = c p₀
        · exact Or.inr ⟨u, hu, hc, rfl⟩
        · refine Or.inl ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hc⟩, ?_⟩
          rw [hparent_other u hu hc, Sym2.eq_swap]
      · by_cases hc : c v = c p₀
        · exact Or.inr ⟨v, hv, hc, Sym2.eq_swap⟩
        · refine Or.inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩, ?_⟩
          rw [hparent_other v hv hc]
  have hplane_spoke_outer : ∀ b₁ ∈ B, ∀ r (hr : r ≠ p₀) (hrc : c r = c p₀),
      ¬ EdgesCross pos s(p₀, b₁) s(r, parent r) := by
    intro b₁ hb₁ r hr hrc hcr
    have hb₂ : parent r ∈ B := hparent_B r hr hrc
    have hr_ne_pr : r ≠ parent r := fun heq ↦ (Finset.mem_filter.mp hb₂).2 (heq ▸ hrc)
    have hdisj := hcr.disjoint_endpoints_of_inGeneralPosition hp (hB_ne_p₀ b₁ hb₁).symm hr_ne_pr
    have hb₁₂ : b₁ ≠ parent r := hdisj.2.2.2
    let w := pos b₁ - pos p₀
    let c₀ := EuclideanGeometry.planarCross w (pos p₀)
    have hval : ∀ z : V, EuclideanGeometry.planarCross w (pos z) - c₀ =
        EuclideanGeometry.planarCross w (pos z - pos p₀) := fun z ↦ by
      simp only [c₀]
      rw [← EuclideanGeometry.planarCross_sub_right]
    have hp₀_eq : EuclideanGeometry.planarCross w (pos p₀) = c₀ := rfl
    have hb₁_eq : EuclideanGeometry.planarCross w (pos b₁) = c₀ := by
      have := hval b₁
      rw [EuclideanGeometry.planarCross_self] at this
      linarith
    rcases hrad_trich (hB_ne_p₀ b₁ hb₁) (hB_ne_p₀ (parent r) hb₂) hb₁₂ with hlt | hgt
    · have hpr_lt_r : radLt (parent r) r := hparent_rad_gt r hr hrc b₁ hb₁ hlt
      have hb₁_lt_r : radLt b₁ r :=
        hrad_trans (hB_ne_p₀ b₁ hb₁) (hB_ne_p₀ (parent r) hb₂) hr hlt hpr_lt_r
      have hr_gt : c₀ < EuclideanGeometry.planarCross w (pos r) := by
        have := hval r; linarith
      have hpr_gt : c₀ < EuclideanGeometry.planarCross w (pos (parent r)) := by
        have := hval (parent r); linarith
      exact not_edgesCross_of_planarCross_sep (w := -w) (c := -c₀)
        (by rw [planarCross_neg_left]; linarith)
        (by rw [planarCross_neg_left]; linarith)
        (Or.inl (by rw [planarCross_neg_left]; linarith))
        (by rw [planarCross_neg_left, hp₀_eq])
        (by rw [planarCross_neg_left, hb₁_eq]) hcr.symm
    · have hr_lt_b₁ : radLt r b₁ := hparent_rad_lt r hr hrc b₁ hb₁ hgt
      have hpr_lt : EuclideanGeometry.planarCross w (pos (parent r)) < c₀ := by
        have := hval (parent r)
        have hanti := EuclideanGeometry.planarCross_antisymm (pos (parent r) - pos p₀) w
        linarith
      have hr_lt : EuclideanGeometry.planarCross w (pos r) < c₀ := by
        have := hval r
        have hanti := EuclideanGeometry.planarCross_antisymm (pos r - pos p₀) w
        linarith
      exact not_edgesCross_of_planarCross_sep (w := w) (c := c₀)
        hr_lt.le hpr_lt.le (Or.inl hr_lt) hp₀_eq.ge hb₁_eq.ge hcr.symm
  have hT_plane : IsPlane pos T := by
    rw [isPlane_iff]
    intro e₁ e₂ he₁ he₂ hcr
    rcases hedge_form e₁ he₁ with ⟨b₁, hb₁, rfl⟩ | ⟨r₁, hr₁, hrc₁, rfl⟩ <;>
      rcases hedge_form e₂ he₂ with ⟨b₂, hb₂, rfl⟩ | ⟨r₂, hr₂, hrc₂, rfl⟩
    · have hdisj := hcr.disjoint_endpoints_of_inGeneralPosition hp
        (hB_ne_p₀ b₁ hb₁).symm (hB_ne_p₀ b₂ hb₂).symm
      exact hdisj.1 rfl
    · exact hplane_spoke_outer b₁ hb₁ r₂ hr₂ hrc₂ hcr
    · exact hplane_spoke_outer b₂ hb₂ r₁ hr₁ hrc₁ hcr.symm
    · have hb₁ : parent r₁ ∈ B := hparent_B r₁ hr₁ hrc₁
      have hb₂ : parent r₂ ∈ B := hparent_B r₂ hr₂ hrc₂
      have hr₁_ne : r₁ ≠ parent r₁ := fun heq ↦ (Finset.mem_filter.mp hb₁).2 (heq ▸ hrc₁)
      have hr₂_ne : r₂ ≠ parent r₂ := fun heq ↦ (Finset.mem_filter.mp hb₂).2 (heq ▸ hrc₂)
      have hdisj := hcr.disjoint_endpoints_of_inGeneralPosition hp hr₁_ne hr₂_ne
      have hb₁₂ : parent r₁ ≠ parent r₂ := hdisj.2.2.2
      have houter : ∀ x (hx : x ≠ p₀) (hxc : c x = c p₀) y (hy : y ≠ p₀) (hyc : c y = c p₀),
          radLt (parent x) (parent y) →
          ¬ EdgesCross pos s(x, parent x) s(y, parent y) := by
        intro x hx hxc y hy hyc hlt
        have hbx : parent x ∈ B := hparent_B x hx hxc
        have hby : parent y ∈ B := hparent_B y hy hyc
        let w := pos (parent y) - pos p₀
        let c₀ := EuclideanGeometry.planarCross w (pos p₀)
        have hval : ∀ z : V, EuclideanGeometry.planarCross w (pos z) - c₀ =
            EuclideanGeometry.planarCross w (pos z - pos p₀) := fun z ↦ by
          simp only [c₀]
          rw [← EuclideanGeometry.planarCross_sub_right]
        have hpy_eq : EuclideanGeometry.planarCross w (pos (parent y)) = c₀ := by
          have := hval (parent y)
          rw [EuclideanGeometry.planarCross_self] at this
          linarith
        have hy_gt : c₀ < EuclideanGeometry.planarCross w (pos y) := by
          have h := hparent_rad_gt y hy hyc (parent x) hbx hlt
          have := hval y
          linarith
        have hpx_lt : EuclideanGeometry.planarCross w (pos (parent x)) < c₀ := by
          have := hval (parent x)
          have hanti := EuclideanGeometry.planarCross_antisymm (pos (parent x) - pos p₀) w
          linarith
        have hx_lt : EuclideanGeometry.planarCross w (pos x) < c₀ := by
          have h := hparent_rad_lt x hx hxc (parent y) hby hlt
          have := hval x
          have hanti := EuclideanGeometry.planarCross_antisymm (pos x - pos p₀) w
          linarith
        exact not_edgesCross_of_planarCross_sep (w := w) (c := c₀)
          hx_lt.le hpx_lt.le (Or.inl hx_lt) hy_gt.le hpy_eq.ge
      rcases hrad_trich (hB_ne_p₀ _ hb₁) (hB_ne_p₀ _ hb₂) hb₁₂ with hlt | hgt
      · exact houter r₁ hr₁ hrc₁ r₂ hr₂ hrc₂ hlt hcr
      · exact houter r₂ hr₂ hrc₂ r₁ hr₁ hrc₁ hgt hcr.symm
  exact ⟨T, isPlaneProperSpanningTree_iff.mpr
    ⟨isProperSpanningTree_iff.mpr ⟨⟨hT_conn, hT_acyc⟩, hT_proper⟩, hT_plane⟩⟩

/-- **Lemma 1 (`\label{exsitence-lemma}`, `main.tex:223-226`)**:
Every finite set of red and blue points in general position in the plane, containing at least one
red and at least one blue point, admits a plane bichromatic spanning tree. -/
theorem exists_planeBichromaticSpanningTree {V : Type*} [Finite V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c) :
    ∃ T : SimpleGraph V, IsPlaneBichromaticSpanningTree pos c T := by
  obtain ⟨T, hT⟩ := exists_planeProperSpanningTree hp (hasBothColors_iff_hasTwoColors.mp hcol)
  exact ⟨T, isPlaneBichromaticSpanningTree_iff.mpr hT⟩

end Papers.arxiv_2409_11614
