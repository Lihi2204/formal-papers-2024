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

public import Papers.arxiv_2402_13985.NetworkDecomp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `LOCAL` Locality of Deterministic Rozhoň–Ghaffari Network Decomposition

This module proves that the deterministic Rozhoň–Ghaffari network decomposition defined in
`NetworkDecomp.lean` is `rgRadius b`-local (`rgDecomp_ballIso`) and packages it as a genuine
`rgRadius b`-round `LocalProtocol` (`rgDecomp_localProtocol`), with `rgRadius b ≤ 54 * b ^ 7`.
-/

public section

namespace Papers.arxiv_2402_13985

/-! #### `LOCAL` Locality of Rozhoň–Ghaffari -/

/-- One `rgStep` is `(2 * rad + 3)`-local under `BallIso` whenever both graphs satisfy
`RGHasRadiusBound` with radius `rad`. -/
private lemma rgStep_ballIso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {Input : Type}
    {b rad R L : ℕ} (hR : 2 * rad + 3 ≤ R)
    {H₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input}
    {H₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input}
    (hid₁ : Function.Injective id₁) (hid₂ : Function.Injective id₂)
    {bit : ℕ} {st₁ : V₁ → RGPhaseState} {st₂ : V₂ → RGPhaseState}
    (hrad₁ : RGHasRadiusBound H₁ id₁ rad st₁) (hrad₂ : RGHasRadiusBound H₂ id₂ rad st₂)
    (hst : ∀ u₁ u₂, BallIso L H₁ id₁ inp₁ u₁ H₂ id₂ inp₂ u₂ → st₁ u₁ = st₂ u₂)
    {u₁ : V₁} {u₂ : V₂} (e : BallIso (R + L) H₁ id₁ inp₁ u₁ H₂ id₂ inp₂ u₂) :
    rgStep b H₁ id₁ bit st₁ u₁ = rgStep b H₂ id₂ bit st₂ u₂ := by
  classical
  have hle_rad : ∀ d (hd : d ≤ R), ∀ x : V₁, (hx : H₁.edist u₁ x ≤ (d : ℕ∞)) →
      let hx' : H₁.edist u₁ x ≤ ((R + L : ℕ) : ℕ∞) :=
        hx.trans (by exact_mod_cast (show d ≤ R + L by omega))
      st₁ x = st₂ (e.toEquiv ⟨x, hx'⟩).1 := by
    intro d hd x hx
    have hxR : H₁.edist u₁ x ≤ (R : ℕ∞) := hx.trans (Nat.cast_le.mpr hd)
    exact hst x _ (e.restrict x hxR)
  have hu_eq : st₁ u₁ = st₂ u₂ := by
    have h := hle_rad 0 (Nat.zero_le R) u₁ (by simp)
    simpa [e.map_center] using h
  -- Local agreement of `rgProposesTo` on `B(u₁, 2 * rad + 2)`.
  have hprop_eq : ∀ x : V₁, (hx : H₁.edist u₁ x ≤ ((2 * rad + 2 : ℕ) : ℕ∞)) →
      let hx' : H₁.edist u₁ x ≤ ((R + L : ℕ) : ℕ∞) :=
        hx.trans (by exact_mod_cast (show 2 * rad + 2 ≤ R + L by omega))
      rgProposesTo H₁ id₁ bit st₁ x = rgProposesTo H₂ id₂ bit st₂ (e.toEquiv ⟨x, hx'⟩).1 := by
    intro x hx hx'
    let x₂ := (e.toEquiv ⟨x, hx'⟩).1
    have hstx : st₁ x = st₂ x₂ := hle_rad (2 * rad + 2) (by omega) x hx
    have hnb_map : ∀ w : V₁, H₁.Adj x w →
        ∃ (hw : H₁.edist u₁ w ≤ ((R + L : ℕ) : ℕ∞)),
          H₂.Adj x₂ (e.toEquiv ⟨w, hw⟩).1 ∧
          id₁ w = id₂ (e.toEquiv ⟨w, hw⟩).1 ∧
          st₁ w = st₂ (e.toEquiv ⟨w, hw⟩).1 := by
      intro w hxw
      have hw1 : H₁.edist u₁ w ≤ ((2 * rad + 3 : ℕ) : ℕ∞) := by
        calc H₁.edist u₁ w ≤ H₁.edist u₁ x + H₁.edist x w := H₁.edist_triangle
          _ ≤ ((2 * rad + 2 : ℕ) : ℕ∞) + 1 :=
            add_le_add hx (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hxw))
          _ = ((2 * rad + 3 : ℕ) : ℕ∞) := by push_cast; rfl
      have hw' : H₁.edist u₁ w ≤ ((R + L : ℕ) : ℕ∞) :=
        hw1.trans (by exact_mod_cast (show 2 * rad + 3 ≤ R + L by omega))
      exact ⟨hw', (e.map_adj ⟨x, hx'⟩ ⟨w, hw'⟩).mp hxw, e.map_id ⟨w, hw'⟩,
        hle_rad (2 * rad + 3) hR w hw1⟩
    have hnb_symm : ∀ w₂ : V₂, H₂.Adj x₂ w₂ →
        ∃ w : V₁, ∃ (hw : H₁.edist u₁ w ≤ ((R + L : ℕ) : ℕ∞)),
          (e.toEquiv ⟨w, hw⟩).1 = w₂ ∧ H₁.Adj x w ∧
          id₁ w = id₂ w₂ ∧ st₁ w = st₂ w₂ := by
      intro w₂ hxw₂
      have hx₂_d : H₂.edist u₂ x₂ ≤ ((2 * rad + 2 : ℕ) : ℕ∞) := by
        rw [← e.edist_center_eq ⟨x, hx'⟩]; exact hx
      have hw₂1 : H₂.edist u₂ w₂ ≤ ((2 * rad + 3 : ℕ) : ℕ∞) := by
        calc H₂.edist u₂ w₂ ≤ H₂.edist u₂ x₂ + H₂.edist x₂ w₂ := H₂.edist_triangle
          _ ≤ ((2 * rad + 2 : ℕ) : ℕ∞) + 1 :=
            add_le_add hx₂_d (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hxw₂))
          _ = ((2 * rad + 3 : ℕ) : ℕ∞) := by push_cast; rfl
      have hw₂' : H₂.edist u₂ w₂ ≤ ((R + L : ℕ) : ℕ∞) :=
        hw₂1.trans (by exact_mod_cast (show 2 * rad + 3 ≤ R + L by omega))
      let y := e.toEquiv.symm ⟨w₂, hw₂'⟩
      have hey : (e.toEquiv y).1 = w₂ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hxw : H₁.Adj x y.1 := (e.map_adj ⟨x, hx'⟩ y).mpr (hey.symm ▸ hxw₂)
      obtain ⟨hw', _, hidw, hstw⟩ := hnb_map y.1 hxw
      have hsub : (e.toEquiv ⟨y.1, hw'⟩).1 = w₂ := hey
      exact ⟨y.1, hw', hsub, hxw, by rwa [hsub] at hidw, by rwa [hsub] at hstw⟩
    exact rgProposesTo_congr hstx
      (fun w hxw hred => by
        obtain ⟨hw', hxw₂, hidw, hstw⟩ := hnb_map w hxw
        refine ⟨(e.toEquiv ⟨w, hw'⟩).1, hxw₂, ?_, hidw, congrArg RGPhaseState.cid hstw⟩
        rw [rgIsActiveRed_eq, ← hstw, ← rgIsActiveRed_eq]; exact hred)
      (fun w₂ hxw₂ hred => by
        obtain ⟨w, _, _, hxw, hidw, hstw⟩ := hnb_symm w₂ hxw₂
        refine ⟨w, hxw, ?_, hidw, congrArg RGPhaseState.cid hstw⟩
        rw [rgIsActiveRed_eq, hstw, ← rgIsActiveRed_eq]; exact hred)
      hid₂
  -- Local agreement of `rgAccepts` for any cluster `c` witnessed by an active vertex at distance ≤
  -- 1.
  have hacc_eq : ∀ w₁ : V₁, (hw₁ : H₁.edist u₁ w₁ ≤ (1 : ℕ∞)) →
      let hw₁' : H₁.edist u₁ w₁ ≤ ((R + L : ℕ) : ℕ∞) :=
        hw₁.trans (by exact_mod_cast (show 1 ≤ R + L by omega))
      (st₁ w₁).active = true →
      rgAccepts b H₁ id₁ bit st₁ (st₁ w₁).cid =
        rgAccepts b H₂ id₂ bit st₂ (st₁ w₁).cid := by
    intro w₁ hw₁ hw₁' hw₁act
    let w₂ := (e.toEquiv ⟨w₁, hw₁'⟩).1
    let c := (st₁ w₁).cid
    have hstw : st₁ w₁ = st₂ w₂ := hle_rad 1 (by omega) w₁ hw₁
    have hw₂act : (st₂ w₂).active = true := hstw ▸ hw₁act
    have hw₂c : (st₂ w₂).cid = c := congrArg RGPhaseState.cid hstw.symm
    have hw₂d : H₂.edist u₂ w₂ ≤ (1 : ℕ∞) := by
      rw [← e.edist_center_eq ⟨w₁, hw₁'⟩]; exact hw₁
    -- Every vertex of `rgClusterOf st₁ c` lies in `B_{H₁}(u₁, 2 * rad + 1)`.
    have hC₁_ball : ∀ x ∈ rgClusterOf st₁ c, H₁.edist u₁ x ≤ ((2 * rad + 1 : ℕ) : ℕ∞) := by
      intro x hx
      rw [mem_rgClusterOf_iff] at hx
      obtain ⟨r₁, hr₁, hd₁⟩ := hrad₁ w₁ hw₁act
      obtain ⟨r₂, hr₂, hd₂⟩ := hrad₁ x hx.1
      have hr : r₁ = r₂ := hid₁ (hr₁.trans (hx.2.symm.trans hr₂.symm))
      subst hr
      calc H₁.edist u₁ x ≤ H₁.edist u₁ w₁ + H₁.edist w₁ x := H₁.edist_triangle
        _ ≤ 1 + (H₁.edist w₁ r₁ + H₁.edist r₁ x) := add_le_add hw₁ H₁.edist_triangle
        _ = 1 + (H₁.edist r₁ w₁ + H₁.edist r₁ x) := by rw [SimpleGraph.edist_comm]
        _ ≤ 1 + ((rad : ℕ∞) + (rad : ℕ∞)) := add_le_add le_rfl (add_le_add hd₁ hd₂)
        _ = ((2 * rad + 1 : ℕ) : ℕ∞) := by push_cast; ring
    have hC₂_ball : ∀ x ∈ rgClusterOf st₂ c, H₂.edist u₂ x ≤ ((2 * rad + 1 : ℕ) : ℕ∞) := by
      intro x hx
      rw [mem_rgClusterOf_iff] at hx
      obtain ⟨r₁, hr₁, hd₁⟩ := hrad₂ w₂ hw₂act
      obtain ⟨r₂, hr₂, hd₂⟩ := hrad₂ x hx.1
      have hr : r₁ = r₂ := hid₂ (hr₁.trans (hw₂c.trans (hx.2.symm.trans hr₂.symm)))
      subst hr
      calc H₂.edist u₂ x ≤ H₂.edist u₂ w₂ + H₂.edist w₂ x := H₂.edist_triangle
        _ ≤ 1 + (H₂.edist w₂ r₁ + H₂.edist r₁ x) := add_le_add hw₂d H₂.edist_triangle
        _ = 1 + (H₂.edist r₁ w₂ + H₂.edist r₁ x) := by rw [SimpleGraph.edist_comm]
        _ ≤ 1 + ((rad : ℕ∞) + (rad : ℕ∞)) := add_le_add le_rfl (add_le_add hd₁ hd₂)
        _ = ((2 * rad + 1 : ℕ) : ℕ∞) := by push_cast; ring
    have hC_card : (rgClusterOf st₁ c).card = (rgClusterOf st₂ c).card := by
      refine Finset.card_bij
        (fun x hx => (e.toEquiv ⟨x, (hC₁_ball x hx).trans
          (by exact_mod_cast (show 2 * rad + 1 ≤ R + L by omega))⟩).1) ?_ ?_ ?_
      · intro x hx
        have hstx := hle_rad (2 * rad + 1) (by omega) x (hC₁_ball x hx)
        rw [mem_rgClusterOf_iff] at hx ⊢
        exact ⟨hstx ▸ hx.1, hstx ▸ hx.2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have hsub : e.toEquiv ⟨x₁, _⟩ = e.toEquiv ⟨x₂, _⟩ := Subtype.ext heq
        exact congrArg Subtype.val (e.toEquiv.injective hsub)
      · intro y hy
        have hy' : H₂.edist u₂ y ≤ ((R + L : ℕ) : ℕ∞) :=
          (hC₂_ball y hy).trans (by exact_mod_cast (show 2 * rad + 1 ≤ R + L by omega))
        let z := e.toEquiv.symm ⟨y, hy'⟩
        have hez : (e.toEquiv z).1 = y := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        have hzd : H₁.edist u₁ z.1 ≤ ((2 * rad + 1 : ℕ) : ℕ∞) := by
          rw [e.edist_center_eq z, hez]; exact hC₂_ball y hy
        have hstz := hle_rad (2 * rad + 1) (by omega) z.1 hzd
        have hzC : z.1 ∈ rgClusterOf st₁ c := by
          rw [mem_rgClusterOf_iff] at hy ⊢
          have hstz' : st₁ z.1 = st₂ y := by
            have h1 : (e.toEquiv ⟨z.1, hzd.trans
                (by exact_mod_cast (show 2 * rad + 1 ≤ R + L by omega))⟩).1 = y := hez
            exact hstz.trans (congrArg st₂ h1)
          exact ⟨hstz'.symm ▸ hy.1, hstz'.symm ▸ hy.2⟩
        exact ⟨z.1, hzC, hez⟩
    -- Every vertex of `rgProposersOf ... c` is adjacent to a vertex of `rgClusterOf ... c`,
    -- hence lies in `B(u, 2 * rad + 2)`.
    have hP₁_ball : ∀ x ∈ rgProposersOf H₁ id₁ bit st₁ c,
        H₁.edist u₁ x ≤ ((2 * rad + 2 : ℕ) : ℕ∞) := by
      intro x hx
      rw [mem_rgProposersOf_iff] at hx
      obtain ⟨_, y, hxy, hyred, hyc⟩ := rgProposesTo_some_exists hx
      have hyC : y ∈ rgClusterOf st₁ c := mem_rgClusterOf_iff.mpr ⟨rgIsActiveRed_active hyred, hyc⟩
      calc H₁.edist u₁ x ≤ H₁.edist u₁ y + H₁.edist y x := H₁.edist_triangle
        _ ≤ ((2 * rad + 1 : ℕ) : ℕ∞) + 1 :=
          add_le_add (hC₁_ball y hyC) (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hxy.symm))
        _ = ((2 * rad + 2 : ℕ) : ℕ∞) := by push_cast; rfl
    have hP₂_ball : ∀ x ∈ rgProposersOf H₂ id₂ bit st₂ c,
        H₂.edist u₂ x ≤ ((2 * rad + 2 : ℕ) : ℕ∞) := by
      intro x hx
      rw [mem_rgProposersOf_iff] at hx
      obtain ⟨_, y, hxy, hyred, hyc⟩ := rgProposesTo_some_exists hx
      have hyC : y ∈ rgClusterOf st₂ c := mem_rgClusterOf_iff.mpr ⟨rgIsActiveRed_active hyred, hyc⟩
      calc H₂.edist u₂ x ≤ H₂.edist u₂ y + H₂.edist y x := H₂.edist_triangle
        _ ≤ ((2 * rad + 1 : ℕ) : ℕ∞) + 1 :=
          add_le_add (hC₂_ball y hyC) (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hxy.symm))
        _ = ((2 * rad + 2 : ℕ) : ℕ∞) := by push_cast; rfl
    have hP_card : (rgProposersOf H₁ id₁ bit st₁ c).card =
      (rgProposersOf H₂ id₂ bit st₂ c).card := by
      refine Finset.card_bij
        (fun x hx => (e.toEquiv ⟨x, (hP₁_ball x hx).trans
          (by exact_mod_cast (show 2 * rad + 2 ≤ R + L by omega))⟩).1) ?_ ?_ ?_
      · intro x hx
        have hpx := hprop_eq x (hP₁_ball x hx)
        rw [mem_rgProposersOf_iff] at hx ⊢
        exact hpx.symm.trans hx
      · intro x₁ hx₁ x₂ hx₂ heq
        have hsub : e.toEquiv ⟨x₁, _⟩ = e.toEquiv ⟨x₂, _⟩ := Subtype.ext heq
        exact congrArg Subtype.val (e.toEquiv.injective hsub)
      · intro y hy
        have hy' : H₂.edist u₂ y ≤ ((R + L : ℕ) : ℕ∞) :=
          (hP₂_ball y hy).trans (by exact_mod_cast (show 2 * rad + 2 ≤ R + L by omega))
        let z := e.toEquiv.symm ⟨y, hy'⟩
        have hez : (e.toEquiv z).1 = y := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        have hzd : H₁.edist u₁ z.1 ≤ ((2 * rad + 2 : ℕ) : ℕ∞) := by
          rw [e.edist_center_eq z, hez]; exact hP₂_ball y hy
        have hpz := hprop_eq z.1 hzd
        have hzP : z.1 ∈ rgProposersOf H₁ id₁ bit st₁ c := by
          rw [mem_rgProposersOf_iff] at hy ⊢
          have hpz' : rgProposesTo H₁ id₁ bit st₁ z.1 = rgProposesTo H₂ id₂ bit st₂ y := by
            have h1 : (e.toEquiv ⟨z.1, hzd.trans
                (by exact_mod_cast (show 2 * rad + 2 ≤ R + L by omega))⟩).1 = y := hez
            exact hpz.trans (congrArg (rgProposesTo H₂ id₂ bit st₂) h1)
          exact hpz'.trans hy
        exact ⟨z.1, hzP, hez⟩
    rw [rgAccepts_eq, rgAccepts_eq, hC_card, hP_card]
  -- Combine to show `rgStep` agrees at `u₁` and `u₂`.
  have hp : rgProposesTo H₁ id₁ bit st₁ u₁ = rgProposesTo H₂ id₂ bit st₂ u₂ :=
    (hprop_eq u₁ (by simp)).trans (congrArg (rgProposesTo H₂ id₂ bit st₂) e.map_center)
  refine rgStep_congr hu_eq (fun hred => ?_) hp (fun c hpr => ?_)
  · rw [← hu_eq]; exact hacc_eq u₁ (by simp) (rgIsActiveRed_active hred)
  · obtain ⟨_, w₁, huw₁, hw₁red, hwc⟩ := rgProposesTo_some_exists hpr
    have hw₁d : H₁.edist u₁ w₁ ≤ (1 : ℕ∞) :=
      le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huw₁)
    have ha := hacc_eq w₁ hw₁d (rgIsActiveRed_active hw₁red)
    rwa [hwc] at ha

/-- Locality of deterministic Rozhoň–Ghaffari network decomposition: `rgDecompColor` and
`rgDecompCid` depend only on the `rgRadius b`-ball in `H`. -/
theorem rgDecomp_ballIso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {Input : Type}
    (b : ℕ)
    {H₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {H₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (hid₁ : Function.Injective id₁) (hid₂ : Function.Injective id₂)
    (e : BallIso (rgRadius b) H₁ id₁ inp₁ u₁ H₂ id₂ inp₂ u₂) :
    rgDecompColor b H₁ id₁ u₁ = rgDecompColor b H₂ id₂ u₂ ∧
    rgDecompCid b H₁ id₁ u₁ = rgDecompCid b H₂ id₂ u₂ := by
  have hrun : ∀ m u₁ u₂,
      BallIso (m * (b * (rgStepsPerBit b * rgStepRadius b))) H₁ id₁ inp₁ u₁ H₂ id₂ inp₂ u₂ →
      rgRun b H₁ id₁ m u₁ = rgRun b H₂ id₂ m u₂ := by
    intro m
    induction m with
    | zero =>
      intro u₁ u₂ e0
      have hid_eq : id₁ u₁ = id₂ u₂ :=
        (e0.map_id ⟨u₁, by simp⟩).trans (congrArg id₂ e0.map_center)
      simp [hid_eq]
    | succ m ih =>
      let L0 := m * (b * (rgStepsPerBit b * rgStepRadius b))
      let st0₁ : V₁ → RGPhaseState := fun v =>
        { active := (rgRun b H₁ id₁ m v).color.isNone, cid := id₁ v, stopped := false }
      let st0₂ : V₂ → RGPhaseState := fun v =>
        { active := (rgRun b H₂ id₂ m v).color.isNone, cid := id₂ v, stopped := false }
      have hst0 : ∀ v₁ v₂, BallIso L0 H₁ id₁ inp₁ v₁ H₂ id₂ inp₂ v₂ → st0₁ v₁ = st0₂ v₂ := by
        intro v₁ v₂ ev
        have hg := ih v₁ v₂ ev
        have hid_eq : id₁ v₁ = id₂ v₂ :=
          (ev.map_id ⟨v₁, by simp⟩).trans (congrArg id₂ ev.map_center)
        simp [st0₁, st0₂, hg, hid_eq]
      have hbit : ∀ k ≤ b, ∀ v₁ v₂,
          BallIso (k * (rgStepsPerBit b * rgStepRadius b) + L0) H₁ id₁ inp₁ v₁ H₂ id₂ inp₂ v₂ →
          rgBitPhases b H₁ id₁ k st0₁ v₁ = rgBitPhases b H₂ id₂ k st0₂ v₂ := by
        intro k
        induction k with
        | zero =>
          intro _ v₁ v₂ ev
          simpa using hst0 v₁ v₂ (by simpa using ev)
        | succ k ihk =>
          intro hkb
          let Lk := k * (rgStepsPerBit b * rgStepRadius b) + L0
          have hsteps : ∀ t ≤ rgStepsPerBit b, ∀ v₁ v₂,
              BallIso (t * rgStepRadius b + Lk) H₁ id₁ inp₁ v₁ H₂ id₂ inp₂ v₂ →
              rgSteps b H₁ id₁ k t (fun v => { rgBitPhases b H₁ id₁ k st0₁ v with stopped :=
                false })
                v₁ =
              rgSteps b H₂ id₂ k t (fun v => { rgBitPhases b H₂ id₂ k st0₂ v with stopped :=
                false })
                v₂ := by
            intro t
            induction t with
            | zero =>
              intro _ v₁ v₂ ev
              have hp := ihk (by omega) v₁ v₂ (by simpa [Lk] using ev)
              simp [hp]
            | succ t iht =>
              intro htb v₁ v₂ ev
              have hrad_le : k * rgStepsPerBit b + t ≤ rgRadMax b := by
                rw [rgRadMax_eq]
                have : k + 1 ≤ b := hkb
                nlinarith
              have hrad₁ : RGHasRadiusBound H₁ id₁ (k * rgStepsPerBit b + t)
                  (rgSteps b H₁ id₁ k t
                    (fun v => { rgBitPhases b H₁ id₁ k st0₁ v with stopped := false })) :=
                hasRadiusBound_rgSteps (fun v hv =>
                  hasRadiusBound_rgBitPhases (b := b) (H := H₁) (id := id₁) (st := st0₁)
                    (fun w _ => ⟨w, rfl, by simp⟩) k v hv)
              have hrad₂ : RGHasRadiusBound H₂ id₂ (k * rgStepsPerBit b + t)
                  (rgSteps b H₂ id₂ k t
                    (fun v => { rgBitPhases b H₂ id₂ k st0₂ v with stopped := false })) :=
                hasRadiusBound_rgSteps (fun v hv =>
                  hasRadiusBound_rgBitPhases (b := b) (H := H₂) (id := id₂) (st := st0₂)
                    (fun w _ => ⟨w, rfl, by simp⟩) k v hv)
              have hR : 2 * (k * rgStepsPerBit b + t) + 3 ≤ rgStepRadius b := by
                rw [rgStepRadius_eq]; omega
              have ev' : BallIso (rgStepRadius b + (t * rgStepRadius b + Lk))
                  H₁ id₁ inp₁ v₁ H₂ id₂ inp₂ v₂ := by
                have heq : (t + 1) * rgStepRadius b + Lk =
                    rgStepRadius b + (t * rgStepRadius b + Lk) := by ring
                exact heq ▸ ev
              exact rgStep_ballIso hR hid₁ hid₂ hrad₁ hrad₂ (iht (by omega)) ev'
          intro v₁ v₂ ev
          have heq : (k + 1) * (rgStepsPerBit b * rgStepRadius b) + L0 =
              rgStepsPerBit b * rgStepRadius b + Lk := by simp only [Lk]; ring
          exact hsteps (rgStepsPerBit b) le_rfl v₁ v₂ (heq ▸ ev)
      intro v₁ v₂ ev
      have heq : (m + 1) * (b * (rgStepsPerBit b * rgStepRadius b)) =
          b * (rgStepsPerBit b * rgStepRadius b) + L0 := by simp only [L0]; ring
      have ev' : BallIso (b * (rgStepsPerBit b * rgStepRadius b) + L0)
          H₁ id₁ inp₁ v₁ H₂ id₂ inp₂ v₂ := heq ▸ ev
      have hstEnd := hbit b le_rfl v₁ v₂ ev'
      have hgprev : rgRun b H₁ id₁ m v₁ = rgRun b H₂ id₂ m v₂ := by
        have ev0 := ev'.restrict v₁ (by simp)
        have hmid : (ev'.toEquiv ⟨v₁, by simp⟩).1 = v₂ := ev'.map_center
        exact ih v₁ v₂ (hmid ▸ ev0)
      rw [rgRun_succ, rgRun_succ, rgColorPhase_eq, rgColorPhase_eq]
      dsimp only
      rw [hgprev, hstEnd]
  have heq := hrun (b + 1) u₁ u₂ e
  exact ⟨congrArg (fun g => g.color.getD 0) heq, congrArg RGGlobalState.cid heq⟩

/-- Packaging deterministic Rozhoň–Ghaffari network decomposition as a genuine `rgRadius b`-round
`LocalProtocol`. -/
theorem rgDecomp_localProtocol.{u} (b : ℕ) (hb : 1 ≤ b) :
    ∃ (P : LocalProtocol ℕ Unit (BallView Unit) (BallView Unit) (ℕ × ℕ)),
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : SimpleGraph V) [DecidableRel H.Adj]
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b),
        IsNetworkDecomposition H (b + 1) (6 * b ^ 3)
          (fun v => (P.run H id (fun _ => ()) (rgRadius b) v).1)
          (fun v => (P.run H id (fun _ => ()) (rgRadius b) v).2) := by
  obtain ⟨P, hP⟩ := localProtocol_of_ballIso.{u} (Input := Unit) (Out := ℕ × ℕ) (rgRadius b)
    (fun H _ id _ v => (rgDecompColor b H id v, rgDecompCid b H id v))
    (fun H _ id _ v => (rgDecompColor b H id v, rgDecompCid b H id v))
    (fun H₁ _ id₁ _ u₁ H₂ _ id₂ _ u₂ hid₁ hid₂ e => by
      obtain ⟨h1, h2⟩ := rgDecomp_ballIso b hid₁ hid₂ e
      exact Prod.ext h1 h2)
  refine ⟨P, fun H _ id hid hid_lt => ?_⟩
  have heq : ∀ v, P.run H id (fun _ => ()) (rgRadius b) v =
      (rgDecompColor b H id v, rgDecompCid b H id v) := fun v => hP H id hid (fun _ => ()) v
  simpa [heq] using rgDecomp_isNetworkDecomposition hb H hid hid_lt

end Papers.arxiv_2402_13985
