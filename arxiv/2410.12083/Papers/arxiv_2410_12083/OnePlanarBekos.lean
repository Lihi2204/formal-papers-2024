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

public import Papers.arxiv_2410_12083.OnePlanarStellate

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSplit

/-!
# Bekos's Lemma 7: Deleting Crossing Vertices Preserves `3`-Connectivity

Proves Bekos's Lemma 7 (`bekos_lemma7_delete_crossings`): deleting all crossing vertices `X`
from a clean `3`-connected `OnePlanarMap V X` (after stellating faces of length `≥ 4`) yields a
`3`-vertex-connected planar map `M*` on `V' ⊇ V` whose faces all have length `3` or `4`, with an
exact bijection between `X` and the `4`-faces of `M*`.
-/

public section

open SimpleGraph Equiv Equiv.Perm Finset Set

namespace Papers.arxiv_2410_12083

/-! ### 4. Bekos's Lemma 7: Deleting Crossing Vertices Preserves `3`-Connectivity -/

section BekosLemma7

universe u
variable {V X : Type u}

/-- Iterated vertex deletion on a triangulated `OnePlanarMap V X` removes all crossing vertices `X`
and leaves a `2`-connected planar map `M*` on `V` where every face has length `3` or `4`, with an
exact bijection between `X` and the `4`-faces of `M*`. -/
private theorem delete_all_crossings_map [Finite V] [Finite X]
    (K : OnePlanarMap V X) (h3 : K.G.IsVertexConnected 3)
    (hall3 : ∀ d : K.G.Dart, faceLen K.M d = 3) :
    let H : SimpleGraph V := K.G.comap Sum.inl
    ∃ (M_star : PlanarMap H) (faceDart : X → H.Dart),
      H.IsVertexConnected 2 ∧
      (∀ d : H.Dart, faceLen M_star d = 3 ∨ faceLen M_star d = 4) ∧
      (∀ x : X, faceLen M_star (faceDart x) = 4) ∧
      (∀ x₁ x₂ : X, M_star.SameFace (faceDart x₁) (faceDart x₂) → x₁ = x₂) ∧
      (∀ d : H.Dart, faceLen M_star d = 4 → ∃ x : X, M_star.SameFace d (faceDart x)) ∧
      (∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
        ∃ (i : ℕ), i < 4 ∧
          Sum.inl ((M_star.facePerm ^ i) (faceDart x)).fst = d.snd ∧
          Sum.inl ((M_star.facePerm ^ ((i + 2) % 4)) (faceDart x)).fst =
            ((K.M.rot ^ 2) d).snd) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite X
  -- First, note that for every `x : X` and every dart `d` leaving `Sum.inr x`,
  -- `K.G.Adj d.snd (K.M.rot d).snd` (because every face incident to `x` is a triangle!).
  have hkite_edge : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
      K.G.Adj d.snd (K.M.rot d).snd := by
    intro x d hd
    have hlen3 : faceLen K.M d.symm = 3 := by
      have hsf : K.M.SameFace d.symm (K.M.rot d) :=
        ⟨1, by rw [zpow_one, K.M.facePerm_apply, Dart.symm_symm]⟩
      rw [faceLen_of_sameFace K.M hsf, hall3]
    have hper3 : (K.M.facePerm ^ 3) d.symm = d.symm := by
      simpa [hlen3] using facePerm_pow_faceLen K.M d.symm
    have h1 : K.M.facePerm d.symm = K.M.rot d := by
      rw [K.M.facePerm_apply, Dart.symm_symm]
    let d2 := K.M.facePerm (K.M.rot d)
    have h2_fst : d2.fst = (K.M.rot d).snd := K.M.facePerm_fst (K.M.rot d)
    have h2_snd : d2.snd = d.snd := by
      have h3eq : K.M.facePerm d2 = d.symm := by
        dsimp only [d2]; rw [← h1]
        rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
          Perm.mul_apply, Perm.mul_apply] at hper3
        exact hper3
      have := K.M.facePerm_fst d2; rw [h3eq] at this; exact this.symm
    exact (h2_fst ▸ h2_snd ▸ d2.adj).symm
  -- Key connectivity lemma: for any `S : Set X`, `K.G.induce (Sum.inr '' S)ᶜ` is `2`-connected.
  have hcardV4 : 4 ≤ Fintype.card V := by
    by_cases hXe : IsEmpty X
    · have h4 : 4 ≤ Nat.card (V ⊕ X) := h3.add_one_le_natCard
      have hX0 : Fintype.card X = 0 := @Fintype.card_eq_zero X _ hXe
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, hX0] at h4; omega
    · rw [not_isEmpty_iff] at hXe; obtain ⟨x⟩ := hXe
      have hsub : K.G.neighborSet (Sum.inr x) ⊆ Sum.inl '' (Set.univ : Set V) := by
        intro z hz; cases z with
        | inl v => exact ⟨v, Set.mem_univ v, rfl⟩
        | inr y => exact (K.no_xx x y hz).elim
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [K.deg4 x, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_univ, Nat.card_eq_fintype_card] at hle
      exact hle
  have h2_compl : ∀ (S : Set X), (K.G.induce (Sum.inr '' S)ᶜ).IsVertexConnected 2 := by
    intro S
    rw [isVertexConnected_iff]
    constructor
    · have hsub : Sum.inl '' (Set.univ : Set V) ⊆ (Sum.inr '' S)ᶜ := by
        rintro _ ⟨v, -, rfl⟩ ⟨x, -, h⟩; cases h
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
        Nat.card_eq_fintype_card] at hle
      rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
      exact_mod_cast (show 3 ≤ (Sum.inr '' S)ᶜ.ncard by omega)
    · intro s hs_lt
      have hs_fin := Set.toFinite s
      have hs_le1 : s.ncard ≤ 1 := by
        rw [← hs_fin.cast_ncard_eq] at hs_lt
        have : s.ncard < 2 := by exact_mod_cast hs_lt
        omega
      let sG : Set (V ⊕ X) := Subtype.val '' s
      have hsG_le1 : sG.ncard ≤ 1 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hs_le1
      have hG_conn : (K.G.induce sGᶜ).Preconnected := by
        apply (isVertexConnected_iff.mp h3).2
        rw [← (Set.toFinite sG).cast_ncard_eq]; exact_mod_cast (show sG.ncard < 3 by omega)
      -- Bypass lemma: for any `x ∈ S` and two real neighbors `u, v` of `x` outside `sG`,
      -- `u` and `v` are reachable in `(K.G.induce (Sum.inr '' S)ᶜ).induce sᶜ`!
      have hbypass : ∀ (x : X) (u v : V)
          (hu : Sum.inl u ∈ (Sum.inr '' S)ᶜ) (hv : Sum.inl v ∈ (Sum.inr '' S)ᶜ)
          (hu' : ⟨Sum.inl u, hu⟩ ∉ s) (hv' : ⟨Sum.inl v, hv⟩ ∉ s),
          K.G.Adj (Sum.inr x) (Sum.inl u) → K.G.Adj (Sum.inr x) (Sum.inl v) →
          ((K.G.induce (Sum.inr '' S)ᶜ).induce sᶜ).Reachable
            ⟨⟨Sum.inl u, hu⟩, hu'⟩ ⟨⟨Sum.inl v, hv⟩, hv'⟩ := by
        intro x u v hu hv hu' hv' hxu hxv
        let du : K.G.Dart := ⟨(Sum.inr x, Sum.inl u), hxu⟩
        let dv : K.G.Dart := ⟨(Sum.inr x, Sum.inl v), hxv⟩
        obtain ⟨k, hk4, hk⟩ := K.exists_rot_pow_lt_four (d := du) (d' := dv) rfl rfl
        have hnode : ∀ i : ℕ, ∃ w : V, ((K.M.rot ^ i) du).snd = Sum.inl w := fun i ↦ by
          have hfst : ((K.M.rot ^ i) du).fst = Sum.inr x := by
            induction i with
            | zero => rfl
            | succ i ih => rw [pow_succ', Perm.mul_apply, K.M.rot_fst, ih]
          exact K.snd_isLeft hfst
        -- Forward arc `0 → 1 → ... → k` and backward arc `k → ... → 4` are internally disjoint!
        -- Since `|sG| ≤ 1`, at least one of the two arcs avoids `sG` completely!
        let p_in (i : ℕ) : V ⊕ X := ((K.M.rot ^ i) du).snd
        have hp_compl : ∀ i : ℕ, p_in i ∈ (Sum.inr '' S)ᶜ := fun i ⟨y, _, hy⟩ ↦ by
          obtain ⟨w, hw⟩ := hnode i
          dsimp only [p_in] at hy; rw [hw] at hy; cases hy
        have hp_adj : ∀ i : ℕ, K.G.Adj (p_in i) (p_in (i + 1)) := fun i ↦ by
          have hfst : ((K.M.rot ^ i) du).fst = Sum.inr x := by
            induction i with
            | zero => rfl
            | succ i ih => rw [pow_succ', Perm.mul_apply, K.M.rot_fst, ih]
          simpa [p_in, pow_succ', Perm.mul_apply] using hkite_edge x ((K.M.rot ^ i) du) hfst
        have hwalk_arc : ∀ (a b : ℕ), a ≤ b →
            (∀ i, a ≤ i → i ≤ b → ⟨p_in i, hp_compl i⟩ ∉ s) →
            ∀ (ha' : ⟨p_in a, hp_compl a⟩ ∉ s) (hb' : ⟨p_in b, hp_compl b⟩ ∉ s),
            ((K.G.induce (Sum.inr '' S)ᶜ).induce sᶜ).Reachable
              ⟨⟨p_in a, hp_compl a⟩, ha'⟩ ⟨⟨p_in b, hp_compl b⟩, hb'⟩ := by
          intro a b hab
          induction b with
          | zero =>
            intro _ ha' hb'
            have ha0 : a = 0 := by omega
            subst ha0; exact Reachable.refl _
          | succ b ihb =>
            intro havoid ha' hb'
            by_cases hab' : a = b + 1
            · subst hab'; exact Reachable.refl _
            · have hb_not : ⟨p_in b, hp_compl b⟩ ∉ s := havoid b (by omega) (by omega)
              have h1 := ihb (by omega) (fun i hi1 hi2 ↦ havoid i hi1 (by omega)) ha' hb_not
              exact h1.trans (Adj.reachable (hp_adj b))
        have hp0 : p_in 0 = Sum.inl u := rfl
        have hpk : p_in k = Sum.inl v := by dsimp only [p_in]; rw [hk]
        have hp4 : p_in 4 = Sum.inl u := by dsimp only [p_in]; rw [K.rot_pow_four rfl]
        by_cases hfwd : ∀ i, 0 ≤ i → i ≤ k → ⟨p_in i, hp_compl i⟩ ∉ s
        · have h := hwalk_arc 0 k (by omega) hfwd
            (by simpa [hp0] using hu') (by simpa [hpk] using hv')
          convert h using 1 <;> (apply Subtype.ext; apply Subtype.ext; simp [hp0, hpk])
        · push Not at hfwd
          obtain ⟨i₀, -, hi₀k, hi₀s⟩ := hfwd
          have hi₀_pos : 0 < i₀ := by
            by_contra h0
            have hi0 : i₀ = 0 := by omega
            subst hi0
            have hEq : (⟨p_in 0, hp_compl 0⟩ : ↑(Sum.inr '' S)ᶜ) = ⟨Sum.inl u, hu⟩ :=
              Subtype.ext hp0
            exact hu' (hEq ▸ hi₀s)
          have hi₀_lt : i₀ < k := by
            by_contra hge
            have hik : i₀ = k := by omega
            have hEq : (⟨p_in k, hp_compl k⟩ : ↑(Sum.inr '' S)ᶜ) = ⟨Sum.inl v, hv⟩ :=
              Subtype.ext hpk
            rw [hik] at hi₀s
            exact hv' (hEq ▸ hi₀s)
          -- Every vertex on the backward arc `k ≤ j ≤ 4` is distinct from `p_in i₀`, hence `∉ s`!
          have hbwd : ∀ j, k ≤ j → j ≤ 4 → ⟨p_in j, hp_compl j⟩ ∉ s := by
            intro j hkj hj4 hjs
            have heq_sub : (⟨p_in j, hp_compl j⟩ : ↑(Sum.inr '' S)ᶜ) = ⟨p_in i₀, hp_compl i₀⟩ := by
              by_contra hne
              have h2 :
                  ({⟨p_in j, hp_compl j⟩, ⟨p_in i₀, hp_compl i₀⟩} :
                    Set ↑(Sum.inr '' S)ᶜ).ncard = 2 :=
                Set.ncard_pair hne
              have hsub2 :
                  ({⟨p_in j, hp_compl j⟩, ⟨p_in i₀, hp_compl i₀⟩} :
                    Set ↑(Sum.inr '' S)ᶜ) ⊆ s := by
                intro z hz; rcases hz with rfl | rfl <;> assumption
              have := Set.ncard_le_ncard hsub2 hs_fin; omega
            have heq_p : p_in j = p_in i₀ := congrArg Subtype.val heq_sub
            by_cases hj4' : j = 4
            · subst hj4'; rw [hp4] at heq_p
              exact K.rot_pow_snd_ne (d := du) rfl (i := 0) (j := i₀)
                (by omega) (by omega) (by omega) heq_p
            · exact K.rot_pow_snd_ne (d := du) rfl (i := j) (j := i₀)
                (by omega) (by omega) (by omega) heq_p
          have h := hwalk_arc k 4 (by omega) hbwd
            (by simpa [hpk] using hv') (by simpa [hp4] using hu')
          have h' := h.symm
          convert h' using 1 <;> (apply Subtype.ext; apply Subtype.ext; simp [hp4, hpk])
      -- Lift any walk in `K.G.induce sGᶜ` between two vertices of `(Sum.inr '' S)ᶜ \ s` by length!
      rintro ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩
      have haG : a ∉ sG := fun ⟨z, hz, hza⟩ ↦ ha' (by
        have : z = ⟨a, ha⟩ := Subtype.ext hza; exact this ▸ hz)
      have hbG : b ∉ sG := fun ⟨z, hz, hzb⟩ ↦ hb' (by
        have : z = ⟨b, hb⟩ := Subtype.ext hzb; exact this ▸ hz)
      obtain ⟨p⟩ := hG_conn ⟨a, haG⟩ ⟨b, hbG⟩
      have hlift_len : ∀ (L : ℕ) {u v : ↑sGᶜ} (q : (K.G.induce sGᶜ).Walk u v), q.length ≤ L →
          ∀ (hu : u.1 ∈ (Sum.inr '' S)ᶜ) (hv : v.1 ∈ (Sum.inr '' S)ᶜ)
            (hu' : ⟨u.1, hu⟩ ∉ s) (hv' : ⟨v.1, hv⟩ ∉ s),
          ((K.G.induce (Sum.inr '' S)ᶜ).induce sᶜ).Reachable
            ⟨⟨u.1, hu⟩, hu'⟩ ⟨⟨v.1, hv⟩, hv'⟩ := by
        intro L
        induction L with
        | zero =>
          intro u v q hq0 hu hv hu' hv'
          cases q with
          | nil => exact Reachable.refl _
          | cons _ _ => simp at hq0
        | succ L ihL =>
          intro u v q hqL hu hv hu' hv'
          cases q with
          | nil => exact Reachable.refl _
          | @cons _ d _ hcd tail =>
            by_cases hd : d.1 ∈ (Sum.inr '' S)ᶜ
            · have hd' : ⟨d.1, hd⟩ ∉ s := fun hmem ↦ d.2 ⟨⟨d.1, hd⟩, hmem, rfl⟩
              have hadj' : ((K.G.induce (Sum.inr '' S)ᶜ).induce sᶜ).Adj
                  ⟨⟨u.1, hu⟩, hu'⟩ ⟨⟨d.1, hd⟩, hd'⟩ := hcd
              exact (Adj.reachable hadj').trans
                (ihL tail (by simp at hqL; omega) hd hv hd' hv')
            · rw [Set.mem_compl_iff, not_not] at hd
              obtain ⟨x, hxS, hdx⟩ := hd
              cases tail with
              | nil => exact (hv ⟨x, hxS, hdx⟩).elim
              | @cons _ f _ hdf tail' =>
                obtain ⟨uc, hc_eq⟩ :=
                  K.snd_isLeft (d := ⟨(d.1, u.1), hcd.symm⟩) hdx.symm
                obtain ⟨uf, hf_eq⟩ :=
                  K.snd_isLeft (d := ⟨(d.1, f.1), hdf⟩) hdx.symm
                change u.1 = Sum.inl uc at hc_eq
                change f.1 = Sum.inl uf at hf_eq
                have hf_c : f.1 ∈ (Sum.inr '' S)ᶜ := by
                  rw [hf_eq]; rintro ⟨y, -, h⟩; cases h
                have hf' : ⟨f.1, hf_c⟩ ∉ s := fun hmem ↦ f.2 ⟨⟨f.1, hf_c⟩, hmem, rfl⟩
                have hstep1 : ((K.G.induce (Sum.inr '' S)ᶜ).induce sᶜ).Reachable
                    ⟨⟨u.1, hu⟩, hu'⟩ ⟨⟨f.1, hf_c⟩, hf'⟩ := by
                  have hu_s : (⟨Sum.inl uc, hc_eq ▸ hu⟩ : ↑(Sum.inr '' S)ᶜ) ∉ s := by
                    have hEq : (⟨Sum.inl uc, hc_eq ▸ hu⟩ : ↑(Sum.inr '' S)ᶜ) = ⟨u.1, hu⟩ :=
                      Subtype.ext hc_eq.symm
                    exact hEq ▸ hu'
                  have hf_s : (⟨Sum.inl uf, hf_eq ▸ hf_c⟩ : ↑(Sum.inr '' S)ᶜ) ∉ s := by
                    have hEq : (⟨Sum.inl uf, hf_eq ▸ hf_c⟩ : ↑(Sum.inr '' S)ᶜ) = ⟨f.1, hf_c⟩ :=
                      Subtype.ext hf_eq.symm
                    exact hEq ▸ hf'
                  have hb1 := hbypass x uc uf (hc_eq ▸ hu) (hf_eq ▸ hf_c) hu_s hf_s
                    (hdx ▸ hc_eq ▸ hcd.symm) (hdx ▸ hf_eq ▸ hdf)
                  convert hb1 using 1
                  · apply Subtype.ext; apply Subtype.ext; exact hc_eq
                  · apply Subtype.ext; apply Subtype.ext; exact hf_eq
                exact hstep1.trans (ihL tail' (by simp at hqL; omega) hf_c hv hf' hv')
      exact hlift_len p.length p le_rfl ha hb ha' hb'
  -- Now iteratively delete `x ∈ S` one by one via `PlanarMap.deleteVertex` on `Finset X`!
  -- Maintain exact face structure for any `S : Finset X`:
  -- `G_S := K.G.induce (Sum.inr '' (S : Set X))ᶜ`, `M_S : PlanarMap G_S`:
  -- (a) Every face of `M_S` incident to any remaining `x ∉ S` is preserved identically (length 3).
  -- (b) Every deleted `x ∈ S` corresponds to a `4`-face `faceDart_S x` of `M_S` whose 4 vertices
  --     are the 4 real neighbors of `x` in `K.M.rot` cyclic order!
  -- (c) Every other face of `M_S` is a real triangle preserved identically from `K.M` (length 3)!
  have hdel_finset : ∀ S : Finset X,
      let U : Set (V ⊕ X) := (Sum.inr '' (S : Set X))ᶜ
      let GS : SimpleGraph U := K.G.induce U
      ∃ (MS : PlanarMap GS) (fD : ∀ x ∈ S, GS.Dart),
        -- Every dart whose `K.M`-face avoids `Sum.inr '' S` follows the exact same `K.M.facePerm`!
        (∀ (d : GS.Dart),
          (∀ e : K.G.Dart, K.M.SameFace (dartIncl K.G U d) e → e.fst ∉ Sum.inr '' (S : Set X)) →
          ∀ n : ℕ, dartIncl K.G U ((MS.facePerm ^ n) d) =
            (K.M.facePerm ^ n) (dartIncl K.G U d)) ∧
        -- Every `x ∈ S` has a `4`-face `fD x hx` on all-real vertices matching `K.M.rot` at `x`!
        (∀ (x : X) (hx : x ∈ S),
          faceLen MS (fD x hx) = 4 ∧
          (∀ i < 4, ∃ v : V, ((MS.facePerm ^ i) (fD x hx)).fst.1 = Sum.inl v) ∧
          (∀ d : K.G.Dart, d.fst = Sum.inr x →
            ∃ i < 4, ((MS.facePerm ^ i) (fD x hx)).fst.1 = d.snd ∧
              ((MS.facePerm ^ ((i + 2) % 4)) (fD x hx)).fst.1 = ((K.M.rot ^ 2) d).snd)) ∧
        -- Distinct `x₁, x₂ ∈ S` give distinct `4`-faces!
        (∀ (x₁ : X) (h₁ : x₁ ∈ S) (x₂ : X) (h₂ : x₂ ∈ S),
          MS.SameFace (fD x₁ h₁) (fD x₂ h₂) → x₁ = x₂) ∧
        -- Every dart of `GS` either has a `K.M`-face avoiding `S` (hence length `3`) or lies on
        -- `fD x hx` for some `x ∈ S`!
        (∀ d : GS.Dart,
          (∀ e : K.G.Dart, K.M.SameFace (dartIncl K.G U d) e → e.fst ∉ Sum.inr '' (S : Set X)) ∨
          ∃ (x : X) (hx : x ∈ S), MS.SameFace d (fD x hx)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      let U0 : Set (V ⊕ X) := (Sum.inr '' ((∅ : Finset X) : Set X))ᶜ
      let eUniv : U0 ≃ V ⊕ X :=
        { toFun := Subtype.val
          invFun := fun z ↦ ⟨z, fun ⟨_, h, _⟩ ↦ by simp at h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let iso0 : K.G.induce U0 ≃g K.G :=
        { toEquiv := eUniv, map_rel_iff' := fun {a b} ↦ Iff.rfl }
      let M0 : PlanarMap (K.G.induce U0) := K.M.ofIso iso0.symm
      refine ⟨M0, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_,
        fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ ↦ Or.inl (fun _ _ h ↦ by simp at h)⟩
      intro d _ n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← ih]; rfl
    | @insert x₀ S hx₀ ih =>
      obtain ⟨MS, fD, hpowS, hfD, hfD_inj, hdartsS⟩ := ih
      let U : Set (V ⊕ X) := (Sum.inr '' (S : Set X))ᶜ
      let U' : Set (V ⊕ X) := (Sum.inr '' ((insert x₀ S : Finset X) : Set X))ᶜ
      have hx₀_U : Sum.inr x₀ ∈ U := by
        rintro ⟨y, hy, hEq⟩; exact hx₀ (Sum.inr.inj hEq ▸ hy)
      let v₀ : U := ⟨Sum.inr x₀, hx₀_U⟩
      have h2S : (K.G.induce U).IsVertexConnected 2 := h2_compl S
      let M_del : PlanarMap ((K.G.induce U).induce ({v₀}ᶜ : Set U)) := MS.deleteVertex h2S v₀
      -- Canonical iso between `(K.G.induce U).induce {v₀}ᶜ` and `K.G.induce U'`!
      let eU : ↑({v₀}ᶜ : Set U) ≃ U' :=
        { toFun := fun z ↦ ⟨z.1.1, by
            rintro ⟨y, hy, hEq⟩
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact z.2 (Subtype.ext hEq.symm)
            · exact z.1.2 ⟨y, hyS, hEq⟩⟩
          invFun := fun z ↦ ⟨⟨z.1, fun ⟨y, hyS, hEq⟩ ↦
            z.2 ⟨y, Finset.mem_insert_of_mem hyS, hEq⟩⟩,
            fun hEq ↦ z.2 ⟨x₀, Finset.mem_insert_self x₀ S, (congrArg Subtype.val hEq).symm⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let isoU : (K.G.induce U).induce ({v₀}ᶜ : Set U) ≃g K.G.induce U' :=
        { toEquiv := eU, map_rel_iff' := fun {a b} ↦ Iff.rfl }
      let M' : PlanarMap (K.G.induce U') := M_del.ofIso isoU
      -- Every `K.M`-face incident to `Sum.inr x₀` is a triangle `[x₀, v_i, v_{i+1}]` avoiding `S`!
      obtain ⟨dx0, hdx0_fst⟩ := K.exists_dart_inr x₀
      have hfst_i : ∀ m : ℕ, ((K.M.rot ^ m) dx0).fst = Sum.inr x₀ := fun m ↦ by
        induction m with
        | zero => exact hdx0_fst
        | succ m ihm => rw [pow_succ', Perm.mul_apply, K.M.rot_fst, ihm]
      -- Compute the 4 boundary darts `b_0, b_1, b_2, b_3` of `x₀`'s kite in `K.G.induce U'`.
      -- In `M_del`, `b 3 → b 2 → b 1 → b 0 → b 3` forms the merged `4`-face of `x₀`.
      have hkite_noS : ∀ (i : ℕ) (e : K.G.Dart),
          K.M.SameFace ((K.M.rot ^ i) dx0) e → e.fst ∉ Sum.inr '' (S : Set X) := by
        intro i e hsf ⟨y, hyS, hey⟩
        have hy_ne : y ≠ x₀ := fun h ↦ hx₀ (h ▸ hyS)
        obtain ⟨r, hr3, hr⟩ := (sameFace_iff_exists_pow_lt K.M).mp hsf
        rw [hall3] at hr3
        have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [pow_zero, Perm.one_apply] at hr; rw [← hr, hfst_i i] at hey
          exact hy_ne (Sum.inr.inj hey)
        · rw [pow_one] at hr; rw [← hr, K.M.facePerm_fst] at hey
          exact K.no_xx x₀ y ((hfst_i i) ▸ hey ▸ ((K.M.rot ^ i) dx0).adj)
        · have hper3 : (K.M.facePerm ^ 3) ((K.M.rot ^ i) dx0) = (K.M.rot ^ i) dx0 := by
            simpa [hall3] using facePerm_pow_faceLen K.M ((K.M.rot ^ i) dx0)
          have hstep : K.M.facePerm e = (K.M.rot ^ i) dx0 := by
            rw [← hr, ← Perm.mul_apply, ← pow_succ']; exact hper3
          have hesnd : e.snd = Sum.inr x₀ := by
            rw [← K.M.facePerm_fst, hstep, hfst_i i]
          exact K.no_xx y x₀ (hey ▸ hesnd ▸ e.adj)
      have hreal_dart : ∀ (i : ℕ), ∃ (u v : V),
          (K.M.facePerm ((K.M.rot ^ i) dx0)).fst = Sum.inl u ∧
          (K.M.facePerm ((K.M.rot ^ i) dx0)).snd = Sum.inl v := fun i ↦ by
        obtain ⟨u, hu⟩ := K.snd_isLeft (hfst_i i)
        have hper3 : (K.M.facePerm ^ 3) ((K.M.rot ^ i) dx0) = (K.M.rot ^ i) dx0 := by
          simpa [hall3] using facePerm_pow_faceLen K.M ((K.M.rot ^ i) dx0)
        have h3eq : K.M.facePerm ((K.M.facePerm ^ 2) ((K.M.rot ^ i) dx0)) = (K.M.rot ^ i) dx0 := by
          rw [← Perm.mul_apply, ← pow_succ']; exact hper3
        have h2_snd : ((K.M.facePerm ^ 2) ((K.M.rot ^ i) dx0)).snd = Sum.inr x₀ := by
          rw [← K.M.facePerm_fst, h3eq, hfst_i i]
        have h2_fst : ((K.M.facePerm ^ 2) ((K.M.rot ^ i) dx0)).fst =
            (K.M.facePerm ((K.M.rot ^ i) dx0)).snd := by
          rw [pow_two, Perm.mul_apply, K.M.facePerm_fst]
        obtain ⟨v, hv⟩ := K.snd_isLeft (d := ((K.M.facePerm ^ 2) ((K.M.rot ^ i) dx0)).symm) h2_snd
        exact ⟨u, v, by rw [K.M.facePerm_fst, hu], h2_fst.symm.trans hv⟩
      -- Lift the 4 boundary darts `b i` into `K.G.induce U'` and verify `M'.facePerm`.
      let dEqU := PlanarMap.dartEquivOfIso isoU
      let b_K (i : ℕ) : K.G.Dart := K.M.facePerm ((K.M.rot ^ i) dx0)
      have hb_U' : ∀ i : ℕ, (b_K i).fst ∈ U' ∧ (b_K i).snd ∈ U' := fun i ↦ by
        obtain ⟨u, v, hu, hv⟩ := hreal_dart i
        exact ⟨(by rw [hu]; rintro ⟨_, _, h⟩; cases h), (by rw [hv]; rintro ⟨_, _, h⟩; cases h)⟩
      let b (i : ℕ) : (K.G.induce U').Dart :=
        ⟨(⟨(b_K i).fst, (hb_U' i).1⟩, ⟨(b_K i).snd, (hb_U' i).2⟩), (b_K i).adj⟩
      have hMS_b : ∀ i : ℕ,
          let dS : (K.G.induce U).Dart := dartInclCompl v₀ (dEqU.symm (b i))
          dartIncl K.G U (MS.facePerm dS) = K.M.facePerm (b_K i) ∧
          (MS.facePerm dS).snd = v₀ ∧
          dartIncl K.G U (MS.facePerm (MS.facePerm dS)) = (K.M.rot ^ i) dx0 := by
        intro i dS
        have hdS_incl : dartIncl K.G U dS = b_K i := rfl
        have hnoS : ∀ e : K.G.Dart, K.M.SameFace (dartIncl K.G U dS) e →
            e.fst ∉ Sum.inr '' (S : Set X) := fun e hsf ↦
          hkite_noS i e (K.M.sameFace_trans ⟨1, by rw [zpow_one]⟩ (hdS_incl ▸ hsf))
        have hp1 := hpowS dS hnoS 1; rw [pow_one, pow_one, hdS_incl] at hp1
        have hp2 := hpowS dS hnoS 2
        rw [pow_two, pow_two, Perm.mul_apply, Perm.mul_apply, hdS_incl] at hp2
        have hper3 : (K.M.facePerm ^ 3) ((K.M.rot ^ i) dx0) = (K.M.rot ^ i) dx0 := by
          simpa [hall3] using facePerm_pow_faceLen K.M ((K.M.rot ^ i) dx0)
        have hp2_eq : K.M.facePerm (K.M.facePerm (b_K i)) = (K.M.rot ^ i) dx0 := by
          dsimp only [b_K]
          rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
            Perm.mul_apply, Perm.mul_apply] at hper3
          exact hper3
        have hsnd_v0 : (MS.facePerm dS).snd = v₀ := by
          apply Subtype.ext
          change (dartIncl K.G U (MS.facePerm dS)).snd = Sum.inr x₀
          rw [hp1, ← K.M.facePerm_fst, hp2_eq, hfst_i i]
        exact ⟨hp1, hsnd_v0, hp2.trans hp2_eq⟩
      -- Compute `M'.facePerm (b (i + 1)) = b i` for all `i : ℕ`.
      have hM'_b_step : ∀ i : ℕ, M'.facePerm (b (i + 1)) = b i := fun i ↦ by
        let d_del := dEqU.symm (b (i + 1))
        have hsnd_eq := (hMS_b (i + 1)).2.1
        have hfp_del := MS.deleteVertex_facePerm_of_snd_eq h2S hsnd_eq
        have hsymm_eq : dartIncl K.G U (MS.facePerm (dartInclCompl v₀ d_del)).symm =
            (K.M.rot ^ i) dx0 := by
          have h1 := (hMS_b (i + 1)).1
          have hnoS' : ∀ e' : K.G.Dart,
              K.M.SameFace (dartIncl K.G U (dartInclCompl v₀ d_del)) e' →
              e'.fst ∉ Sum.inr '' (S : Set X) := fun e' hsf' ↦
            hkite_noS (i + 1) e' (K.M.sameFace_trans ⟨1, by rw [zpow_one]; rfl⟩ hsf')
          have hp2 : dartIncl K.G U (MS.facePerm (MS.facePerm (dartInclCompl v₀ d_del))) =
              K.M.facePerm (K.M.facePerm (b_K (i + 1))) := by
            have h := hpowS (dartInclCompl v₀ d_del) hnoS' 2
            rw [pow_two, pow_two, Perm.mul_apply, Perm.mul_apply] at h
            exact h
          have hrot_eq :
              K.M.rot (K.M.facePerm (b_K (i + 1))).symm = (K.M.rot ^ (i + 1)) dx0 := by
            rw [← K.M.facePerm_apply]; exact hp2.symm.trans (hMS_b (i + 1)).2.2
          rw [pow_succ', Perm.mul_apply] at hrot_eq
          have h1' : dartIncl K.G U (MS.facePerm (dartInclCompl v₀ d_del)) =
              K.M.facePerm (b_K (i + 1)) := h1
          rw [← dartIncl_symm, h1', K.M.rot.injective hrot_eq]
        have hstep_incl : dartIncl K.G U (dartInclCompl v₀ (M_del.facePerm d_del)) = b_K i := by
          rw [hfp_del]
          have hd_next_noS : ∀ e : K.G.Dart,
              K.M.SameFace (dartIncl K.G U (MS.facePerm (dartInclCompl v₀ d_del)).symm) e →
              e.fst ∉ Sum.inr '' (S : Set X) := fun e hsf ↦ by
            rw [hsymm_eq] at hsf; exact hkite_noS i e hsf
          have hp1 := hpowS (MS.facePerm (dartInclCompl v₀ d_del)).symm hd_next_noS 1
          rw [pow_one, pow_one, hsymm_eq] at hp1
          exact hp1
        have hM'_eq : M'.facePerm (b (i + 1)) = dEqU (M_del.facePerm d_del) := by
          have hb_eq : b (i + 1) = dEqU d_del := (dEqU.apply_symm_apply _).symm
          rw [hb_eq]; exact ofIso_facePerm_dartEquiv isoU M_del d_del
        rw [hM'_eq]
        apply Dart.ext; apply Prod.ext <;> apply Subtype.ext
        · exact congrArg (fun d : K.G.Dart ↦ d.fst) hstep_incl
        · exact congrArg (fun d : K.G.Dart ↦ d.snd) hstep_incl
      have hb_4 : b 4 = b 0 := by
        apply Dart.ext; apply Prod.ext <;> apply Subtype.ext <;>
          simp [b, b_K, K.rot_pow_four hdx0_fst]
      have hb_pow : ∀ j : ℕ, j ≤ 3 → (M'.facePerm ^ j) (b 3) = b (3 - j) := fun j hj ↦ by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [pow_succ', Perm.mul_apply, ih (by omega),
            show 3 - j = (3 - (j + 1)) + 1 by omega, hM'_b_step]
      have hb3_len : faceLen M' (b 3) = 4 := by
        have hper4 : Function.IsPeriodicPt M'.facePerm 4 (b 3) := by
          change (M'.facePerm ^ 4) (b 3) = b 3
          rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', Perm.mul_apply, hb_pow 3 le_rfl,
            Nat.sub_self, ← hb_4, hM'_b_step]
        have hle4 : faceLen M' (b 3) ≤ 4 := hper4.minimalPeriod_le (by omega)
        have hge4 : 4 ≤ faceLen M' (b 3) := by
          set m := faceLen M' (b 3)
          have hpos : 0 < m := faceLen_pos M' (b 3)
          by_contra hlt
          have hEq : (M'.facePerm ^ m) (b 3) = b 3 := facePerm_pow_faceLen M' (b 3)
          rw [hb_pow m (by omega)] at hEq
          have hfst : (b_K (3 - m)).fst = (b_K 3).fst :=
            congrArg (fun d : (K.G.induce U').Dart ↦ d.fst.1) hEq
          dsimp only [b_K] at hfst
          rw [K.M.facePerm_fst, K.M.facePerm_fst] at hfst
          exact K.rot_pow_snd_ne hdx0_fst (i := 3 - m) (j := 3)
            (by omega) (by omega) (by omega) hfst
        omega
      -- Lift existing `fD x hx` (`x ∈ S`) into `K.G.induce U'`.
      have hfD_real : ∀ (x : X) (hx : x ∈ S) (e : (K.G.induce U).Dart),
          MS.SameFace (fD x hx) e → e.fst ≠ v₀ := by
        intro x hx e hsf
        have : Finite (K.G.induce U).Dart := MS.finite_dart
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite MS.facePerm (fD x hx) e).mp hsf
        have hlen4 := (hfD x hx).1
        have hmod : (MS.facePerm ^ (k % 4)) (fD x hx) = e := by
          have h1 : (MS.facePerm ^ (k % faceLen MS (fD x hx))) (fD x hx) =
              (MS.facePerm ^ k) (fD x hx) := facePerm_pow_mod_faceLen MS (fD x hx) k
          rw [hlen4] at h1; exact h1.trans hk
        obtain ⟨v, hv⟩ := (hfD x hx).2.1 (k % 4) (Nat.mod_lt k (by omega))
        rw [hmod] at hv
        intro hEq; rw [hEq] at hv; cases hv
      let liftU' (d : (K.G.induce U).Dart) (h1 : d.fst ≠ v₀) (h2 : d.snd ≠ v₀) :
          (K.G.induce U').Dart :=
        dEqU (dartLiftCompl v₀ d h1 h2)
      let fD' : ∀ x ∈ insert x₀ S, (K.G.induce U').Dart := fun x hx ↦
        if hEq : x = x₀ then b 3
        else
          have hxS : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hEq
          liftU' (fD x hxS) (hfD_real x hxS _ (MS.sameFace_refl _))
            (by rw [← MS.facePerm_fst]; exact hfD_real x hxS _ ⟨1, by simp⟩)
      have hM'_not_v0 : ∀ (d : (K.G.induce U').Dart),
          (∀ e : (K.G.induce U).Dart, MS.SameFace (dartInclCompl v₀ (dEqU.symm d)) e →
            e.fst ≠ v₀) →
          ∀ n : ℕ, dartInclCompl v₀ (dEqU.symm ((M'.facePerm ^ n) d)) =
            (MS.facePerm ^ n) (dartInclCompl v₀ (dEqU.symm d)) := by
        intro d hnonV n
        have hpow_iso : dEqU.symm ((M'.facePerm ^ n) d) =
            (M_del.facePerm ^ n) (dEqU.symm d) := by
          apply dEqU.injective
          rw [dEqU.apply_symm_apply, ← ofIso_pow_facePerm_dartEquiv isoU M_del,
            dEqU.apply_symm_apply]
        rw [hpow_iso]
        exact MS.deleteVertex_pow_facePerm_of_not_incident h2S hnonV n
      have hsf_M'_iff : ∀ (d₁ d₂ : (K.G.induce U').Dart),
          M'.SameFace d₁ d₂ ↔ M_del.SameFace (dEqU.symm d₁) (dEqU.symm d₂) := by
        intro d₁ d₂
        have : Finite (K.G.induce U').Dart := M'.finite_dart
        have : Finite ((K.G.induce U).induce ({v₀}ᶜ : Set U)).Dart := M_del.finite_dart
        change M'.facePerm.SameCycle d₁ d₂ ↔ M_del.facePerm.SameCycle (dEqU.symm d₁) (dEqU.symm d₂)
        rw [sameCycle_iff_exists_nat_pow_of_finite, sameCycle_iff_exists_nat_pow_of_finite]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k, dEqU.injective ?_⟩
          rw [dEqU.apply_symm_apply, ← ofIso_pow_facePerm_dartEquiv isoU M_del,
            dEqU.apply_symm_apply, hk]
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have := congrArg dEqU hk
          rwa [dEqU.apply_symm_apply, ← ofIso_pow_facePerm_dartEquiv isoU M_del,
            dEqU.apply_symm_apply] at this
      refine ⟨M', fD', ?_, ?_, ?_, ?_⟩
      · intro d hnoI n
        have hnoS : ∀ e : K.G.Dart,
            K.M.SameFace (dartIncl K.G U (dartInclCompl v₀ (dEqU.symm d))) e →
            e.fst ∉ Sum.inr '' (S : Set X) := fun e hsf hmem ↦
          hnoI e hsf (Set.image_mono (Finset.subset_insert x₀ S) hmem)
        have hnonV : ∀ e : (K.G.induce U).Dart,
            MS.SameFace (dartInclCompl v₀ (dEqU.symm d)) e → e.fst ≠ v₀ := by
          intro e hsf hEq
          have : Finite (K.G.induce U).Dart := MS.finite_dart
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite MS.facePerm _ e).mp hsf
          have hp := hpowS (dartInclCompl v₀ (dEqU.symm d)) hnoS k
          rw [hk] at hp
          have hsfK : K.M.SameFace (dartIncl K.G U' d) (dartIncl K.G U e) :=
            ⟨(k : ℤ), by rw [zpow_natCast]; exact hp.symm⟩
          exact hnoI (dartIncl K.G U e) hsfK ⟨x₀, Finset.mem_insert_self x₀ S,
            (congrArg Subtype.val hEq).symm⟩
        have h1 := congrArg (dartIncl K.G U) (hM'_not_v0 d hnonV n)
        exact h1.trans (hpowS (dartInclCompl v₀ (dEqU.symm d)) hnoS n)
      · intro x hx
        dsimp only [fD']; split_ifs with hEq
        · subst hEq
          refine ⟨hb3_len, ?_, ?_⟩
          · intro i hi4
            have hi_eq : (M'.facePerm ^ i) (b 3) = b (3 - i) := hb_pow i (by omega)
            have hfst_eq : ((M'.facePerm ^ i) (b 3)).fst.1 = (b_K (3 - i)).fst :=
              congrArg (fun d : (K.G.induce U').Dart ↦ d.fst.1) hi_eq
            change ∃ v : V, ((M'.facePerm ^ i) (b 3)).fst.1 = Sum.inl v
            rw [hfst_eq]
            obtain ⟨u, _, hu, _⟩ := hreal_dart (3 - i)
            exact ⟨u, hu⟩
          · intro d hd
            obtain ⟨k, hk4, hk⟩ := K.exists_rot_pow_lt_four (d := dx0) (d' := d) hdx0_fst hd
            refine ⟨3 - k, by omega, ?_, ?_⟩
            · have hk_eq : (M'.facePerm ^ (3 - k)) (b 3) = b k := by
                simpa [Nat.sub_sub_self (show k ≤ 3 by omega)] using hb_pow (3 - k) (by omega)
              have hfst_eq : ((M'.facePerm ^ (3 - k)) (b 3)).fst.1 = (b_K k).fst :=
                congrArg (fun d : (K.G.induce U').Dart ↦ d.fst.1) hk_eq
              change ((M'.facePerm ^ (3 - k)) (b 3)).fst.1 = d.snd
              rw [hfst_eq]; dsimp only [b_K]; rw [← hk]; exact K.M.facePerm_fst _
            · have hi2 : (3 - k + 2) % 4 ≤ 3 := by omega
              have hk2_eq : (M'.facePerm ^ ((3 - k + 2) % 4)) (b 3) =
                  b (3 - (3 - k + 2) % 4) := hb_pow _ hi2
              have hfst_eq : ((M'.facePerm ^ ((3 - k + 2) % 4)) (b 3)).fst.1 =
                  (b_K (3 - (3 - k + 2) % 4)).fst :=
                congrArg (fun d : (K.G.induce U').Dart ↦ d.fst.1) hk2_eq
              change ((M'.facePerm ^ ((3 - k + 2) % 4)) (b 3)).fst.1 = ((K.M.rot ^ 2) d).snd
              rw [hfst_eq]; dsimp only [b_K]
              rw [K.M.facePerm_fst, ← hk, ← Perm.mul_apply, ← pow_add]
              have hmod : (K.M.rot ^ ((2 + k) % 4)) dx0 = (K.M.rot ^ (2 + k)) dx0 := by
                have h :=
                  Function.iterate_mod_minimalPeriod_eq (f := K.M.rot) (x := dx0) (n := 2 + k)
                rwa [K.rot_minimalPeriod_eq_four hdx0_fst] at h
              have hidx : 3 - (3 - k + 2) % 4 = (2 + k) % 4 := by omega
              rw [hidx, hmod]
        · have hxS : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hEq
          let d0 := liftU' (fD x hxS) (hfD_real x hxS _ (MS.sameFace_refl _))
            (by rw [← MS.facePerm_fst]; exact hfD_real x hxS _ ⟨1, by simp⟩)
          have hd0_incl : dartInclCompl v₀ (dEqU.symm d0) = fD x hxS := by
            dsimp only [d0, liftU']; rw [dEqU.symm_apply_apply, dartInclCompl_dartLiftCompl]
          have hnonV : ∀ e : (K.G.induce U).Dart,
              MS.SameFace (dartInclCompl v₀ (dEqU.symm d0)) e → e.fst ≠ v₀ := by
            rw [hd0_incl]; exact hfD_real x hxS
          have hpow_d0 := hM'_not_v0 d0 hnonV
          have hlen4 : faceLen M' d0 = 4 := by
            have hper_iff : ∀ k : ℕ, Function.IsPeriodicPt M'.facePerm k d0 ↔
                Function.IsPeriodicPt MS.facePerm k (fD x hxS) := fun k ↦ by
              change (M'.facePerm ^ k) d0 = d0 ↔ (MS.facePerm ^ k) (fD x hxS) = fD x hxS
              constructor
              · intro h; have hp := hpow_d0 k; rw [h, hd0_incl] at hp; exact hp.symm
              · intro h; have hp := hpow_d0 k; rw [hd0_incl, h, ← hd0_incl] at hp
                exact dEqU.symm.injective (dartInclCompl_injective v₀ hp)
            have h4S := (hfD x hxS).1
            have hper4S : Function.IsPeriodicPt MS.facePerm 4 (fD x hxS) := by
              change (MS.facePerm ^ 4) (fD x hxS) = fD x hxS
              simpa [h4S] using facePerm_pow_faceLen MS (fD x hxS)
            apply le_antisymm
            · exact ((hper_iff 4).mpr hper4S).minimalPeriod_le (by omega)
            · have hperM : Function.IsPeriodicPt M'.facePerm (faceLen M' d0) d0 :=
                facePerm_pow_faceLen M' d0
              have := ((hper_iff _).mp hperM).minimalPeriod_le (faceLen_pos M' d0)
              change faceLen MS (fD x hxS) ≤ _ at this; omega
          refine ⟨hlen4, ?_, ?_⟩
          · intro i hi4
            have hfst : ((M'.facePerm ^ i) d0).fst.1 = ((MS.facePerm ^ i) (fD x hxS)).fst.1 := by
              have hp := hpow_d0 i; rw [hd0_incl] at hp
              exact congrArg (fun y : (K.G.induce U).Dart ↦ y.fst.1) hp
            change ∃ v : V, ((M'.facePerm ^ i) d0).fst.1 = Sum.inl v
            rw [hfst]; exact (hfD x hxS).2.1 i hi4
          · intro d hd
            obtain ⟨i, hi4, h1, h2⟩ := (hfD x hxS).2.2 d hd
            refine ⟨i, hi4, ?_, ?_⟩
            · have hp := hpow_d0 i; rw [hd0_incl] at hp
              exact (congrArg (fun y : (K.G.induce U).Dart ↦ y.fst.1) hp).trans h1
            · have hp := hpow_d0 ((i + 2) % 4); rw [hd0_incl] at hp
              exact (congrArg (fun y : (K.G.induce U).Dart ↦ y.fst.1) hp).trans h2
      · intro x₁ h₁ x₂ h₂ hsf
        have hv0_on : MS.SameFace (dartInclCompl v₀ (dEqU.symm (b 3)))
            (MS.facePerm (MS.facePerm (dartInclCompl v₀ (dEqU.symm (b 3))))) :=
          ⟨2, by rw [zpow_two, Perm.mul_apply]⟩
        have hv0_fst :
            (MS.facePerm (MS.facePerm (dartInclCompl v₀ (dEqU.symm (b 3))))).fst = v₀ := by
          apply Subtype.ext
          change (dartIncl K.G U
            (MS.facePerm (MS.facePerm (dartInclCompl v₀ (dEqU.symm (b 3)))))).fst = Sum.inr x₀
          rw [(hMS_b 3).2.2]
          exact hfst_i 3
        dsimp only [fD'] at hsf
        by_cases e1 : x₁ = x₀ <;> by_cases e2 : x₂ = x₀
        · exact e1.trans e2.symm
        · exfalso
          simp only [e1, e2, ↓reduceDIte] at hsf
          have hx₂S : x₂ ∈ S := (Finset.mem_insert.mp h₂).resolve_left e2
          let d₂ := liftU' (fD x₂ hx₂S) (hfD_real x₂ hx₂S _ (MS.sameFace_refl _))
            (by rw [← MS.facePerm_fst]; exact hfD_real x₂ hx₂S _ ⟨1, by simp⟩)
          have hd2_incl : dartInclCompl v₀ (dEqU.symm d₂) = fD x₂ hx₂S := by
            dsimp only [d₂, liftU']; rw [dEqU.symm_apply_apply, dartInclCompl_dartLiftCompl]
          have hsf_del := (hsf_M'_iff (b 3) d₂).mp hsf
          have hsf_S := (MS.deleteVertex_sameFace_of_not_incident h2S (d₁ := dEqU.symm d₂)
            (d₂ := dEqU.symm (b 3)) (by rw [hd2_incl]; exact hfD_real x₂ hx₂S)).mp hsf_del.symm
          rw [hd2_incl] at hsf_S
          exact hfD_real x₂ hx₂S _ (MS.sameFace_trans hsf_S hv0_on) hv0_fst
        · exfalso
          simp only [e1, e2, ↓reduceDIte] at hsf
          have hx₁S : x₁ ∈ S := (Finset.mem_insert.mp h₁).resolve_left e1
          let d₁ := liftU' (fD x₁ hx₁S) (hfD_real x₁ hx₁S _ (MS.sameFace_refl _))
            (by rw [← MS.facePerm_fst]; exact hfD_real x₁ hx₁S _ ⟨1, by simp⟩)
          have hd1_incl : dartInclCompl v₀ (dEqU.symm d₁) = fD x₁ hx₁S := by
            dsimp only [d₁, liftU']; rw [dEqU.symm_apply_apply, dartInclCompl_dartLiftCompl]
          have hsf_del := (hsf_M'_iff d₁ (b 3)).mp hsf
          have hsf_S := (MS.deleteVertex_sameFace_of_not_incident h2S (d₁ := dEqU.symm d₁)
            (d₂ := dEqU.symm (b 3)) (by rw [hd1_incl]; exact hfD_real x₁ hx₁S)).mp hsf_del
          rw [hd1_incl] at hsf_S
          exact hfD_real x₁ hx₁S _ (MS.sameFace_trans hsf_S hv0_on) hv0_fst
        · simp only [e1, e2, ↓reduceDIte] at hsf
          have hx₁S : x₁ ∈ S := (Finset.mem_insert.mp h₁).resolve_left e1
          have hx₂S : x₂ ∈ S := (Finset.mem_insert.mp h₂).resolve_left e2
          let d₁ := liftU' (fD x₁ hx₁S) (hfD_real x₁ hx₁S _ (MS.sameFace_refl _))
            (by rw [← MS.facePerm_fst]; exact hfD_real x₁ hx₁S _ ⟨1, by simp⟩)
          let d₂ := liftU' (fD x₂ hx₂S) (hfD_real x₂ hx₂S _ (MS.sameFace_refl _))
            (by rw [← MS.facePerm_fst]; exact hfD_real x₂ hx₂S _ ⟨1, by simp⟩)
          have hd1_incl : dartInclCompl v₀ (dEqU.symm d₁) = fD x₁ hx₁S := by
            dsimp only [d₁, liftU']; rw [dEqU.symm_apply_apply, dartInclCompl_dartLiftCompl]
          have hd2_incl : dartInclCompl v₀ (dEqU.symm d₂) = fD x₂ hx₂S := by
            dsimp only [d₂, liftU']; rw [dEqU.symm_apply_apply, dartInclCompl_dartLiftCompl]
          have hsf_del := (hsf_M'_iff d₁ d₂).mp hsf
          have hsf_S := (MS.deleteVertex_sameFace_of_not_incident h2S (d₁ := dEqU.symm d₁)
            (d₂ := dEqU.symm d₂) (by rw [hd1_incl]; exact hfD_real x₁ hx₁S)).mp hsf_del
          rw [hd1_incl, hd2_incl] at hsf_S
          exact hfD_inj x₁ hx₁S x₂ hx₂S hsf_S
      · intro d
        let dS : (K.G.induce U).Dart := dartInclCompl v₀ (dEqU.symm d)
        rcases hdartsS dS with hnoS | ⟨x, hxS, hsfS⟩
        · by_cases hvis : ∃ e : K.G.Dart, K.M.SameFace (dartIncl K.G U' d) e ∧ e.fst = Sum.inr x₀
          · right
            obtain ⟨e, hsfK, he_fst⟩ := hvis
            obtain ⟨k, hk4, hk⟩ := K.exists_rot_pow_lt_four (d := dx0) (d' := e) hdx0_fst he_fst
            have hsf_k : K.M.SameFace ((K.M.rot ^ k) dx0) (dartIncl K.G U' d) :=
              K.M.sameFace_symm (hk ▸ hsfK)
            obtain ⟨r, hr3, hr⟩ := (sameFace_iff_exists_pow_lt K.M).mp hsf_k
            rw [hall3] at hr3
            have hfst_k : ((K.M.rot ^ k) dx0).fst = Sum.inr x₀ := by rw [hk]; exact he_fst
            have hr_eq1 : r = 1 := by
              by_cases hr0 : r = 0
              · subst hr0; rw [pow_zero, Perm.one_apply] at hr
                have h := congrArg (fun y : K.G.Dart ↦ y.fst) hr; rw [hfst_k] at h
                exact (d.fst.2 ⟨x₀, Finset.mem_insert_self x₀ S, h⟩).elim
              · by_cases hr2 : r = 2
                · subst hr2
                  have hper3 : (K.M.facePerm ^ 3) ((K.M.rot ^ k) dx0) = (K.M.rot ^ k) dx0 := by
                    simpa [hall3] using facePerm_pow_faceLen K.M ((K.M.rot ^ k) dx0)
                  have hsnd : (dartIncl K.G U' d).snd = Sum.inr x₀ := by
                    rw [← K.M.facePerm_fst, ← hr, ← Perm.mul_apply, ← pow_succ', hper3, hfst_k]
                  exact (d.snd.2 ⟨x₀, Finset.mem_insert_self x₀ S, hsnd.symm⟩).elim
                · omega
            subst hr_eq1; rw [pow_one] at hr
            have hd_eq_bk : d = b k := by
              apply Dart.ext; apply Prod.ext <;> apply Subtype.ext
              · exact (congrArg (fun y : K.G.Dart ↦ y.fst) hr).symm
              · exact (congrArg (fun y : K.G.Dart ↦ y.snd) hr).symm
            refine ⟨x₀, Finset.mem_insert_self x₀ S, ?_⟩
            dsimp only [fD']; simp only [↓reduceDIte, hd_eq_bk]
            exact M'.sameFace_symm ⟨((3 - k : ℕ) : ℤ), by
              rw [zpow_natCast, hb_pow (3 - k) (by omega), Nat.sub_sub_self (by omega)]⟩
          · left
            intro e hsfK ⟨y, hyI, hey⟩
            rcases Finset.mem_insert.mp hyI with rfl | hyS
            · exact hvis ⟨e, hsfK, hey.symm⟩
            · exact hnoS e hsfK ⟨y, hyS, hey⟩
        · right
          have hx_ne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hxS)
          refine ⟨x, Finset.mem_insert_of_mem hxS, ?_⟩
          dsimp only [fD']; simp only [hx_ne, ↓reduceDIte]
          let dx := liftU' (fD x hxS) (hfD_real x hxS _ (MS.sameFace_refl _))
            (by rw [← MS.facePerm_fst]; exact hfD_real x hxS _ ⟨1, by simp⟩)
          have hdx_incl : dartInclCompl v₀ (dEqU.symm dx) = fD x hxS := by
            dsimp only [dx, liftU']; rw [dEqU.symm_apply_apply, dartInclCompl_dartLiftCompl]
          have hsf_del := (MS.deleteVertex_sameFace_of_not_incident h2S (d₁ := dEqU.symm dx)
            (d₂ := dEqU.symm d) (by rw [hdx_incl]; exact hfD_real x hxS)).mpr
            (by rw [hdx_incl]; exact hsfS.symm)
          exact M'.sameFace_symm ((hsf_M'_iff dx d).mpr hsf_del)
  -- Instantiate `hdel_finset` at `S = Finset.univ` and transport to `H`.
  obtain ⟨M_univ, fD_univ, hpow_u, hfD_u, hfD_inj_u, hdarts_u⟩ := hdel_finset Finset.univ
  let U_all : Set (V ⊕ X) := (Sum.inr '' ((Finset.univ : Finset X) : Set X))ᶜ
  let H : SimpleGraph V := K.G.comap Sum.inl
  let eV : U_all ≃ V :=
    { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | Sum.inl v, _ => v
        | Sum.inr x, hz => (hz ⟨x, Finset.mem_univ x, rfl⟩).elim
      invFun := fun v ↦ ⟨Sum.inl v, fun ⟨_, _, h⟩ ↦ by cases h⟩
      left_inv := by
        rintro ⟨v | x, hz⟩
        · rfl
        · exact (hz ⟨x, Finset.mem_univ x, rfl⟩).elim
      right_inv := fun _ ↦ rfl }
  let isoH : K.G.induce U_all ≃g H :=
    { toEquiv := eV
      map_rel_iff' := by
        rintro ⟨a | x, ha⟩ ⟨b | y, hb⟩
        · rfl
        · exact (hb ⟨y, Finset.mem_univ y, rfl⟩).elim
        · exact (ha ⟨x, Finset.mem_univ x, rfl⟩).elim
        · exact (ha ⟨x, Finset.mem_univ x, rfl⟩).elim }
  let M_star : PlanarMap H := M_univ.ofIso isoH
  let dEqH := PlanarMap.dartEquivOfIso isoH
  have h2H : H.IsVertexConnected 2 :=
    isoH.isVertexConnected_iff.mpr (h2_compl ((Finset.univ : Finset X) : Set X))
  have hpow_isoH : ∀ (d : (K.G.induce U_all).Dart) (n : ℕ),
      (M_star.facePerm ^ n) (dEqH d) = dEqH ((M_univ.facePerm ^ n) d) :=
    fun d n ↦ ofIso_pow_facePerm_dartEquiv isoH M_univ d n
  have hfaceLen_isoH : ∀ d : (K.G.induce U_all).Dart,
      faceLen M_star (dEqH d) = faceLen M_univ d :=
    fun d ↦ ofIso_faceLen isoH M_univ d
  let faceDart (x : X) : H.Dart := dEqH (fD_univ x (Finset.mem_univ x))
  have hfaceLen_3_of_noX : ∀ d : (K.G.induce U_all).Dart,
      (∀ e : K.G.Dart, K.M.SameFace (dartIncl K.G U_all d) e →
        e.fst ∉ Sum.inr '' ((Finset.univ : Finset X) : Set X)) →
      faceLen M_univ d = 3 := fun d hno ↦ by
    have hp := hpow_u d hno
    have hper3 : Function.IsPeriodicPt M_univ.facePerm 3 d := by
      change (M_univ.facePerm ^ 3) d = d
      have h1 := hp 3
      rw [show (K.M.facePerm ^ 3) (dartIncl K.G U_all d) = dartIncl K.G U_all d by
        simpa [hall3] using facePerm_pow_faceLen K.M (dartIncl K.G U_all d)] at h1
      exact dartIncl_injective K.G U_all h1
    have hle3 : faceLen M_univ d ≤ 3 := hper3.minimalPeriod_le (by omega)
    have hge3 := three_le_faceLen (h2_compl ((Finset.univ : Finset X) : Set X)) M_univ d
    omega
  have heV_inl : ∀ z : U_all, Sum.inl (eV z) = z.1 := by
    rintro ⟨v | x, hz⟩
    · rfl
    · exact (hz ⟨x, Finset.mem_univ x, rfl⟩).elim
  refine ⟨M_star, faceDart, h2H, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    let dU := dEqH.symm d
    have hd_eq : d = dEqH dU := (dEqH.apply_symm_apply d).symm
    rw [hd_eq, hfaceLen_isoH]
    rcases hdarts_u dU with hno | ⟨x, hx, hsf⟩
    · exact Or.inl (hfaceLen_3_of_noX dU hno)
    · right; rw [faceLen_of_sameFace M_univ hsf, (hfD_u x hx).1]
  · intro x; exact (hfaceLen_isoH _).trans (hfD_u x (Finset.mem_univ x)).1
  · intro x₁ x₂ hsf
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite M_star.facePerm _ _).mp hsf
    rw [hpow_isoH] at hk
    have heq : (M_univ.facePerm ^ k) (fD_univ x₁ (Finset.mem_univ x₁)) =
        fD_univ x₂ (Finset.mem_univ x₂) := dEqH.injective hk
    exact hfD_inj_u x₁ (Finset.mem_univ x₁) x₂ (Finset.mem_univ x₂) ⟨(k : ℤ), by simpa using heq⟩
  · intro d h4
    let dU := dEqH.symm d
    have hd_eq : d = dEqH dU := (dEqH.apply_symm_apply d).symm
    rcases hdarts_u dU with hno | ⟨x, hx, hsf⟩
    · exfalso; rw [hd_eq, hfaceLen_isoH, hfaceLen_3_of_noX dU hno] at h4; omega
    · refine ⟨x, ?_⟩
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite M_univ.facePerm _ _).mp hsf
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast, hd_eq, hpow_isoH, hk]
  · intro x d hd
    obtain ⟨i, hi4, h1, h2⟩ := (hfD_u x (Finset.mem_univ x)).2.2 d hd
    refine ⟨i, hi4, ?_, ?_⟩
    · rw [hpow_isoH]; exact (heV_inl _).trans h1
    · rw [hpow_isoH]; exact (heV_inl _).trans h2

/-- **Bekos's Lemma 7 (`arXiv:2410.12083`, Section 3)**: given a `3`-vertex-connected clean
`OnePlanarMap V X` (all crossing faces have length `3` and no crossed edge is duplicated uncrossed
or at another crossing), stellating all faces of length `≥ 4` and deleting `X` yields a
`3`-vertex-connected planar map `M*` on `V' ⊇ V` whose faces all have length `3` or `4`, with an
exact bijection between `X` and the `4`-faces of `M*` matching each crossing's opposite pairs. -/
theorem bekos_lemma7_delete_crossings [Finite V] [Finite X]
    (K : OnePlanarMap V X) (h3 : K.G.IsVertexConnected 3)
    (hkite3 : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x → faceLen K.M d = 3)
    (hnodup_unc : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
      ¬ K.G.Adj d.snd ((K.M.rot ^ 2) d).snd)
    (hnodup_cross : ∀ (x₁ x₂ : X) (d₁ d₂ : K.G.Dart),
      d₁.fst = Sum.inr x₁ → d₂.fst = Sum.inr x₂ →
      s(d₁.snd, ((K.M.rot ^ 2) d₁).snd) = s(d₂.snd, ((K.M.rot ^ 2) d₂).snd) → x₁ = x₂) :
    ∃ (V' : Type u) (_ : Finite V') (ι : V → V') (H : SimpleGraph V')
      (M_star : PlanarMap H) (faceDart : X → H.Dart),
      Function.Injective ι ∧
      H.IsVertexConnected 3 ∧
      (∀ u v : V, H.Adj (ι u) (ι v) ↔ K.G.Adj (Sum.inl u) (Sum.inl v)) ∧
      (∀ d : H.Dart, faceLen M_star d = 3 ∨ faceLen M_star d = 4) ∧
      (∀ x : X, faceLen M_star (faceDart x) = 4) ∧
      (∀ x₁ x₂ : X, M_star.SameFace (faceDart x₁) (faceDart x₂) → x₁ = x₂) ∧
      (∀ d : H.Dart, faceLen M_star d = 4 → ∃ x : X, M_star.SameFace d (faceDart x)) ∧
      (∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
        ∀ u v : V, d.snd = Sum.inl u → ((K.M.rot ^ 2) d).snd = Sum.inl v →
        ∃ i < 4, ((M_star.facePerm ^ i) (faceDart x)).fst = ι u ∧
          ((M_star.facePerm ^ ((i + 2) % 4)) (faceDart x)).fst = ι v) := by
  classical
  -- Step 1: stellate all faces of length `≥ 4` to obtain triangulated 3-connected `K'`.
  obtain ⟨V', hfinV', ι, K', hι_inj, h3', hsub', hadj_x', hrot', hall3'⟩ :=
    stellate_all_long_faces K h3 hkite3
  let _ := Fintype.ofFinite V'
  let _ := Fintype.ofFinite X
  -- Helper: relate `K'.M.rot ^ 2` at `Sum.inr x` back to `K.M.rot ^ 2` at `Sum.inr x`!
  have hrot_lift : ∀ (x : X) (d : K.G.Dart) (hd : d.fst = Sum.inr x) (u v : V),
      d.snd = Sum.inl u → ((K.M.rot ^ 2) d).snd = Sum.inl v →
      ∃ d' : K'.G.Dart, d'.fst = Sum.inr x ∧ d'.snd = Sum.inl (ι u) ∧
        ((K'.M.rot ^ 2) d').snd = Sum.inl (ι v) := by
    intro x d hd u v hu hv
    obtain ⟨d1', hd1'_fst, hd1'_snd, hd1'_rot⟩ := hrot' x d hd
    obtain ⟨w, hw⟩ := K.snd_isLeft (d := K.M.rot d) (by rw [K.M.rot_fst, hd])
    obtain ⟨d2', hd2'_fst, hd2'_snd, hd2'_rot⟩ := hrot' x (K.M.rot d) (by rw [K.M.rot_fst, hd])
    have hd2'_eq : d2' = K'.M.rot d1' := by
      ext
      · exact hd2'_fst.trans (by rw [K'.M.rot_fst, hd1'_fst])
      · exact (hd2'_snd w hw).trans (hd1'_rot w hw).symm
    refine ⟨d1', hd1'_fst, hd1'_snd u hu, ?_⟩
    rw [pow_two, Perm.mul_apply, ← hd2'_eq]
    exact hd2'_rot v (by simpa [pow_two, Perm.mul_apply] using hv)
  -- Transfer `hnodup_unc` and `hnodup_cross` to `K'`!
  have hnodup_unc' : ∀ (x : X) (d' : K'.G.Dart), d'.fst = Sum.inr x →
      ¬ K'.G.Adj d'.snd ((K'.M.rot ^ 2) d').snd := by
    intro x d' hd'
    obtain ⟨w, hw⟩ := K'.snd_isLeft hd'
    obtain ⟨u, rfl, hu⟩ := (hadj_x' x w).mp (hd' ▸ hw ▸ d'.adj)
    let d : K.G.Dart := ⟨(Sum.inr x, Sum.inl u), hu⟩
    obtain ⟨v, hv⟩ := K.snd_isLeft (d := (K.M.rot ^ 2) d)
      (by rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst])
    obtain ⟨d1', hd1'_fst, hd1'_snd, hd1'_rot2⟩ := hrot_lift x d rfl u v rfl hv
    have hd'_eq : d' = d1' := by
      ext
      · exact hd'.trans hd1'_fst.symm
      · exact hw.trans hd1'_snd.symm
    rw [hd'_eq, hd1'_snd, hd1'_rot2, hsub']
    have hnot := hnodup_unc x d rfl; simpa [d, hv] using hnot
  have hnodup_cross' : ∀ (x₁ x₂ : X) (d₁' d₂' : K'.G.Dart),
      d₁'.fst = Sum.inr x₁ → d₂'.fst = Sum.inr x₂ →
      s(d₁'.snd, ((K'.M.rot ^ 2) d₁').snd) = s(d₂'.snd, ((K'.M.rot ^ 2) d₂').snd) → x₁ = x₂ := by
    intro x₁ x₂ d₁' d₂' h1 h2 hEq
    obtain ⟨w₁, hw₁⟩ := K'.snd_isLeft h1
    obtain ⟨u₁, rfl, hu₁⟩ := (hadj_x' x₁ w₁).mp (h1 ▸ hw₁ ▸ d₁'.adj)
    obtain ⟨w₂, hw₂⟩ := K'.snd_isLeft h2
    obtain ⟨u₂, rfl, hu₂⟩ := (hadj_x' x₂ w₂).mp (h2 ▸ hw₂ ▸ d₂'.adj)
    let d₁ : K.G.Dart := ⟨(Sum.inr x₁, Sum.inl u₁), hu₁⟩
    let d₂ : K.G.Dart := ⟨(Sum.inr x₂, Sum.inl u₂), hu₂⟩
    obtain ⟨v₁, hv₁⟩ := K.snd_isLeft (d := (K.M.rot ^ 2) d₁)
      (by rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst])
    obtain ⟨v₂, hv₂⟩ := K.snd_isLeft (d := (K.M.rot ^ 2) d₂)
      (by rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst])
    obtain ⟨e₁', he₁_f, he₁_s, he₁_r⟩ := hrot_lift x₁ d₁ rfl u₁ v₁ rfl hv₁
    obtain ⟨e₂', he₂_f, he₂_s, he₂_r⟩ := hrot_lift x₂ d₂ rfl u₂ v₂ rfl hv₂
    have hEq1 : d₁' = e₁' :=
      Dart.ext _ _ (Prod.ext (h1.trans he₁_f.symm) (hw₁.trans he₁_s.symm))
    have hEq2 : d₂' = e₂' :=
      Dart.ext _ _ (Prod.ext (h2.trans he₂_f.symm) (hw₂.trans he₂_s.symm))
    rw [hEq1, hEq2, he₁_s, he₁_r, he₂_s, he₂_r] at hEq
    apply hnodup_cross x₁ x₂ d₁ d₂ rfl rfl
    rw [hv₁, hv₂]; dsimp only [d₁, d₂]
    rcases Sym2.eq_iff.mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hι_inj (Sum.inl.inj ha), hι_inj (Sum.inl.inj hb)]
    · rw [hι_inj (Sum.inl.inj ha), hι_inj (Sum.inl.inj hb), Sym2.eq_swap]
  -- Step 2: delete all crossings `X` from `K'`!
  obtain ⟨M_star, faceDart, h2H, hlen34, hfD_4, hfD_inj, h4_ex, hfD_match⟩ :=
    delete_all_crossings_map K' h3' hall3'
  let H : SimpleGraph V' := K'.G.comap Sum.inl
  -- Step 3: Prove **Bekos's Lemma 7** (`H.IsVertexConnected 3`)!
  have h3H : H.IsVertexConnected 3 := by
    by_contra hnot3
    have hcard4 : 4 ≤ Fintype.card V' := by
      by_cases hXe : IsEmpty X
      · have h4 := h3'.add_one_le_natCard
        have hX0 : Fintype.card X = 0 := @Fintype.card_eq_zero X _ hXe
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, hX0] at h4; omega
      · rw [not_isEmpty_iff] at hXe; obtain ⟨x⟩ := hXe
        have hsub : K'.G.neighborSet (Sum.inr x) ⊆ Sum.inl '' (Set.univ : Set V') := by
          intro z hz; cases z with
          | inl v => exact ⟨v, Set.mem_univ v, rfl⟩
          | inr y => exact (K'.no_xx x y hz).elim
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [K'.deg4 x, Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_univ, Nat.card_eq_fintype_card] at hle
        exact hle
    rw [isVertexConnected_iff] at hnot3; push Not at hnot3
    have hcard_enat : (3 : ENat) + 1 ≤ ENat.card V' := by
      rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard4
    obtain ⟨s, hs_lt, hdisc⟩ := hnot3 hcard_enat
    have hs_ge2 : (2 : ENat) ≤ s.encard := by
      by_contra hlt2; push Not at hlt2
      exact hdisc ((isVertexConnected_iff.mp h2H).2 hlt2)
    have hs_eq2 : s.encard = 2 := by
      have hfin := Set.toFinite s
      rw [← hfin.cast_ncard_eq] at hs_lt hs_ge2 ⊢
      have h1 : s.ncard < 3 := by exact_mod_cast hs_lt
      have h2' : 2 ≤ s.ncard := by exact_mod_cast hs_ge2
      exact_mod_cast (show s.ncard = 2 by omega)
    obtain ⟨u, v, huv_ne, rfl⟩ := Set.encard_eq_two.mp hs_eq2
    -- Split `V' \ {u, v}` into nonempty `A` and `B` with NO `H`-edge between `A` and `B`!
    have hne_c : ({u, v}ᶜ : Set V').Nonempty := by
      have hlt : ({u, v} : Set V').ncard < (Set.univ : Set V').ncard := by
        rw [Set.ncard_pair huv_ne, Set.ncard_univ, Nat.card_eq_fintype_card]; omega
      have hss : ({u, v} : Set V') ⊂ Set.univ :=
        Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ by
          rw [hEq] at hlt; exact lt_irrefl _ hlt⟩
      obtain ⟨z, _, hz⟩ := Set.exists_of_ssubset hss; exact ⟨z, hz⟩
    obtain ⟨a₀, ha₀⟩ := hne_c
    let H_uv := H.induce ({u, v}ᶜ : Set V')
    let A : Set V' := {z | ∃ hz : z ∈ ({u, v}ᶜ : Set V'), H_uv.Reachable ⟨a₀, ha₀⟩ ⟨z, hz⟩}
    let B : Set V' := {z | z ∈ ({u, v}ᶜ : Set V') ∧ z ∉ A}
    have hAne : A.Nonempty := ⟨a₀, ha₀, Reachable.refl _⟩
    have hBne : B.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hdisc; intro x y
      have hx : x.1 ∈ A := by
        by_contra hnx; exact Set.eq_empty_iff_forall_notMem.mp hemp x.1 ⟨x.2, hnx⟩
      have hy : y.1 ∈ A := by
        by_contra hny; exact Set.eq_empty_iff_forall_notMem.mp hemp y.1 ⟨y.2, hny⟩
      exact hx.choose_spec.symm.trans hy.choose_spec
    have hno_AB : ∀ ⦃x y : V'⦄, x ∈ A → y ∈ B → ¬ H.Adj x y := fun x y hx hy hadj ↦
      hy.2 ⟨hy.1, hx.choose_spec.trans (Adj.reachable hadj)⟩
    -- Claim 1: Some crossing `x₀ : X` has opposite vertices `{u, v}`, so `¬ H.Adj u v`!
    have hnot_uv : ¬ H.Adj u v := by
      -- Since `K'.G` is 3-connected, `K'.G - {inl u, inl v}` is connected!
      let S_uv : Set (V' ⊕ X) := {Sum.inl u, Sum.inl v}
      have hG_uv_conn : (K'.G.induce S_uvᶜ).Preconnected := by
        apply (isVertexConnected_iff.mp h3').2
        rw [← (Set.toFinite S_uv).cast_ncard_eq, Set.ncard_pair (fun h ↦ huv_ne (Sum.inl.inj h))]
        exact_mod_cast (show (2 : ℕ) < 3 by omega)
      obtain ⟨a₁, ha₁A⟩ := hAne; obtain ⟨b₁, hb₁B⟩ := hBne
      have ha₁S : Sum.inl a₁ ∈ S_uvᶜ := by
        rintro (h | h)
        · exact ha₁A.choose (Or.inl (Sum.inl.inj h))
        · exact ha₁A.choose (Or.inr (Sum.inl.inj h))
      have hb₁S : Sum.inl b₁ ∈ S_uvᶜ := by
        rintro (h | h)
        · exact hb₁B.1 (Or.inl (Sum.inl.inj h))
        · exact hb₁B.1 (Or.inr (Sum.inl.inj h))
      obtain ⟨p⟩ := hG_uv_conn ⟨Sum.inl a₁, ha₁S⟩ ⟨Sum.inl b₁, hb₁S⟩
      -- Find a crossing `x : X` on `p` with one neighbor in `A` and one neighbor in `B`.
      have hex_bridge_len : ∀ (L : ℕ) {w₁ w₂ : ↑S_uvᶜ} (q : (K'.G.induce S_uvᶜ).Walk w₁ w₂),
          q.length ≤ L → (∃ a ∈ A, w₁.1 = Sum.inl a) → (∃ b ∈ B, w₂.1 = Sum.inl b) →
          ∃ x : X, ∃ a ∈ A, ∃ b ∈ B,
            K'.G.Adj (Sum.inr x) (Sum.inl a) ∧ K'.G.Adj (Sum.inr x) (Sum.inl b) := by
        intro L
        induction L with
        | zero =>
          intro w₁ w₂ q hq0 ha hb
          cases q with
          | nil =>
            rcases ha with ⟨a, haA, h1⟩; rcases hb with ⟨b, hbB, h2⟩
            exact (hbB.2 ((Sum.inl.inj (h1.symm.trans h2)) ▸ haA)).elim
          | cons _ _ => simp at hq0
        | succ L ihL =>
          intro w₁ w₂ q hqL ha hb
          cases q with
          | nil =>
            rcases ha with ⟨a, haA, h1⟩; rcases hb with ⟨b, hbB, h2⟩
            exact (hbB.2 ((Sum.inl.inj (h1.symm.trans h2)) ▸ haA)).elim
          | @cons p₁ p₂ p₃ hp12 tail =>
            rcases ha with ⟨a, haA, hp1⟩
            cases hp2 : p₂.1 with
            | inl z =>
              have hz_c : z ∈ ({u, v}ᶜ : Set V') := by
                rintro (rfl | rfl)
                · exact p₂.2 (hp2 ▸ Or.inl rfl)
                · exact p₂.2 (hp2 ▸ Or.inr rfl)
              have hzA : z ∈ A := ⟨hz_c, haA.choose_spec.trans
                (Adj.reachable (show H_uv.Adj ⟨a, haA.choose⟩ ⟨z, hz_c⟩ from by
                  change K'.G.Adj (Sum.inl a) (Sum.inl z)
                  rw [← hp1, ← hp2]; exact hp12))⟩
              exact ihL tail (by simp at hqL; omega) ⟨z, hzA, hp2⟩ hb
            | inr x =>
              cases tail with
              | nil => rcases hb with ⟨_, _, hEq⟩; rw [hp2] at hEq; cases hEq
              | @cons _ p₄ _ hp24 tail' =>
                cases hp4 : p₄.1 with
                | inr y => exact (K'.no_xx x y (hp2 ▸ hp4 ▸ hp24)).elim
                | inl z =>
                  have hz_c : z ∈ ({u, v}ᶜ : Set V') := by
                    rintro (rfl | rfl)
                    · exact p₄.2 (hp4 ▸ Or.inl rfl)
                    · exact p₄.2 (hp4 ▸ Or.inr rfl)
                  by_cases hzA : z ∈ A
                  · exact ihL tail' (by simp at hqL; omega) ⟨z, hzA, hp4⟩ hb
                  · exact ⟨x, a, haA, z, ⟨hz_c, hzA⟩, hp2 ▸ hp1 ▸ hp12.symm, hp2 ▸ hp4 ▸ hp24⟩
      obtain ⟨x₀, a, haA, b, hbB, hxa, hxb⟩ :=
        hex_bridge_len p.length p le_rfl ⟨a₁, ha₁A, rfl⟩ ⟨b₁, hb₁B, rfl⟩
      -- Look at `x₀`'s 4-face in `M_star`: `a ∈ A` and `b ∈ B` must be opposite, so the other two
      -- opposite vertices are `{u, v}` (since both are adjacent in `H` to `a ∈ A` and `b ∈ B`)!
      let da : K'.G.Dart := ⟨(Sum.inr x₀, Sum.inl a), hxa⟩
      let db : K'.G.Dart := ⟨(Sum.inr x₀, Sum.inl b), hxb⟩
      obtain ⟨ia, hia4, hia, hia2⟩ := hfD_match x₀ da rfl
      obtain ⟨ib, hib4, hib, _⟩ := hfD_match x₀ db rfl
      -- Consecutive vertices on `faceDart x₀` are adjacent in `H`!
      have hface_adj : ∀ j : ℕ, H.Adj ((M_star.facePerm ^ j) (faceDart x₀)).fst
          ((M_star.facePerm ^ ((j + 1) % 4)) (faceDart x₀)).fst := fun j ↦ by
        have h1 : ((M_star.facePerm ^ (j + 1)) (faceDart x₀)).fst =
            ((M_star.facePerm ^ j) (faceDart x₀)).snd := facePerm_pow_fst_succ M_star _ j
        have hmod : (M_star.facePerm ^ ((j + 1) % 4)) (faceDart x₀) =
            (M_star.facePerm ^ (j + 1)) (faceDart x₀) := by
          have := facePerm_pow_mod_faceLen M_star (faceDart x₀) (j + 1)
          rwa [hfD_4 x₀] at this
        rw [hmod, h1]; exact ((M_star.facePerm ^ j) (faceDart x₀)).adj
      have hia_ne_ib : ia ≠ ib := fun h ↦ by
        subst h; exact hbB.2 ((Sum.inl.inj (hia.symm.trans hib)) ▸ haA)
      have hab_opp : ib = (ia + 2) % 4 := by
        by_contra hne
        have hcases : ib = (ia + 1) % 4 ∨ ia = (ib + 1) % 4 := by omega
        rcases hcases with rfl | rfl
        · have hadj := hface_adj ia
          rw [Sum.inl.inj hia, Sum.inl.inj hib] at hadj
          exact hno_AB haA hbB hadj
        · have hadj := hface_adj ib
          rw [Sum.inl.inj hia, Sum.inl.inj hib] at hadj
          exact hno_AB haA hbB hadj.symm
      -- Thus the two neighbors `v₁ := vertex (ia + 1) % 4` and `v₃ := vertex (ia + 3) % 4` are
      -- adjacent to BOTH `a ∈ A` and `b ∈ B`, hence `{v₁, v₃} = {u, v}`!
      let w1 := ((M_star.facePerm ^ ((ia + 1) % 4)) (faceDart x₀)).fst
      let w3 := ((M_star.facePerm ^ ((ia + 3) % 4)) (faceDart x₀)).fst
      have hw1_uv : w1 = u ∨ w1 = v := by
        have h1a : H.Adj a w1 := by
          have := hface_adj ia; rwa [Sum.inl.inj hia] at this
        have h1b : H.Adj w1 b := by
          have := hface_adj ((ia + 1) % 4)
          have hidx : ((ia + 1) % 4 + 1) % 4 = ib := by omega
          rw [hidx, Sum.inl.inj hib] at this; exact this
        by_contra hnot
        have h1c : w1 ∈ ({u, v}ᶜ : Set V') := fun h ↦ hnot h
        have h1A : w1 ∈ A := ⟨h1c, haA.choose_spec.trans
          (Adj.reachable (show H_uv.Adj ⟨a, haA.choose⟩ ⟨w1, h1c⟩ from h1a))⟩
        exact hno_AB h1A hbB h1b
      have hw3_uv : w3 = u ∨ w3 = v := by
        have h3a : H.Adj w3 a := by
          have := hface_adj ((ia + 3) % 4)
          have hidx : ((ia + 3) % 4 + 1) % 4 = ia := by omega
          rw [hidx, Sum.inl.inj hia] at this; exact this
        have h3b : H.Adj b w3 := by
          have := hface_adj ib
          have hidx : (ib + 1) % 4 = (ia + 3) % 4 := by omega
          rw [hidx, Sum.inl.inj hib] at this; exact this
        by_contra hnot
        have h3c : w3 ∈ ({u, v}ᶜ : Set V') := fun h ↦ hnot h
        have h3A : w3 ∈ A := ⟨h3c, haA.choose_spec.trans
          (Adj.reachable (show H_uv.Adj ⟨a, haA.choose⟩ ⟨w3, h3c⟩ from h3a.symm))⟩
        exact hno_AB h3A hbB h3b.symm
      have hw1_ne_w3 : w1 ≠ w3 := by
        intro hEq
        have hsf : M_star.SameFace ((M_star.facePerm ^ ((ia + 1) % 4)) (faceDart x₀))
            ((M_star.facePerm ^ ((ia + 3) % 4)) (faceDart x₀)) :=
          M_star.sameFace_trans
            (M_star.sameFace_symm ⟨(((ia + 1) % 4 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
            ⟨(((ia + 3) % 4 : ℕ) : ℤ), by rw [zpow_natCast]⟩
        have hdeq := M_star.eq_of_sameFace_of_fst_eq h2H hsf hEq
        have := facePerm_pow_injOn M_star (faceDart x₀)
          (by rw [hfD_4]; omega) (by rw [hfD_4]; omega) hdeq
        omega
      -- Now `K'.M.rot da` has `.snd = Sum.inl w1` or `Sum.inl w3` (opposite to `w3`/`w1`), so
      -- `s(u, v) = s(w1, w3)` is crossed at `x₀`, hence `¬ H.Adj u v` by `hnodup_unc'`!
      obtain ⟨j1, hj14, hj1, hj1_opp⟩ := hfD_match x₀ (K'.M.rot da) (by rw [K'.M.rot_fst])
      have hj1_ne_ia : j1 ≠ ia := fun h ↦ by
        rw [h] at hj1
        exact K'.rot_pow_snd_ne (d := da) rfl (i := 1) (j := 0) (by omega) (by omega) (by omega)
          (by simpa [pow_one, pow_zero] using hj1.symm.trans hia)
      have hj1_ne_ib : j1 ≠ ib := fun h ↦ by
        rw [h] at hj1
        have h2eq : Sum.inl ((M_star.facePerm ^ ib) (faceDart x₀)).fst =
            ((K'.M.rot ^ 2) da).snd := by
          rw [hab_opp]; exact hia2
        exact K'.rot_pow_snd_ne (d := da) rfl (i := 1) (j := 2) (by omega) (by omega) (by omega)
          (by simpa [pow_one] using hj1.symm.trans h2eq)
      have hpair_eq : s((K'.M.rot da).snd, ((K'.M.rot ^ 2) (K'.M.rot da)).snd) =
          s(Sum.inl u, Sum.inl v) := by
        have hcases : (j1 = (ia + 1) % 4 ∧ (j1 + 2) % 4 = (ia + 3) % 4) ∨
            (j1 = (ia + 3) % 4 ∧ (j1 + 2) % 4 = (ia + 1) % 4) := by omega
        have hs_w : s(w1, w3) = s(u, v) := by
          rcases hw1_uv with h1 | h1 <;> rcases hw3_uv with h3' | h3'
          · exact (hw1_ne_w3 (h1.trans h3'.symm)).elim
          · rw [h1, h3']
          · rw [h1, h3', Sym2.eq_swap]
          · exact (hw1_ne_w3 (h1.trans h3'.symm)).elim
        rw [← hj1, ← hj1_opp]
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2, h1]; change s(Sum.inl w1, Sum.inl w3) = _
          rcases Sym2.eq_iff.mp hs_w with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · rw [ha1, hb1]
          · rw [ha1, hb1, Sym2.eq_swap]
        · rw [h2, h1]; change s(Sum.inl w3, Sum.inl w1) = _
          rw [Sym2.eq_swap]
          rcases Sym2.eq_iff.mp hs_w with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · rw [ha1, hb1]
          · rw [ha1, hb1, Sym2.eq_swap]
      intro huv_adj
      have hnot := hnodup_unc' x₀ (K'.M.rot da) (by rw [K'.M.rot_fst])
      rcases Sym2.eq_iff.mp hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot (h1.symm ▸ h2.symm ▸ huv_adj)
      · exact hnot (h1.symm ▸ h2.symm ▸ huv_adj.symm)
    -- Claim 2: Since `H` is 2-connected and `¬ H.Adj u v`, `u` has neighbors in BOTH `A` and `B`!
    have hu_adj_A : ∃ a ∈ A, H.Adj u a := by
      have hHv_conn : (H.induce ({v}ᶜ : Set V')).Preconnected := by
        apply (isVertexConnected_iff.mp h2H).2
        rw [← (Set.finite_singleton v).cast_ncard_eq, Set.ncard_singleton]; norm_num
      obtain ⟨a₁, ha₁A⟩ := hAne
      have ha₁v : a₁ ≠ v := fun h ↦ ha₁A.choose (Or.inr h)
      obtain ⟨p⟩ := hHv_conn ⟨a₁, ha₁v⟩ ⟨u, huv_ne⟩
      have hback : ∀ {w₁ w₂ : ↑({v}ᶜ : Set V')} (q : (H.induce ({v}ᶜ : Set V')).Walk w₁ w₂),
          w₂.1 = u → w₁.1 ∈ A → ∃ a ∈ A, H.Adj u a := by
        intro w₁ w₂ q; induction q with
        | nil => intro hu1 ha1; exact (ha1.choose (Or.inl hu1)).elim
        | @cons c d e hcd tail ih =>
          intro heu hcA
          by_cases hdu : d.1 = u
          · exact ⟨c.1, hcA, hdu ▸ hcd.symm⟩
          · have hdc : d.1 ∈ ({u, v}ᶜ : Set V') := by
              rintro (h | h)
              · exact hdu h
              · exact d.2 h
            exact ih heu ⟨hdc, hcA.choose_spec.trans (Adj.reachable hcd)⟩
      exact hback p rfl ha₁A
    have hu_adj_B : ∃ b ∈ B, H.Adj u b := by
      have hHv_conn : (H.induce ({v}ᶜ : Set V')).Preconnected := by
        apply (isVertexConnected_iff.mp h2H).2
        rw [← (Set.finite_singleton v).cast_ncard_eq, Set.ncard_singleton]; norm_num
      obtain ⟨b₁, hb₁B⟩ := hBne
      have hb₁v : b₁ ≠ v := fun h ↦ hb₁B.1 (Or.inr h)
      obtain ⟨p⟩ := hHv_conn ⟨b₁, hb₁v⟩ ⟨u, huv_ne⟩
      have hback : ∀ {w₁ w₂ : ↑({v}ᶜ : Set V')} (q : (H.induce ({v}ᶜ : Set V')).Walk w₁ w₂),
          w₂.1 = u → w₁.1 ∈ B → ∃ b ∈ B, H.Adj u b := by
        intro w₁ w₂ q; induction q with
        | nil => intro hu1 hb1; exact (hb1.1 (Or.inl hu1)).elim
        | @cons c d e hcd tail ih =>
          intro heu hcB
          by_cases hdu : d.1 = u
          · exact ⟨c.1, hcB, hdu ▸ hcd.symm⟩
          · have hdc : d.1 ∈ ({u, v}ᶜ : Set V') := by
              rintro (h | h)
              · exact hdu h
              · exact d.2 h
            have hdB : d.1 ∈ B := ⟨hdc, fun hdA ↦ hno_AB hdA hcB hcd.symm⟩
            exact ih heu hdB
      exact hback p rfl hb₁B
    -- Claim 3: Around `u` in `M_star.rot`, find BOTH an `A → B` transition (`dA → dB`) AND a
    -- `B → A` transition (`dB' → dA'`)! Both yield 4-faces with opposite vertices `{u, v}`,
    -- giving two distinct crossings `x₁ ≠ x₂` for `s(u, v)` — contradicting `hnodup_cross'`!
    obtain ⟨a_u, ha_uA, hua⟩ := hu_adj_A
    obtain ⟨b_u, hb_uB, hub⟩ := hu_adj_B
    let d_au : H.Dart := ⟨(u, a_u), hua⟩
    let d_bu : H.Dart := ⟨(u, b_u), hub⟩
    have : Finite H.Dart := M_star.finite_dart
    have hpow_u_fst : ∀ (d0 : H.Dart) (hd0 : d0.fst = u) (n : ℕ),
        ((M_star.rot ^ n) d0).fst = u := fun d0 hd0 n ↦ by
      induction n with
      | zero => exact hd0
      | succ n ih => rw [pow_succ', Perm.mul_apply, M_star.rot_fst, ih]
    have htrans : ∀ (S₁ S₂ : Set V'), (∀ z, H.Adj u z → z ∈ S₁ ∨ z ∈ S₂) →
        Disjoint S₁ S₂ → ∀ (d1 d2 : H.Dart),
        d1.fst = u → d2.fst = u → d1.snd ∈ S₁ → d2.snd ∈ S₂ →
        ∃ (e1 e2 : H.Dart), e1.fst = u ∧ e2.fst = u ∧ M_star.rot e1 = e2 ∧
          e1.snd ∈ S₁ ∧ e2.snd ∈ S₂ := by
      intro S₁ S₂ hcov hdisj d1 d2 hd1 hd2 hs1 hs2
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite M_star.rot d1 d2).mp
        (M_star.sameCycle_of_fst_eq d1 d2 (hd1.trans hd2.symm))
      let T : Finset ℕ := (Finset.range (k + 1)).filter fun i ↦ ((M_star.rot ^ i) d1).snd ∈ S₂
      have hTne : T.Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hk]⟩⟩
      let j := T.min' hTne
      have hj_mem := Finset.mem_filter.mp (Finset.min'_mem T hTne)
      have hj_pos : 1 ≤ j := by
        by_contra h0; have hj0 : j = 0 := by omega
        have hj2 : ((M_star.rot ^ j) d1).snd ∈ S₂ := hj_mem.2
        rw [hj0, pow_zero, Perm.one_apply] at hj2
        exact Set.disjoint_left.mp hdisj hs1 hj2
      let e1 := (M_star.rot ^ (j - 1)) d1
      let e2 := (M_star.rot ^ j) d1
      have he1_not2 : e1.snd ∉ S₂ := fun h2 ↦ by
        have hm : j - 1 ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj_mem.1; omega), h2⟩
        have := Finset.min'_le T (j - 1) hm; omega
      have he1_in1 : e1.snd ∈ S₁ := by
        rcases hcov e1.snd ((hpow_u_fst d1 hd1 (j - 1)) ▸ e1.adj) with h1 | h2
        · exact h1
        · exact (he1_not2 h2).elim
      exact ⟨e1, e2, hpow_u_fst d1 hd1 (j - 1), hpow_u_fst d1 hd1 j,
        by dsimp only [e1, e2]; rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hj_pos],
        he1_in1, hj_mem.2⟩
    have hcov_AB : ∀ z : V', H.Adj u z → z ∈ A ∨ z ∈ B := fun z huz ↦ by
      have hzc : z ∈ ({u, v}ᶜ : Set V') := by
        rintro (rfl | rfl)
        · exact huz.ne rfl
        · exact hnot_uv huz
      by_cases hzA : z ∈ A
      · exact Or.inl hzA
      · exact Or.inr ⟨hzc, hzA⟩
    have hdisj_AB : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ hB.2 hA
    obtain ⟨eA1, eB1, heA1_f, heB1_f, hrot1, heA1_inA, heB1_inB⟩ :=
      htrans A B hcov_AB hdisj_AB d_au d_bu rfl rfl ha_uA hb_uB
    obtain ⟨eB2, eA2, heB2_f, heA2_f, hrot2, heB2_inB, heA2_inA⟩ :=
      htrans B A (fun z h ↦ (hcov_AB z h).symm) hdisj_AB.symm d_bu d_au rfl rfl hb_uB ha_uA
    -- Every `A ↔ B` transition `(e₁, e₂)` around `u` lies on a 4-face of some crossing `x : X`
    -- whose opposite pair at `u` is `s(u, v)`!
    have htrans_crossing : ∀ (e₁ e₂ : H.Dart),
        e₁.fst = u → e₂.fst = u → M_star.rot e₁ = e₂ →
        ((e₁.snd ∈ A ∧ e₂.snd ∈ B) ∨ (e₁.snd ∈ B ∧ e₂.snd ∈ A)) →
        ∃ (x : X) (dx : K'.G.Dart),
          M_star.SameFace e₂ (faceDart x) ∧
          dx.fst = Sum.inr x ∧ dx.snd = Sum.inl u ∧ ((K'.M.rot ^ 2) dx).snd = Sum.inl v := by
      intro e₁ e₂ hf1 hf2 hrot12 hside
      have hprev : M_star.facePerm e₁.symm = e₂ := by
        rw [M_star.facePerm_apply, Dart.symm_symm, hrot12]
      have hlen4 : faceLen M_star e₂ = 4 := by
        rcases hlen34 e₂ with h3e | h4e
        · exfalso
          -- If length 3, then `e₁.snd` and `e₂.snd` are adjacent in `H`, contradicting `hno_AB`!
          have hper3 : (M_star.facePerm ^ 3) e₁.symm = e₁.symm := by
            have hsf : M_star.SameFace e₁.symm e₂ := ⟨1, by simpa using hprev⟩
            have hl : faceLen M_star e₁.symm = 3 := (faceLen_of_sameFace M_star hsf).trans h3e
            simpa [hl] using facePerm_pow_faceLen M_star e₁.symm
          have h3eq : M_star.facePerm (M_star.facePerm e₂) = e₁.symm := by
            rw [← hprev]
            rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
              Perm.mul_apply, Perm.mul_apply] at hper3
            exact hper3
          have hadj_12 : H.Adj e₂.snd e₁.snd := by
            have hfst : (M_star.facePerm e₂).fst = e₂.snd := M_star.facePerm_fst e₂
            have hsnd : (M_star.facePerm e₂).snd = e₁.snd := by
              rw [← M_star.facePerm_fst, h3eq]; rfl
            exact hfst ▸ hsnd ▸ (M_star.facePerm e₂).adj
          rcases hside with ⟨hA, hB⟩ | ⟨hB, hA⟩
          · exact hno_AB hA hB hadj_12.symm
          · exact hno_AB hA hB hadj_12
        · exact h4e
      obtain ⟨x, hsf_x⟩ := h4_ex e₂ hlen4
      -- The 4th vertex `w_opp := ((M_star.facePerm ^ 2) e₂).fst` is adjacent to BOTH `e₁.snd`
      -- and `e₂.snd`, hence CANNOT lie in `A` or `B` (nor equal `u`), so `w_opp = v`!
      have hper4 : (M_star.facePerm ^ 4) e₁.symm = e₁.symm := by
        have hsf : M_star.SameFace e₁.symm e₂ := ⟨1, by simpa using hprev⟩
        have hl : faceLen M_star e₁.symm = 4 := (faceLen_of_sameFace M_star hsf).trans hlen4
        simpa [hl] using facePerm_pow_faceLen M_star e₁.symm
      let w_opp := ((M_star.facePerm ^ 2) e₂).fst
      have hw_adj2 : H.Adj e₂.snd w_opp := by
        have h1 : (M_star.facePerm e₂).fst = e₂.snd := M_star.facePerm_fst e₂
        have h2 : (M_star.facePerm e₂).snd = w_opp := by
          dsimp only [w_opp]; rw [pow_two, Perm.mul_apply, M_star.facePerm_fst]
        exact h1 ▸ h2 ▸ (M_star.facePerm e₂).adj
      have hw_adj1 : H.Adj w_opp e₁.snd := by
        have h4eq : M_star.facePerm ((M_star.facePerm ^ 2) e₂) = e₁.symm := by
          rw [← Perm.mul_apply, ← pow_succ', ← hprev, ← Perm.mul_apply, ← pow_succ]
          exact hper4
        have h2 : ((M_star.facePerm ^ 2) e₂).snd = e₁.snd := by
          rw [← M_star.facePerm_fst, h4eq]; rfl
        exact h2 ▸ ((M_star.facePerm ^ 2) e₂).adj
      have hw_ne_u : w_opp ≠ u := fun hEq ↦ by
        have hsf2 : M_star.SameFace e₂ ((M_star.facePerm ^ 2) e₂) :=
          ⟨2, by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]⟩
        have hdeq := M_star.eq_of_sameFace_of_fst_eq h2H hsf2 (hf2.trans hEq.symm)
        have := facePerm_pow_injOn M_star e₂ (i := 0) (j := 2) (by omega) (by omega)
          (by simpa using hdeq)
        omega
      have hw_eq_v : w_opp = v := by
        by_contra hnev
        have hwc : w_opp ∈ ({u, v}ᶜ : Set V') := by
          rintro (h | h)
          · exact hw_ne_u h
          · exact hnev h
        rcases hside with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · have hwA : w_opp ∈ A := ⟨hwc, hA.choose_spec.trans (Adj.reachable hw_adj1.symm)⟩
          exact hno_AB hwA hB hw_adj2.symm
        · have hwA : w_opp ∈ A := ⟨hwc, hA.choose_spec.trans (Adj.reachable hw_adj2)⟩
          exact hno_AB hwA hB hw_adj1
      -- Match `e₂` (tail `u`) and `(M_star.facePerm ^ 2) e₂` (tail `v`) with `faceDart x` and `x`!
      obtain ⟨j, hj4, hj⟩ := (sameFace_iff_exists_pow_lt M_star).mp hsf_x.symm
      rw [hfD_4 x] at hj4
      obtain ⟨dx0, hdx0⟩ := K'.exists_dart_inr x
      -- Pick the dart `dx = (K'.M.rot ^ r) dx0` whose target is `Sum.inl u`!
      have hex_u : ∃ dx : K'.G.Dart, dx.fst = Sum.inr x ∧ dx.snd = Sum.inl u := by
        -- Since `u` lies on `x`'s 4-face, `Sum.inl u` is one of the 4 neighbors of `Sum.inr x`!
        obtain ⟨i0, hi04, hi0, hi02⟩ := hfD_match x dx0 hdx0
        obtain ⟨i1, hi14, hi1, hi12⟩ := hfD_match x (K'.M.rot dx0) (by rw [K'.M.rot_fst, hdx0])
        have hi0_ne_i1 : i0 ≠ i1 := fun h ↦ by
          subst h
          exact K'.rot_pow_snd_ne hdx0 (i := 0) (j := 1) (by omega) (by omega) (by omega)
            (by simpa [pow_zero, pow_one] using hi0.symm.trans hi1)
        have hi0_ne_i12 : i0 ≠ (i1 + 2) % 4 := fun h ↦ by
          have h3rot : ((K'.M.rot ^ 2) (K'.M.rot dx0)).snd = ((K'.M.rot ^ 3) dx0).snd := by
            rw [← Perm.mul_apply, ← pow_succ]
          rw [← h] at hi12
          exact K'.rot_pow_snd_ne hdx0 (i := 0) (j := 3) (by omega) (by omega) (by omega)
            (by simpa [pow_zero, h3rot] using hi0.symm.trans hi12)
        have hcov4 : j = i0 ∨ j = (i0 + 2) % 4 ∨ j = i1 ∨ j = (i1 + 2) % 4 := by omega
        have hj_fst : ((M_star.facePerm ^ j) (faceDart x)).fst = u := by rw [hj, hf2]
        rcases hcov4 with rfl | rfl | rfl | rfl
        · exact ⟨dx0, hdx0, hi0.symm.trans (congrArg Sum.inl hj_fst)⟩
        · exact ⟨(K'.M.rot ^ 2) dx0,
            by rw [pow_two, Perm.mul_apply, K'.M.rot_fst, K'.M.rot_fst, hdx0],
            hi02.symm.trans (congrArg Sum.inl hj_fst)⟩
        · exact ⟨K'.M.rot dx0, by rw [K'.M.rot_fst, hdx0],
            hi1.symm.trans (congrArg Sum.inl hj_fst)⟩
        · exact ⟨(K'.M.rot ^ 2) (K'.M.rot dx0),
            by rw [pow_two, Perm.mul_apply, K'.M.rot_fst, K'.M.rot_fst, K'.M.rot_fst, hdx0],
            hi12.symm.trans (congrArg Sum.inl hj_fst)⟩
      obtain ⟨dx, hdx_f, hdx_s⟩ := hex_u
      obtain ⟨idx, hidx4, hidx1, hidx2⟩ := hfD_match x dx hdx_f
      have hidx_eq : idx = j := by
        have hfst_eq : ((M_star.facePerm ^ idx) (faceDart x)).fst =
            ((M_star.facePerm ^ j) (faceDart x)).fst := by
          rw [hj, hf2]; exact Sum.inl.inj (hidx1.trans hdx_s)
        have hsf_ij : M_star.SameFace ((M_star.facePerm ^ idx) (faceDart x))
            ((M_star.facePerm ^ j) (faceDart x)) :=
          M_star.sameFace_trans
            (M_star.sameFace_symm ⟨(idx : ℤ), by rw [zpow_natCast]⟩)
            ⟨(j : ℤ), by rw [zpow_natCast]⟩
        exact facePerm_pow_injOn M_star (faceDart x) (by rw [hfD_4]; exact hidx4)
          (by rw [hfD_4]; exact hj4) (M_star.eq_of_sameFace_of_fst_eq h2H hsf_ij hfst_eq)
      refine ⟨x, dx, hsf_x, hdx_f, hdx_s, ?_⟩
      rw [← hidx2, hidx_eq]
      have hmod : (M_star.facePerm ^ ((j + 2) % 4)) (faceDart x) =
          (M_star.facePerm ^ 2) e₂ := by
        have h1 := facePerm_pow_mod_faceLen M_star (faceDart x) (j + 2)
        rw [hfD_4 x] at h1
        rw [h1, show j + 2 = 2 + j by omega, pow_add, Perm.mul_apply, hj]
      rw [hmod]; exact congrArg Sum.inl hw_eq_v
    obtain ⟨x₁, dx₁, hsf1, hdx1_f, hdx1_s, hdx1_o⟩ :=
      htrans_crossing eA1 eB1 heA1_f heB1_f hrot1 (Or.inl ⟨heA1_inA, heB1_inB⟩)
    obtain ⟨x₂, dx₂, hsf2, hdx2_f, hdx2_s, hdx2_o⟩ :=
      htrans_crossing eB2 eA2 heB2_f heA2_f hrot2 (Or.inr ⟨heB2_inB, heA2_inA⟩)
    have hx_eq : x₁ = x₂ :=
      hnodup_cross' x₁ x₂ dx₁ dx₂ hdx1_f hdx2_f (by rw [hdx1_s, hdx1_o, hdx2_s, hdx2_o])
    subst hx_eq
    have hsf12 : M_star.SameFace eB1 eA2 := M_star.sameFace_trans hsf1 hsf2.symm
    have hdeq : eB1 = eA2 := M_star.eq_of_sameFace_of_fst_eq h2H hsf12 (heB1_f.trans heA2_f.symm)
    exact Set.disjoint_left.mp hdisj_AB heA2_inA (hdeq ▸ heB1_inB)
  -- Package final Bekos Lemma 7 output!
  refine ⟨V', hfinV', ι, H, M_star, faceDart, hι_inj, h3H, hsub', hlen34, hfD_4, hfD_inj, h4_ex,
    ?_⟩
  intro x d hd u v hu hv
  obtain ⟨d', hd'_f, hd'_s, hd'_r⟩ := hrot_lift x d hd u v hu hv
  obtain ⟨i, hi4, h1, h2⟩ := hfD_match x d' hd'_f
  exact ⟨i, hi4, Sum.inl.inj (h1.trans hd'_s), Sum.inl.inj (h2.trans hd'_r)⟩

end BekosLemma7

end Papers.arxiv_2410_12083
