module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2407_10171.GraphWidths
public import Papers.arxiv_2407_10171.ZXDiagrams
public import Papers.arxiv_2407_10171.ZXFusion

import Mathlib.Data.Finset.Max

/-!
# Spider Unfusing and Straight-Wire 2D Layouts (Algorithm 1 Core)

This module constructs the fiberwise spider-unfusing framework and straight-wire 2D layout used
by Algorithm 1 and Sections 4–5 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`, `main.tex:641-662`).

## Main definitions

* `Papers.arxiv_2407_10171.FiberUnfusing`: a rooted spanning-forest unfusing of each spider
  fiber of a ZX-diagram `D` into regular spider-fusion trees in `D'`.
* `Papers.arxiv_2407_10171.unfuseDiagram`: the unfused ZX-diagram created from a wire ordering.
* `Papers.arxiv_2407_10171.unfuseLayout`: the straight-wire 2D layout of `unfuseDiagram`.
* `Papers.arxiv_2407_10171.isNonHorizontalWire`, `horizontalCutCount`, `nonHorizontalCutCount`,
  `wireKey`.

## Main results

* `Papers.arxiv_2407_10171.isFusionEquiv_of_fiberUnfusing`: any rooted-forest fiber unfusing
  `D'` of `D` satisfies `IsFusionEquiv D' D`.
* `Papers.arxiv_2407_10171.isFusionEquiv_unfuseDiagram`: `unfuseDiagram D ord` is
  fusion-equivalent to `D`.
* `Papers.arxiv_2407_10171.verticalCutCount_eq_horizontal_add_nonHorizontal`,
  `Papers.arxiv_2407_10171.nonHorizontalCutCount_le_one`,
  `Papers.arxiv_2407_10171.nonHorizontalCutCount_eq_zero_of_all_ne`,
  `Papers.arxiv_2407_10171.horizontalCutCount_le_card_active`,
  `Papers.arxiv_2407_10171.exists_monotone_wireOrder`.
-/

public section

namespace Papers.arxiv_2407_10171

/-! ### Fiberwise rooted-forest spider unfusing -/

section FiberUnfusingSection

/-- A diagram `D'` is a fiberwise rooted-forest unfusing of `D` if `owner` surjectively maps
`D'`-spiders onto `D`-spiders, `rank` linearly orders `D'`-spiders, every non-minimum-rank spider
in a fiber has a regular tree wire from a strictly lower-rank spider in the same fiber, and the
phase of `s` in `D` sits on the unique minimum-rank spider of its fiber (`0` on all others). -/
structure FiberUnfusing (D D' : ZXDiagram) where
  /-- Input counts match. -/
  hIn : D'.numIn = D.numIn
  /-- Output counts match. -/
  hOut : D'.numOut = D.numOut
  /-- Fiber projection mapping each spider of `D'` to its parent spider in `D`. -/
  owner : Fin D'.numSpiders → Fin D.numSpiders
  /-- Every spider of `D` has a nonempty fiber in `D'`. -/
  owner_surj : Function.Surjective owner
  /-- Strictly injective linear rank ordering the spiders of `D'`. -/
  rank : Fin D'.numSpiders → ℕ
  /-- `rank` is injective. -/
  rank_inj : Function.Injective rank
  /-- Every spider in a fiber inherits its parent spider's color. -/
  color_eq : ∀ s', D'.color s' = D.color (owner s')
  /-- Only the minimum-rank spider in each fiber carries the original phase; others have `0`. -/
  phase_eq : ∀ s', D'.phase s' =
    if ∃ t', owner t' = owner s' ∧ rank t' < rank s' then 0 else D.phase (owner s')
  /-- Partition of wires of `D'` into original wires of `D` and intra-fiber tree wires. -/
  wireSplit : Fin D'.numWires ≃
    Fin D.numWires ⊕ {s' : Fin D'.numSpiders // ∃ t', owner t' = owner s' ∧ rank t' < rank s'}
  /-- Original wires preserve their wire kind. -/
  orig_kind : ∀ e : Fin D.numWires, D'.wireKind (wireSplit.symm (.inl e)) = D.wireKind e
  /-- Source endpoints of original wires project to those of `D`. -/
  orig_src : ∀ e : Fin D.numWires,
    (match D'.src (wireSplit.symm (.inl e)) with
      | .input i => .input (Fin.cast hIn i)
      | .spider s => .spider (owner s)
      | .output o => .output (Fin.cast hOut o)) = D.src e
  /-- Target endpoints of original wires project to those of `D`. -/
  orig_tgt : ∀ e : Fin D.numWires,
    (match D'.tgt (wireSplit.symm (.inl e)) with
      | .input i => .input (Fin.cast hIn i)
      | .spider s => .spider (owner s)
      | .output o => .output (Fin.cast hOut o)) = D.tgt e
  /-- Every intra-fiber tree wire is a regular wire. -/
  chain_kind : ∀ c, D'.wireKind (wireSplit.symm (.inr c)) = .regular
  /-- Each tree wire starts at a strictly lower-rank spider in the same fiber. -/
  chain_src : ∀ c, ∃ p : Fin D'.numSpiders,
    D'.src (wireSplit.symm (.inr c)) = .spider p ∧ owner p = owner c.1 ∧ rank p < rank c.1
  /-- Each tree wire ends at the indexed non-minimum spider `c.1`. -/
  chain_tgt : ∀ c, D'.tgt (wireSplit.symm (.inr c)) = .spider c.1

private theorem isFusionEquiv_of_fiberUnfusing_aux :
    ∀ (k : ℕ) {D D' : ZXDiagram}, FiberUnfusing D D' →
      D'.numSpiders - D.numSpiders = k → IsFusionEquiv D' D := by
  intro k
  induction k with
  | zero =>
    intro D D' F hk
    have hle : D.numSpiders ≤ D'.numSpiders := by
      have := Fintype.card_le_of_surjective F.owner F.owner_surj
      simpa using this
    have heq_card : D'.numSpiders = D.numSpiders := by omega
    have hbij : Function.Bijective F.owner :=
      (Fintype.bijective_iff_surjective_and_card F.owner).mpr
        ⟨F.owner_surj, by simp [heq_card]⟩
    let σ : Fin D'.numSpiders ≃ Fin D.numSpiders := Equiv.ofBijective F.owner hbij
    have hno_chain : IsEmpty {s' : Fin D'.numSpiders //
        ∃ t', F.owner t' = F.owner s' ∧ F.rank t' < F.rank s'} := ⟨fun ⟨s', t', ho, hlt⟩ ↦
      lt_irrefl _ ((σ.injective ho) ▸ hlt)⟩
    let ω : Fin D'.numWires ≃ Fin D.numWires := F.wireSplit.trans (Equiv.sumEmpty _ _)
    refine isFusionEquiv_of_isZXIso (isZXIso_iff.mpr ⟨F.hIn, F.hOut, σ, ω, ?_, ?_, ?_⟩)
    · intro s'; exact (F.color_eq s').symm
    · intro s'
      have h1 := F.phase_eq s'
      have hnot : ¬ ∃ t', F.owner t' = F.owner s' ∧ F.rank t' < F.rank s' :=
        fun ⟨t', ho, hlt⟩ ↦ lt_irrefl _ ((σ.injective ho) ▸ hlt)
      simp only [hnot, ↓reduceIte] at h1
      exact h1.symm
    · intro w
      cases hsp : F.wireSplit w with
      | inr c => exact isEmptyElim c
      | inl e =>
        have hw_eq : w = F.wireSplit.symm (.inl e) := F.wireSplit.injective (by simp [hsp])
        have hω : ω w = e := by simp [ω, hsp]
        rw [hω, hw_eq, F.orig_kind e]
        exact ⟨rfl, Or.inl ⟨(F.orig_src e).symm, (F.orig_tgt e).symm⟩⟩
  | succ k ih =>
    intro D D' F hk
    classical
    have hne_chain : (Finset.univ.filter fun s' : Fin D'.numSpiders ↦
        ∃ t', F.owner t' = F.owner s' ∧ F.rank t' < F.rank s').Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hinj : Function.Injective F.owner := by
        intro a b hab
        by_contra hne
        rcases lt_or_gt_of_ne (F.rank_inj.ne hne) with hlt | hgt
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, hab, hlt⟩)
            (hemp ▸ Finset.notMem_empty b)
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, hab.symm, hgt⟩)
            (hemp ▸ Finset.notMem_empty a)
      have hcard := Fintype.card_le_of_injective F.owner hinj
      simp only [Fintype.card_fin] at hcard; omega
    obtain ⟨s₂, hs₂_mem, hs₂_max⟩ := Finset.exists_max_image _ F.rank hne_chain
    have hs₂_prev : ∃ t', F.owner t' = F.owner s₂ ∧ F.rank t' < F.rank s₂ :=
      (Finset.mem_filter.mp hs₂_mem).2
    let c₂ : {s' : Fin D'.numSpiders // ∃ t', F.owner t' = F.owner s' ∧ F.rank t' < F.rank s'} :=
      ⟨s₂, hs₂_prev⟩
    obtain ⟨s₁, hs₁_src, hs₁_own, hs₁_lt⟩ := F.chain_src c₂
    have hs₂_top : ∀ t' : Fin D'.numSpiders, F.owner t' = F.owner s₂ → F.rank t' ≤ F.rank s₂ := by
      intro t' ht'
      by_contra hgt
      have hlt : F.rank s₂ < F.rank t' := not_le.mp hgt
      have ht'_mem : t' ∈ Finset.univ.filter fun s' : Fin D'.numSpiders ↦
          ∃ u', F.owner u' = F.owner s' ∧ F.rank u' < F.rank s' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₂, ht'.symm, hlt⟩
      exact not_le_of_gt hlt (hs₂_max t' ht'_mem)
    have hs₁₂_ne : s₁ ≠ s₂ := fun h ↦ lt_irrefl _ (h ▸ hs₁_lt)
    let σ : {s : Fin D'.numSpiders // s ≠ s₂} ≃ Fin (D'.numSpiders - 1) :=
      Fintype.equivFinOfCardEq (by simp)
    let φNode : D'.Node → ZXNode D'.numIn (D'.numSpiders - 1) D'.numOut := fun
      | .input i => .input (Fin.cast rfl i)
      | .spider s => if h : s = s₂ then .spider (σ ⟨s₁, hs₁₂_ne⟩) else .spider (σ ⟨s, h⟩)
      | .output o => .output (Fin.cast rfl o)
    let projD : D'.Node → D.Node := fun
      | .input i => .input (Fin.cast F.hIn i)
      | .spider s => .spider (F.owner s)
      | .output o => .output (Fin.cast F.hOut o)
    let owner'' : Fin (D'.numSpiders - 1) → Fin D.numSpiders := fun s ↦ F.owner (σ.symm s).1
    let projD'' : ZXNode D'.numIn (D'.numSpiders - 1) D'.numOut → D.Node := fun
      | .input i => .input (Fin.cast F.hIn i)
      | .spider s => .spider (owner'' s)
      | .output o => .output (Fin.cast F.hOut o)
    have hproj_comp : ∀ v : D'.Node, projD'' (φNode v) = projD v := fun v ↦ by
      cases v with
      | input _ => rfl
      | output _ => rfl
      | spider s =>
        dsimp only [φNode, projD'', projD, owner'']
        split_ifs with hs
        · subst hs; simp [c₂, hs₁_own]
        · simp
    let e₀ : Fin D'.numWires := F.wireSplit.symm (.inr c₂)
    have hdrop_iff : ∀ w : Fin D'.numWires, φNode (D'.src w) = φNode (D'.tgt w) ↔ w = e₀ := by
      intro w
      constructor
      · intro heq
        cases hsp : F.wireSplit w with
        | inl e =>
          exfalso
          have hw_eq : w = F.wireSplit.symm (.inl e) := F.wireSplit.injective (by simp [hsp])
          rw [hw_eq] at heq
          have h1 := congrArg projD'' heq
          rw [hproj_comp, hproj_comp] at h1
          exact D.loopless e ((F.orig_src e).symm.trans (h1.trans (F.orig_tgt e)))
        | inr c =>
          have hw_eq : w = F.wireSplit.symm (.inr c) := F.wireSplit.injective (by simp [hsp])
          obtain ⟨p, hp_src, hp_own, hp_lt⟩ := F.chain_src c
          have hc_tgt := F.chain_tgt c
          rw [hw_eq, hp_src, hc_tgt] at heq
          simp only [φNode] at heq
          split_ifs at heq with hp hc hc
          · exact absurd (hp.trans hc.symm) (fun h ↦ lt_irrefl _ (h ▸ hp_lt))
          · exfalso; subst hp; exact not_le_of_gt hp_lt (hs₂_top c.1 hp_own.symm)
          · have hce : c = c₂ := Subtype.ext hc
            rw [hw_eq, hce]
          · have hpe := congrArg Subtype.val (σ.injective (ZXNode.spider.inj heq))
            exact absurd hpe (fun h ↦ lt_irrefl _ (h ▸ hp_lt))
      · rintro rfl
        rw [hs₁_src, F.chain_tgt c₂]
        simp [φNode, hs₁₂_ne, c₂]
    let Alive := {w : Fin D'.numWires // φNode (D'.src w) ≠ φNode (D'.tgt w)}
    let ω : Alive ≃ Fin (D'.numWires - 1) :=
      Fintype.equivFinOfCardEq (by
        have heqv : Alive ≃ {w : Fin D'.numWires // w ≠ e₀} :=
          Equiv.subtypeEquivRight fun w ↦ not_congr (hdrop_iff w)
        rw [Fintype.card_congr heqv]
        simp)
    let D'' : ZXDiagram :=
      { numIn := D'.numIn
        numSpiders := D'.numSpiders - 1
        numOut := D'.numOut
        numWires := D'.numWires - 1
        color := fun s ↦ D'.color (σ.symm s).1
        phase := fun s ↦
          if (σ.symm s).1 = s₁ then D'.phase s₁ + D'.phase s₂ else D'.phase (σ.symm s).1
        wireKind := fun w ↦ D'.wireKind (ω.symm w).1
        src := fun w ↦ φNode (D'.src (ω.symm w).1)
        tgt := fun w ↦ φNode (D'.tgt (ω.symm w).1)
        loopless := fun w ↦ (ω.symm w).2
        input_deg_one := fun i ↦ by
          obtain ⟨w, hw, huniq⟩ := D'.input_deg_one i
          have hne_w : φNode (D'.src w) ≠ φNode (D'.tgt w) := by
            intro hEq
            have hwe : w = e₀ := (hdrop_iff w).mp hEq
            rw [hwe, hs₁_src, F.chain_tgt c₂] at hw; rcases hw with h | h <;> cases h
          refine ⟨ω ⟨w, hne_w⟩, ?_, ?_⟩
          · simp only [Equiv.symm_apply_apply]
            rcases hw with hs | ht
            · left; rw [hs]; simp [φNode]
            · right; rw [ht]; simp [φNode]
          · intro w' hw'
            have hsrc_in : ∀ v, φNode v = .input i → v = .input i := fun v hv ↦ by
              cases v with
              | input j => simpa [φNode] using hv
              | spider s => dsimp [φNode] at hv; split_ifs at hv
              | output o => cases hv
            have hw1 : D'.src (ω.symm w').1 = .input i ∨ D'.tgt (ω.symm w').1 = .input i :=
              hw'.imp (hsrc_in _) (hsrc_in _)
            have heq := huniq (ω.symm w').1 hw1
            exact ω.symm.injective (Subtype.ext (by simpa using heq))
        output_deg_one := fun o ↦ by
          obtain ⟨w, hw, huniq⟩ := D'.output_deg_one o
          have hne_w : φNode (D'.src w) ≠ φNode (D'.tgt w) := by
            intro hEq
            have hwe : w = e₀ := (hdrop_iff w).mp hEq
            rw [hwe, hs₁_src, F.chain_tgt c₂] at hw; rcases hw with h | h <;> cases h
          refine ⟨ω ⟨w, hne_w⟩, ?_, ?_⟩
          · simp only [Equiv.symm_apply_apply]
            rcases hw with hs | ht
            · left; rw [hs]; simp [φNode]
            · right; rw [ht]; simp [φNode]
          · intro w' hw'
            have hsrc_out : ∀ v, φNode v = .output o → v = .output o := fun v hv ↦ by
              cases v with
              | input j => cases hv
              | spider s => dsimp [φNode] at hv; split_ifs at hv
              | output o' => simpa [φNode] using hv
            have hw1 : D'.src (ω.symm w').1 = .output o ∨ D'.tgt (ω.symm w').1 = .output o :=
              hw'.imp (hsrc_out _) (hsrc_out _)
            have heq := huniq (ω.symm w').1 hw1
            exact ω.symm.injective (Subtype.ext (by simpa using heq))
        no_in_in := fun w i₁ i₂ ⟨h1, h2⟩ ↦ by
          have hin : ∀ v i, φNode v = .input i → v = .input i := fun v i hv ↦ by
            cases v with
            | input _ => simpa [φNode] using hv
            | spider _ => dsimp [φNode] at hv; split_ifs at hv
            | output _ => cases hv
          exact D'.no_in_in (ω.symm w).1 i₁ i₂ ⟨hin _ _ h1, hin _ _ h2⟩
        no_out_out := fun w o₁ o₂ ⟨h1, h2⟩ ↦ by
          have hout : ∀ v o, φNode v = .output o → v = .output o := fun v o hv ↦ by
            cases v with
            | input _ => cases hv
            | spider _ => dsimp [φNode] at hv; split_ifs at hv
            | output _ => simpa [φNode] using hv
          exact D'.no_out_out (ω.symm w).1 o₁ o₂ ⟨hout _ _ h1, hout _ _ h2⟩ }
    have hstep : IsFusionStep D' D'' := isFusionStep_iff.mpr <| by
      refine ⟨rfl, rfl, s₁, s₂, hs₁₂_ne, by rw [F.color_eq, F.color_eq, hs₁_own],
        ⟨e₀, F.chain_kind c₂, Or.inl ⟨hs₁_src, F.chain_tgt c₂⟩⟩, σ, ?_, ?_, ?_, ω, ?_⟩
      · intro w hw; rw [(hdrop_iff w).mp hw]; exact F.chain_kind c₂
      · intro s; change D'.color (σ.symm (σ s)).1 = D'.color s.1; rw [Equiv.symm_apply_apply]
      · intro s
        change (if (σ.symm (σ s)).1 = s₁ then D'.phase s₁ + D'.phase s₂
          else D'.phase (σ.symm (σ s)).1) = _
        rw [Equiv.symm_apply_apply]
      · intro w
        have hww : (ω.symm (ω ⟨w.1, w.2⟩)).1 = w.1 :=
          congrArg Subtype.val (ω.symm_apply_apply ⟨w.1, w.2⟩)
        exact ⟨congrArg D'.wireKind hww,
          Or.inl ⟨congrArg (fun x ↦ φNode (D'.src x)) hww,
            congrArg (fun x ↦ φNode (D'.tgt x)) hww⟩⟩
    have hs₂_phase : D'.phase s₂ = 0 := by
      rw [F.phase_eq s₂]; simp [hs₂_prev]
    let rank'' : Fin D''.numSpiders → ℕ := fun s ↦ F.rank (σ.symm s).1
    have hprev_iff : ∀ s : Fin D''.numSpiders,
        (∃ t : Fin D''.numSpiders, owner'' t = owner'' s ∧ rank'' t < rank'' s) ↔
        (∃ t' : Fin D'.numSpiders, F.owner t' = F.owner (σ.symm s).1 ∧
          F.rank t' < F.rank (σ.symm s).1) := by
      intro s
      constructor
      · rintro ⟨t, ho, hlt⟩; exact ⟨(σ.symm t).1, ho, hlt⟩
      · rintro ⟨t', ho, hlt⟩
        have ht'_ne : t' ≠ s₂ := by
          rintro rfl; exact not_le_of_gt hlt (hs₂_top (σ.symm s).1 ho.symm)
        exact ⟨σ ⟨t', ht'_ne⟩, by simp [owner'', ho], by simp [rank'', hlt]⟩
    let Chain'' := {s : Fin D''.numSpiders // ∃ t, owner'' t = owner'' s ∧ rank'' t < rank'' s}
    let Chain' := {s' : Fin D'.numSpiders // ∃ t', F.owner t' = F.owner s' ∧ F.rank t' < F.rank s'}
    let eChain : {c : Chain' // c ≠ c₂} ≃ Chain'' :=
      { toFun := fun ⟨c, hc⟩ ↦
          ⟨σ ⟨c.1, fun h ↦ hc (Subtype.ext h)⟩, (hprev_iff _).mpr (by simpa using c.2)⟩
        invFun := fun c ↦
          ⟨⟨(σ.symm c.1).1, (hprev_iff c.1).mp c.2⟩,
            fun h ↦ (σ.symm c.1).2 (congrArg Subtype.val h)⟩
        left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (Subtype.ext (by simp))
        right_inv := fun c ↦ Subtype.ext (by simp) }
    let eAliveNe : Alive ≃ {w : Fin D'.numWires // w ≠ e₀} :=
      Equiv.subtypeEquivRight fun w ↦ not_congr (hdrop_iff w)
    let eSplitNe : {w : Fin D'.numWires // w ≠ e₀} ≃
        {x : Fin D.numWires ⊕ Chain' // x ≠ .inr c₂} :=
      Equiv.subtypeEquiv F.wireSplit fun w ↦ by
        constructor
        · intro hne heq
          exact hne (F.wireSplit.injective (by simpa [e₀] using heq))
        · intro hne heq
          exact hne (by simp [heq, e₀])
    let eSumNe : {x : Fin D.numWires ⊕ Chain' // x ≠ .inr c₂} ≃
        Fin D.numWires ⊕ {c : Chain' // c ≠ c₂} :=
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | .inl e, _ => .inl e
          | .inr c, hc => .inr ⟨c, fun h ↦ hc (congrArg Sum.inr h)⟩
        invFun := fun
          | .inl e => ⟨.inl e, fun h ↦ by cases h⟩
          | .inr c => ⟨.inr c.1, fun h ↦ c.2 (Sum.inr.inj h)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl
        right_inv := fun x ↦ by cases x <;> rfl }
    let wireSplit'' : Fin D''.numWires ≃ Fin D.numWires ⊕ Chain'' :=
      (((ω.symm.trans eAliveNe).trans eSplitNe).trans eSumNe).trans
        (Equiv.sumCongr (Equiv.refl _) eChain)
    have hws_inl : ∀ e : Fin D.numWires,
        (ω.symm (wireSplit''.symm (.inl e))).1 = F.wireSplit.symm (.inl e) := fun e ↦ by
      simp [wireSplit'', eSumNe, eSplitNe, eAliveNe]; rfl
    have hws_inr : ∀ c : Chain'',
        (ω.symm (wireSplit''.symm (.inr c))).1 = F.wireSplit.symm (.inr (eChain.symm c).1) :=
      fun c ↦ by simp [wireSplit'', eSumNe, eSplitNe, eAliveNe]; rfl
    have hF'' : FiberUnfusing D D'' :=
      { hIn := F.hIn
        hOut := F.hOut
        owner := owner''
        owner_surj := fun s ↦ by
          obtain ⟨s', hs'⟩ := F.owner_surj s
          by_cases h2 : s' = s₂
          · subst h2; exact ⟨σ ⟨s₁, hs₁₂_ne⟩, by simp [owner'', c₂, hs₁_own, hs']⟩
          · exact ⟨σ ⟨s', h2⟩, by simp [owner'', hs']⟩
        rank := rank''
        rank_inj := fun a b hab ↦ σ.symm.injective (Subtype.ext (F.rank_inj hab))
        color_eq := fun s ↦ F.color_eq (σ.symm s).1
        phase_eq := fun s ↦ by
          change (if (σ.symm s).1 = s₁ then D'.phase s₁ + D'.phase s₂
            else D'.phase (σ.symm s).1) = _
          split_ifs with h1 h2 h2
          · have h2'' : ∃ t', F.owner t' = F.owner s₁ ∧ F.rank t' < F.rank s₁ := by
              rw [← h1]; exact (hprev_iff s).mp h2
            rw [hs₂_phase, add_zero, F.phase_eq s₁]; simp only [h2'', ↓reduceIte]
          · have h2'' : ¬ ∃ t', F.owner t' = F.owner s₁ ∧ F.rank t' < F.rank s₁ := by
              rw [← h1]; exact mt (hprev_iff s).mpr h2
            rw [hs₂_phase, add_zero, F.phase_eq s₁]; simp only [h2'', ↓reduceIte, owner'', h1]
          · have h2' := (hprev_iff s).mp h2
            rw [F.phase_eq]; simp only [h2', ↓reduceIte]
          · have h2' : ¬ ∃ t', F.owner t' = F.owner (σ.symm s).1 ∧
                F.rank t' < F.rank (σ.symm s).1 := mt (hprev_iff s).mpr h2
            rw [F.phase_eq]; simp only [h2', ↓reduceIte, owner'']
        wireSplit := wireSplit''
        orig_kind := fun e ↦ by
          change D'.wireKind (ω.symm (wireSplit''.symm (.inl e))).1 = D.wireKind e
          rw [hws_inl e]; exact F.orig_kind e
        orig_src := fun e ↦ by
          have h := (hproj_comp (D'.src (F.wireSplit.symm (.inl e)))).trans (F.orig_src e)
          dsimp only [D'']; rw [hws_inl e]
          cases hv : φNode (D'.src (F.wireSplit.symm (.inl e))) <;> rw [hv] at h <;> exact h
        orig_tgt := fun e ↦ by
          have h := (hproj_comp (D'.tgt (F.wireSplit.symm (.inl e)))).trans (F.orig_tgt e)
          dsimp only [D'']; rw [hws_inl e]
          cases hv : φNode (D'.tgt (F.wireSplit.symm (.inl e))) <;> rw [hv] at h <;> exact h
        chain_kind := fun c ↦ by
          change D'.wireKind (ω.symm (wireSplit''.symm (.inr c))).1 = .regular
          rw [hws_inr c]; exact F.chain_kind _
        chain_src := fun c ↦ by
          change ∃ p, φNode (D'.src (ω.symm (wireSplit''.symm (.inr c))).1) = .spider p ∧ _
          rw [hws_inr c]
          obtain ⟨p, hp_src, hp_own, hp_lt⟩ := F.chain_src (eChain.symm c).1
          have hec_val : (eChain.symm c).1.1 = (σ.symm c.1).1 := rfl
          rw [hec_val] at hp_own hp_lt
          have hp_ne : p ≠ s₂ := by
            rintro rfl; exact not_le_of_gt hp_lt (hs₂_top (σ.symm c.1).1 hp_own.symm)
          refine ⟨σ ⟨p, hp_ne⟩, ?_, by simp [owner'', hp_own], by simp [rank'', hp_lt]⟩
          rw [hp_src]; simp [φNode, hp_ne]
        chain_tgt := fun c ↦ by
          change φNode (D'.tgt (ω.symm (wireSplit''.symm (.inr c))).1) = .spider c.1
          rw [hws_inr c, F.chain_tgt (eChain.symm c).1]
          have hec_val : (eChain.symm c).1.1 = (σ.symm c.1).1 := rfl
          rw [hec_val]
          simp [φNode, (σ.symm c.1).2] }
    have hk'' : D''.numSpiders - D.numSpiders = k := by
      have hpos : 1 ≤ D'.numSpiders := Nat.pos_of_ne_zero (Fin.pos s₂).ne'
      change D'.numSpiders - 1 - D.numSpiders = k; omega
    exact isFusionEquiv_trans (isFusionEquiv_of_isFusionStep hstep) (ih hF'' hk'')

/-- Every rooted-forest fiber unfusing `D'` of `D` is fusion-equivalent to `D`. -/
theorem isFusionEquiv_of_fiberUnfusing {D D' : ZXDiagram} (F : FiberUnfusing D D') :
    IsFusionEquiv D' D :=
  isFusionEquiv_of_fiberUnfusing_aux _ F rfl

end FiberUnfusingSection

/-! ### Algorithm 1: Constructive spider-unfusing layout (`main.tex:641-662`) -/

section UnfuseConstruction

/-- Raw index of spider copies created by unfusing `D`: one copy per spider endpoint of each wire,
plus one copy for each isolated spider. -/
private abbrev RawCopy (D : ZXDiagram) : Type := (Fin D.numWires × Bool) ⊕ Fin D.numSpiders

private def isValidCopy (D : ZXDiagram) : RawCopy D → Prop
  | .inl (e, false) => ∃ s, D.src e = .spider s
  | .inl (e, true) => ∃ s, D.tgt e = .spider s
  | .inr s => ∀ e : Fin D.numWires, D.src e ≠ .spider s ∧ D.tgt e ≠ .spider s

private abbrev ValidCopy (D : ZXDiagram) : Type := {p : RawCopy D // isValidCopy D p}

@[implicit_reducible]
private noncomputable def fintypeValidCopy (D : ZXDiagram) : Fintype (ValidCopy D) := by
  classical exact Fintype.ofFinite _

private noncomputable def validCopyEquiv (D : ZXDiagram) :
    ValidCopy D ≃ Fin (@Fintype.card (ValidCopy D) (fintypeValidCopy D)) :=
  @Fintype.equivFin (ValidCopy D) (fintypeValidCopy D)

private def copyOwner {D : ZXDiagram} : ValidCopy D → Fin D.numSpiders
  | ⟨.inl (e, false), h⟩ =>
    match hs : D.src e with
    | .spider s => s
    | .input _ => by exfalso; obtain ⟨_, h'⟩ := h; rw [hs] at h'; cases h'
    | .output _ => by exfalso; obtain ⟨_, h'⟩ := h; rw [hs] at h'; cases h'
  | ⟨.inl (e, true), h⟩ =>
    match ht : D.tgt e with
    | .spider s => s
    | .input _ => by exfalso; obtain ⟨_, h'⟩ := h; rw [ht] at h'; cases h'
    | .output _ => by exfalso; obtain ⟨_, h'⟩ := h; rw [ht] at h'; cases h'
  | ⟨.inr s, _⟩ => s

private theorem copyOwner_src {D : ZXDiagram} {e : Fin D.numWires} {s : Fin D.numSpiders}
    (h : D.src e = .spider s) : copyOwner ⟨.inl (e, false), ⟨s, h⟩⟩ = s := by
  dsimp only [copyOwner]
  split
  · rename_i s' hs; exact ZXNode.spider.inj (hs.symm.trans h)
  · rename_i i hs; rw [hs] at h; cases h
  · rename_i o hs; rw [hs] at h; cases h

private theorem copyOwner_tgt {D : ZXDiagram} {e : Fin D.numWires} {s : Fin D.numSpiders}
    (h : D.tgt e = .spider s) : copyOwner ⟨.inl (e, true), ⟨s, h⟩⟩ = s := by
  dsimp only [copyOwner]
  split
  · rename_i s' ht; exact ZXNode.spider.inj (ht.symm.trans h)
  · rename_i i ht; rw [ht] at h; cases h
  · rename_i o ht; rw [ht] at h; cases h

private def rawCopyX {D : ZXDiagram} (ord : Fin D.numWires ≃ Fin D.numWires) : RawCopy D → ℕ
  | .inl (e, false) => 2 * (ord e).1 + 1
  | .inl (e, true) =>
    match D.src e with
    | .spider _ => 2 * (ord e).1 + 2
    | _ => 2 * (ord e).1 + 1
  | .inr s => 2 * D.numWires + 1 + s.1

private def copyX {D : ZXDiagram} (ord : Fin D.numWires ≃ Fin D.numWires) (c : ValidCopy D) : ℕ :=
  rawCopyX ord c.1

private theorem copyX_pos {D : ZXDiagram} (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ValidCopy D) : 0 < copyX ord c := by
  rcases c with ⟨⟨e, b⟩ | s, h⟩
  · cases b
    · dsimp [copyX, rawCopyX]; omega
    · dsimp [copyX, rawCopyX]; cases D.src e <;> dsimp only <;> omega
  · dsimp [copyX, rawCopyX]; omega

private theorem copyX_lt {D : ZXDiagram} (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ValidCopy D) : copyX ord c < 2 * D.numWires + D.numSpiders + 1 := by
  rcases c with ⟨⟨e, b⟩ | s, h⟩
  · cases b
    · dsimp [copyX, rawCopyX]; have := (ord e).isLt; omega
    · dsimp [copyX, rawCopyX]; have := (ord e).isLt; cases D.src e <;> dsimp only <;> omega
  · dsimp [copyX, rawCopyX]; have := s.isLt; omega

private theorem copyX_injective {D : ZXDiagram} (ord : Fin D.numWires ≃ Fin D.numWires) :
    Function.Injective (copyX ord) := by
  rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ heq
  apply Subtype.ext
  rcases p₁ with ⟨e₁, b₁⟩ | s₁ <;> rcases p₂ with ⟨e₂, b₂⟩ | s₂
  · cases b₁ <;> cases b₂ <;> dsimp only [copyX, rawCopyX] at heq
    · have he : e₁ = e₂ := ord.injective (Fin.ext (by omega))
      subst he; rfl
    · cases hs₂ : D.src e₂ <;> simp only [hs₂] at heq
      · have he : e₁ = e₂ := ord.injective (Fin.ext (by omega))
        subst he; obtain ⟨_, hs⟩ := h₁; rw [hs₂] at hs; cases hs
      · omega
      · have he : e₁ = e₂ := ord.injective (Fin.ext (by omega))
        subst he; obtain ⟨_, hs⟩ := h₁; rw [hs₂] at hs; cases hs
    · cases hs₁ : D.src e₁ <;> simp only [hs₁] at heq
      · have he : e₁ = e₂ := ord.injective (Fin.ext (by omega))
        subst he; obtain ⟨_, hs⟩ := h₂; rw [hs₁] at hs; cases hs
      · omega
      · have he : e₁ = e₂ := ord.injective (Fin.ext (by omega))
        subst he; obtain ⟨_, hs⟩ := h₂; rw [hs₁] at hs; cases hs
    · cases hs₁ : D.src e₁ <;> cases hs₂ : D.src e₂ <;> simp only [hs₁, hs₂] at heq
      all_goals try omega
      all_goals (have he : e₁ = e₂ := ord.injective (Fin.ext (by omega)); subst he; rfl)
  · cases b₁ <;> dsimp only [copyX, rawCopyX] at heq
    · have := (ord e₁).isLt; omega
    · have := (ord e₁).isLt; cases h' : D.src e₁ <;> simp only [h'] at heq <;> omega
  · cases b₂ <;> dsimp only [copyX, rawCopyX] at heq
    · have := (ord e₂).isLt; omega
    · have := (ord e₂).isLt; cases h' : D.src e₂ <;> simp only [h'] at heq <;> omega
  · dsimp only [copyX, rawCopyX] at heq
    exact congrArg Sum.inr (Fin.ext (by omega))

private theorem copyOwner_surjective (D : ZXDiagram) :
    Function.Surjective (copyOwner (D := D)) := by
  intro s
  by_cases h : ∃ e : Fin D.numWires, D.src e = .spider s ∨ D.tgt e = .spider s
  · obtain ⟨e, hs | ht⟩ := h
    · exact ⟨⟨.inl (e, false), ⟨s, hs⟩⟩, copyOwner_src hs⟩
    · exact ⟨⟨.inl (e, true), ⟨s, ht⟩⟩, copyOwner_tgt ht⟩
  · push Not at h
    exact ⟨⟨.inr s, h⟩, rfl⟩

private def hasPrevCopy {D : ZXDiagram} (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ValidCopy D) : Prop :=
  ∃ c' : ValidCopy D, copyOwner c' = copyOwner c ∧ copyX ord c' < copyX ord c

private abbrev ChainCopy (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires) : Type :=
  {c : ValidCopy D // hasPrevCopy ord c}

@[implicit_reducible]
private noncomputable def fintypeChainCopy (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) : Fintype (ChainCopy D ord) := by
  classical exact Fintype.ofFinite _

@[implicit_reducible]
private noncomputable def fintypeUnfuseWire (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) :
    Fintype (Fin D.numWires ⊕ ChainCopy D ord) :=
  let _ : Fintype (ChainCopy D ord) := fintypeChainCopy D ord
  instFintypeSum _ _

private noncomputable def unfuseWireEquiv (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) :
    (Fin D.numWires ⊕ ChainCopy D ord) ≃
      Fin (@Fintype.card (Fin D.numWires ⊕ ChainCopy D ord) (fintypeUnfuseWire D ord)) :=
  @Fintype.equivFin _ (fintypeUnfuseWire D ord)

private noncomputable def prevCopy {D : ZXDiagram} (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ChainCopy D ord) : ValidCopy D := by
  classical
  let _ : Fintype (ValidCopy D) := fintypeValidCopy D
  let S : Finset (ValidCopy D) :=
    Finset.univ.filter fun c' ↦ copyOwner c' = copyOwner c.1 ∧ copyX ord c' < copyX ord c.1
  have hSne : S.Nonempty := by
    obtain ⟨c', hc'⟩ := c.2
    exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩⟩
  exact Classical.choose (Finset.exists_max_image S (copyX ord) hSne)

private theorem prevCopy_spec {D : ZXDiagram} (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ChainCopy D ord) :
    copyOwner (prevCopy ord c) = copyOwner c.1 ∧
    copyX ord (prevCopy ord c) < copyX ord c.1 ∧
    ∀ c' : ValidCopy D, copyOwner c' = copyOwner c.1 → copyX ord c' < copyX ord c.1 →
      copyX ord c' ≤ copyX ord (prevCopy ord c) := by
  classical
  let _ : Fintype (ValidCopy D) := fintypeValidCopy D
  let S : Finset (ValidCopy D) :=
    Finset.univ.filter fun c' ↦ copyOwner c' = copyOwner c.1 ∧ copyX ord c' < copyX ord c.1
  have hSne : S.Nonempty := by
    obtain ⟨c', hc'⟩ := c.2
    exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image S (copyX ord) hSne)
  have hmem := (Finset.mem_filter.mp hspec.1).2
  exact ⟨hmem.1, hmem.2, fun c' ho hlt ↦
    hspec.2 c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hlt⟩)⟩

/-- Constructive unfused ZX-diagram produced by Algorithm 1 (`main.tex:641-662`) from a wire
ordering `ord : Fin D.numWires ≃ Fin D.numWires`: each spider `s` is unfused into one copy per
incident wire endpoint, chained horizontally in increasing x-order by regular wires. -/
noncomputable def unfuseDiagram (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires) :
    ZXDiagram := by
  classical
  let eCopy := validCopyEquiv D
  let eWire := unfuseWireEquiv D ord
  let nSp := @Fintype.card (ValidCopy D) (fintypeValidCopy D)
  let nW := @Fintype.card (Fin D.numWires ⊕ ChainCopy D ord) (fintypeUnfuseWire D ord)
  let mapSrc : Fin D.numWires → ZXNode D.numIn nSp D.numOut := fun e ↦
    match h : D.src e with
    | .input i => .input i
    | .spider s => .spider (eCopy ⟨.inl (e, false), ⟨s, h⟩⟩)
    | .output o => .output o
  let mapTgt : Fin D.numWires → ZXNode D.numIn nSp D.numOut := fun e ↦
    match h : D.tgt e with
    | .input i => .input i
    | .spider s => .spider (eCopy ⟨.inl (e, true), ⟨s, h⟩⟩)
    | .output o => .output o
  exact
    { numIn := D.numIn
      numSpiders := nSp
      numOut := D.numOut
      numWires := nW
      color := fun s ↦ D.color (copyOwner (eCopy.symm s))
      phase := fun s ↦
        if hasPrevCopy ord (eCopy.symm s) then 0 else D.phase (copyOwner (eCopy.symm s))
      wireKind := fun w ↦
        match eWire.symm w with
        | .inl e => D.wireKind e
        | .inr _ => .regular
      src := fun w ↦
        match eWire.symm w with
        | .inl e => mapSrc e
        | .inr c => .spider (eCopy (prevCopy ord c))
      tgt := fun w ↦
        match eWire.symm w with
        | .inl e => mapTgt e
        | .inr c => .spider (eCopy c.1)
      loopless := fun w ↦ by
        cases hw : eWire.symm w with
        | inl e =>
          dsimp only [mapSrc, mapTgt]
          split <;> split <;> intro heq
          · exact D.loopless e (by rw [‹D.src e = _›, ‹D.tgt e = _›, ZXNode.input.inj heq])
          · cases heq
          · cases heq
          · cases heq
          · have hc := eCopy.injective (ZXNode.spider.inj heq)
            have := congrArg Subtype.val hc; cases this
          · cases heq
          · cases heq
          · cases heq
          · exact D.loopless e (by rw [‹D.src e = _›, ‹D.tgt e = _›, ZXNode.output.inj heq])
        | inr c =>
          intro heq
          have hc := eCopy.injective (ZXNode.spider.inj heq)
          have hlt := (prevCopy_spec ord c).2.1
          rw [hc] at hlt; exact lt_irrefl _ hlt
      input_deg_one := fun i ↦ by
        obtain ⟨e, he, huniq⟩ := D.input_deg_one i
        refine ⟨eWire (.inl e), ?_, ?_⟩
        · simp only [Equiv.symm_apply_apply]
          rcases he with hs | ht
          · left; dsimp [mapSrc]; split <;> simp_all
          · right; dsimp [mapTgt]; split <;> simp_all
        · intro w hw
          cases hw' : eWire.symm w with
          | inl e' =>
            rw [hw'] at hw
            have he' : D.src e' = .input i ∨ D.tgt e' = .input i := by
              rcases hw with hs | ht
              · left; dsimp only [mapSrc] at hs
                split at hs
                · rename_i j hsrc; exact (ZXNode.input.inj hs) ▸ hsrc
                · cases hs
                · cases hs
              · right; dsimp only [mapTgt] at ht
                split at ht
                · rename_i j htgt; exact (ZXNode.input.inj ht) ▸ htgt
                · cases ht
                · cases ht
            have hEq := huniq e' he'
            subst hEq
            exact eWire.symm.injective (by simpa using hw')
          | inr c => rw [hw'] at hw; rcases hw with h | h <;> cases h
      output_deg_one := fun o ↦ by
        obtain ⟨e, he, huniq⟩ := D.output_deg_one o
        refine ⟨eWire (.inl e), ?_, ?_⟩
        · simp only [Equiv.symm_apply_apply]
          rcases he with hs | ht
          · left; dsimp [mapSrc]; split <;> simp_all
          · right; dsimp [mapTgt]; split <;> simp_all
        · intro w hw
          cases hw' : eWire.symm w with
          | inl e' =>
            rw [hw'] at hw
            have he' : D.src e' = .output o ∨ D.tgt e' = .output o := by
              rcases hw with hs | ht
              · left; dsimp only [mapSrc] at hs
                split at hs
                · cases hs
                · cases hs
                · rename_i o' hsrc; exact (ZXNode.output.inj hs) ▸ hsrc
              · right; dsimp only [mapTgt] at ht
                split at ht
                · cases ht
                · cases ht
                · rename_i o' htgt; exact (ZXNode.output.inj ht) ▸ htgt
            have hEq := huniq e' he'
            subst hEq
            exact eWire.symm.injective (by simpa using hw')
          | inr c => rw [hw'] at hw; rcases hw with h | h <;> cases h
      no_in_in := fun w i₁ i₂ ⟨h1, h2⟩ ↦ by
        cases hw : eWire.symm w with
        | inl e =>
          rw [hw] at h1 h2
          have hs : D.src e = .input i₁ := by dsimp [mapSrc] at h1; split at h1 <;> simp_all
          have ht : D.tgt e = .input i₂ := by dsimp [mapTgt] at h2; split at h2 <;> simp_all
          exact D.no_in_in e i₁ i₂ ⟨hs, ht⟩
        | inr c => rw [hw] at h1; cases h1
      no_out_out := fun w o₁ o₂ ⟨h1, h2⟩ ↦ by
        cases hw : eWire.symm w with
        | inl e =>
          rw [hw] at h1 h2
          have hs : D.src e = .output o₁ := by dsimp [mapSrc] at h1; split at h1 <;> simp_all
          have ht : D.tgt e = .output o₂ := by dsimp [mapTgt] at h2; split at h2 <;> simp_all
          exact D.no_out_out e o₁ o₂ ⟨hs, ht⟩
        | inr c => rw [hw] at h1; cases h1 }

private theorem unfuseDiagram_src_orig_input (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) {w : Fin (unfuseDiagram D ord).numWires}
    {e : Fin D.numWires} (hsp : (unfuseWireEquiv D ord).symm w = .inl e)
    {i : Fin D.numIn} (hs : D.src e = .input i) :
    (unfuseDiagram D ord).src w = .input i := by
  dsimp only [unfuseDiagram]; rw [hsp]; dsimp only
  split
  · rename_i h'; rw [hs] at h'; exact congrArg ZXNode.input (ZXNode.input.inj h'.symm)
  · rename_i h'; rw [hs] at h'; cases h'
  · rename_i h'; rw [hs] at h'; cases h'

private theorem unfuseDiagram_src_orig_spider (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) {w : Fin (unfuseDiagram D ord).numWires}
    {e : Fin D.numWires} (hsp : (unfuseWireEquiv D ord).symm w = .inl e)
    {s : Fin D.numSpiders} (hs : D.src e = .spider s) :
    (unfuseDiagram D ord).src w = .spider (validCopyEquiv D ⟨.inl (e, false), ⟨s, hs⟩⟩) := by
  dsimp only [unfuseDiagram]; rw [hsp]; dsimp only
  split
  · rename_i h'; rw [hs] at h'; cases h'
  · rfl
  · rename_i h'; rw [hs] at h'; cases h'

private theorem unfuseDiagram_src_orig_output (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) {w : Fin (unfuseDiagram D ord).numWires}
    {e : Fin D.numWires} (hsp : (unfuseWireEquiv D ord).symm w = .inl e)
    {o : Fin D.numOut} (hs : D.src e = .output o) :
    (unfuseDiagram D ord).src w = .output o := by
  dsimp only [unfuseDiagram]; rw [hsp]; dsimp only
  split
  · rename_i h'; rw [hs] at h'; cases h'
  · rename_i h'; rw [hs] at h'; cases h'
  · rename_i h'; rw [hs] at h'; exact congrArg ZXNode.output (ZXNode.output.inj h'.symm)

private theorem unfuseDiagram_tgt_orig_input (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) {w : Fin (unfuseDiagram D ord).numWires}
    {e : Fin D.numWires} (hsp : (unfuseWireEquiv D ord).symm w = .inl e)
    {i : Fin D.numIn} (ht : D.tgt e = .input i) :
    (unfuseDiagram D ord).tgt w = .input i := by
  dsimp only [unfuseDiagram]; rw [hsp]; dsimp only
  split
  · rename_i h'; rw [ht] at h'; exact congrArg ZXNode.input (ZXNode.input.inj h'.symm)
  · rename_i h'; rw [ht] at h'; cases h'
  · rename_i h'; rw [ht] at h'; cases h'

private theorem unfuseDiagram_tgt_orig_spider (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) {w : Fin (unfuseDiagram D ord).numWires}
    {e : Fin D.numWires} (hsp : (unfuseWireEquiv D ord).symm w = .inl e)
    {s : Fin D.numSpiders} (ht : D.tgt e = .spider s) :
    (unfuseDiagram D ord).tgt w = .spider (validCopyEquiv D ⟨.inl (e, true), ⟨s, ht⟩⟩) := by
  dsimp only [unfuseDiagram]; rw [hsp]; dsimp only
  split
  · rename_i h'; rw [ht] at h'; cases h'
  · rfl
  · rename_i h'; rw [ht] at h'; cases h'

private theorem unfuseDiagram_tgt_orig_output (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) {w : Fin (unfuseDiagram D ord).numWires}
    {e : Fin D.numWires} (hsp : (unfuseWireEquiv D ord).symm w = .inl e)
    {o : Fin D.numOut} (ht : D.tgt e = .output o) :
    (unfuseDiagram D ord).tgt w = .output o := by
  dsimp only [unfuseDiagram]; rw [hsp]; dsimp only
  split
  · rename_i h'; rw [ht] at h'; cases h'
  · rename_i h'; rw [ht] at h'; cases h'
  · rename_i h'; rw [ht] at h'; exact congrArg ZXNode.output (ZXNode.output.inj h'.symm)

/-- Every diagram produced by `unfuseDiagram D ord` is fusion-equivalent to `D`
(`main.tex:650, 657`). -/
theorem isFusionEquiv_unfuseDiagram (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires) :
    IsFusionEquiv (unfuseDiagram D ord) D := by
  classical
  let eCopy : ValidCopy D ≃ Fin (unfuseDiagram D ord).numSpiders := validCopyEquiv D
  let eWire : (Fin D.numWires ⊕ ChainCopy D ord) ≃ Fin (unfuseDiagram D ord).numWires :=
    unfuseWireEquiv D ord
  let owner' : Fin (unfuseDiagram D ord).numSpiders → Fin D.numSpiders :=
    fun s ↦ copyOwner (eCopy.symm s)
  let rank' : Fin (unfuseDiagram D ord).numSpiders → ℕ :=
    fun s ↦ copyX ord (eCopy.symm s)
  have hprev_iff : ∀ s : Fin (unfuseDiagram D ord).numSpiders,
      (∃ t, owner' t = owner' s ∧ rank' t < rank' s) ↔ hasPrevCopy ord (eCopy.symm s) := by
    intro s
    constructor
    · rintro ⟨t, ho, hlt⟩; exact ⟨eCopy.symm t, ho, hlt⟩
    · rintro ⟨c', ho, hlt⟩; exact ⟨eCopy c', by simp [owner', ho], by simp [rank', hlt]⟩
  let eChain : ChainCopy D ord ≃
      {s : Fin (unfuseDiagram D ord).numSpiders // ∃ t, owner' t = owner' s ∧ rank' t < rank' s} :=
    { toFun := fun c ↦ ⟨eCopy c.1, (hprev_iff (eCopy c.1)).mpr (by simpa using c.2)⟩
      invFun := fun s ↦ ⟨eCopy.symm s.1, (hprev_iff s.1).mp s.2⟩
      left_inv := fun c ↦ Subtype.ext (eCopy.symm_apply_apply c.1)
      right_inv := fun s ↦ Subtype.ext (eCopy.apply_symm_apply s.1) }
  let F : FiberUnfusing D (unfuseDiagram D ord) :=
    { hIn := rfl
      hOut := rfl
      owner := owner'
      owner_surj := fun s ↦ by
        obtain ⟨c, hc⟩ := copyOwner_surjective D s
        exact ⟨eCopy c, by simp [owner', hc]⟩
      rank := rank'
      rank_inj := fun a b h ↦ eCopy.symm.injective (copyX_injective ord h)
      color_eq := fun _ ↦ rfl
      phase_eq := fun s ↦ by
        change (if hasPrevCopy ord (eCopy.symm s) then 0 else D.phase (owner' s)) = _
        by_cases h : hasPrevCopy ord (eCopy.symm s)
        · simp [h, (hprev_iff s).mpr h]
        · simp [h, mt (hprev_iff s).mp h]
      wireSplit := eWire.symm.trans (Equiv.sumCongr (Equiv.refl _) eChain)
      orig_kind := fun e ↦ by
        change (match eWire.symm (eWire (.inl e)) with
          | .inl e' => D.wireKind e' | .inr _ => WireKind.regular) = _
        simp
      orig_src := fun e ↦ by
        have hsp : (unfuseWireEquiv D ord).symm
            ((eWire.symm.trans (Equiv.sumCongr (Equiv.refl _) eChain)).symm (.inl e)) = .inl e := by
          simp only [eWire, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm, Equiv.refl_apply]
          exact (unfuseWireEquiv D ord).symm.apply_symm_apply (.inl e)
        have hcases : (∃ i, D.src e = .input i) ∨ (∃ s, D.src e = .spider s) ∨
            (∃ o, D.src e = .output o) := by cases D.src e <;> simp
        rcases hcases with ⟨i, hs⟩ | ⟨s, hs⟩ | ⟨o, hs⟩
        · rw [unfuseDiagram_src_orig_input D ord hsp hs, hs]; rfl
        · rw [unfuseDiagram_src_orig_spider D ord hsp hs]
          change ZXNode.spider (copyOwner ((validCopyEquiv D).symm (validCopyEquiv D _))) = D.src e
          rw [Equiv.symm_apply_apply, copyOwner_src hs, hs]
        · rw [unfuseDiagram_src_orig_output D ord hsp hs, hs]; rfl
      orig_tgt := fun e ↦ by
        have hsp : (unfuseWireEquiv D ord).symm
            ((eWire.symm.trans (Equiv.sumCongr (Equiv.refl _) eChain)).symm (.inl e)) = .inl e := by
          simp only [eWire, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm, Equiv.refl_apply]
          exact (unfuseWireEquiv D ord).symm.apply_symm_apply (.inl e)
        have hcases : (∃ i, D.tgt e = .input i) ∨ (∃ s, D.tgt e = .spider s) ∨
            (∃ o, D.tgt e = .output o) := by cases D.tgt e <;> simp
        rcases hcases with ⟨i, ht⟩ | ⟨s, ht⟩ | ⟨o, ht⟩
        · rw [unfuseDiagram_tgt_orig_input D ord hsp ht, ht]; rfl
        · rw [unfuseDiagram_tgt_orig_spider D ord hsp ht]
          change ZXNode.spider (copyOwner ((validCopyEquiv D).symm (validCopyEquiv D _))) = D.tgt e
          rw [Equiv.symm_apply_apply, copyOwner_tgt ht, ht]
        · rw [unfuseDiagram_tgt_orig_output D ord hsp ht, ht]; rfl
      chain_kind := fun c ↦ by
        change (match eWire.symm (eWire (.inr (eChain.symm c))) with
          | .inl e' => D.wireKind e' | .inr _ => WireKind.regular) = .regular
        simp
      chain_src := fun c ↦ by
        change ∃ p, (match eWire.symm (eWire (.inr (eChain.symm c))) with
          | .inl e' =>
            match h : D.src e' with
            | ZXNode.input i => ZXNode.input i
            | ZXNode.spider s => ZXNode.spider (eCopy ⟨.inl (e', false), ⟨s, h⟩⟩)
            | ZXNode.output o => ZXNode.output o
          | .inr ch => ZXNode.spider (eCopy (prevCopy ord ch))) = ZXNode.spider p ∧ _
        simp only [Equiv.symm_apply_apply]
        have hsp := prevCopy_spec ord (eChain.symm c)
        refine ⟨eCopy (prevCopy ord (eChain.symm c)), rfl, ?_, ?_⟩
        · dsimp only [owner', eChain]; rw [Equiv.symm_apply_apply]; exact hsp.1
        · dsimp only [rank', eChain]; rw [Equiv.symm_apply_apply]; exact hsp.2.1
      chain_tgt := fun c ↦ by
        change (match eWire.symm (eWire (.inr (eChain.symm c))) with
          | .inl e' =>
            match h : D.tgt e' with
            | ZXNode.input i => ZXNode.input i
            | ZXNode.spider s => ZXNode.spider (eCopy ⟨.inl (e', true), ⟨s, h⟩⟩)
            | ZXNode.output o => ZXNode.output o
          | .inr ch => ZXNode.spider (eCopy ch.1)) = ZXNode.spider c.1
        simp only [Equiv.symm_apply_apply]
        exact congrArg ZXNode.spider (eCopy.apply_symm_apply c.1) }
  exact isFusionEquiv_of_fiberUnfusing F

/-- Straight-wire 2D layout produced by Algorithm 1 for `unfuseDiagram D ord` (`main.tex:660-661`).
-/
noncomputable def unfuseLayout (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires) :
    ZXLayout (unfuseDiagram D ord) :=
  let eCopy := validCopyEquiv D
  let W := 2 * D.numWires + D.numSpiders + 1
  let xc : (unfuseDiagram D ord).Node → ℕ := fun
    | .input _ => 0
    | .spider s => copyX ord (eCopy.symm s)
    | .output _ => W
  { width := W
    width_pos := by omega
    xCoord := xc
    input_x := fun _ ↦ rfl
    output_x := fun _ ↦ rfl
    spider_x_pos := fun s ↦ copyX_pos ord (eCopy.symm s)
    spider_x_lt := fun s ↦ copyX_lt ord (eCopy.symm s)
    wirePath := fun w ↦ [xc ((unfuseDiagram D ord).src w), xc ((unfuseDiagram D ord).tgt w)]
    wirePath_len := fun _ ↦ le_rfl
    wirePath_head := fun _ ↦ rfl
    wirePath_last := fun _ ↦ rfl
    wirePath_bounds := fun w x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · cases (unfuseDiagram D ord).src w with
        | input _ => exact Nat.zero_le _
        | spider s => exact (copyX_lt ord (eCopy.symm s)).le
        | output _ => exact le_rfl
      · cases (unfuseDiagram D ord).tgt w with
        | input _ => exact Nat.zero_le _
        | spider s => exact (copyX_lt ord (eCopy.symm s)).le
        | output _ => exact le_rfl
    no_vertical_wire := fun w k hk ↦ by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      intro heq
      have hinj : Function.Injective (fun s : Fin (unfuseDiagram D ord).numSpiders ↦
          xc (.spider s)) := fun a b h ↦ eCopy.symm.injective (copyX_injective ord h)
      cases hs : (unfuseDiagram D ord).src w <;> cases ht : (unfuseDiagram D ord).tgt w
      · exact (unfuseDiagram D ord).no_in_in w _ _ ⟨hs, ht⟩
      · rw [hs, ht] at heq; have := copyX_pos ord (eCopy.symm ‹_›); dsimp [xc] at heq; omega
      · rw [hs, ht] at heq; dsimp [xc, W] at heq; omega
      · rw [hs, ht] at heq; have := copyX_pos ord (eCopy.symm ‹_›); dsimp [xc] at heq; omega
      · rw [hs, ht] at heq; exact (unfuseDiagram D ord).loopless w (by rw [hs, ht, hinj heq])
      · rw [hs, ht] at heq; have := copyX_lt ord (eCopy.symm ‹_›); dsimp [xc, W] at heq; omega
      · rw [hs, ht] at heq; dsimp [xc, W] at heq; omega
      · rw [hs, ht] at heq; have := copyX_lt ord (eCopy.symm ‹_›); dsimp [xc, W] at heq; omega
      · exact (unfuseDiagram D ord).no_out_out w _ _ ⟨hs, ht⟩ }

/-- Predicate identifying the non-horizontal (original spider-to-spider) wires in
`unfuseDiagram D ord`. -/
def isNonHorizontalWire (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (w : Fin (unfuseDiagram D ord).numWires) : Prop :=
  match (unfuseWireEquiv D ord).symm w with
  | .inl e => (∃ s₁, D.src e = .spider s₁) ∧ (∃ s₂, D.tgt e = .spider s₂)
  | .inr _ => False

/-- Number of horizontal wires (input wires, output wires, and spider-fusion chain wires) crossing
vertical cut `c + 1/2` in `unfuseLayout D ord`. -/
noncomputable def horizontalCutCount (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ℕ) : ℕ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w ↦ ¬ isNonHorizontalWire D ord w),
    segCrossCount ((unfuseLayout D ord).wirePath w) c

/-- Number of non-horizontal (spider-to-spider) wires crossing vertical cut `c + 1/2` in
`unfuseLayout D ord`. -/
noncomputable def nonHorizontalCutCount (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ℕ) : ℕ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w ↦ isNonHorizontalWire D ord w),
    segCrossCount ((unfuseLayout D ord).wirePath w) c

/-- Vertical cuts decompose additively into horizontal and non-horizontal wire crossings. -/
theorem verticalCutCount_eq_horizontal_add_nonHorizontal (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) (c : ℕ) :
    (unfuseLayout D ord).verticalCutCount c =
      horizontalCutCount D ord c + nonHorizontalCutCount D ord c := by
  classical
  rw [(unfuseLayout D ord).verticalCutCount_eq_sum]
  unfold horizontalCutCount nonHorizontalCutCount
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun w ↦ isNonHorizontalWire D ord w) _).symm

private theorem unfuseLayout_xCoord_src_orig (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) {w : Fin (unfuseDiagram D ord).numWires}
    {e : Fin D.numWires} (hsp : (unfuseWireEquiv D ord).symm w = .inl e) :
    (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w) =
      match D.src e with
      | .input _ => 0
      | .spider _ => 2 * (ord e).1 + 1
      | .output _ => 2 * D.numWires + D.numSpiders + 1 := by
  have hcases : (∃ i, D.src e = .input i) ∨ (∃ s, D.src e = .spider s) ∨
      (∃ o, D.src e = .output o) := by
    cases D.src e <;> simp
  rcases hcases with ⟨i, hs⟩ | ⟨s, hs⟩ | ⟨o, hs⟩
  · rw [unfuseDiagram_src_orig_input D ord hsp hs, hs]; rfl
  · rw [unfuseDiagram_src_orig_spider D ord hsp hs]
    simp only [unfuseLayout, Equiv.symm_apply_apply, copyX, rawCopyX]
    rw [hs]
  · rw [unfuseDiagram_src_orig_output D ord hsp hs, hs]; rfl

private theorem unfuseLayout_xCoord_tgt_orig (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) {w : Fin (unfuseDiagram D ord).numWires}
    {e : Fin D.numWires} (hsp : (unfuseWireEquiv D ord).symm w = .inl e) :
    (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w) =
      match D.tgt e with
      | .input _ => 0
      | .spider _ =>
        match D.src e with | .spider _ => 2 * (ord e).1 + 2 | _ => 2 * (ord e).1 + 1
      | .output _ => 2 * D.numWires + D.numSpiders + 1 := by
  have hcases : (∃ i, D.tgt e = .input i) ∨ (∃ s, D.tgt e = .spider s) ∨
      (∃ o, D.tgt e = .output o) := by
    cases D.tgt e <;> simp
  rcases hcases with ⟨i, ht⟩ | ⟨s, ht⟩ | ⟨o, ht⟩
  · rw [unfuseDiagram_tgt_orig_input D ord hsp ht, ht]; rfl
  · rw [unfuseDiagram_tgt_orig_spider D ord hsp ht]
    simp only [unfuseLayout, Equiv.symm_apply_apply, copyX, rawCopyX]
    rw [ht]
  · rw [unfuseDiagram_tgt_orig_output D ord hsp ht, ht]; rfl

/-- Every vertical cut of `unfuseLayout D ord` intersects at most one non-horizontal wire
(`main.tex:695`). -/
theorem nonHorizontalCutCount_le_one (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ℕ) : nonHorizontalCutCount D ord c ≤ 1 := by
  classical
  let eWire := unfuseWireEquiv D ord
  unfold nonHorizontalCutCount
  have hterm : ∀ w ∈ Finset.univ.filter (fun w ↦ isNonHorizontalWire D ord w),
      segCrossCount ((unfuseLayout D ord).wirePath w) c =
        if ∃ e : Fin D.numWires, eWire.symm w = .inl e ∧ c = 2 * (ord e).1 + 1 then 1 else 0 := by
    intro w hw
    have hnh := (Finset.mem_filter.mp hw).2
    unfold isNonHorizontalWire at hnh
    cases hsp : eWire.symm w with
    | inr _ => simp [eWire, hsp] at hnh
    | inl e =>
      simp only [eWire, hsp] at hnh
      obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := hnh
      change segCrossCount [(unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w),
        (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)] c = _
      rw [segCrossCount_pair]
      have hxs : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w) =
          2 * (ord e).1 + 1 := by
        rw [unfuseLayout_xCoord_src_orig D ord hsp, hs₁]
      have hxt : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w) =
          2 * (ord e).1 + 2 := by
        rw [unfuseLayout_xCoord_tgt_orig D ord hsp, hs₂, hs₁]
      change (if min ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
          ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) ≤ c ∧
          c < max ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
          ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) then 1 else 0) = _
      rw [hxs, hxt]
      congr 1; apply propext
      constructor
      · intro h; exact ⟨e, rfl, by omega⟩
      · rintro ⟨e', he', hc⟩
        have : e' = e := Sum.inl.inj he'.symm
        subst this; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  obtain ⟨e₁, he₁, hc₁⟩ := (Finset.mem_filter.mp hw₁).2
  obtain ⟨e₂, he₂, hc₂⟩ := (Finset.mem_filter.mp hw₂).2
  have he : e₁ = e₂ := ord.injective (Fin.ext (by omega))
  exact eWire.symm.injective (by rw [he₁, he₂, he])

/-- If no spider-to-spider wire `e` has `2 * (ord e).1 + 1 = c`, then no non-horizontal wire
crosses vertical cut `c + 1/2`. -/
theorem nonHorizontalCutCount_eq_zero_of_all_ne (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) (c : ℕ)
    (h : ∀ e : Fin D.numWires, (∃ s₁, D.src e = .spider s₁) → (∃ s₂, D.tgt e = .spider s₂) →
      2 * (ord e).1 + 1 ≠ c) :
    nonHorizontalCutCount D ord c = 0 := by
  classical
  let eWire := unfuseWireEquiv D ord
  unfold nonHorizontalCutCount
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hnh := (Finset.mem_filter.mp hw).2
  unfold isNonHorizontalWire at hnh
  cases hsp : eWire.symm w with
  | inr _ => simp [eWire, hsp] at hnh
  | inl e =>
    simp only [eWire, hsp] at hnh
    obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := hnh
    have hne := h e ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    change segCrossCount [(unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w),
      (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)] c = 0
    rw [segCrossCount_pair]
    have hxs : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w) = 2 * (ord e).1 + 1 := by
      rw [unfuseLayout_xCoord_src_orig D ord hsp, hs₁]
    have hxt : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w) = 2 * (ord e).1 + 2 := by
      rw [unfuseLayout_xCoord_tgt_orig D ord hsp, hs₂, hs₁]
    change (if min ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
        ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) ≤ c ∧
        c < max ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
        ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) then 1 else 0) = 0
    rw [hxs, hxt]; split_ifs <;> omega

/-- Every horizontal cut of `unfuseLayout D ord` is bounded by the count of active input/output
wires plus the count of active spiders whose incident wire endpoints straddle cut `c + 1/2`. -/
theorem horizontalCutCount_le_card_active (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) (c : ℕ) :
    horizontalCutCount D ord c ≤
      (Finset.univ.filter fun e : Fin D.numWires ↦
        ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
         (∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
         c < 2 * D.numWires + D.numSpiders + 1) ∨
        ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
         (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
         c < 2 * (ord e).1 + 1) ∨
        ((∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
         (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
         2 * (ord e).1 + 1 ≤ c ∧ c < 2 * D.numWires + D.numSpiders + 1)).card +
      (Finset.univ.filter fun s : Fin D.numSpiders ↦
        (∃ e₁ : Fin D.numWires, (D.src e₁ = .spider s ∨ D.tgt e₁ = .spider s) ∧
          2 * (ord e₁).1 + 1 ≤ c) ∧
        (∃ e₂ : Fin D.numWires,
          (D.src e₂ = .spider s ∧ c < 2 * (ord e₂).1 + 1) ∨
          (D.tgt e₂ = .spider s ∧
            c < match D.src e₂ with
              | .spider _ => 2 * (ord e₂).1 + 2
              | _ => 2 * (ord e₂).1 + 1))).card := by
  classical
  let eWire := unfuseWireEquiv D ord
  unfold horizontalCutCount
  have hterm : ∀ w : Fin (unfuseDiagram D ord).numWires,
      segCrossCount ((unfuseLayout D ord).wirePath w) c =
        if min ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
            ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) ≤ c ∧
            c < max ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
            ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w))
        then 1 else 0 := fun w ↦ segCrossCount_pair _ _ _
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
  let S := Finset.univ.filter fun w : Fin (unfuseDiagram D ord).numWires ↦
    ¬ isNonHorizontalWire D ord w ∧
    min ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
        ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) ≤ c ∧
    c < max ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
        ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w))
  have hS_eq : ((Finset.univ.filter fun w ↦ ¬ isNonHorizontalWire D ord w).filter fun w ↦
      min ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
          ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) ≤ c ∧
      c < max ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
          ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w))).card = S.card := by
    congr 1; ext w; simp [S]
  rw [hS_eq]
  have hS_mem : ∀ w ∈ S, ¬ isNonHorizontalWire D ord w ∧
      min ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
          ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) ≤ c ∧
      c < max ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w))
          ((unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w)) := by
    intro w hw; simpa [S] using hw
  let S_orig : Finset (Fin (unfuseDiagram D ord).numWires) :=
    S.filter fun w ↦ (eWire.symm w).isLeft
  let S_chain : Finset (Fin (unfuseDiagram D ord).numWires) :=
    S.filter fun w ↦ ! (eWire.symm w).isLeft
  have hsplit : S.card = S_orig.card + S_chain.card := by
    have hdisj : Disjoint S_orig S_chain := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hunion : S_orig ∪ S_chain = S := by
      ext w; simp only [Finset.mem_union, S_orig, S_chain]
      cases h : eWire.symm w <;> simp [h]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [hsplit]
  apply Nat.add_le_add
  · let A := Finset.univ.filter fun e : Fin D.numWires ↦
      ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
       (∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
       c < 2 * D.numWires + D.numSpiders + 1) ∨
      ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
       (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
       c < 2 * (ord e).1 + 1) ∨
      ((∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
       (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
       2 * (ord e).1 + 1 ≤ c ∧ c < 2 * D.numWires + D.numSpiders + 1)
    by_cases hne : S_orig.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      have h0 := (Finset.mem_filter.mp hw₀).2
      cases hsp₀ : eWire.symm w₀ with
      | inr _ => simp [hsp₀] at h0
      | inl e₀ =>
        let proj : Fin (unfuseDiagram D ord).numWires → Fin D.numWires := fun w ↦
          match eWire.symm w with | .inl e => e | .inr _ => e₀
        refine Finset.card_le_card_of_injOn proj ?_ ?_
        · intro w hw
          obtain ⟨hwS, hL⟩ := Finset.mem_filter.mp hw
          obtain ⟨hnh', hcross⟩ := hS_mem w hwS
          unfold isNonHorizontalWire at hnh'
          cases hsp : eWire.symm w with
          | inr _ => simp [hsp] at hL
          | inl e =>
            simp only [proj, hsp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [eWire, hsp] at hnh'
            rw [unfuseLayout_xCoord_src_orig D ord hsp, unfuseLayout_xCoord_tgt_orig D ord hsp]
              at hcross
            have hltW : 2 * (ord e).1 + 1 ≤ 2 * D.numWires + D.numSpiders + 1 := by
              have := (ord e).isLt; omega
            cases hs : D.src e <;> cases ht : D.tgt e <;>
              simp only [hs, ht, Nat.zero_min, Nat.min_zero, Nat.zero_max, Nat.max_zero,
                min_eq_left hltW, min_eq_right hltW, max_eq_left hltW, max_eq_right hltW] at hcross
            · exact absurd ⟨hs, ht⟩ (D.no_in_in e _ _)
            · right; left; exact ⟨⟨_, Or.inl rfl⟩, ⟨_, Or.inr rfl⟩, hcross.2⟩
            · left; exact ⟨⟨_, Or.inl rfl⟩, ⟨_, Or.inr rfl⟩, hcross.2⟩
            · right; left; exact ⟨⟨_, Or.inr rfl⟩, ⟨_, Or.inl rfl⟩, hcross.2⟩
            · exact absurd ⟨⟨_, hs⟩, ⟨_, ht⟩⟩ hnh'
            · right; right; exact ⟨⟨_, Or.inr rfl⟩, ⟨_, Or.inl rfl⟩, hcross.1, hcross.2⟩
            · left; exact ⟨⟨_, Or.inr rfl⟩, ⟨_, Or.inl rfl⟩, hcross.2⟩
            · right; right; exact ⟨⟨_, Or.inl rfl⟩, ⟨_, Or.inr rfl⟩, hcross.1, hcross.2⟩
            · exact absurd ⟨hs, ht⟩ (D.no_out_out e _ _)
        · intro w₁ hw₁ w₂ hw₂ heq
          have hL1 := (Finset.mem_filter.mp hw₁).2
          have hL2 := (Finset.mem_filter.mp hw₂).2
          cases h1 : eWire.symm w₁ <;> cases h2 : eWire.symm w₂
          · simp only [proj, h1, h2] at heq
            exact eWire.symm.injective (by rw [h1, h2, heq])
          · simp [h2] at hL2
          · simp [h1] at hL1
          · simp [h1] at hL1
    · change S_orig.card ≤ A.card
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hne : S_chain.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      have hR₀ := (Finset.mem_filter.mp hw₀).2
      cases hsp₀ : eWire.symm w₀ with
      | inl _ => simp [hsp₀] at hR₀
      | inr c₀ =>
        let proj : Fin (unfuseDiagram D ord).numWires → Fin D.numSpiders := fun w ↦
          match eWire.symm w with | .inl _ => copyOwner c₀.1 | .inr c => copyOwner c.1
        refine Finset.card_le_card_of_injOn proj ?_ ?_
        · intro w hw
          obtain ⟨hwS, hR⟩ := Finset.mem_filter.mp hw
          have hcross := (hS_mem w hwS).2
          cases hsp : eWire.symm w with
          | inl _ => simp [hsp] at hR
          | inr ch =>
            simp only [proj, hsp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            have hxs : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w) =
                copyX ord (prevCopy ord ch) := by
              dsimp only [unfuseLayout, unfuseDiagram]
              rw [show (unfuseWireEquiv D ord).symm w = .inr ch from hsp]; simp
            have hxt : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w) =
                copyX ord ch.1 := by
              dsimp only [unfuseLayout, unfuseDiagram]
              rw [show (unfuseWireEquiv D ord).symm w = .inr ch from hsp]; simp
            rw [hxs, hxt] at hcross
            have hlt := (prevCopy_spec ord ch).2.1
            have hown := (prevCopy_spec ord ch).1
            have hle_c : copyX ord (prevCopy ord ch) ≤ c := by omega
            have hc_lt : c < copyX ord ch.1 := by omega
            have hno_iso : ∀ c₁ c₂ : ValidCopy D, copyOwner c₁ = copyOwner c₂ →
                copyX ord c₁ < copyX ord c₂ → (∀ s, c₁.1 ≠ .inr s) ∧ (∀ s, c₂.1 ≠ .inr s) := by
              intro c₁ c₂ ho hlt'
              constructor
              · intro s hs₁
                rcases c₁ with ⟨p₁, h₁⟩; dsimp only at hs₁; subst hs₁
                rcases c₂ with ⟨⟨e₂, b₂⟩ | s₂, h₂⟩
                · cases b₂
                  · obtain ⟨s', hs'⟩ := h₂
                    have : s' = s := (copyOwner_src hs').symm.trans ho.symm
                    exact (h₁ e₂).1 (this ▸ hs')
                  · obtain ⟨s', hs'⟩ := h₂
                    have : s' = s := (copyOwner_tgt hs').symm.trans ho.symm
                    exact (h₁ e₂).2 (this ▸ hs')
                · have : s = s₂ := ho
                  subst this; exact lt_irrefl _ hlt'
              · intro s hs₂
                rcases c₂ with ⟨p₂, h₂⟩; dsimp only at hs₂; subst hs₂
                rcases c₁ with ⟨⟨e₁, b₁⟩ | s₁, h₁⟩
                · cases b₁
                  · obtain ⟨s', hs'⟩ := h₁
                    have : s' = s := (copyOwner_src hs').symm.trans ho
                    exact (h₂ e₁).1 (this ▸ hs')
                  · obtain ⟨s', hs'⟩ := h₁
                    have : s' = s := (copyOwner_tgt hs').symm.trans ho
                    exact (h₂ e₁).2 (this ▸ hs')
                · have : s₁ = s := ho
                  subst this; exact lt_irrefl _ hlt'
            have ⟨h1ni, h2ni⟩ := hno_iso (prevCopy ord ch) ch.1 hown hlt
            constructor
            · rcases hcp₁ : prevCopy ord ch with ⟨⟨e₁, b₁⟩ | s₁, h₁⟩
              · rw [hcp₁] at hle_c hown
                cases b₁
                · obtain ⟨s', hs'⟩ := h₁
                  have heq' : s' = copyOwner ch.1 := (copyOwner_src hs').symm.trans hown
                  refine ⟨e₁, Or.inl (heq' ▸ hs'), ?_⟩
                  dsimp only [copyX, rawCopyX] at hle_c; omega
                · obtain ⟨s', hs'⟩ := h₁
                  have heq' : s' = copyOwner ch.1 := (copyOwner_tgt hs').symm.trans hown
                  refine ⟨e₁, Or.inr (heq' ▸ hs'), ?_⟩
                  dsimp only [copyX, rawCopyX] at hle_c
                  cases h' : D.src e₁ <;> simp only [h'] at hle_c <;> omega
              · exact absurd (congrArg Subtype.val hcp₁) (h1ni s₁)
            · rcases hcp₂ : ch.1 with ⟨⟨e₂, b₂⟩ | s₂, h₂⟩
              · rw [hcp₂] at hc_lt
                cases b₂
                · obtain ⟨s', hs'⟩ := h₂
                  refine ⟨e₂, Or.inl ⟨?_, ?_⟩⟩
                  · rw [copyOwner_src hs']; exact hs'
                  · dsimp only [copyX, rawCopyX] at hc_lt; omega
                · obtain ⟨s', hs'⟩ := h₂
                  refine ⟨e₂, Or.inr ⟨?_, ?_⟩⟩
                  · rw [copyOwner_tgt hs']; exact hs'
                  · dsimp only [copyX, rawCopyX] at hc_lt; exact hc_lt
              · exact absurd (congrArg Subtype.val hcp₂) (h2ni s₂)
        · intro w₁ hw₁ w₂ hw₂ heq
          obtain ⟨hwS₁, hR₁⟩ := Finset.mem_filter.mp hw₁
          obtain ⟨hwS₂, hR₂⟩ := Finset.mem_filter.mp hw₂
          have hc₁ := (hS_mem w₁ hwS₁).2
          have hc₂ := (hS_mem w₂ hwS₂).2
          cases h1 : eWire.symm w₁ <;> cases h2 : eWire.symm w₂
          · simp [h1] at hR₁
          · simp [h1] at hR₁
          · simp [h2] at hR₂
          · rename_i ch₁ ch₂
            simp only [proj, h1, h2] at heq
            have hxs1 : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w₁) =
                copyX ord (prevCopy ord ch₁) := by
              dsimp only [unfuseLayout, unfuseDiagram]
              rw [show (unfuseWireEquiv D ord).symm w₁ = .inr ch₁ from h1]; simp
            have hxt1 : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w₁) =
                copyX ord ch₁.1 := by
              dsimp only [unfuseLayout, unfuseDiagram]
              rw [show (unfuseWireEquiv D ord).symm w₁ = .inr ch₁ from h1]; simp
            have hxs2 : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).src w₂) =
                copyX ord (prevCopy ord ch₂) := by
              dsimp only [unfuseLayout, unfuseDiagram]
              rw [show (unfuseWireEquiv D ord).symm w₂ = .inr ch₂ from h2]; simp
            have hxt2 : (unfuseLayout D ord).xCoord ((unfuseDiagram D ord).tgt w₂) =
                copyX ord ch₂.1 := by
              dsimp only [unfuseLayout, unfuseDiagram]
              rw [show (unfuseWireEquiv D ord).symm w₂ = .inr ch₂ from h2]; simp
            rw [hxs1, hxt1] at hc₁; rw [hxs2, hxt2] at hc₂
            have hlt1 := (prevCopy_spec ord ch₁).2.1
            have hlt2 := (prevCopy_spec ord ch₂).2.1
            have h1' : copyX ord (prevCopy ord ch₁) ≤ c ∧ c < copyX ord ch₁.1 := by omega
            have h2' : copyX ord (prevCopy ord ch₂) ≤ c ∧ c < copyX ord ch₂.1 := by omega
            have hch_eq : ch₁ = ch₂ := by
              apply Subtype.ext
              apply copyX_injective ord
              rcases lt_trichotomy (copyX ord ch₁.1) (copyX ord ch₂.1) with hlt | hEq | hgt
              · have := (prevCopy_spec ord ch₂).2.2 ch₁.1 heq hlt; omega
              · exact hEq
              · have := (prevCopy_spec ord ch₁).2.2 ch₂.1 heq.symm hgt; omega
            exact eWire.symm.injective (by rw [h1, h2, hch_eq])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Sorting key `max (f (src e)) (f (tgt e))` used by Algorithm 1 to order wires from a vertex
ordering `f` of `D.signatureGraph`. -/
def wireKey (D : ZXDiagram) (f : VertexOrdering D.Node) (e : Fin D.numWires) : ℕ :=
  max (f (D.src e)).1 (f (D.tgt e)).1

/-- Unfolding lemma for `wireKey`. -/
theorem wireKey_eq (D : ZXDiagram) (f : VertexOrdering D.Node) (e : Fin D.numWires) :
    wireKey D f e = max (f (D.src e)).1 (f (D.tgt e)).1 := by rfl

/-- Any `key : Fin m → ℕ` admits a permutation `ord : Fin m ≃ Fin m` sorting `Fin m` in
non-decreasing order of `key`. -/
theorem exists_monotone_wireOrder {m : ℕ} (key : Fin m → ℕ) :
    ∃ ord : Fin m ≃ Fin m, ∀ e₁ e₂ : Fin m, ord e₁ < ord e₂ → key e₁ ≤ key e₂ := by
  obtain ⟨f, hf⟩ := exists_vertexOrdering_monotone key
  let eFin : Fin (Fintype.card (Fin m)) ≃ Fin m := finCongr (Fintype.card_fin m)
  refine ⟨f.trans eFin, fun e₁ e₂ hlt ↦ ?_⟩
  by_contra hgt
  have h1 : f e₂ < f e₁ := hf e₂ e₁ (not_le.mp hgt)
  have h2 : (f e₁).1 < (f e₂).1 := hlt
  have h3 : (f e₂).1 < (f e₁).1 := h1
  omega

end UnfuseConstruction

end Papers.arxiv_2407_10171
