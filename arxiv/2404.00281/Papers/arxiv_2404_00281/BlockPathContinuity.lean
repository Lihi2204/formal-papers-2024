/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.PairedPathFamily

/-!
# Disjoint Sign Positivity and Continuous 1-Factors for Multi-Block Paths

Formalizes the bridge from `IsAllDisjoint` `PairedPathFamily` configurations to
`MultiBlockPathFamily` and the continuity of compatible 1-factors (Section 5,
`stembridge_Mar29.tex`, Definition `\label{continuous1factor}` and
Theorem `\label{pf2}`, lines 971–998 and 1068–1092):

* `arcSign_eq_one_of_isAllDisjoint`, `sign_eq_oneFactorSign_of_isAllDisjoint`: under
  `IsBlockDCompatible`, every `IsAllDisjoint` `PairedPathFamily` has all internal order signs
  equal to `1`.
* `PairedPathFamily.toMultiBlockPathFamily`: converts any `IsAllDisjoint` `PairedPathFamily` under
  `IsBlockDSeparated` into a `MultiBlockPathFamily` with `even_unmatchedU`/`even_unmatchedV`.
* `isContinuousOneFactor_of_uvPaired_iff`, `isContinuousOneFactor_of_uvPaired_eq`: every
  admissible 1-factor compatible with a `MultiBlockPathFamily` under `IsBlockDCompatible` satisfies
  `IsContinuousOneFactor`.

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

section DisjointToMultiBlock

variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}
  {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
  {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
  {M : ℕ} {heven : ∑ k, r k + ∑ l, s l = 2 * M}

/-- Under `IsBlockDCompatible`, every arc of an `IsAllDisjoint` `PairedPathFamily` has
`arcSign = 1`. -/
theorem arcSign_eq_one_of_isAllDisjoint (τ : BlockOrder m n)
    (hcomp : IsBlockDCompatible D τ u v I J) (cfg : PairedPathFamily D u v I J heven)
    (hAll : cfg.IsAllDisjoint) {arc : Fin (2 * M) × Fin (2 * M)} (harc : arc ∈ cfg.π.arcSet) :
    cfg.arcSign arc = 1 := by
  rcases arc with ⟨x₁', x₂'⟩
  let e := pfaffianIdxEquiv r s heven
  obtain ⟨hlt, hπ⟩ := Matrix.OneFactor.mem_arcSet.mp harc
  obtain ⟨x₁, hx₁⟩ := e.surjective x₁'; obtain ⟨x₂, hx₂⟩ := e.surjective x₂'
  rw [← hx₁, ← hx₂] at hlt hπ ⊢
  rcases x₁ with ⟨k₁, i₁⟩ | ⟨l₁, j₁⟩ <;> rcases x₂ with ⟨k₂, i₂⟩ | ⟨l₂, j₂⟩
  · have hblk : k₁ = k₂ := (isAdmissibleOneFactor_iff.mp cfg.adm).1 ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hπ
    subst hblk
    have h12 : (⟨k₁, i₁⟩ : SrcIdx r) ≠ ⟨k₁, i₂⟩ :=
      fun heq ↦ hlt.ne (congrArg (fun a ↦ e (.inl a)) heq)
    have hlt_a : i₁ < i₂ := by
      have hlt_e := (pfaffianIdxEquiv_inl_lt_inl_iff r s heven).mp hlt
      rcases hlt_e with hlt1 | ⟨_, h2⟩
      · exact (lt_irrefl _ hlt1).elim
      · exact h2
    have hL1 := cfg.endU_isLeft_of_inl_pair hπ
    have hL2 := cfg.endU_isLeft_of_inl_pair (cfg.π.apply_eq_iff.mp hπ)
    rcases hU1 : cfg.endU ⟨k₁, i₁⟩ with α₁ | c; swap; · simp [hU1] at hL1
    rcases hU2 : cfg.endU ⟨k₁, i₂⟩ with α₂ | c; swap; · simp [hU2] at hL2
    have hα_lt : α₁ < α₂ := by
      by_contra hnot
      have hdisj := PairedPathFamily.isUDisjoint_iff.mp
        (PairedPathFamily.isAllDisjoint_iff.mp hAll).1 h12
      rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
      · have h2x2 := hcomp.u_I k₁ hlt_a hgt
        let p₁ : ArrowWalk D.AdjHom (u k₁ i₁) (I k₁ α₁) :=
          castWalk rfl (by simp [hU1]) (cfg.walkU ⟨k₁, i₁⟩)
        let p₂ : ArrowWalk D.AdjHom (u k₁ i₂) (I k₁ α₂) :=
          castWalk rfl (by simp [hU2]) (cfg.walkU ⟨k₁, i₂⟩)
        have hdd : AreVertexDisjoint p₁ p₂ := by
          rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
          exact hdisj
        exact h2x2 (i := 0) (i' := 1) (j := 1) (j' := 0) (by decide) (by decide) p₁ p₂ hdd
      · have hpend : I k₁ α₁ = I k₁ α₂ := by rw [heq]
        have hm1 : I k₁ α₁ ∈ (cfg.walkU ⟨k₁, i₁⟩).vertices := by
          simpa [hU1] using
            @_root_.Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ (cfg.walkU ⟨k₁, i₁⟩)
        have hm2 : I k₁ α₁ ∈ (cfg.walkU ⟨k₁, i₂⟩).vertices := by
          rw [hpend]
          simpa [hU2] using
            @_root_.Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ (cfg.walkU ⟨k₁, i₂⟩)
        exact areVertexDisjoint_iff.mp hdisj _ hm1 hm2
    simp [e, PairedPathFamily.arcSign_inl_inl, hU1, hU2, ordSign_of_lt hα_lt]
  · simp [e, PairedPathFamily.arcSign_inl_inr]
  · exact (not_pfaffianIdxEquiv_inr_lt_inl r s heven ⟨l₁, j₁⟩ ⟨k₂, i₂⟩ hlt).elim
  · have hblk : l₁ = l₂ := (isAdmissibleOneFactor_iff.mp cfg.adm).2 ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ hπ
    subst hblk
    have h12 : (⟨l₁, j₁⟩ : TgtIdx s) ≠ ⟨l₁, j₂⟩ :=
      fun heq ↦ hlt.ne (congrArg (fun c ↦ e (.inr c)) heq)
    have hlt_c : j₂ < j₁ := by
      have hlt_e := (pfaffianIdxEquiv_inr_lt_inr_iff r s heven).mp hlt
      rcases hlt_e with hlt1 | ⟨_, h2⟩
      · exact (lt_irrefl _ hlt1).elim
      · exact h2
    have hL1 := cfg.startV_isLeft_of_inr_pair hπ
    have hL2 := cfg.startV_isLeft_of_inr_pair (cfg.π.apply_eq_iff.mp hπ)
    rcases hV1 : cfg.startV ⟨l₁, j₁⟩ with β₁ | a; swap; · simp [hV1] at hL1
    rcases hV2 : cfg.startV ⟨l₁, j₂⟩ with β₂ | a; swap; · simp [hV2] at hL2
    have hβ_lt : β₂ < β₁ := by
      by_contra hnot
      have hdisj := PairedPathFamily.isVDisjoint_iff.mp
        (PairedPathFamily.isAllDisjoint_iff.mp hAll).2 h12
      rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
      · have h2x2 := hcomp.J_v l₁ hgt hlt_c
        let q₁ : ArrowWalk D.AdjHom (J l₁ β₁) (v l₁ j₁) :=
          castWalk (by simp [hV1]) rfl (cfg.walkV ⟨l₁, j₁⟩)
        let q₂ : ArrowWalk D.AdjHom (J l₁ β₂) (v l₁ j₂) :=
          castWalk (by simp [hV2]) rfl (cfg.walkV ⟨l₁, j₂⟩)
        have hdd : AreVertexDisjoint q₁ q₂ := by
          rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
          exact hdisj
        exact h2x2 (i := 0) (i' := 1) (j := 1) (j' := 0) (by decide) (by decide) q₁ q₂ hdd
      · have hpst : J l₁ β₁ = J l₁ β₂ := by rw [← heq]
        have hm1 : J l₁ β₁ ∈ (cfg.walkV ⟨l₁, j₁⟩).vertices := by
          simpa [hV1] using
            @_root_.Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ (cfg.walkV ⟨l₁, j₁⟩)
        have hm2 : J l₁ β₁ ∈ (cfg.walkV ⟨l₁, j₂⟩).vertices := by
          rw [hpst]
          simpa [hV2] using
            @_root_.Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ (cfg.walkV ⟨l₁, j₂⟩)
        exact areVertexDisjoint_iff.mp hdisj _ hm1 hm2
    simp [e, PairedPathFamily.arcSign_inr_inr, hV1, hV2, ordSign_of_lt hβ_lt]

/-- Under `IsBlockDCompatible`, `cfg.sign = (Matrix.oneFactorSign cfg.π : ℤ)` for every
`IsAllDisjoint` `PairedPathFamily`. -/
theorem sign_eq_oneFactorSign_of_isAllDisjoint (τ : BlockOrder m n)
    (hcomp : IsBlockDCompatible D τ u v I J) (cfg : PairedPathFamily D u v I J heven)
    (hAll : cfg.IsAllDisjoint) :
    cfg.sign = (Matrix.oneFactorSign cfg.π : ℤ) := by
  rw [PairedPathFamily.sign_def, Finset.prod_eq_one (fun arc harc ↦
    arcSign_eq_one_of_isAllDisjoint τ hcomp cfg hAll harc), mul_one]

private lemma even_card_of_involutive {α : Type*} (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hne : ∀ x ∈ S, f x ≠ x) (hinv : ∀ x ∈ S, f (f x) = x) :
    Even S.card := by
  classical
  have hrec : ∀ N : ℕ, ∀ S : Finset α, S.card = N →
      (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f x ≠ x) → (∀ x ∈ S, f (f x) = x) → Even S.card := by
    intro N; induction N using Nat.strongRecOn with
    | ind N ih =>
      intro S hN hm hn hi
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨0, by simp⟩
      · have hfx := hm x hx; have hfx_ne := hn x hx
        let S' := (S.erase x).erase (f x)
        have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
        have hcard : S'.card + 2 = S.card := by
          rw [Finset.card_erase_of_mem hfx', Finset.card_erase_of_mem hx]
          have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨x, hx, f x, hfx, hfx_ne.symm⟩
          omega
        have hm' : ∀ y ∈ S', f y ∈ S' := fun y hy ↦ by
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨fun hfy ↦ hy2.1 ?_, Finset.mem_erase.mpr
            ⟨fun hfy ↦ hy1.1 ?_, hm y hy2.2⟩⟩
          · rw [← hi y hy2.2, hfy, hi x hx]
          · rw [← hi y hy2.2, hfy]
        have hev := ih S'.card (by omega) S' rfl hm'
          (fun y hy ↦ hn y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
          (fun y hy ↦ hi y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        obtain ⟨k, hk⟩ := hev; exact ⟨k + 1, by omega⟩
  exact hrec S.card S rfl hmem hne hinv

private lemma sigma_mk_cast {α : Type*} {β : α → Type*} {x : α} (s : Σ a, β a) (h : s.1 = x) :
    (⟨x, h ▸ s.2⟩ : Σ a, β a) = s := by
  cases s; subst h; rfl

private noncomputable def unmatchedPartnerU (cfg : PairedPathFamily D u v I J heven) (k : Fin m)
    (i : Fin (r k)) : Fin (r k) :=
  let e := pfaffianIdxEquiv r s heven
  match e.symm (cfg.π (e (.inl ⟨k, i⟩))) with
  | .inl b => if h : b.1 = k then h ▸ b.2 else i
  | .inr _ => i

private lemma unmatchedPartnerU_spec (cfg : PairedPathFamily D u v I J heven) (k : Fin m)
    {i : Fin (r k)} (hi : (cfg.endU ⟨k, i⟩).isLeft) :
    (cfg.endU ⟨k, unmatchedPartnerU cfg k i⟩).isLeft ∧
      unmatchedPartnerU cfg k i ≠ i ∧
      unmatchedPartnerU cfg k (unmatchedPartnerU cfg k i) = i := by
  let e := pfaffianIdxEquiv r s heven
  obtain ⟨u', hu'⟩ := e.surjective (cfg.π (e (.inl ⟨k, i⟩)))
  rcases u' with b | c
  · have hblk : b.1 = k := ((isAdmissibleOneFactor_iff.mp cfg.adm).1 ⟨k, i⟩ b hu'.symm).symm
    have hi' : unmatchedPartnerU cfg k i = hblk ▸ b.2 := by
      dsimp only [unmatchedPartnerU, e]; rw [← hu', e.symm_apply_apply]
      dsimp only; rw [dite_eq_left hblk]
    have hb_eq : (⟨k, hblk ▸ b.2⟩ : SrcIdx r) = b := sigma_mk_cast b hblk
    have hπb : cfg.π (e (.inl b)) = e (.inl ⟨k, i⟩) := cfg.π.apply_eq_iff.mp hu'.symm
    have hLb : (cfg.endU b).isLeft := cfg.endU_isLeft_of_inl_pair hπb
    refine ⟨by rw [hi', hb_eq]; exact hLb, fun heq ↦ ?_, ?_⟩
    · apply cfg.π.apply_ne (e (.inl ⟨k, i⟩))
      rw [hu'.symm]; congr 1; apply congrArg Sum.inl
      rw [← hb_eq, ← hi', heq]
    · have hu'' : cfg.π (e (.inl ⟨k, unmatchedPartnerU cfg k i⟩)) = e (.inl ⟨k, i⟩) := by
        rw [hi', hb_eq, hπb]
      let j := unmatchedPartnerU cfg k i
      have hj : (pfaffianIdxEquiv r s heven).symm
          (cfg.π (pfaffianIdxEquiv r s heven (.inl ⟨k, j⟩))) = .inl ⟨k, i⟩ := by
        change e.symm (cfg.π (e (.inl ⟨k, unmatchedPartnerU cfg k i⟩))) = .inl ⟨k, i⟩
        rw [hu'', e.symm_apply_apply]
      change unmatchedPartnerU cfg k j = i
      unfold unmatchedPartnerU
      dsimp only
      rw [hj]; dsimp only; exact dite_eq_left rfl
  · exfalso
    have hU : cfg.endU ⟨k, i⟩ = .inr c :=
      (cfg.endU_inr_iff ⟨k, i⟩ c).mpr (uvPaired_iff.mpr hu'.symm)
    rw [hU] at hi; exact absurd hi (by simp)

private noncomputable def unmatchedPartnerV (cfg : PairedPathFamily D u v I J heven) (l : Fin n)
    (j : Fin (s l)) : Fin (s l) :=
  let e := pfaffianIdxEquiv r s heven
  match e.symm (cfg.π (e (.inr ⟨l, j⟩))) with
  | .inr d => if h : d.1 = l then h ▸ d.2 else j
  | .inl _ => j

private lemma unmatchedPartnerV_spec (cfg : PairedPathFamily D u v I J heven) (l : Fin n)
    {j : Fin (s l)} (hj : (cfg.startV ⟨l, j⟩).isLeft) :
    (cfg.startV ⟨l, unmatchedPartnerV cfg l j⟩).isLeft ∧
      unmatchedPartnerV cfg l j ≠ j ∧
      unmatchedPartnerV cfg l (unmatchedPartnerV cfg l j) = j := by
  let e := pfaffianIdxEquiv r s heven
  obtain ⟨u', hu'⟩ := e.surjective (cfg.π (e (.inr ⟨l, j⟩)))
  rcases u' with a | d
  · exfalso
    have hV : cfg.startV ⟨l, j⟩ = .inr a :=
      (cfg.startV_inr_iff ⟨l, j⟩ a).mpr (uvPaired_iff.mpr (cfg.π.apply_eq_iff.mp hu'.symm))
    rw [hV] at hj; exact absurd hj (by simp)
  · have hblk : d.1 = l := ((isAdmissibleOneFactor_iff.mp cfg.adm).2 ⟨l, j⟩ d hu'.symm).symm
    have hj' : unmatchedPartnerV cfg l j = hblk ▸ d.2 := by
      dsimp only [unmatchedPartnerV, e]; rw [← hu', e.symm_apply_apply]
      dsimp only; rw [dite_eq_left hblk]
    have hd_eq : (⟨l, hblk ▸ d.2⟩ : TgtIdx s) = d := sigma_mk_cast d hblk
    have hπd : cfg.π (e (.inr d)) = e (.inr ⟨l, j⟩) := cfg.π.apply_eq_iff.mp hu'.symm
    have hLd : (cfg.startV d).isLeft := cfg.startV_isLeft_of_inr_pair hπd
    refine ⟨by rw [hj', hd_eq]; exact hLd, fun heq ↦ ?_, ?_⟩
    · apply cfg.π.apply_ne (e (.inr ⟨l, j⟩))
      rw [hu'.symm]; congr 1; apply congrArg Sum.inr
      rw [← hd_eq, ← hj', heq]
    · have hu'' : cfg.π (e (.inr ⟨l, unmatchedPartnerV cfg l j⟩)) = e (.inr ⟨l, j⟩) := by
        rw [hj', hd_eq, hπd]
      let j' := unmatchedPartnerV cfg l j
      have hj'' : (pfaffianIdxEquiv r s heven).symm
          (cfg.π (pfaffianIdxEquiv r s heven (.inr ⟨l, j'⟩))) = .inr ⟨l, j⟩ := by
        change e.symm (cfg.π (e (.inr ⟨l, unmatchedPartnerV cfg l j⟩))) = .inr ⟨l, j⟩
        rw [hu'', e.symm_apply_apply]
      change unmatchedPartnerV cfg l j' = j
      unfold unmatchedPartnerV
      dsimp only
      rw [hj'']; dsimp only; exact dite_eq_left rfl

/-- Every `IsAllDisjoint` `PairedPathFamily` under `IsBlockDSeparated` yields a
`MultiBlockPathFamily`. -/
def PairedPathFamily.toMultiBlockPathFamily (hsep : IsBlockDSeparated D u v I J)
    (cfg : PairedPathFamily D u v I J heven) (hAll : cfg.IsAllDisjoint) :
    MultiBlockPathFamily D u v I J where
  endU := cfg.endU
  startV := cfg.startV
  match_iff a c := (cfg.endU_inr_iff a c).trans (cfg.startV_inr_iff c a).symm
  walkU := cfg.walkU
  walkV := cfg.walkV
  walk_match a c h := cfg.walk_match a c ((cfg.endU_inr_iff a c).mp h)
  disjoint_walkU :=
    PairedPathFamily.isUDisjoint_iff.mp (PairedPathFamily.isAllDisjoint_iff.mp hAll).1
  disjoint_walkV :=
    PairedPathFamily.isVDisjoint_iff.mp (PairedPathFamily.isAllDisjoint_iff.mp hAll).2
  disjoint_walkU_walkV a c hne := by
    have hU_cases : (∃ α, cfg.endU a = .inl α) ∨ (∃ c', cfg.endU a = .inr c') :=
      match cfg.endU a with
      | .inl α => Or.inl ⟨α, rfl⟩
      | .inr c' => Or.inr ⟨c', rfl⟩
    have hV_cases : (∃ β, cfg.startV c = .inl β) ∨ (∃ a', cfg.startV c = .inr a') :=
      match cfg.startV c with
      | .inl β => Or.inl ⟨β, rfl⟩
      | .inr a' => Or.inr ⟨a', rfl⟩
    rcases hU_cases with ⟨α, hU⟩ | ⟨c', hU⟩
    · rcases hV_cases with ⟨β, hV⟩ | ⟨a', hV⟩
      · let p : ArrowWalk D.AdjHom (u a.1 a.2) (I a.1 α) :=
          castWalk rfl (by simp [hU]) (cfg.walkU a)
        let q : ArrowWalk D.AdjHom (J c.1 β) (v c.1 c.2) :=
          castWalk (by simp [hV]) rfl (cfg.walkV c)
        have hdisj := (isBlockDSeparated_iff.mp hsep).2.2 a.1 a.2 α c.1 β c.2 p q
        rwa [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
          at hdisj
      · have haa' : a ≠ a' := fun h ↦ hne (by
          rw [← h] at hV; exact (cfg.endU_inr_iff a c).mpr ((cfg.startV_inr_iff c a).mp hV))
        have heq := (cfg.vertices_walkU_eq_walkV.{_, 0} ((cfg.startV_inr_iff c a').mp hV)).1
        rw [areVertexDisjoint_def, ← heq, ← areVertexDisjoint_def]
        exact
          PairedPathFamily.isUDisjoint_iff.mp (PairedPathFamily.isAllDisjoint_iff.mp hAll).1 haa'
    · have hcc' : c' ≠ c := fun h ↦ hne (h ▸ hU)
      have heq := (cfg.vertices_walkU_eq_walkV.{_, 0} ((cfg.endU_inr_iff a c').mp hU)).1
      rw [areVertexDisjoint_def, heq, ← areVertexDisjoint_def]
      exact PairedPathFamily.isVDisjoint_iff.mp (PairedPathFamily.isAllDisjoint_iff.mp hAll).2 hcc'
  even_unmatchedU k := by
    classical
    exact even_card_of_involutive _ (unmatchedPartnerU cfg k)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (unmatchedPartnerU_spec cfg k (Finset.mem_filter.mp hi).2).1⟩)
      (fun i hi ↦ (unmatchedPartnerU_spec cfg k (Finset.mem_filter.mp hi).2).2.1)
      (fun i hi ↦ (unmatchedPartnerU_spec cfg k (Finset.mem_filter.mp hi).2).2.2)
  even_unmatchedV l := by
    classical
    exact even_card_of_involutive _ (unmatchedPartnerV cfg l)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (unmatchedPartnerV_spec cfg l (Finset.mem_filter.mp hj).2).1⟩)
      (fun j hj ↦ (unmatchedPartnerV_spec cfg l (Finset.mem_filter.mp hj).2).2.1)
      (fun j hj ↦ (unmatchedPartnerV_spec cfg l (Finset.mem_filter.mp hj).2).2.2)

@[simp] theorem PairedPathFamily.toMultiBlockPathFamily_endU (hsep : IsBlockDSeparated D u v I J)
    (cfg : PairedPathFamily D u v I J heven) (hAll : cfg.IsAllDisjoint) :
    (cfg.toMultiBlockPathFamily hsep hAll).endU = cfg.endU := by
  unfold PairedPathFamily.toMultiBlockPathFamily; rfl

@[simp] theorem PairedPathFamily.toMultiBlockPathFamily_startV (hsep : IsBlockDSeparated D u v I J)
    (cfg : PairedPathFamily D u v I J heven) (hAll : cfg.IsAllDisjoint) :
    (cfg.toMultiBlockPathFamily hsep hAll).startV = cfg.startV := by
  unfold PairedPathFamily.toMultiBlockPathFamily; rfl

@[simp] theorem PairedPathFamily.toMultiBlockPathFamily_walkU (hsep : IsBlockDSeparated D u v I J)
    (cfg : PairedPathFamily D u v I J heven) (hAll : cfg.IsAllDisjoint) (a : SrcIdx r) :
    HEq ((cfg.toMultiBlockPathFamily hsep hAll).walkU a) (cfg.walkU a) := by
  unfold PairedPathFamily.toMultiBlockPathFamily; rfl

@[simp] theorem PairedPathFamily.toMultiBlockPathFamily_walkV (hsep : IsBlockDSeparated D u v I J)
    (cfg : PairedPathFamily D u v I J heven) (hAll : cfg.IsAllDisjoint) (c : TgtIdx s) :
    HEq ((cfg.toMultiBlockPathFamily hsep hAll).walkV c) (cfg.walkV c) := by
  unfold PairedPathFamily.toMultiBlockPathFamily; rfl

@[simp] theorem PairedPathFamily.toMultiBlockPathFamily_weight {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) (hsep : IsBlockDSeparated D u v I J)
    (cfg : PairedPathFamily D u v I J heven) (hAll : cfg.IsAllDisjoint) :
    (cfg.toMultiBlockPathFamily hsep hAll).weight w = cfg.weight w := by
  rw [MultiBlockPathFamily.weight_def, PairedPathFamily.weight_def]
  rfl

end DisjointToMultiBlock

section ContinuousOneFactor

variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}
  {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
  {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}

private def AdjSrc (r : Fin m → ℕ) (τ : BlockOrder m n) (a₀ a₁ : SrcIdx r) : Prop :=
  srcIdxEquivFin r a₀ < srcIdxEquivFin r a₁ ∧
  (∀ a : SrcIdx r, srcIdxEquivFin r a ≤ srcIdxEquivFin r a₀ ∨
    srcIdxEquivFin r a₁ ≤ srcIdxEquivFin r a) ∧
  (a₀.1 = a₁.1 ∨ (τ.pos (.inl a₀.1)).1 + 1 = (τ.pos (.inl a₁.1)).1)

private def AdjTgt (s : Fin n → ℕ) (τ : BlockOrder m n) (c₀ c₁ : TgtIdx s) : Prop :=
  srcIdxEquivFin s c₀ < srcIdxEquivFin s c₁ ∧
  (∀ c : TgtIdx s, srcIdxEquivFin s c ≤ srcIdxEquivFin s c₀ ∨
    srcIdxEquivFin s c₁ ≤ srcIdxEquivFin s c) ∧
  (c₀.1 = c₁.1 ∨ (τ.pos (.inr c₀.1)).1 + 1 = (τ.pos (.inr c₁.1)).1)

private lemma pos_inl_between {τ : BlockOrder m n} {c₀ c₁ : TgtIdx s} {a : SrcIdx r}
    (hadj : c₀.1 = c₁.1 ∨ (τ.pos (.inr c₀.1)).1 + 1 = (τ.pos (.inr c₁.1)).1)
    (hlt : τ.pos (.inr c₀.1) < τ.pos (.inl a.1)) :
    τ.pos (.inr c₁.1) < τ.pos (.inl a.1) := by
  rcases hadj with heq | hsucc
  · rwa [← heq]
  · refine lt_of_le_of_ne ?_ (fun h ↦ Sum.inr_ne_inl (τ.pos_injective h))
    rw [Fin.le_def]; have : (τ.pos (.inr c₀.1)).1 < (τ.pos (.inl a.1)).1 := hlt; omega

private lemma pos_inl_between_rev {τ : BlockOrder m n} {c₀ c₁ : TgtIdx s} {a : SrcIdx r}
    (hadj : c₀.1 = c₁.1 ∨ (τ.pos (.inr c₀.1)).1 + 1 = (τ.pos (.inr c₁.1)).1)
    (hlt : τ.pos (.inl a.1) < τ.pos (.inr c₁.1)) :
    τ.pos (.inl a.1) < τ.pos (.inr c₀.1) := by
  rcases hadj with heq | hsucc
  · rwa [heq]
  · refine lt_of_le_of_ne ?_ (fun h ↦ Sum.inl_ne_inr (τ.pos_injective h))
    have : (τ.pos (.inl a.1)).1 < (τ.pos (.inr c₁.1)).1 := hlt
    rw [Fin.le_def]; omega

private lemma pos_inr_between {τ : BlockOrder m n} {a₀ a₁ : SrcIdx r} {c : TgtIdx s}
    (hadj : a₀.1 = a₁.1 ∨ (τ.pos (.inl a₀.1)).1 + 1 = (τ.pos (.inl a₁.1)).1)
    (hlt : τ.pos (.inl a₀.1) < τ.pos (.inr c.1)) :
    τ.pos (.inl a₁.1) < τ.pos (.inr c.1) := by
  rcases hadj with heq | hsucc
  · rwa [← heq]
  · refine lt_of_le_of_ne ?_ (fun h ↦ Sum.inl_ne_inr (τ.pos_injective h))
    rw [Fin.le_def]; have : (τ.pos (.inl a₀.1)).1 < (τ.pos (.inr c.1)).1 := hlt; omega

private lemma pos_inr_between_rev {τ : BlockOrder m n} {a₀ a₁ : SrcIdx r} {c : TgtIdx s}
    (hadj : a₀.1 = a₁.1 ∨ (τ.pos (.inl a₀.1)).1 + 1 = (τ.pos (.inl a₁.1)).1)
    (hlt : τ.pos (.inr c.1) < τ.pos (.inl a₁.1)) :
    τ.pos (.inr c.1) < τ.pos (.inl a₀.1) := by
  rcases hadj with heq | hsucc
  · rwa [heq]
  · refine lt_of_le_of_ne ?_ (fun h ↦ Sum.inr_ne_inl (τ.pos_injective h))
    have : (τ.pos (.inr c.1)).1 < (τ.pos (.inl a₁.1)).1 := hlt
    rw [Fin.le_def]; omega

private lemma hcomp_cast {τ : BlockOrder m n} (hcomp : IsBlockDCompatible D τ u v I J)
    {x x' : SrcIdx r ⊕ JIdx q} {y y' : IIdx p ⊕ TgtIdx s}
    (hx : srcBlockLt τ x x') (hy : tgtBlockLt τ y' y)
    {s₁ t₁ s₂ t₂ : V} {p₁ : ArrowWalk D.AdjHom s₁ t₁} {p₂ : ArrowWalk D.AdjHom s₂ t₂}
    (hdisj : AreVertexDisjoint p₁ p₂)
    (hs₁ : s₁ = srcVertex u J x) (ht₁ : t₁ = tgtVertex I v y)
    (hs₂ : s₂ = srcVertex u J x') (ht₂ : t₂ = tgtVertex I v y') : False := by
  apply (isBlockDCompatible_iff.mp hcomp) hx hy (castWalk hs₁ ht₁ p₁) (castWalk hs₂ ht₂ p₂)
  rwa [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]

private lemma endU_inr_of_adj_of_inr (τ : BlockOrder m n)
    (hcomp : IsBlockDCompatible D τ u v I J) (P : MultiBlockPathFamily D u v I J)
    {a₀ a₁ : SrcIdx r} {c₀ c₁ : TgtIdx s} (hA : AdjSrc r τ a₀ a₁) (hC : AdjTgt s τ c₀ c₁)
    (h0 : P.endU a₀ = .inr c₀) : P.endU a₁ = .inr c₁ := by
  have ha01 := hA.1; have hc01 := hC.1
  have hne01 : P.endU a₀ ≠ .inr c₁ := fun h ↦ hc01.ne (congrArg _ (Sum.inr.inj (h0.symm.trans h)))
  rcases hU1 : P.endU a₁ with α | c'
  · exfalso
    have hc_ne : τ.pos (.inl a₁.1) ≠ τ.pos (.inr c₀.1) :=
      fun h ↦ Sum.inl_ne_inr (τ.pos_injective h)
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · exact hcomp_cast hcomp
        ((srcBlockLt_inl_inl τ a₀ a₁).mpr ((srcIdxEquivFin_lt_iff r).mp ha01))
        ((srcBlockLt_inl_inr τ ⟨a₁.1, α⟩ c₀).mpr hlt)
        (P.disjoint_walkU (fun heq ↦ ha01.ne (congrArg _ heq)))
        (by simp) (by simp [h0]) (by simp) (by simp [hU1])
    · have hgt1 : τ.pos (.inr c₁.1) < τ.pos (.inl a₁.1) := pos_inl_between hC.2.2 hgt
      have hgt0 : τ.pos (.inr c₁.1) < τ.pos (.inl a₀.1) := pos_inr_between_rev hA.2.2 hgt1
      rcases hV1 : P.startV c₁ with γ | a'
      · exact hcomp_cast hcomp
          ((srcBlockLt_inr_inl τ ⟨c₁.1, γ⟩ a₀).mpr hgt0)
          ((srcBlockLt_inr_inr τ c₀ c₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc01))
          (P.disjoint_walkU_walkV a₀ c₁ hne01).symm
          (by simp [hV1]) (by simp) (by simp) (by simp [h0])
      · rcases hA.2.1 a' with ha'_le | ha1_le
        · have ha'0 : srcIdxEquivFin r a' < srcIdxEquivFin r a₀ :=
              lt_of_le_of_ne ha'_le fun heq ↦ by
            have ha'eq : a' = a₀ := (srcIdxEquivFin r).injective heq
            have := (P.match_iff a₀ c₁).mpr (ha'eq ▸ hV1)
            rw [h0] at this; exact hc01.ne (congrArg _ (Sum.inr.inj this))
          exact hcomp_cast hcomp
            ((srcBlockLt_inl_inl τ a' a₀).mpr ((srcIdxEquivFin_lt_iff r).mp ha'0))
            ((srcBlockLt_inr_inr τ c₀ c₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc01))
            (P.disjoint_walkU_walkV a₀ c₁ hne01).symm
            (by simp [hV1]) (by simp) (by simp) (by simp [h0])
        · have ha1' : srcIdxEquivFin r a₁ < srcIdxEquivFin r a' :=
              lt_of_le_of_ne ha1_le fun heq ↦ by
            have ha1eq : a₁ = a' := (srcIdxEquivFin r).injective heq
            have := (P.match_iff a₁ c₁).mpr (ha1eq ▸ hV1)
            rw [hU1] at this; cases this
          exact hcomp_cast hcomp
            ((srcBlockLt_inl_inl τ a₁ a').mpr ((srcIdxEquivFin_lt_iff r).mp ha1'))
            ((srcBlockLt_inr_inl τ c₁ ⟨a₁.1, α⟩).mpr hgt1)
            (P.disjoint_walkU_walkV a₁ c₁ (by simp [hU1]))
            (by simp) (by simp [hU1]) (by simp [hV1]) (by simp)
  · rcases hC.2.1 c' with hc'_le | hc1_le
    · exfalso
      have hc'0 : srcIdxEquivFin s c' < srcIdxEquivFin s c₀ := lt_of_le_of_ne hc'_le fun heq ↦ by
        have hc'eq : c' = c₀ := (srcIdxEquivFin s).injective heq
        have hstart0 := (P.match_iff a₀ c₀).mp h0
        have hstart' := (P.match_iff a₁ c').mp hU1
        rw [hc'eq, hstart0] at hstart'
        exact ha01.ne (congrArg _ (Sum.inr.inj hstart'))
      exact hcomp_cast hcomp
        ((srcBlockLt_inl_inl τ a₀ a₁).mpr ((srcIdxEquivFin_lt_iff r).mp ha01))
        ((srcBlockLt_inr_inr τ c' c₀).mpr ((srcIdxEquivFin_lt_iff s).mp hc'0))
        (P.disjoint_walkU (fun heq ↦ ha01.ne (congrArg _ heq)))
        (by simp) (by simp [h0]) (by simp) (by simp [hU1])
    · rcases eq_or_lt_of_le hc1_le with heq | hc1'
      · rw [((srcIdxEquivFin s).injective heq).symm]
      · exfalso
        have hne11 : P.endU a₁ ≠ .inr c₁ :=
          fun h ↦ hc1'.ne' (congrArg _ (Sum.inr.inj (hU1.symm.trans h)))
        rcases hV1 : P.startV c₁ with γ | a'
        · have hc_ne : τ.pos (.inl a₀.1) ≠ τ.pos (.inr c₁.1) :=
            fun h ↦ Sum.inl_ne_inr (τ.pos_injective h)
          rcases lt_or_gt_of_ne hc_ne with hlt0 | hgt0
          · have hlt1 : τ.pos (.inl a₁.1) < τ.pos (.inr c₁.1) := pos_inr_between hA.2.2 hlt0
            exact hcomp_cast hcomp
              ((srcBlockLt_inl_inr τ a₁ ⟨c₁.1, γ⟩).mpr hlt1)
              ((srcBlockLt_inr_inr τ c₁ c').mpr ((srcIdxEquivFin_lt_iff s).mp hc1'))
              (P.disjoint_walkU_walkV a₁ c₁ hne11)
              (by simp) (by simp [hU1]) (by simp [hV1]) (by simp)
          · exact hcomp_cast hcomp
              ((srcBlockLt_inr_inl τ ⟨c₁.1, γ⟩ a₀).mpr hgt0)
              ((srcBlockLt_inr_inr τ c₀ c₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc01))
              (P.disjoint_walkU_walkV a₀ c₁ hne01).symm
              (by simp [hV1]) (by simp) (by simp) (by simp [h0])
        · rcases hA.2.1 a' with ha'_le | ha1_le
          · have ha'0 : srcIdxEquivFin r a' < srcIdxEquivFin r a₀ :=
                lt_of_le_of_ne ha'_le fun heq ↦ by
              have ha'eq : a' = a₀ := (srcIdxEquivFin r).injective heq
              have := (P.match_iff a₀ c₁).mpr (ha'eq ▸ hV1)
              rw [h0] at this; exact hc01.ne (congrArg _ (Sum.inr.inj this))
            exact hcomp_cast hcomp
              ((srcBlockLt_inl_inl τ a' a₀).mpr ((srcIdxEquivFin_lt_iff r).mp ha'0))
              ((srcBlockLt_inr_inr τ c₀ c₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc01))
              (P.disjoint_walkU_walkV a₀ c₁ hne01).symm
              (by simp [hV1]) (by simp) (by simp) (by simp [h0])
          · have ha1' : srcIdxEquivFin r a₁ < srcIdxEquivFin r a' :=
                lt_of_le_of_ne ha1_le fun heq ↦ by
              have ha1eq : a₁ = a' := (srcIdxEquivFin r).injective heq
              have := (P.match_iff a₁ c₁).mpr (ha1eq ▸ hV1)
              rw [hU1] at this; exact hc1'.ne (congrArg _ (Sum.inr.inj this).symm)
            exact hcomp_cast hcomp
              ((srcBlockLt_inl_inl τ a₁ a').mpr ((srcIdxEquivFin_lt_iff r).mp ha1'))
              ((srcBlockLt_inr_inr τ c₁ c').mpr ((srcIdxEquivFin_lt_iff s).mp hc1'))
              (P.disjoint_walkU_walkV a₁ c₁ hne11)
              (by simp) (by simp [hU1]) (by simp [hV1]) (by simp)

private lemma endU_inr_of_adj_of_inr_rev (τ : BlockOrder m n)
    (hcomp : IsBlockDCompatible D τ u v I J) (P : MultiBlockPathFamily D u v I J)
    {a₀ a₁ : SrcIdx r} {c₀ c₁ : TgtIdx s} (hA : AdjSrc r τ a₀ a₁) (hC : AdjTgt s τ c₀ c₁)
    (h1 : P.endU a₁ = .inr c₁) : P.endU a₀ = .inr c₀ := by
  have ha01 := hA.1; have hc01 := hC.1
  have hne10 : P.endU a₁ ≠ .inr c₀ := fun h ↦ hc01.ne' (congrArg _ (Sum.inr.inj (h1.symm.trans h)))
  rcases hU0 : P.endU a₀ with α | c'
  · exfalso
    have hc_ne : τ.pos (.inl a₀.1) ≠ τ.pos (.inr c₁.1) :=
      fun h ↦ Sum.inl_ne_inr (τ.pos_injective h)
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · have hlt0 : τ.pos (.inl a₀.1) < τ.pos (.inr c₀.1) := pos_inl_between_rev hC.2.2 hlt
      have hlt1 : τ.pos (.inl a₁.1) < τ.pos (.inr c₀.1) := pos_inr_between hA.2.2 hlt0
      rcases hV0 : P.startV c₀ with γ | a'
      · exact hcomp_cast hcomp
          ((srcBlockLt_inl_inr τ a₁ ⟨c₀.1, γ⟩).mpr hlt1)
          ((srcBlockLt_inr_inr τ c₀ c₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc01))
          (P.disjoint_walkU_walkV a₁ c₀ hne10)
          (by simp) (by simp [h1]) (by simp [hV0]) (by simp)
      · rcases hA.2.1 a' with ha'_le | ha1_le
        · have ha'0 : srcIdxEquivFin r a' < srcIdxEquivFin r a₀ :=
              lt_of_le_of_ne ha'_le fun heq ↦ by
            have ha'eq : a' = a₀ := (srcIdxEquivFin r).injective heq
            have := (P.match_iff a₀ c₀).mpr (ha'eq ▸ hV0)
            rw [hU0] at this; cases this
          exact hcomp_cast hcomp
            ((srcBlockLt_inl_inl τ a' a₀).mpr ((srcIdxEquivFin_lt_iff r).mp ha'0))
            ((srcBlockLt_inl_inr τ ⟨a₀.1, α⟩ c₀).mpr hlt0)
            (P.disjoint_walkU_walkV a₀ c₀ (by simp [hU0])).symm
            (by simp [hV0]) (by simp) (by simp) (by simp [hU0])
        · have ha1' : srcIdxEquivFin r a₁ < srcIdxEquivFin r a' :=
              lt_of_le_of_ne ha1_le fun heq ↦ by
            have ha1eq : a₁ = a' := (srcIdxEquivFin r).injective heq
            have := (P.match_iff a₁ c₀).mpr (ha1eq ▸ hV0)
            rw [h1] at this; exact hc01.ne (congrArg _ (Sum.inr.inj this).symm)
          exact hcomp_cast hcomp
            ((srcBlockLt_inl_inl τ a₁ a').mpr ((srcIdxEquivFin_lt_iff r).mp ha1'))
            ((srcBlockLt_inr_inr τ c₀ c₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc01))
            (P.disjoint_walkU_walkV a₁ c₀ hne10)
            (by simp) (by simp [h1]) (by simp [hV0]) (by simp)
    · exact hcomp_cast hcomp
        ((srcBlockLt_inl_inl τ a₀ a₁).mpr ((srcIdxEquivFin_lt_iff r).mp ha01))
        ((srcBlockLt_inr_inl τ c₁ ⟨a₀.1, α⟩).mpr hgt)
        (P.disjoint_walkU (fun heq ↦ ha01.ne (congrArg _ heq)))
        (by simp) (by simp [hU0]) (by simp) (by simp [h1])
  · rcases hC.2.1 c' with hc'_le | hc1_le
    · rcases eq_or_lt_of_le hc'_le with heq | hc'0
      · rw [(srcIdxEquivFin s).injective heq]
      · exfalso
        have hne00 : P.endU a₀ ≠ .inr c₀ :=
          fun h ↦ hc'0.ne (congrArg _ (Sum.inr.inj (hU0.symm.trans h)))
        rcases hV0 : P.startV c₀ with γ | a'
        · have hc_ne : τ.pos (.inl a₁.1) ≠ τ.pos (.inr c₀.1) :=
            fun h ↦ Sum.inl_ne_inr (τ.pos_injective h)
          rcases lt_or_gt_of_ne hc_ne with hlt1 | hgt1
          · exact hcomp_cast hcomp
              ((srcBlockLt_inl_inr τ a₁ ⟨c₀.1, γ⟩).mpr hlt1)
              ((srcBlockLt_inr_inr τ c₀ c₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc01))
              (P.disjoint_walkU_walkV a₁ c₀ hne10)
              (by simp) (by simp [h1]) (by simp [hV0]) (by simp)
          · have hgt0 : τ.pos (.inr c₀.1) < τ.pos (.inl a₀.1) := pos_inr_between_rev hA.2.2 hgt1
            exact hcomp_cast hcomp
              ((srcBlockLt_inr_inl τ ⟨c₀.1, γ⟩ a₀).mpr hgt0)
              ((srcBlockLt_inr_inr τ c' c₀).mpr ((srcIdxEquivFin_lt_iff s).mp hc'0))
              (P.disjoint_walkU_walkV a₀ c₀ hne00).symm
              (by simp [hV0]) (by simp) (by simp) (by simp [hU0])
        · rcases hA.2.1 a' with ha'_le | ha1_le
          · have ha'0 : srcIdxEquivFin r a' < srcIdxEquivFin r a₀ :=
                lt_of_le_of_ne ha'_le fun heq ↦ by
              have ha'eq : a' = a₀ := (srcIdxEquivFin r).injective heq
              have := (P.match_iff a₀ c₀).mpr (ha'eq ▸ hV0)
              rw [hU0] at this; exact hc'0.ne (congrArg _ (Sum.inr.inj this))
            exact hcomp_cast hcomp
              ((srcBlockLt_inl_inl τ a' a₀).mpr ((srcIdxEquivFin_lt_iff r).mp ha'0))
              ((srcBlockLt_inr_inr τ c' c₀).mpr ((srcIdxEquivFin_lt_iff s).mp hc'0))
              (P.disjoint_walkU_walkV a₀ c₀ hne00).symm
              (by simp [hV0]) (by simp) (by simp) (by simp [hU0])
          · have ha1' : srcIdxEquivFin r a₁ < srcIdxEquivFin r a' :=
                lt_of_le_of_ne ha1_le fun heq ↦ by
              have ha1eq : a₁ = a' := (srcIdxEquivFin r).injective heq
              have := (P.match_iff a₁ c₀).mpr (ha1eq ▸ hV0)
              rw [h1] at this; exact hc01.ne (congrArg _ (Sum.inr.inj this).symm)
            exact hcomp_cast hcomp
              ((srcBlockLt_inl_inl τ a₁ a').mpr ((srcIdxEquivFin_lt_iff r).mp ha1'))
              ((srcBlockLt_inr_inr τ c₀ c₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc01))
              (P.disjoint_walkU_walkV a₁ c₀ hne10)
              (by simp) (by simp [h1]) (by simp [hV0]) (by simp)
    · exfalso
      have hc1' : srcIdxEquivFin s c₁ < srcIdxEquivFin s c' := lt_of_le_of_ne hc1_le fun heq ↦ by
        have hc1eq : c₁ = c' := (srcIdxEquivFin s).injective heq
        have hstart1 := (P.match_iff a₁ c₁).mp h1
        have hstart0 := (P.match_iff a₀ c').mp hU0
        rw [← hc1eq, hstart1] at hstart0
        exact ha01.ne (congrArg _ (Sum.inr.inj hstart0).symm)
      exact hcomp_cast hcomp
        ((srcBlockLt_inl_inl τ a₀ a₁).mpr ((srcIdxEquivFin_lt_iff r).mp ha01))
        ((srcBlockLt_inr_inr τ c₁ c').mpr ((srcIdxEquivFin_lt_iff s).mp hc1'))
        (P.disjoint_walkU (fun heq ↦ ha01.ne (congrArg _ heq)))
        (by simp) (by simp [hU0]) (by simp) (by simp [h1])

private lemma adjSrc_intra {m n : ℕ} {r : Fin m → ℕ} {τ : BlockOrder m n} (p₀ : Fin m)
    {k : ℕ} (hk1 : k + 1 < r p₀) :
    AdjSrc r τ ⟨p₀, ⟨k, by omega⟩⟩ ⟨p₀, ⟨k + 1, hk1⟩⟩ := by
  refine ⟨(srcIdxEquivFin_lt_iff r).mpr (Or.inr ⟨rfl, by simp⟩), fun a ↦ ?_, Or.inl rfl⟩
  rcases lt_trichotomy a.1 p₀ with hlt | heq | hgt
  · exact Or.inl (le_of_lt ((srcIdxEquivFin_lt_iff r).mpr (Or.inl hlt)))
  · rcases a with ⟨p', i'⟩; dsimp only at heq; subst heq
    by_cases hi : i'.1 ≤ k
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inl (le_of_eq (by simp))
      · exact Or.inl (le_of_lt ((srcIdxEquivFin_lt_iff r).mpr (Or.inr ⟨rfl, hlt⟩)))
    · have hk_le : k + 1 ≤ i'.1 := by omega
      rcases eq_or_lt_of_le hk_le with heq' | hlt
      · exact Or.inr (le_of_eq (by congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext heq'))))
      · exact Or.inr (le_of_lt ((srcIdxEquivFin_lt_iff r).mpr (Or.inr ⟨rfl, hlt⟩)))
  · exact Or.inr (le_of_lt ((srcIdxEquivFin_lt_iff r).mpr (Or.inl hgt)))

private lemma adjTgt_intra {m n : ℕ} {s : Fin n → ℕ} {τ : BlockOrder m n} (q₀ : Fin n)
    {l : ℕ} (hl1 : l + 1 < s q₀) :
    AdjTgt s τ ⟨q₀, ⟨l, by omega⟩⟩ ⟨q₀, ⟨l + 1, hl1⟩⟩ := by
  refine ⟨(srcIdxEquivFin_lt_iff s).mpr (Or.inr ⟨rfl, by simp⟩), fun c ↦ ?_, Or.inl rfl⟩
  rcases lt_trichotomy c.1 q₀ with hlt | heq | hgt
  · exact Or.inl (le_of_lt ((srcIdxEquivFin_lt_iff s).mpr (Or.inl hlt)))
  · rcases c with ⟨q', j'⟩; dsimp only at heq; subst heq
    by_cases hj : j'.1 ≤ l
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inl (le_of_eq (by simp))
      · exact Or.inl (le_of_lt ((srcIdxEquivFin_lt_iff s).mpr (Or.inr ⟨rfl, hlt⟩)))
    · have hl_le : l + 1 ≤ j'.1 := by omega
      rcases eq_or_lt_of_le hl_le with heq' | hlt
      · exact Or.inr (le_of_eq (by congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext heq'))))
      · exact Or.inr (le_of_lt ((srcIdxEquivFin_lt_iff s).mpr (Or.inr ⟨rfl, hlt⟩)))
  · exact Or.inr (le_of_lt ((srcIdxEquivFin_lt_iff s).mpr (Or.inl hgt)))

private lemma adjSrc_inter {m n : ℕ} {r : Fin m → ℕ} {τ : BlockOrder m n} {p₁ p₂ : Fin m}
    (hp : p₁.1 + 1 = p₂.1) (hpos : (τ.pos (.inl p₁)).1 + 1 = (τ.pos (.inl p₂)).1)
    (hp₁ : 0 < r p₁) (hp₂ : 0 < r p₂) :
    AdjSrc r τ ⟨p₁, ⟨r p₁ - 1, by omega⟩⟩ ⟨p₂, ⟨0, hp₂⟩⟩ := by
  have hp12 : p₁ < p₂ := Fin.lt_def.mpr (by omega)
  refine ⟨(srcIdxEquivFin_lt_iff r).mpr (Or.inl hp12), fun a ↦ ?_, Or.inr hpos⟩
  rcases le_or_gt a.1 p₁ with hle | hgt
  · rcases eq_or_lt_of_le hle with ha | hlt
    · rcases a with ⟨p', i'⟩; dsimp only at ha; subst ha
      by_cases hi : i'.1 = r p' - 1
      · exact Or.inl (le_of_eq (by congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))))
      · have hlt' : i'.1 < r p' - 1 := by have := i'.isLt; omega
        exact Or.inl (le_of_lt ((srcIdxEquivFin_lt_iff r).mpr (Or.inr ⟨rfl, hlt'⟩)))
    · exact Or.inl (le_of_lt ((srcIdxEquivFin_lt_iff r).mpr (Or.inl hlt)))
  · have hp2_le : p₂ ≤ a.1 := Fin.le_def.mpr (by have : p₁.1 < a.1 := hgt; omega)
    rcases eq_or_lt_of_le hp2_le with ha | hlt
    · rcases a with ⟨p', i'⟩; dsimp only at ha; subst ha
      by_cases hi : i'.1 = 0
      · exact Or.inr (le_of_eq (by congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))))
      · have hlt' : 0 < i'.1 := by omega
        exact Or.inr (le_of_lt ((srcIdxEquivFin_lt_iff r).mpr (Or.inr ⟨rfl, hlt'⟩)))
    · exact Or.inr (le_of_lt ((srcIdxEquivFin_lt_iff r).mpr (Or.inl hlt)))

private lemma adjTgt_inter {m n : ℕ} {s : Fin n → ℕ} {τ : BlockOrder m n} {q₁ q₂ : Fin n}
    (hq : q₁.1 + 1 = q₂.1) (hpos : (τ.pos (.inr q₁)).1 + 1 = (τ.pos (.inr q₂)).1)
    (hq₁ : 0 < s q₁) (hq₂ : 0 < s q₂) :
    AdjTgt s τ ⟨q₁, ⟨s q₁ - 1, by omega⟩⟩ ⟨q₂, ⟨0, hq₂⟩⟩ := by
  have hq12 : q₁ < q₂ := Fin.lt_def.mpr (by omega)
  refine ⟨(srcIdxEquivFin_lt_iff s).mpr (Or.inl hq12), fun c ↦ ?_, Or.inr hpos⟩
  rcases le_or_gt c.1 q₁ with hle | hgt
  · rcases eq_or_lt_of_le hle with hc | hlt
    · rcases c with ⟨q', j'⟩; dsimp only at hc; subst hc
      by_cases hj : j'.1 = s q' - 1
      · exact Or.inl (le_of_eq (by congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))))
      · have hlt' : j'.1 < s q' - 1 := by have := j'.isLt; omega
        exact Or.inl (le_of_lt ((srcIdxEquivFin_lt_iff s).mpr (Or.inr ⟨rfl, hlt'⟩)))
    · exact Or.inl (le_of_lt ((srcIdxEquivFin_lt_iff s).mpr (Or.inl hlt)))
  · have hq2_le : q₂ ≤ c.1 := Fin.le_def.mpr (by have : q₁.1 < c.1 := hgt; omega)
    rcases eq_or_lt_of_le hq2_le with hc | hlt
    · rcases c with ⟨q', j'⟩; dsimp only at hc; subst hc
      by_cases hj : j'.1 = 0
      · exact Or.inr (le_of_eq (by congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj.symm))))
      · have hlt' : 0 < j'.1 := by omega
        exact Or.inr (le_of_lt ((srcIdxEquivFin_lt_iff s).mpr (Or.inr ⟨rfl, hlt'⟩)))
    · exact Or.inr (le_of_lt ((srcIdxEquivFin_lt_iff s).mpr (Or.inl hlt)))

/-- Every admissible 1-factor `π` whose `u`-`v` pairings agree with a `MultiBlockPathFamily`
under `IsBlockDCompatible` is continuous (`IsContinuousOneFactor`). -/
theorem isContinuousOneFactor_of_uvPaired_iff (τ : BlockOrder m n)
    (hcomp : IsBlockDCompatible D τ u v I J) (P : MultiBlockPathFamily D u v I J)
    {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M) {π : Matrix.OneFactor M}
    (hadm : IsAdmissibleOneFactor r s heven π)
    (hpair : ∀ a c, uvPaired r s heven π a c ↔ P.endU a = .inr c) :
    IsContinuousOneFactor τ r s heven π := by
  rw [isContinuousOneFactor_iff]
  refine ⟨hadm, fun p₀ k q₀ l hkl ↦ ⟨fun hk hl ↦ ?_, fun hk hl ↦ ?_⟩,
    fun p₁ p₂ hp hpos hp₁ hp₂ q₀ l hl hpl ↦ ?_, fun q₁ q₂ hq hpos hq₁ hq₂ p₀ k hk hpk ↦ ?_⟩
  · have h0 := (hpair _ _).mp hkl
    exact (hpair _ _).mpr (endU_inr_of_adj_of_inr τ hcomp P
      (adjSrc_intra (r := r) (τ := τ) p₀ hk) (adjTgt_intra (s := s) (τ := τ) q₀ hl) h0)
  · have h1 : P.endU ⟨p₀, k⟩ = .inr ⟨q₀, l⟩ := (hpair _ _).mp hkl
    have hk' : k.1 - 1 + 1 < r p₀ := by rw [Nat.sub_add_cancel hk]; exact k.isLt
    have hl' : l.1 - 1 + 1 < s q₀ := by rw [Nat.sub_add_cancel hl]; exact l.isLt
    have hA := adjSrc_intra (r := r) (τ := τ) p₀ hk'
    have hC := adjTgt_intra (s := s) (τ := τ) q₀ hl'
    have hk_eq : (⟨k.1 - 1 + 1, hk'⟩ : Fin (r p₀)) = k := Fin.ext (Nat.sub_add_cancel hk)
    have hl_eq : (⟨l.1 - 1 + 1, hl'⟩ : Fin (s q₀)) = l := Fin.ext (Nat.sub_add_cancel hl)
    rw [hk_eq] at hA; rw [hl_eq] at hC
    exact (hpair _ _).mpr (endU_inr_of_adj_of_inr_rev τ hcomp P hA hC h1)
  · have h0 := (hpair _ _).mp hpl
    exact (hpair _ _).mpr (endU_inr_of_adj_of_inr τ hcomp P
      (adjSrc_inter (r := r) (τ := τ) hp hpos hp₁ hp₂)
      (adjTgt_intra (s := s) (τ := τ) q₀ hl) h0)
  · have h0 := (hpair _ _).mp hpk
    exact (hpair _ _).mpr (endU_inr_of_adj_of_inr τ hcomp P
      (adjSrc_intra (r := r) (τ := τ) p₀ hk)
      (adjTgt_inter (s := s) (τ := τ) hq hpos hq₁ hq₂) h0)

/-- Alias for `isContinuousOneFactor_of_uvPaired_iff`. -/
theorem isContinuousOneFactor_of_uvPaired_eq (τ : BlockOrder m n)
    (hcomp : IsBlockDCompatible D τ u v I J) (P : MultiBlockPathFamily D u v I J)
    {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M) {π : Matrix.OneFactor M}
    (hadm : IsAdmissibleOneFactor r s heven π)
    (hpair : ∀ a c, uvPaired r s heven π a c ↔ P.endU a = .inr c) :
    IsContinuousOneFactor τ r s heven π :=
  isContinuousOneFactor_of_uvPaired_iff τ hcomp P heven hadm hpair

end ContinuousOneFactor

end PathPfaffians
end Papers.arxiv_2404_00281
