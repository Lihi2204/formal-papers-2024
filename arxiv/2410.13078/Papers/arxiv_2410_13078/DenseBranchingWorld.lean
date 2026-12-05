module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Lambert, "A Topos-Theoretic
   Semantics of Intuitionistic Modal Logic with an Application to the Logic of Branching
   Spacetime", arXiv:2410.13078 (v1), https://arxiv.org/abs/2410.13078. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13078.ObviouslyUndivided
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Continuous Branching Spacetime Realizing Belnap's Postulates and (IS5)

This module constructs `DenseBranchingWorld`, a continuous Y-branching causal partial order over
`ℝ` with past trunk `{t ≤ 0}` and two incomparable future branches `(0, ∞)_false` and
`(0, ∞)_true` splitting at the choice point `past ⟨0, le_rfl⟩`, witnessing joint satisfiability of
the Section 3.4 branching-spacetime hypotheses of Michael J. Lambert's *A Topos-Theoretic Semantics
of Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime*
(`arXiv:2410.13078v1`):

- `DenseBranchingWorld` simultaneously instantiates `PartialOrder`, `DenselyOrdered`,
  `HasChainInfima`, and `HasPriorChoice`.
- `DenseBranchingWorld` has exactly two distinct histories (`denseHistory false` and
  `denseHistory true`), which are obviously undivided at every strictly negative past event
  `past ⟨t, ht⟩` (`t < 0`) and apparently diverge at the choice point `past ⟨0, le_rfl⟩`.
- Consequently, `historiesPresheaf_maoCouple DenseBranchingWorld` instantiates Theorem 3.26 on a
  nontrivially branching continuous spacetime.

## Main declarations

- `Papers.arxiv_2410_13078.DenseBranchingWorld`,
  `Papers.arxiv_2410_13078.DenseBranchingWorld.instDenselyOrdered`,
  `Papers.arxiv_2410_13078.DenseBranchingWorld.instHasChainInfima`,
  `Papers.arxiv_2410_13078.DenseBranchingWorld.instHasPriorChoice`
- `Papers.arxiv_2410_13078.DenseBranchingWorld.denseHistory`,
  `Papers.arxiv_2410_13078.DenseBranchingWorld.denseBranchingWorld_nontrivial_branching`,
  `Papers.arxiv_2410_13078.DenseBranchingWorld.denseBranchingWorld_maoCouple`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2410.13078v1`):
  - `\label{lemma:obviouslyundividedisanequivalencerelation}` (Lemma 3.24, L1678–1686) and
    `\label{theorem:historiespresheafmodelsIS5}` (Theorem 3.26, L1716–1728): intended-domain
    joint non-vacuity witness `DenseBranchingWorld` and `denseBranchingWorld_maoCouple`.

## Formalization Notes

- Verifies that adding `[HasPriorChoice W]` in Lemma 3.24 / Theorem 3.26 remains jointly
  satisfiable with `[PartialOrder W]`, `[DenselyOrdered W]`, and `[HasChainInfima W]` on a
  nontrivially branching spacetime.
-/

public section

namespace Papers.arxiv_2410_13078

open CategoryTheory

/-- Continuous Y-branching spacetime with shared past trunk `past t` (`t ≤ 0`) and two
incomparable future branches `future false t` and `future true t` (`0 < t`). -/
inductive DenseBranchingWorld : Type where
  | past (t : { x : ℝ // x ≤ 0 })
  | future (b : Bool) (t : { x : ℝ // 0 < x })

namespace DenseBranchingWorld

/-- Real time coordinate of an event in `DenseBranchingWorld`. -/
def coord : DenseBranchingWorld → ℝ
  | past t => t.1
  | future _ t => t.1

instance instPartialOrder : PartialOrder DenseBranchingWorld where
  le x y := match x, y with
    | past s, past t => s.1 ≤ t.1
    | past _, future _ _ => True
    | future _ _, past _ => False
    | future b₁ s, future b₂ t => b₁ = b₂ ∧ s.1 ≤ t.1
  le_refl x := by
    cases x with
    | past _ => exact le_rfl
    | future _ _ => exact ⟨rfl, le_rfl⟩
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact hxy.trans hyz
    · trivial
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩
  le_antisymm x y hxy hyx := by
    cases x with
    | past s =>
      cases y with
      | past t => exact congrArg past (Subtype.ext (le_antisymm hxy hyx))
      | future _ _ => exact False.elim hyx
    | future b₁ s =>
      cases y with
      | past _ => exact False.elim hxy
      | future b₂ t =>
        rcases hxy with ⟨rfl, h1⟩
        exact congrArg (future b₁) (Subtype.ext (le_antisymm h1 hyx.2))

private lemma monotone_coord {x y : DenseBranchingWorld} (h : x ≤ y) : x.coord ≤ y.coord := by
  cases x with
  | past s =>
    cases y with
    | past _ => exact h
    | future _ t => exact s.2.trans t.2.le
  | future _ _ =>
    cases y with
    | past _ => exact False.elim h
    | future _ _ => exact h.2

/-- `DenseBranchingWorld` is densely ordered. -/
instance instDenselyOrdered : DenselyOrdered DenseBranchingWorld where
  dense x y hxy := by
    have hle : x ≤ y := hxy.le
    have hnot : ¬ y ≤ x := hxy.not_ge
    cases x with
    | past s =>
      cases y with
      | past t =>
        have hst : s.1 < t.1 := lt_of_le_of_ne hle fun h ↦
          hxy.ne (congrArg past (Subtype.ext h))
        have hm1 : s.1 < (s.1 + t.1) / 2 := left_lt_add_div_two.mpr hst
        have hm2 : (s.1 + t.1) / 2 < t.1 := add_div_two_lt_right.mpr hst
        exact ⟨past ⟨(s.1 + t.1) / 2, hm2.le.trans t.2⟩,
          lt_iff_le_not_ge.mpr ⟨hm1.le, hm1.not_ge⟩,
          lt_iff_le_not_ge.mpr ⟨hm2.le, hm2.not_ge⟩⟩
      | future b t =>
        have ht2 : t.1 / 2 < t.1 := half_lt_self t.2
        exact ⟨future b ⟨t.1 / 2, half_pos t.2⟩,
          lt_iff_le_not_ge.mpr ⟨trivial, False.elim⟩,
          lt_iff_le_not_ge.mpr ⟨⟨rfl, ht2.le⟩, fun h ↦ ht2.not_ge h.2⟩⟩
    | future b₁ s =>
      cases y with
      | past _ => exact False.elim hle
      | future b₂ t =>
        rcases hle with ⟨rfl, h1⟩
        have hst : s.1 < t.1 := lt_iff_le_not_ge.mpr ⟨h1, fun h ↦ hnot ⟨rfl, h⟩⟩
        have hm1 : s.1 < (s.1 + t.1) / 2 := left_lt_add_div_two.mpr hst
        have hm2 : (s.1 + t.1) / 2 < t.1 := add_div_two_lt_right.mpr hst
        exact ⟨future b₁ ⟨(s.1 + t.1) / 2, s.2.trans hm1⟩,
          lt_iff_le_not_ge.mpr ⟨⟨rfl, hm1.le⟩, fun h ↦ hm1.not_ge h.2⟩,
          lt_iff_le_not_ge.mpr ⟨⟨rfl, hm2.le⟩, fun h ↦ hm2.not_ge h.2⟩⟩

/-- `DenseBranchingWorld` satisfies existence of chain infima (`HasChainInfima`). -/
instance instHasChainInfima : HasChainInfima DenseBranchingWorld where
  exists_isGLB_of_chain C hne hch hbdd := by
    obtain ⟨lb, hlb⟩ := hbdd
    let S : Set ℝ := coord '' C
    have hSne : S.Nonempty := hne.image coord
    have hSbdd : BddBelow S := ⟨lb.coord, fun _ ⟨y, hy, h⟩ ↦ h ▸ monotone_coord (hlb hy)⟩
    have hlb_le : ∀ w, (∀ y ∈ C, w ≤ y) → w.coord ≤ sInf S := fun w hw ↦
      le_csInf hSne fun _ ⟨y, hy, h⟩ ↦ h ▸ monotone_coord (hw y hy)
    by_cases hm : sInf S ≤ 0
    · refine ⟨past ⟨sInf S, hm⟩, fun y hy ↦ ?_, fun w hw ↦ ?_⟩
      · cases y with
        | past u => exact csInf_le hSbdd ⟨past u, hy, rfl⟩
        | future _ _ => trivial
      · have hwm := hlb_le w hw
        cases w with
        | past _ => exact hwm
        | future _ u => exact absurd (hwm.trans hm) (not_le_of_gt u.2)
    · have hmpos : 0 < sInf S := lt_of_not_ge hm
      obtain ⟨x₀, hx₀⟩ := hne
      have hx0_pos : 0 < x₀.coord := hmpos.trans_le (csInf_le hSbdd ⟨x₀, hx₀, rfl⟩)
      cases x₀ with
      | past u => exact absurd u.2 (not_le_of_gt hx0_pos)
      | future b₀ u₀ =>
        refine ⟨future b₀ ⟨sInf S, hmpos⟩, fun y hy ↦ ?_, fun w hw ↦ ?_⟩
        · have hy_pos : 0 < y.coord := hmpos.trans_le (csInf_le hSbdd ⟨y, hy, rfl⟩)
          cases y with
          | past u => exact absurd u.2 (not_le_of_gt hy_pos)
          | future b u =>
            rcases hch.total hx₀ hy with h | h
            · exact ⟨h.1, csInf_le hSbdd ⟨future b u, hy, rfl⟩⟩
            · exact ⟨h.1.symm, csInf_le hSbdd ⟨future b u, hy, rfl⟩⟩
        · cases w with
          | past _ => trivial
          | future b v =>
            have hwx0 : future b v ≤ future b₀ u₀ := hw hx₀
            exact ⟨hwx0.1, hlb_le (future b v) hw⟩

/-- The two branch histories `denseHistory false` and `denseHistory true` in
`DenseBranchingWorld`. -/
def denseHistory (b : Bool) : History DenseBranchingWorld where
  carrier := { x | ∀ b' t, x = future b' t → b' = b }
  nonempty' := ⟨past ⟨0, le_rfl⟩, fun _ _ h ↦ by cases h⟩
  directed' x hx y hy := by
    cases x with
    | past _ =>
      cases y with
      | past _ =>
        exact ⟨future b ⟨1, zero_lt_one⟩, fun _ _ h ↦ (future.inj h).1.symm, trivial, trivial⟩
      | future b' t =>
        have hb' := hy b' t rfl; subst hb'
        exact ⟨future b' t, fun _ _ h ↦ (future.inj h).1.symm, trivial, ⟨rfl, le_rfl⟩⟩
    | future b₁ s =>
      have hb₁ := hx b₁ s rfl
      cases y with
      | past _ =>
        exact ⟨future b₁ s, fun _ _ h ↦ (future.inj h).1.symm.trans hb₁, ⟨rfl, le_rfl⟩, trivial⟩
      | future b₂ t =>
        have hb₂ := hy b₂ t rfl
        exact ⟨future b ⟨max s.1 t.1, s.2.trans_le (le_max_left _ _)⟩,
          fun _ _ h ↦ (future.inj h).1.symm,
          ⟨hb₁, le_max_left _ _⟩, ⟨hb₂, le_max_right _ _⟩⟩
  maximal' D hD hsub := by
    ext x
    refine ⟨fun hxD ↦ ?_, fun hx ↦ hsub hx⟩
    have hf1 : future b ⟨1, zero_lt_one⟩ ∈ D := hsub (fun _ _ h ↦ (future.inj h).1.symm)
    obtain ⟨z, _, hxz, hfz⟩ := hD x hxD _ hf1
    cases z with
    | past _ => exact False.elim hfz
    | future bz tz =>
      rcases hfz with ⟨rfl, _⟩
      intro b' t hx_eq; subst hx_eq
      exact hxz.1

/-- Every past event belongs to both `denseHistory false` and `denseHistory true`. -/
@[simp]
theorem past_mem_denseHistory (b : Bool) (t : { x : ℝ // x ≤ 0 }) :
    past t ∈ denseHistory b :=
  fun _ _ h ↦ by cases h

/-- A future event `future b' t` belongs to `denseHistory b` iff `b' = b`. -/
@[simp]
theorem future_mem_denseHistory_iff (b b' : Bool) (t : { x : ℝ // 0 < x }) :
    future b' t ∈ denseHistory b ↔ b' = b :=
  ⟨fun h ↦ h b' t rfl, fun h _ _ heq ↦ (future.inj heq).1.symm.trans h⟩

/-- `denseHistory false` and `denseHistory true` are distinct histories. -/
theorem denseHistory_false_ne_true : denseHistory false ≠ denseHistory true := by
  intro h
  have hm : future false ⟨1, zero_lt_one⟩ ∈ denseHistory false := by simp
  rw [h] at hm
  simp at hm

/-- Every history in `DenseBranchingWorld` equals `denseHistory false` or `denseHistory true`. -/
theorem history_eq_denseHistory (H : History DenseBranchingWorld) :
    H = denseHistory false ∨ H = denseHistory true := by
  by_cases hf : ∃ t, future false t ∈ H
  · left
    obtain ⟨t₀, ht₀⟩ := hf
    have hsub : (H : Set DenseBranchingWorld) ⊆ denseHistory false := by
      intro x hx b' t hx_eq; subst hx_eq
      obtain ⟨z, _, hxz, htz⟩ := H.directed _ hx _ ht₀
      cases z with
      | past _ => exact False.elim htz
      | future bz _ => exact hxz.1.trans htz.1.symm
    exact SetLike.coe_injective (H.eq_of_subset_directed (denseHistory false).directed hsub).symm
  · by_cases ht : ∃ t, future true t ∈ H
    · right
      obtain ⟨t₀, ht₀⟩ := ht
      have hsub : (H : Set DenseBranchingWorld) ⊆ denseHistory true := by
        intro x hx b' t hx_eq; subst hx_eq
        obtain ⟨z, _, hxz, htz⟩ := H.directed _ hx _ ht₀
        cases z with
        | past _ => exact False.elim htz
        | future bz _ => exact hxz.1.trans htz.1.symm
      exact SetLike.coe_injective (H.eq_of_subset_directed (denseHistory true).directed hsub).symm
    · left
      have hsub : (H : Set DenseBranchingWorld) ⊆ denseHistory false := by
        intro x hx b' t hx_eq; subst hx_eq
        cases b'
        · exact absurd ⟨t, hx⟩ hf
        · exact absurd ⟨t, hx⟩ ht
      exact SetLike.coe_injective (H.eq_of_subset_directed (denseHistory false).directed hsub).symm

/-- `DenseBranchingWorld` satisfies Belnap's Prior Choice Principle (`HasPriorChoice`) with unique
choice point `past ⟨0, le_rfl⟩`. -/
instance instHasPriorChoice : HasPriorChoice DenseBranchingWorld where
  exists_choice_of_chain_diff h₁ h₂ C hne _ _ hdiff := by
    obtain ⟨y₀, hy₀⟩ := hne
    have hne_h : h₁ ≠ h₂ := fun heq ↦ (hdiff hy₀).2 (heq ▸ (hdiff hy₀).1)
    have hcases : (h₁ = denseHistory false ∧ h₂ = denseHistory true) ∨
        (h₁ = denseHistory true ∧ h₂ = denseHistory false) := by
      rcases history_eq_denseHistory h₁ with rfl | rfl <;>
        rcases history_eq_denseHistory h₂ with rfl | rfl
      · exact absurd rfl hne_h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne_h
    refine ⟨past ⟨0, le_rfl⟩, ?_, ?_, ?_, ?_⟩
    · rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    · intro x hx1 hx2 hle
      cases x with
      | past u => exact congrArg past (Subtype.ext (le_antisymm u.2 hle))
      | future b t =>
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [future_mem_denseHistory_iff] at hx1 hx2
          exact absurd (hx1.symm.trans hx2) Bool.false_ne_true
        · simp only [future_mem_denseHistory_iff] at hx1 hx2
          exact absurd (hx2.symm.trans hx1) Bool.false_ne_true
    · intro y hyC
      rcases hdiff hyC with ⟨_, hy2⟩
      cases y with
      | past u =>
        exfalso
        rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hy2 (past_mem_denseHistory _ u)
      | future _ _ => exact lt_iff_le_not_ge.mpr ⟨trivial, False.elim⟩

/-- `DenseBranchingWorld` simultaneously satisfies `DenselyOrdered`, `HasChainInfima`, and
`HasPriorChoice`, while possessing two distinct histories that are obviously undivided at
`past ⟨-1, ...⟩` and apparently diverge at the choice point `past ⟨0, le_rfl⟩`. -/
theorem denseBranchingWorld_nontrivial_branching :
    DenselyOrdered DenseBranchingWorld ∧
      HasChainInfima DenseBranchingWorld ∧
      HasPriorChoice DenseBranchingWorld ∧
      denseHistory false ≠ denseHistory true ∧
      ObviouslyUndivided (past ⟨-1, by norm_num⟩)
        ⟨denseHistory false, past_mem_denseHistory false _⟩
        ⟨denseHistory true, past_mem_denseHistory true _⟩ ∧
      ¬ ObviouslyUndivided (past ⟨0, le_rfl⟩)
        ⟨denseHistory false, past_mem_denseHistory false _⟩
        ⟨denseHistory true, past_mem_denseHistory true _⟩ := by
  refine ⟨inferInstance, inferInstance, inferInstance, denseHistory_false_ne_true, ?_, ?_⟩
  · rw [obviouslyUndivided_iff]
    intro _
    refine ⟨past ⟨0, le_rfl⟩, ?_, past_mem_denseHistory false _, past_mem_denseHistory true _⟩
    exact lt_iff_le_not_ge.mpr ⟨show (-1 : ℝ) ≤ 0 by norm_num, show ¬ (0 : ℝ) ≤ -1 by norm_num⟩
  · rw [obviouslyUndivided_iff]
    intro huv
    have hlt : past ⟨0, le_rfl⟩ < future false ⟨1, zero_lt_one⟩ :=
      lt_iff_le_not_ge.mpr ⟨trivial, False.elim⟩
    obtain ⟨e', hee', h1, h2⟩ := huv ⟨_, hlt⟩
    cases e' with
    | past u =>
      have hpos : 0 < u.1 :=
        lt_of_le_of_ne hee'.le fun h ↦ hee'.ne (congrArg past (Subtype.ext h))
      exact hpos.not_ge u.2
    | future b t =>
      simp only [future_mem_denseHistory_iff] at h1 h2
      exact Bool.false_ne_true (h1.symm.trans h2)

/-- Canonical `MaoCouple` on the power object of `historiesPresheaf DenseBranchingWorld` induced
by `obviouslyUndividedRel DenseBranchingWorld`. -/
noncomputable def denseBranchingWorld_maoCouple :
    let 𝒞 := Presheaf.classifier DenseBranchingWorld
    let H := historiesPresheaf.{0} DenseBranchingWorld
    MaoCouple (DenseBranchingWorldᵒᵖ ⥤ Type 0) (𝒞.powerObject H).obj :=
  historiesPresheaf_maoCouple DenseBranchingWorld

end DenseBranchingWorld

end Papers.arxiv_2410_13078
