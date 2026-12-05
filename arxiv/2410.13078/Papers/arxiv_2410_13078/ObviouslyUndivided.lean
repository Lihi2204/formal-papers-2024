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

public import Papers.arxiv_2410_13078.AlexandrovOperators
public import Papers.arxiv_2410_13078.HistoriesPresheaf
public import PaperLib.CategoryTheory.Logic.PresheafForcing

/-!
# The Obviously Undivided Relation and Branching Spacetime Models of (IS5)

This module formalizes Section 3.4 of Michael J. Lambert's *A Topos-Theoretic Semantics of
Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime*
(`arXiv:2410.13078v1`):

- **Obviously undivided histories (`ObviouslyUndivided`)**: two histories `h₁, h₂ ∈ H_e` are
  obviously undivided at `e` (`h₁ ≈_e h₂`) iff whenever `e` is not maximal in `W`, `h₁` and `h₂`
  share some strictly later event `e' > e`; otherwise they apparently diverge at `e`.
- **Simple branching model (`Example 3.23`)**: classification of `ObviouslyUndivided` in
  `SimpleWorld`, verifying that `simpleH1 ≈_{eNeg1} simpleH2` while `e0` is their unique choice
  point (`¬ ObviouslyUndivided e0 simpleH1 simpleH2`).
- **Equivalence relation theorem (`Lemma 3.24`, repaired)**: assuming existence of chain infima
  (`HasChainInfima W`), order density (`DenselyOrdered W`), and Belnap's Prior Choice Principle
  (`HasPriorChoice W`), `ObviouslyUndivided e` is an equivalence relation on `H_e` for every
  `e : W` (recovering Belnap (1992) Fact 46).
- **Pointwise equivalence characterization (`Lemma 3.25`)**: equivalence relations on a presheaf
  coincide with pointwise equivalence relations on its fibers (`presheaf_isEquivRel_iff_pointwise`).
- **Histories presheaf models `(IS5)` (`Theorem 3.26`)**: `obviouslyUndividedRel W` defines an
  internal equivalence relation on `historiesPresheaf W`, hence an `MaoCouple` and distributive
  `(IS4)` model on `(Presheaf.classifier W).powerObject (historiesPresheaf W)`, both under
  `(HasChainInfima, DenselyOrdered, HasPriorChoice)` and directly on `SimpleWorld`.

## Main declarations

- `Papers.arxiv_2410_13078.ObviouslyUndivided`,
  `Papers.arxiv_2410_13078.obviouslyUndivided_refl`,
  `Papers.arxiv_2410_13078.obviouslyUndivided_symm`,
  `Papers.arxiv_2410_13078.obviouslyUndivided_mono`
- `Papers.arxiv_2410_13078.HasChainInfima`, `Papers.arxiv_2410_13078.HasPriorChoice`,
  `Papers.arxiv_2410_13078.obviouslyUndivided_trans`,
  `Papers.arxiv_2410_13078.obviouslyUndivided_equivalence`
- `Papers.arxiv_2410_13078.obviouslyUndividedRel`,
  `Papers.arxiv_2410_13078.obviouslyUndividedRel_isEquivRel`,
  `Papers.arxiv_2410_13078.presheaf_isEquivRel_iff_pointwise`
- `Papers.arxiv_2410_13078.historiesPresheaf_maoCouple`,
  `Papers.arxiv_2410_13078.historiesPresheaf_isDistributiveOrderIs4`,
  `Papers.arxiv_2410_13078.simpleWorld_obviouslyUndividedRel_isEquivRel`,
  `Papers.arxiv_2410_13078.simpleWorld_maoCouple`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2410.13078v1`):
  - `\label{def:obviously-undivided}` (Definition 3.22, `main.tex` L1632–1640):
    `ObviouslyUndivided`.
  - `\label{example:simplesbranchingspacetimeredux}` (Example 3.23, `main.tex` L1642–1666):
    `simpleWorld_obviouslyUndivided_eNeg1`, `simpleWorld_choicePoint_e0`,
    `simpleWorld_obviouslyUndivided_iff`.
  - `\label{lemma:obviouslyundividedisanequivalencerelation}` (Lemma 3.24, `main.tex` L1678–1686):
    `HasChainInfima`, `HasPriorChoice`, `obviouslyUndivided_trans`,
    `obviouslyUndivided_equivalence`.
  - `\label{lemma:pointwisecharacterofequivalencerelations}` (Lemma 3.25, `main.tex` L1694–1714):
    `presheaf_isEquivRel_iff_pointwise`.
  - `\label{theorem:historiespresheafmodelsIS5}` (Theorem 3.26, `main.tex` L1716–1728):
    `obviouslyUndividedRel`, `obviouslyUndividedRel_isEquivRel`,
    `historiesPresheaf_maoCouple`, `historiesPresheaf_isDistributiveOrderIs4`.

## Formalization Notes

- Lemma 3.24 (`\label{lemma:obviouslyundividedisanequivalencerelation}`, `main.tex` L1678–1686)
  omits Belnap's Prior Choice Principle (`HasPriorChoice W`) when citing Belnap (1992) Fact 46;
  infima and density alone do not make `ObviouslyUndivided` transitive (disproved in
  `ErrataCounterexamples.lean`). Adding `[HasPriorChoice W]` repairs transitivity.
-/

public section

universe w v u

namespace Papers.arxiv_2410_13078

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Subobject

/-! ### 1. Obviously Undivided Relation and Simple Branching Model -/

section ObviouslyUndividedDef

variable {W : Type u} [PartialOrder W]

/-- Two histories `h₁, h₂` containing `e` are obviously undivided at `e` (`h₁ ≈_e h₂`) iff
whenever there exists an event strictly later than `e`, `h₁` and `h₂` both contain some common
event `e'` strictly later than `e`. -/
def ObviouslyUndivided (e : W) (h₁ h₂ : { H : History W // e ∈ H }) : Prop :=
  (∃ e₀ : W, e < e₀) → ∃ e' : W, e < e' ∧ e' ∈ h₁.1 ∧ e' ∈ h₂.1

/-- Unfolding of `ObviouslyUndivided`. -/
theorem obviouslyUndivided_iff (e : W) (h₁ h₂ : { H : History W // e ∈ H }) :
    ObviouslyUndivided e h₁ h₂ ↔
      ((∃ e₀ : W, e < e₀) → ∃ e' : W, e < e' ∧ e' ∈ h₁.1 ∧ e' ∈ h₂.1) :=
  Iff.rfl

/-- Every history containing `e` is obviously undivided from itself at `e` in every partial order.
If `e < e₀`, then `e` cannot bound all of `h.1` above without contradicting maximality of `h.1` on
`insert e₀ h.1`, yielding `e' ∈ h.1` with `e < e'`. -/
theorem obviouslyUndivided_refl (e : W) (h : { H : History W // e ∈ H }) :
    ObviouslyUndivided e h h := by
  rintro ⟨e₀, he₀⟩
  by_contra hnone
  have hno : ∀ e', e < e' → e' ∈ h.1 → False := fun e' hee' he' ↦ hnone ⟨e', hee', he', he'⟩
  have hle : ∀ x ∈ h.1, x ≤ e := by
    intro x hx
    obtain ⟨z, hz, hez, hxz⟩ := h.1.directed e h.2 x hx
    have hze : z = e := by
      by_contra hne
      exact hno z (lt_of_le_of_ne hez (Ne.symm hne)) hz
    exact hze ▸ hxz
  let D : Set W := insert e₀ (h.1 : Set W)
  have hD : DirectedOn (· ≤ ·) D := by
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hx, hy]
      exact ⟨e₀, Set.mem_insert e₀ _, le_rfl, le_rfl⟩
    · rw [hx]
      exact ⟨e₀, Set.mem_insert e₀ _, le_rfl, (hle y hy).trans he₀.le⟩
    · rw [hy]
      exact ⟨e₀, Set.mem_insert e₀ _, (hle x hx).trans he₀.le, le_rfl⟩
    · exact ⟨e₀, Set.mem_insert e₀ _, (hle x hx).trans he₀.le, (hle y hy).trans he₀.le⟩
  have hsub : (h.1 : Set W) ⊆ D := Set.subset_insert e₀ _
  have heq : D = h.1 := h.1.eq_of_subset_directed hD hsub
  have he0_mem : e₀ ∈ (h.1 : Set W) := heq ▸ Set.mem_insert e₀ (h.1 : Set W)
  exact hno e₀ he₀ he0_mem

/-- `ObviouslyUndivided e` is symmetric. -/
theorem obviouslyUndivided_symm (e : W) {h₁ h₂ : { H : History W // e ∈ H }}
    (h : ObviouslyUndivided e h₁ h₂) : ObviouslyUndivided e h₂ h₁ := fun hne ↦ by
  obtain ⟨e', hee', h1, h2⟩ := h hne
  exact ⟨e', hee', h2, h1⟩

/-- Presheaf restriction preserves obvious undividedness: if `e₁ ≤ e₂` and `h₁ ≈_{e₂} h₂`, then
`h₁ ≈_{e₁} h₂`. In particular, if `e₁ < e₂`, then `e₂` itself witnesses strict extension in both
histories. -/
theorem obviouslyUndivided_mono {e₁ e₂ : W} (hle : e₁ ≤ e₂)
    {h₁ h₂ : { H : History W // e₂ ∈ H }} (h : ObviouslyUndivided e₂ h₁ h₂) :
    ObviouslyUndivided e₁ ⟨h₁.1, h₁.1.lower_closed h₁.2 hle⟩
      ⟨h₂.1, h₂.1.lower_closed h₂.2 hle⟩ := by
  intro hne
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact h hne
  · exact ⟨e₂, hlt, h₁.2, h₂.2⟩

end ObviouslyUndividedDef

namespace SimpleWorld

/-- In `SimpleWorld`, `simpleH1` and `simpleH2` are obviously undivided at `eNeg1` via the future
event `e0`. -/
theorem simpleWorld_obviouslyUndivided_eNeg1 :
    ObviouslyUndivided eNeg1 ⟨simpleH1, by simp⟩ ⟨simpleH2, by simp⟩ := by
  intro _
  refine ⟨e0, ?_, by simp, by simp⟩
  exact lt_of_le_of_ne (by decide) (by decide)

/-- In `SimpleWorld`, `e0` is the unique choice point of `simpleH1` and `simpleH2`: `e0` is
maximal in `simpleH1 ∩ simpleH2`, and `simpleH1` and `simpleH2` apparently diverge at `e0`. -/
theorem simpleWorld_choicePoint_e0 :
    e0 ∈ simpleH1 ∧ e0 ∈ simpleH2 ∧
      (∀ x ∈ simpleH1, x ∈ simpleH2 → e0 ≤ x → x = e0) ∧
      ¬ ObviouslyUndivided e0 ⟨simpleH1, by simp⟩ ⟨simpleH2, by simp⟩ := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro x hx1 hx2 hle
    simp only [mem_simpleH1_iff] at hx1
    simp only [mem_simpleH2_iff] at hx2
    rcases hx1 with rfl | rfl | rfl
    · exfalso; exact (show ¬ (e0 ≤ eNeg1) by decide) hle
    · rfl
    · rcases hx2 with h | h | h <;> cases h
  · intro h
    have he01 : e0 < e1 := lt_of_le_of_ne (by decide) (by decide)
    obtain ⟨e', hee', h1, h2⟩ := h ⟨e1, he01⟩
    simp only [mem_simpleH1_iff] at h1
    simp only [mem_simpleH2_iff] at h2
    rcases h1 with rfl | rfl | rfl
    · exact absurd hee'.le (by decide)
    · exact hee'.ne rfl
    · rcases h2 with h2 | h2 | h2 <;> cases h2

/-- Complete classification of `ObviouslyUndivided` at every event `e : SimpleWorld`: `h₁ ≈_e h₂`
holds iff either `e ≠ e0` or `h₁ = h₂`. -/
theorem simpleWorld_obviouslyUndivided_iff (e : SimpleWorld)
    (h₁ h₂ : { H : History SimpleWorld // e ∈ H }) :
    ObviouslyUndivided e h₁ h₂ ↔ (e ≠ e0 ∨ h₁ = h₂) := by
  constructor
  · intro huv
    by_cases he : e = e0
    · right
      subst he
      rcases history_eq_simpleH1_or_simpleH2 h₁.1 with hh1 | hh1 <;>
        rcases history_eq_simpleH1_or_simpleH2 h₂.1 with hh2 | hh2
      · exact Subtype.ext (hh1.trans hh2.symm)
      · exfalso
        have heq1 : h₁ = ⟨simpleH1, by simp⟩ := Subtype.ext hh1
        have heq2 : h₂ = ⟨simpleH2, by simp⟩ := Subtype.ext hh2
        rw [heq1, heq2] at huv
        exact simpleWorld_choicePoint_e0.2.2.2 huv
      · exfalso
        have heq1 : h₁ = ⟨simpleH2, by simp⟩ := Subtype.ext hh1
        have heq2 : h₂ = ⟨simpleH1, by simp⟩ := Subtype.ext hh2
        rw [heq1, heq2] at huv
        exact simpleWorld_choicePoint_e0.2.2.2 (obviouslyUndivided_symm e0 huv)
      · exact Subtype.ext (hh1.trans hh2.symm)
    · left; exact he
  · rintro (hne | rfl)
    · cases e with
      | eNeg1 =>
        intro _
        refine ⟨e0, lt_of_le_of_ne (by decide) (by decide), ?_, ?_⟩
        · rcases history_eq_simpleH1_or_simpleH2 h₁.1 with h | h <;> rw [h] <;> simp
        · rcases history_eq_simpleH1_or_simpleH2 h₂.1 with h | h <;> rw [h] <;> simp
      | e0 => exact absurd rfl hne
      | e1 =>
        rintro ⟨e', he'⟩
        exfalso
        cases e' with
        | e1 => exact he'.ne rfl
        | eNeg1 | e0 | e2 => exact absurd he'.le (by decide)
      | e2 =>
        rintro ⟨e', he'⟩
        exfalso
        cases e' with
        | e2 => exact he'.ne rfl
        | eNeg1 | e0 | e1 => exact absurd he'.le (by decide)
    · exact obviouslyUndivided_refl e h₁

end SimpleWorld

/-! ### 2. Belnap's Conditions and Equivalence Relation Theorem -/

section EquivalenceRelation

/-- Existence of chain infima (Belnap 1992, Postulate 4): every nonempty lower-bounded chain in
`W` has a greatest lower bound in `W`. -/
class HasChainInfima (W : Type u) [PartialOrder W] : Prop where
  /-- Every nonempty bounded-below chain in `W` admits an infimum. -/
  exists_isGLB_of_chain :
    ∀ C : Set W, C.Nonempty → IsChain (· ≤ ·) C → BddBelow C → ∃ m : W, IsGLB C m

/-- Every nonempty lower-bounded chain contained in a history `H` admits a greatest lower bound
belonging to `H`, by downward closure of histories (`History.lower_closed`). -/
theorem HasChainInfima.exists_isGLB_mem_history {W : Type u} [PartialOrder W] [HasChainInfima W]
    (H : History W) {C : Set W} (hne : C.Nonempty) (hch : IsChain (· ≤ ·) C)
    (hbdd : BddBelow C) (hsub : C ⊆ H) :
    ∃ m : W, IsGLB C m ∧ m ∈ H := by
  obtain ⟨m, hm⟩ := HasChainInfima.exists_isGLB_of_chain C hne hch hbdd
  obtain ⟨c, hc⟩ := hne
  exact ⟨m, hm, H.lower_closed (hsub hc) (hm.1 hc)⟩

/-- Belnap's Prior Choice Principle (Belnap 1992, Postulate 5): every nonempty lower-bounded
chain `C` contained in `h₁ \ h₂` admits a choice point `c` that is maximal in `h₁ ∩ h₂` and
strictly precedes every element of `C`. -/
class HasPriorChoice (W : Type u) [PartialOrder W] : Prop where
  /-- Every nonempty lower-bounded chain in `h₁ \ h₂` has a lower-bounding choice point maximal in
  `h₁ ∩ h₂`. -/
  exists_choice_of_chain_diff :
    ∀ (h₁ h₂ : History W) (C : Set W),
      C.Nonempty → IsChain (· ≤ ·) C → BddBelow C → C ⊆ (h₁ : Set W) \ (h₂ : Set W) →
      ∃ c : W, c ∈ h₁ ∧ c ∈ h₂ ∧ (∀ x ∈ h₁, x ∈ h₂ → c ≤ x → x = c) ∧ ∀ y ∈ C, c < y

/-- Under chain infima (`HasChainInfima`), order density (`DenselyOrdered`), and Belnap's Prior
Choice Principle (`HasPriorChoice`), `ObviouslyUndivided e` is transitive on `H_e`. -/
theorem obviouslyUndivided_trans {W : Type u} [PartialOrder W] [HasChainInfima W]
    [DenselyOrdered W] [HasPriorChoice W] (e : W)
    {h₁ h₂ h₃ : { H : History W // e ∈ H }}
    (h12 : ObviouslyUndivided e h₁ h₂) (h23 : ObviouslyUndivided e h₂ h₃) :
    ObviouslyUndivided e h₁ h₃ := by
  intro hne
  obtain ⟨a, hea, ha1, ha2⟩ := h12 hne
  obtain ⟨b, heb, hb2, hb3⟩ := h23 hne
  by_cases hb1 : b ∈ h₁.1
  · exact ⟨b, heb, hb1, hb3⟩
  let S : Set W := { x : W | x ∈ h₂.1 ∧ x ∉ h₁.1 ∧ e < x ∧ x ≤ b }
  let T : Set (Set W) := { L : Set W | L ⊆ S ∧ b ∈ L ∧ IsChain (· ≤ ·) L }
  have hsingle : ({b} : Set W) ∈ T := by
    refine ⟨fun x hx ↦ ?_, Set.mem_singleton b, Set.subsingleton_singleton.isChain⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hb2, hb1, heb, le_rfl⟩
  have hchainT : ∀ c ⊆ T, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ T, ∀ s ∈ c, s ⊆ ub := by
    intro c hcT hcch ⟨s₀, hs₀⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · intro x ⟨s, hs, hxs⟩
      exact (hcT hs).1 hxs
    · exact Set.mem_sUnion_of_mem (hcT hs₀).2.1 hs₀
    · intro x ⟨sx, hsx, hxsx⟩ y ⟨sy, hsy, hysy⟩ hne_xy
      rcases hcch.total hsx hsy with hsub | hsub
      · exact (hcT hsy).2.2 (hsub hxsx) hysy hne_xy
      · exact (hcT hsx).2.2 hxsx (hsub hysy) hne_xy
  obtain ⟨L, _, hLT, hLmax⟩ := zorn_subset_nonempty T hchainT {b} hsingle
  have hLsub : L ⊆ S := hLT.1
  have hbL : b ∈ L := hLT.2.1
  have hLch : IsChain (· ≤ ·) L := hLT.2.2
  have hLbdd : BddBelow L := ⟨e, fun y hy ↦ (hLsub hy).2.2.1.le⟩
  have hLdiff : L ⊆ (h₂.1 : Set W) \ (h₁.1 : Set W) := fun y hy ↦
    ⟨(hLsub hy).1, (hLsub hy).2.1⟩
  obtain ⟨m, hm_glb⟩ := HasChainInfima.exists_isGLB_of_chain L ⟨b, hbL⟩ hLch hLbdd
  have hm_le_b : m ≤ b := hm_glb.1 hbL
  have hm2 : m ∈ h₂.1 := h₂.1.lower_closed hb2 hm_le_b
  have he_le_m : e ≤ m := hm_glb.2 (fun y hy ↦ (hLsub hy).2.2.1.le)
  by_cases hm1 : m ∈ h₁.1
  · obtain ⟨c, hc2, hc1, hcmax, hclt⟩ :=
      HasPriorChoice.exists_choice_of_chain_diff h₂.1 h₁.1 L ⟨b, hbL⟩ hLch hLbdd hLdiff
    have hc_le_m : c ≤ m := hm_glb.2 (fun y hy ↦ (hclt y hy).le)
    have hm_eq_c : m = c := hcmax m hm2 hm1 hc_le_m
    have hme : m ≠ e := by
      intro h
      have ha_eq : a = c := hcmax a ha2 ha1 (hm_eq_c ▸ h ▸ hea.le)
      have hc_eq_e : c = e := hm_eq_c ▸ h
      exact hea.ne' (ha_eq.trans hc_eq_e)
    have hem : e < m := lt_of_le_of_ne he_le_m (Ne.symm hme)
    exact ⟨m, hem, hm1, h₃.1.lower_closed hb3 hm_le_b⟩
  · have hme : m ≠ e := fun h ↦ hm1 (h ▸ h₁.2)
    have hem : e < m := lt_of_le_of_ne he_le_m (Ne.symm hme)
    obtain ⟨z, hez, hzm⟩ := DenselyOrdered.dense e m hem
    have hz_le_b : z ≤ b := hzm.le.trans hm_le_b
    have hz2 : z ∈ h₂.1 := h₂.1.lower_closed hb2 hz_le_b
    by_cases hz1 : z ∈ h₁.1
    · exact ⟨z, hez, hz1, h₃.1.lower_closed hb3 hz_le_b⟩
    · have hzS : z ∈ S := ⟨hz2, hz1, hez, hz_le_b⟩
      have hLz : insert z L ∈ T := by
        refine ⟨Set.insert_subset hzS hLsub, Set.mem_insert_of_mem z hbL, ?_⟩
        refine hLch.insert fun y hy _ ↦ Or.inl ?_
        exact hzm.le.trans (hm_glb.1 hy)
      have hzL : z ∈ L := hLmax hLz (Set.subset_insert z L) (Set.mem_insert z L)
      exact absurd (hm_glb.1 hzL) (not_le_of_gt hzm)

/-- Under `HasChainInfima`, `DenselyOrdered`, and `HasPriorChoice`, `ObviouslyUndivided e` is an
equivalence relation on `{ H : History W // e ∈ H }` for every `e : W`. -/
theorem obviouslyUndivided_equivalence {W : Type u} [PartialOrder W] [HasChainInfima W]
    [DenselyOrdered W] [HasPriorChoice W] (e : W) :
    _root_.Equivalence (ObviouslyUndivided e) where
  refl := obviouslyUndivided_refl e
  symm h := obviouslyUndivided_symm e h
  trans h12 h23 := obviouslyUndivided_trans e h12 h23

end EquivalenceRelation

/-! ### 3. Pointwise Equivalence Characterization and Presheaf Model of (IS5) -/

section PresheafIS5Model

/-- The internal relation `obviouslyUndividedRel W` on `historiesPresheaf W` in `Wᵒᵖ ⥤ Type u`,
constructed componentwise from `ObviouslyUndivided e.unop`. -/
noncomputable def obviouslyUndividedRel (W : Type u) [PartialOrder W] :
    Subobject (Limits.prod (historiesPresheaf.{u} W) (historiesPresheaf.{u} W)) :=
  Subobject.ofPointwiseRel
    (fun (e : Wᵒᵖ) (h₁ h₂ : (historiesPresheaf.{u} W).obj e) ↦ ObviouslyUndivided e.unop h₁ h₂)
    (fun {_ _} f _ _ h ↦ obviouslyUndivided_mono (leOfHom f.unop) h)

/-- Componentwise evaluation of `obviouslyUndividedRel W` recovers `ObviouslyUndivided`. -/
@[simp, grind =]
theorem presheafComponentRel_obviouslyUndividedRel (W : Type u) [PartialOrder W] (e : Wᵒᵖ)
    (h₁ h₂ : (historiesPresheaf.{u} W).obj e) :
    (obviouslyUndividedRel W).presheafComponentRel e h₁ h₂ ↔
      ObviouslyUndivided e.unop h₁ h₂ :=
  Subobject.presheafComponentRel_ofPointwiseRel _ _ e h₁ h₂

/-- A binary relation `r : Subobject (Limits.prod P P)` in a presheaf category `Cᵒᵖ ⥤ Type w` is an
internal equivalence relation iff each fiber relation `r.presheafComponentRel c` is an equivalence
relation on `P.obj c`. -/
theorem presheaf_isEquivRel_iff_pointwise {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w}
    (r : Subobject (Limits.prod P P)) :
    r.IsEquivRel ↔ ∀ c : Cᵒᵖ, _root_.Equivalence (r.presheafComponentRel c) :=
  Subobject.isEquivRel_iff_pointwise r

/-- Under chain infima, density, and Prior Choice Principle, `obviouslyUndividedRel W` is an
internal equivalence relation on `historiesPresheaf W` in `Wᵒᵖ ⥤ Type u`. -/
theorem obviouslyUndividedRel_isEquivRel (W : Type u) [PartialOrder W] [HasChainInfima W]
    [DenselyOrdered W] [HasPriorChoice W] :
    (obviouslyUndividedRel.{u} W).IsEquivRel :=
  Subobject.ofPointwiseRel_isEquivRel _ _ fun e ↦ obviouslyUndivided_equivalence e.unop

/-- When `(W, ≤)` satisfies chain infima, density, and the Prior Choice Principle, the histories
presheaf `historiesPresheaf W` with `obviouslyUndividedRel W` induces a canonical `MaoCouple` on
its power object in `Wᵒᵖ ⥤ Type u`. -/
noncomputable def historiesPresheaf_maoCouple (W : Type u) [PartialOrder W] [HasChainInfima W]
    [DenselyOrdered W] [HasPriorChoice W] :
    let 𝒞 := Presheaf.classifier W
    let H := historiesPresheaf.{u} W
    MaoCouple (Wᵒᵖ ⥤ Type u) (𝒞.powerObject H).obj :=
  let 𝒞 := Presheaf.classifier W
  let H := historiesPresheaf.{u} W
  let P_H := 𝒞.powerObject H
  let P_PH := 𝒞.powerObject P_H.obj
  let P_Ω := 𝒞.powerObject 𝒞.Ω
  alexandrovMaoCouple 𝒞 P_H P_PH P_Ω (obviouslyUndividedRel_isEquivRel W)

/-- Under chain infima, density, and the Prior Choice Principle, `historiesPresheaf W` also
induces a distributive `(IS4)` order model validating `(C) : ◇□φ ⊃ □◇φ`. -/
noncomputable def historiesPresheaf_isDistributiveOrderIs4 (W : Type u) [PartialOrder W]
    [HasChainInfima W] [DenselyOrdered W] [HasPriorChoice W] :
    let 𝒞 := Presheaf.classifier W
    let H := historiesPresheaf.{u} W
    IsDistributiveOrderIs4 (Wᵒᵖ ⥤ Type u) (𝒞.powerObject H).obj :=
  (historiesPresheaf_maoCouple W).toIsDistributiveOrderIs4

/-- In `SimpleWorld`, `ObviouslyUndivided e` is directly an equivalence relation at every
event `e : SimpleWorld` without density. -/
theorem simpleWorld_obviouslyUndivided_equivalence (e : SimpleWorld) :
    _root_.Equivalence (ObviouslyUndivided e) where
  refl := obviouslyUndivided_refl e
  symm h := obviouslyUndivided_symm e h
  trans {h₁ h₂ h₃} h12 h23 := by
    rw [SimpleWorld.simpleWorld_obviouslyUndivided_iff] at h12 h23 ⊢
    rcases h12 with hne | rfl
    · exact Or.inl hne
    · exact h23

/-- In `SimpleWorld`, `obviouslyUndividedRel SimpleWorld` is an internal equivalence relation on
`historiesPresheaf SimpleWorld`. -/
theorem simpleWorld_obviouslyUndividedRel_isEquivRel :
    (obviouslyUndividedRel SimpleWorld).IsEquivRel :=
  Subobject.ofPointwiseRel_isEquivRel _ _ fun e ↦ simpleWorld_obviouslyUndivided_equivalence e.unop

/-- The histories presheaf of `SimpleWorld` induces an `MaoCouple` on its power object. -/
noncomputable def simpleWorld_maoCouple :
    let 𝒞 := Presheaf.classifier SimpleWorld
    let H := historiesPresheaf SimpleWorld
    MaoCouple (SimpleWorldᵒᵖ ⥤ Type 0) (𝒞.powerObject H).obj :=
  let 𝒞 := Presheaf.classifier SimpleWorld
  let H := historiesPresheaf SimpleWorld
  let P_H := 𝒞.powerObject H
  let P_PH := 𝒞.powerObject P_H.obj
  let P_Ω := 𝒞.powerObject 𝒞.Ω
  alexandrovMaoCouple 𝒞 P_H P_PH P_Ω simpleWorld_obviouslyUndividedRel_isEquivRel

end PresheafIS5Model

end Papers.arxiv_2410_13078
