module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesTorusDefs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Soundness of the Tiled Torus Predicate $\mathrm{Ttori}'$ (`Section 4.6`)

Formalizes the soundness ("only if") direction of the main representation lemma for
$\mathrm{Ttori}'_{\mathcal{D}}$ from Section 4.6 of Michał Makowski's paper *On the Complexity of
the Conditional Independence Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`),
both anchored at a designated witness label (`predTtori'_sound_from`) and unanchored
(`predTtori'_only_if`).

## Main declarations

- `predTtori'_sound_from`: extracts a valid `K × L` periodic tiling anchored at a designated tile
  from a fixed-encoding `predTtori'Body` model.
- `predTtori'_only_if`: "only if" direction of Lemma (`Section 4.6`, line 1072).

## Source correspondence

- `ci-conexptime.tex`, Section 4.6 (`\label{section:tiles}`,
  lines 1071--1082): soundness ("only if" direction) of $\mathrm{Ttori}'_{\mathcal{D}}$.

## Formalization notes

- Requires the repaired vertical-seam set `{(4u+2, 4u+3, 4v, 4v+1) : (u,v) ∈ H}` for `inD21` /
  `inD21Quad` (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section TtoriSoundness

private lemma find_cycle_period {α : Type*} (f fInv : α → α)
    (S : Finset α) (x₀ : α) (hx₀ : x₀ ∈ S) (hClosed : ∀ x ∈ S, f x ∈ S ∧ fInv (f x) = x)
    (hstep1 : f x₀ ≠ x₀) :
    ∃ K : ℕ, 2 ≤ K ∧ K ≤ S.card ∧ (f^[K] x₀ = x₀) := by
  classical
  have hmem : ∀ n : ℕ, f^[n] x₀ ∈ S := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hClosed _ ih).1
  have hinj_on : ∀ a b, a ≤ b → f^[b] x₀ = f^[a] x₀ → f^[b - a] x₀ = x₀ := by
    intro a b hab heq
    induction a generalizing b with
    | zero => simpa using heq
    | succ a ih =>
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hsucc : f^[b' + 1] x₀ = f (f^[b'] x₀) := Function.iterate_succ_apply' f b' x₀
      have hsuccA : f^[a + 1] x₀ = f (f^[a] x₀) := Function.iterate_succ_apply' f a x₀
      rw [hsucc, hsuccA] at heq
      have hinv := congrArg fInv heq
      rw [(hClosed _ (hmem b')).2, (hClosed _ (hmem a)).2] at hinv
      simpa [Nat.succ_sub_succ_eq_sub] using ih b' (by omega) hinv
  by_cases hnotinj : Set.InjOn (fun i : Fin (S.card + 1) ↦ f^[i.1] x₀) Set.univ
  · have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (S.card + 1))))
      (t := S) (fun i ↦ f^[i.1] x₀) (fun i _ ↦ hmem i.1) (by simpa using hnotinj)
    simp at hcard
  · simp only [Set.InjOn, Set.mem_univ, forall_true_left, not_forall] at hnotinj
    rcases hnotinj with ⟨a, b, heq, hne⟩
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
    · have hper := hinj_on a.1 b.1 hlt.le heq.symm
      have hk1 : b.1 - a.1 ≠ 1 := fun h1 ↦ hstep1 (by simpa [h1] using hper)
      exact ⟨b.1 - a.1, by omega, by omega, hper⟩
    · have hper := hinj_on b.1 a.1 hlt.le heq
      have hk1 : a.1 - b.1 ≠ 1 := fun h1 ↦ hstep1 (by simpa [h1] using hper)
      exact ⟨a.1 - b.1, by omega, by omega, hper⟩

private lemma mod_sub_succ_eq {K : ℕ} (hK : 2 ≤ K) (r : Fin K) :
    ((K - (r.1 + 1) % K) % K + 1) % K = (K - r.1) % K := by
  by_cases hr : r.1 + 1 < K
  · have hm : (r.1 + 1) % K = r.1 + 1 := Nat.mod_eq_of_lt hr
    have hk : K - (r.1 + 1) < K := by omega
    rw [hm, Nat.mod_eq_of_lt hk]
    have hsum : K - (r.1 + 1) + 1 = K - r.1 := by omega
    rw [hsum]
  · have hr' : r.1 + 1 = K := by omega
    rw [hr', Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
    have hkr : K - r.1 = 1 := by omega
    rw [hkr, Nat.mod_eq_of_lt hK]

private lemma isVertGroupPair_comm (a b : ℕ) : isVertGroupPair a b = isVertGroupPair b a := by
  simp only [isVertGroupPair_def, decide_eq_decide]; tauto

private lemma isHorizGroupPair_comm (a b : ℕ) : isHorizGroupPair a b = isHorizGroupPair b a := by
  simp only [isHorizGroupPair_def, decide_eq_decide]; tauto

private lemma vert_pair_unique_left {a b d : ℕ}
    (h1 : isVertGroupPair a b = true) (h2 : isVertGroupPair b d = true) : a = d := by
  rw [isVertGroupPair_def, decide_eq_true_eq] at h1 h2; omega

private lemma horiz_pair_unique_left {a b d : ℕ}
    (h1 : isHorizGroupPair a b = true) (h2 : isHorizGroupPair b d = true) : a = d := by
  rw [isHorizGroupPair_def, decide_eq_true_eq] at h1 h2; omega

private lemma vert_chain_zero_one {a b c : ℕ}
    (h1 : isVertGroupPair a b = true) (h2 : isVertGroupPair b c = true) :
    (c = 0 ∨ c = 1) ↔ (a = 0 ∨ a = 1) := by
  rw [isVertGroupPair_def, decide_eq_true_eq] at h1 h2; omega

private lemma face_quad_of_sat {Ω γ αE β αW αV αVb αF : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq γ] [Fintype αE] [Fintype β] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    {D : TilingSystem} {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {T : Ω → γ} {W : Ω → Fin (4 * D.numTiles + 1) → αW}
    {V : Ω → Fin (4 * D.numTiles + 1) → αV} {Vb : Ω → Fin (4 * D.numTiles + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B T W V Vb F)
    {φF : αF → Fin 2} {φW : Fin (4 * D.numTiles + 1) → αW → Fin 2}
    {φV : Fin (4 * D.numTiles + 1) → αV → Fin 2}
    {φVb : Fin (4 * D.numTiles + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (4 * D.numTiles + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (4 * D.numTiles + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (4 * D.numTiles + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (4 * D.numTiles + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (T ω))
    {signFun : γ → Fin 2} {lblFun : γ → Fin (4 * D.numTiles)}
    (hW_repr : ∀ t ∈ (p.map T).support, wFun t = labelBitVec (signFun t) (lblFun t))
    {E : Ω → αE} (f : γ → αE) (hf : E = f ∘ T)
    {inDQuad : Fin D.numTiles → Fin D.numTiles → Fin D.numTiles → Fin D.numTiles → Bool}
    (hI : ∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inDQuad t₀ t₁ t₂ t₃ = true →
      predSatLeThreeQuarters p B ∅
        (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)) E V Vb F)
    (c₀₀ c₀₁ c₁₀ c₁₁ : γ)
    (hc1 : p.map T c₀₀ ≠ 0) (hc2 : p.map T c₀₁ ≠ 0)
    (hc3 : p.map T c₁₀ ≠ 0) (hc4 : p.map T c₁₁ ≠ 0)
    (hs0 : signFun c₀₀ = 0) (hs1 : signFun c₀₁ = 0)
    (hs2 : signFun c₁₀ = 0) (hs3 : signFun c₁₁ = 0)
    (hfe1 : f c₀₁ = f c₀₀) (hfe2 : f c₁₀ = f c₀₀) (hfe3 : f c₁₁ = f c₀₀)
    (hdist : c₀₀ ≠ c₀₁ ∧ c₀₀ ≠ c₁₀ ∧ c₀₀ ≠ c₁₁ ∧ c₀₁ ≠ c₁₀ ∧ c₀₁ ≠ c₁₁ ∧ c₁₀ ≠ c₁₁)
    (hv0 : isVertGroupPair ((lblFun c₀₀).1 % 4) ((lblFun c₀₁).1 % 4) = true)
    (hv1 : isVertGroupPair ((lblFun c₁₀).1 % 4) ((lblFun c₁₁).1 % 4) = true)
    (hh0 : isHorizGroupPair ((lblFun c₀₀).1 % 4) ((lblFun c₁₀).1 % 4) = true)
    (hh1 : isHorizGroupPair ((lblFun c₀₁).1 % 4) ((lblFun c₁₁).1 % 4) = true)
    (hSplit : SplitsUniformly p T E 4) :
    ∃ t₀ t₁ t₂ t₃ : Fin D.numTiles,
      inDQuad t₀ t₁ t₂ t₃ = true ∧
      ∀ c ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ),
        (lblFun c).1 / 4 =
          match (lblFun c).1 % 4 with
          | 0 => t₀.1 | 1 => t₁.1 | 2 => t₂.1 | _ => t₃.1 := by
  classical
  have hgdist := cycle4_groups_all_distinct hv1 hh0 hh1
  have hlt0 := (vert_pair_lt_four hv0).1
  have hlt1 := (vert_pair_lt_four hv0).2
  have hlt2 := (vert_pair_lt_four hv1).1
  have hlt3 := (vert_pair_lt_four hv1).2
  have hcover : ∀ r < 4, ∃ c ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ),
      (lblFun c).1 % 4 = r := by
    let Sfin : Finset ℕ := {(lblFun c₀₀).1 % 4, (lblFun c₀₁).1 % 4,
      (lblFun c₁₀).1 % 4, (lblFun c₁₁).1 % 4}
    have hScard : Sfin.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hgdist.1, hgdist.2.1, hgdist.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hgdist.2.2.2.1, hgdist.2.2.2.2.1]),
        Finset.card_pair hgdist.2.2.2.2.2]
    have hSsub : Sfin ⊆ Finset.range 4 := by
      intro x hx; simp only [Sfin, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hSeq : Sfin = Finset.range 4 :=
      Finset.eq_of_subset_of_card_le hSsub (by rw [Finset.card_range, hScard])
    intro r hr
    have hr' : r ∈ Sfin := by rw [hSeq, Finset.mem_range]; exact hr
    simp only [Sfin, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with h | h | h | h
    · exact ⟨c₀₀, by simp, h.symm⟩
    · exact ⟨c₀₁, by simp, h.symm⟩
    · exact ⟨c₁₀, by simp, h.symm⟩
    · exact ⟨c₁₁, by simp, h.symm⟩
  obtain ⟨d₀, hd0_mem, hd0⟩ := hcover 0 (by decide)
  obtain ⟨d₁, hd1_mem, hd1⟩ := hcover 1 (by decide)
  obtain ⟨d₂, hd2_mem, hd2⟩ := hcover 2 (by decide)
  obtain ⟨d₃, hd3_mem, hd3⟩ := hcover 3 (by decide)
  let t₀ : Fin D.numTiles := ⟨(lblFun d₀).1 / 4, by omega⟩
  let t₁ : Fin D.numTiles := ⟨(lblFun d₁).1 / 4, by omega⟩
  let t₂ : Fin D.numTiles := ⟨(lblFun d₂).1 / 4, by omega⟩
  let t₃ : Fin D.numTiles := ⟨(lblFun d₃).1 / 4, by omega⟩
  have ht_eq : ∀ {c d : γ} {r : ℕ},
      c ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ) → d ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ) →
      (lblFun c).1 % 4 = r → (lblFun d).1 % 4 = r → c = d := by
    intro c d r hc hd hrc hrd
    have hc' : c = c₀₀ ∨ c = c₀₁ ∨ c = c₁₀ ∨ c = c₁₁ := by simpa using hc
    have hd' : d = c₀₀ ∨ d = c₀₁ ∨ d = c₁₀ ∨ d = c₁₁ := by simpa using hd
    rcases hc' with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd (hrc.trans hrd.symm) hgdist.1 |
        exact absurd (hrc.trans hrd.symm) hgdist.1.symm |
        exact absurd (hrc.trans hrd.symm) hgdist.2.1 |
        exact absurd (hrc.trans hrd.symm) hgdist.2.1.symm |
        exact absurd (hrc.trans hrd.symm) hgdist.2.2.1 |
        exact absurd (hrc.trans hrd.symm) hgdist.2.2.1.symm |
        exact absurd (hrc.trans hrd.symm) hgdist.2.2.2.1 |
        exact absurd (hrc.trans hrd.symm) hgdist.2.2.2.1.symm |
        exact absurd (hrc.trans hrd.symm) hgdist.2.2.2.2.1 |
        exact absurd (hrc.trans hrd.symm) hgdist.2.2.2.2.1.symm |
        exact absurd (hrc.trans hrd.symm) hgdist.2.2.2.2.2 |
        exact absurd (hrc.trans hrd.symm) hgdist.2.2.2.2.2.symm
  have hmatch : ∀ c ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ),
      (lblFun c).1 / 4 =
        match (lblFun c).1 % 4 with | 0 => t₀.1 | 1 => t₁.1 | 2 => t₂.1 | _ => t₃.1 := by
    intro c hc
    rcases show (lblFun c).1 % 4 = 0 ∨ (lblFun c).1 % 4 = 1 ∨ (lblFun c).1 % 4 = 2 ∨
        (lblFun c).1 % 4 = 3 by omega with hm | hm | hm | hm
    · rw [hm, ht_eq hc hd0_mem hm hd0]; rfl
    · rw [hm, ht_eq hc hd1_mem hm hd1]; rfl
    · rw [hm, ht_eq hc hd2_mem hm hd2]; rfl
    · rw [hm, ht_eq hc hd3_mem hm hd3]; rfl
  have hl_match : ∀ c ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ),
      lblFun c = gTile t₀ 0 ∨ lblFun c = gTile t₁ 1 ∨
      lblFun c = gTile t₂ 2 ∨ lblFun c = gTile t₃ 3 := fun c hc ↦ by
    have hm := hmatch c hc
    rcases show (lblFun c).1 % 4 = 0 ∨ (lblFun c).1 % 4 = 1 ∨ (lblFun c).1 % 4 = 2 ∨
        (lblFun c).1 % 4 = 3 by omega with h0 | h1 | h2 | h3
    · rw [h0] at hm; change (lblFun c).1 / 4 = t₀.1 at hm
      left; exact Fin.ext (by rw [gTile_def]; omega)
    · rw [h1] at hm; change (lblFun c).1 / 4 = t₁.1 at hm
      right; left; exact Fin.ext (by rw [gTile_def]; omega)
    · rw [h2] at hm; change (lblFun c).1 / 4 = t₂.1 at hm
      right; right; left; exact Fin.ext (by rw [gTile_def]; omega)
    · rw [h3] at hm; change (lblFun c).1 / 4 = t₃.1 at hm
      right; right; right; exact Fin.ext (by rw [gTile_def]; omega)
  have hgood : inDQuad t₀ t₁ t₂ t₃ = true := by
    by_contra hbad
    have hnot : !inDQuad t₀ t₁ t₂ t₃ = true := by simp [Bool.eq_false_iff.2 hbad]
    have hsat3 := lemma_cold3_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hSplit (hI t₀ t₁ t₂ t₃ hnot)
    have he0 : f c₀₀ ∈ (p.map E).support := by
      obtain ⟨ω, hω, hωt⟩ := (PMF.mem_support_map_iff T p c₀₀).1
        (((p.map T).mem_support_iff _).2 hc1)
      refine (PMF.mem_support_map_iff E p (f c₀₀)).2 ⟨ω, hω, ?_⟩
      rw [hf, Function.comp_apply, hωt]
    have hle3 := hsat3 (f c₀₀) he0
    rw [satCount_eq_card_filter p T E wFun _ _ _ inferInstance] at hle3
    let A := Finset.univ.filter fun x : γ ↦
      p.map (fun ω ↦ (T ω, E ω)) (x, f c₀₀) ≠ 0 ∧
      satIndicator (wFun x) ∅
        (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)) = true
    have hmemA : ∀ c ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ),
        p.map T c ≠ 0 → f c = f c₀₀ → signFun c = 0 → c ∈ A := fun c hcm hc hfe hsc ↦ by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · obtain ⟨ω, hω, hωt⟩ := (PMF.mem_support_map_iff T p c).1
          (((p.map T).mem_support_iff _).2 hc)
        have hEt : E ω = f c₀₀ := by rw [hf, Function.comp_apply, hωt, hfe]
        exact ((p.map _).mem_support_iff _).1
          ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, Prod.ext hωt hEt⟩)
      · rw [hW_repr c ((p.map T).mem_support_iff c |>.2 hc)]
        exact (satIndicator_compl4_pos_iff _ _ _ _ _ _).2 ⟨hsc, hl_match c hcm⟩
    have hsub : ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset _) ⊆ A := fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact hmemA _ (by simp) hc1 rfl hs0
      · exact hmemA _ (by simp) hc2 hfe1 hs1
      · exact hmemA _ (by simp) hc3 hfe2 hs2
      · exact hmemA _ (by simp) hc4 hfe3 hs3
    have hScard4 : ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.card_pair hdist.2.2.2.2.2]
    have h4 := hScard4.symm.trans_le ((Finset.card_le_card hsub).trans hle3)
    omega
  exact ⟨t₀, t₁, t₂, t₃, hgood, hmatch⟩

/-- Core extraction theorem (`predTtori'_sound_from`): given a fixed-encoding `predTtori'Body`
witness with `supportCardRV p B = 2` and a starting vertex `(x₁₀, x₂₀, y₁₀, y₂₀, z_start)` in
support whose sign is `0` and label is `lbl₀`, extracts a valid periodic `K × L` tiling
(`2 ≤ K ≤ supportCardRV p X₁`, `2 ≤ L ≤ supportCardRV p Y₁`) whose `(0, 0)` cell holds tile
`⟨lbl₀.1 / 4, _⟩`. -/
theorem predTtori'_sound_from {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω]
    [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {D : TilingSystem}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂} {Z : Ω → αZ}
    {W : Ω → Fin (4 * D.numTiles + 1) → αW} {V : Ω → Fin (4 * D.numTiles + 1) → αV}
    {Vb : Ω → Fin (4 * D.numTiles + 1) → αVb} {F : Ω → αF}
    (h : predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F)
    {φF : αF → Fin 2} {φW : Fin (4 * D.numTiles + 1) → αW → Fin 2}
    {φV : Fin (4 * D.numTiles + 1) → αV → Fin 2} {φVb : Fin (4 * D.numTiles + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iW : ∀ i : Fin (4 * D.numTiles + 1), ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (4 * D.numTiles + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (4 * D.numTiles + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hMI_WF : mutualInfoBits p W F = 0)
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (4 * D.numTiles + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin (4 * D.numTiles + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support,
      (fun i ↦ φW i (W ω i)) = wFun (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω))
    (x₁₀ : α₁) (x₂₀ : α₂) (y₁₀ : γ₁) (y₂₀ : γ₂) (z_start : αZ)
    (ht0 : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (x₁₀, x₂₀, y₁₀, y₂₀, z_start) ≠ 0)
    (lbl₀ : Fin (4 * D.numTiles))
    (hw0 : wFun (x₁₀, x₂₀, y₁₀, y₂₀, z_start) = labelBitVec 0 lbl₀) :
    ∃ (K L : ℕ) (_ : 2 ≤ K), K ≤ supportCardRV p X₁ ∧ ∃ (_ : 2 ≤ L), L ≤ supportCardRV p Y₁ ∧
      ∃ grid : Fin K → Fin L → Fin D.numTiles,
        IsPeriodicTiling D grid ∧
        grid ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨lbl₀.1 / 4, by have := lbl₀.isLt; omega⟩ := by
  classical
  rw [predTtori'Body_def] at h
  rcases h with ⟨hOt, hI11, hI12, hI21⟩
  have hCt := hOt
  rw [predOtori'_def] at hCt
  have hCt1 := hCt.1
  rw [predCtori'_def] at hCt1
  have hTori := hCt1.1
  have hCold := hCt1.2
  obtain ⟨signFun, lblFun, z₀, z₁, fwdX₂, bwdX₂, fwdX₁, bwdX₁, fwdY₂, bwdY₂, fwdY₁, bwdY₁,
    hzne, hzsupp, hcXeq, hXge2, hcYeq, hYge2, hX1p, hX2p, hY1p, hY2p, hTsupp_iff, hW_repr,
    hEdgeProps⟩ := predOtori'_sound_with hBc hOt iF iW iV iVb hF_law hMI_WF hrel wFun hW_fun
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSF11, hSF12, hSF21⟩ :=
    predTori'_sound hBc hTori
  let T := fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)
  have hlbl_eq : ∀ t, p.map T t ≠ 0 →
      ∀ s' l', wFun t = labelBitVec s' l' → signFun t = s' ∧ lblFun t = l' := fun t ht s' l' hw ↦ by
    have hwr := hW_repr t ((p.map T).mem_support_iff t |>.2 ht)
    have hinj := labelBitVec_injective (a₁ := (signFun t, lblFun t)) (a₂ := (s', l'))
      (hwr.symm.trans hw)
    exact ⟨congrArg Prod.fst hinj, congrArg Prod.snd hinj⟩
  have hsign0 : signFun (x₁₀, x₂₀, y₁₀, y₂₀, z_start) = 0 :=
    (hlbl_eq _ ht0 0 lbl₀ hw0).1
  have hlbl0_eq : lblFun (x₁₀, x₂₀, y₁₀, y₂₀, z_start) = lbl₀ :=
    (hlbl_eq _ ht0 0 lbl₀ hw0).2
  obtain ⟨hx1_0, hx2_0, hy1_0, hy2_0, hz_0⟩ := (hTsupp_iff x₁₀ x₂₀ y₁₀ y₂₀ z_start).1 ht0
  -- Sign on `(x₁₀, bwdX₂ x₁₀, y₁₀, bwdY₂ y₁₀, z_start)` is also `0`
  have hsign_base : signFun (x₁₀, bwdX₂ x₁₀, y₁₀, bwdY₂ y₁₀, z_start) = 0 := by
    have ht_x : p.map T (x₁₀, x₂₀, y₁₀, bwdY₂ y₁₀, z_start) ≠ 0 :=
      (hTsupp_iff _ _ _ _ _).2 ⟨hx1_0, hx2_0, hy1_0, Or.inr rfl, hz_0⟩
    have hsy := (hEdgeProps x₁₀ x₂₀ y₁₀ y₂₀ z_start ht0).1
    have hs_y0 : signFun (x₁₀, x₂₀, y₁₀, bwdY₂ y₁₀, z_start) = 0 := by
      rcases hy2_0 with rfl | rfl
      · rw [← hsy, hsign0]
      · exact hsign0
    have hsx := (hEdgeProps x₁₀ x₂₀ y₁₀ (bwdY₂ y₁₀) z_start ht_x).2.2.1
    rcases hx2_0 with rfl | rfl
    · rw [← hsx, hs_y0]
    · exact hs_y0
  -- Cycles along `T_X = fwdX₁ ∘ fwdX₂` and `T_Y = fwdY₁ ∘ fwdY₂`
  let stepX : α₁ → α₁ := fun x ↦ fwdX₁ (fwdX₂ x)
  let stepXInv : α₁ → α₁ := fun x ↦ bwdX₁ (bwdX₂ x)
  let stepY : γ₁ → γ₁ := fun y ↦ fwdY₁ (fwdY₂ y)
  let stepYInv : γ₁ → γ₁ := fun y ↦ bwdY₁ (bwdY₂ y)
  let SX := Finset.univ.filter fun x : α₁ ↦ p.map X₁ x ≠ 0
  let SY := Finset.univ.filter fun y : γ₁ ↦ p.map Y₁ y ≠ 0
  have hSX_card : SX.card = supportCardRV p X₁ := by
    classical
    rw [supportCardRV_def]
    congr 1; ext x
    simp only [SX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨ω, hω, hx⟩ ↦ ?_⟩
    · obtain ⟨ω, hω, hx⟩ := (PMF.mem_support_map_iff X₁ p x).1 (((p.map X₁).mem_support_iff x).2 hx)
      exact ⟨ω, (p.mem_support_iff ω).1 hω, hx⟩
    · subst hx
      exact ((p.map X₁).mem_support_iff (X₁ ω)).1
        ((PMF.mem_support_map_iff X₁ p (X₁ ω)).2 ⟨ω, (p.mem_support_iff ω).2 hω, rfl⟩)
  have hSY_card : SY.card = supportCardRV p Y₁ := by
    classical
    rw [supportCardRV_def]
    congr 1; ext y
    simp only [SY, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hy ↦ ?_, fun ⟨ω, hω, hy⟩ ↦ ?_⟩
    · obtain ⟨ω, hω, hy⟩ := (PMF.mem_support_map_iff Y₁ p y).1 (((p.map Y₁).mem_support_iff y).2 hy)
      exact ⟨ω, (p.mem_support_iff ω).1 hω, hy⟩
    · subst hy
      exact ((p.map Y₁).mem_support_iff (Y₁ ω)).1
        ((PMF.mem_support_map_iff Y₁ p (Y₁ ω)).2 ⟨ω, (p.mem_support_iff ω).2 hω, rfl⟩)
  have hXClosed : ∀ x ∈ SX, stepX x ∈ SX ∧ stepXInv (stepX x) = x := fun x hx ↦ by
    have hx' : p.map X₁ x ≠ 0 := (Finset.mem_filter.1 hx).2
    have hf2 := (hX1p x hx').1
    have h1 := hX2p (fwdX₂ x) hf2
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.2.1⟩, ?_⟩
    dsimp only [stepX, stepXInv]
    rw [h1.2.2.2.2, (hX1p x hx').2.2.2.1]
  have hYClosed : ∀ y ∈ SY, stepY y ∈ SY ∧ stepYInv (stepY y) = y := fun y hy ↦ by
    have hy' : p.map Y₁ y ≠ 0 := (Finset.mem_filter.1 hy).2
    have hf2 := (hY1p y hy').1
    have h1 := hY2p (fwdY₂ y) hf2
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.2.1⟩, ?_⟩
    dsimp only [stepY, stepYInv]
    rw [h1.2.2.2.2, (hY1p y hy').2.2.2.1]
  have hXstep1 : stepX x₁₀ ≠ x₁₀ := by
    have hf2 := (hX1p x₁₀ hx1_0).1
    exact ne_of_ne_of_eq (hX2p (fwdX₂ x₁₀) hf2).2.2.1 (hX1p x₁₀ hx1_0).2.2.2.1
  have hYstep1 : stepY y₁₀ ≠ y₁₀ := by
    have hf2 := (hY1p y₁₀ hy1_0).1
    exact ne_of_ne_of_eq (hY2p (fwdY₂ y₁₀) hf2).2.2.1 (hY1p y₁₀ hy1_0).2.2.2.1
  obtain ⟨K, hK2, hKS, hKper⟩ :=
    find_cycle_period stepX stepXInv SX x₁₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx1_0⟩)
      hXClosed hXstep1
  obtain ⟨L, hL2, hLS, hLper⟩ :=
    find_cycle_period stepY stepYInv SY y₁₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy1_0⟩)
      hYClosed hYstep1
  rw [hSX_card] at hKS
  rw [hSY_card] at hLS
  have hxMem : ∀ i : ℕ, p.map X₁ (stepX^[i] x₁₀) ≠ 0 := fun i ↦ by
    induction i with
    | zero => exact hx1_0
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (Finset.mem_filter.1 (hXClosed _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ih⟩)).1).2
  have hyMem : ∀ j : ℕ, p.map Y₁ (stepY^[j] y₁₀) ≠ 0 := fun j ↦ by
    induction j with
    | zero => exact hy1_0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Finset.mem_filter.1 (hYClosed _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ih⟩)).1).2
  have hxPer_add : ∀ n, stepX^[n + K] x₁₀ = stepX^[n] x₁₀ := fun n ↦ by
    rw [Function.iterate_add_apply, hKper]
  have hyPer_add : ∀ n, stepY^[n + L] y₁₀ = stepY^[n] y₁₀ := fun n ↦ by
    rw [Function.iterate_add_apply, hLper]
  have hxPer_mod : ∀ n, stepX^[n % K] x₁₀ = stepX^[n] x₁₀ := fun n ↦ by
    have hd : n = n % K + K * (n / K) := (Nat.mod_add_div n K).symm
    have hmul : ∀ c, stepX^[n % K + K * c] x₁₀ = stepX^[n % K] x₁₀ := fun c ↦ by
      induction c with
      | zero => simp
      | succ c ih => rw [Nat.mul_succ, ← Nat.add_assoc, hxPer_add, ih]
    conv_rhs => rw [hd]
    exact (hmul (n / K)).symm
  have hyPer_mod : ∀ n, stepY^[n % L] y₁₀ = stepY^[n] y₁₀ := fun n ↦ by
    have hd : n = n % L + L * (n / L) := (Nat.mod_add_div n L).symm
    have hmul : ∀ c, stepY^[n % L + L * c] y₁₀ = stepY^[n % L] y₁₀ := fun c ↦ by
      induction c with
      | zero => simp
      | succ c ih => rw [Nat.mul_succ, ← Nat.add_assoc, hyPer_add, ih]
    conv_rhs => rw [hd]
    exact (hmul (n / L)).symm
  -- Face vertex definitions
  let v00 : ℕ → ℕ → α₁ × α₂ × γ₁ × γ₂ × αZ := fun i j ↦
    (stepX^[i] x₁₀, bwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀, bwdY₂ (stepY^[j] y₁₀), z_start)
  let v10 : ℕ → ℕ → α₁ × α₂ × γ₁ × γ₂ × αZ := fun i j ↦
    (stepX^[i] x₁₀, fwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀, bwdY₂ (stepY^[j] y₁₀), z_start)
  let v01 : ℕ → ℕ → α₁ × α₂ × γ₁ × γ₂ × αZ := fun i j ↦
    (stepX^[i] x₁₀, bwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)
  let v11 : ℕ → ℕ → α₁ × α₂ × γ₁ × γ₂ × αZ := fun i j ↦
    (stepX^[i] x₁₀, fwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)
  have hv_nz : ∀ i j,
      p.map T (v00 i j) ≠ 0 ∧ p.map T (v10 i j) ≠ 0 ∧
      p.map T (v01 i j) ≠ 0 ∧ p.map T (v11 i j) ≠ 0 := fun i j ↦
    ⟨(hTsupp_iff _ _ _ _ _).2 ⟨hxMem i, Or.inr rfl, hyMem j, Or.inr rfl, hz_0⟩,
     (hTsupp_iff _ _ _ _ _).2 ⟨hxMem i, Or.inl rfl, hyMem j, Or.inr rfl, hz_0⟩,
     (hTsupp_iff _ _ _ _ _).2 ⟨hxMem i, Or.inr rfl, hyMem j, Or.inl rfl, hz_0⟩,
     (hTsupp_iff _ _ _ _ _).2 ⟨hxMem i, Or.inl rfl, hyMem j, Or.inl rfl, hz_0⟩⟩
  have hbwd_succX : ∀ i, bwdX₂ (stepX^[i + 1] x₁₀) = fwdX₂ (stepX^[i] x₁₀) := fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact (hX2p (fwdX₂ (stepX^[i] x₁₀)) (hX1p _ (hxMem i)).1).2.2.2.2
  have hbwd_succY : ∀ j, bwdY₂ (stepY^[j + 1] y₁₀) = fwdY₂ (stepY^[j] y₁₀) := fun j ↦ by
    rw [Function.iterate_succ_apply']
    exact (hY2p (fwdY₂ (stepY^[j] y₁₀)) (hY1p _ (hyMem j)).1).2.2.2.2
  have hv_all_sign : ∀ i j,
      signFun (v00 i j) = 0 ∧ signFun (v10 i j) = 0 ∧
      signFun (v01 i j) = 0 ∧ signFun (v11 i j) = 0 := by
    have hcell : ∀ i j, signFun (v00 i j) = 0 →
        signFun (v00 i j) = 0 ∧ signFun (v10 i j) = 0 ∧
        signFun (v01 i j) = 0 ∧ signFun (v11 i j) = 0 := fun i j h00 ↦ by
      have hz := hv_nz i j
      have hx0 := (hEdgeProps _ _ _ _ _ hz.1).2.2.1
      have hy0 := (hEdgeProps _ _ _ _ _ hz.1).1
      have hy1 := (hEdgeProps _ _ _ _ _ hz.2.1).1
      have hs10 : signFun (v10 i j) = 0 := by rw [hx0]; exact h00
      have hs01 : signFun (v01 i j) = 0 := by rw [hy0]; exact h00
      have hs11 : signFun (v11 i j) = 0 := by rw [hy1]; exact hs10
      exact ⟨h00, hs10, hs01, hs11⟩
    have hrow : ∀ j, signFun (v00 0 j) = 0 := fun j ↦ by
      induction j with
      | zero => exact hsign_base
      | succ j ih =>
        have h01 := (hcell 0 j ih).2.2.1
        have hz := hv_nz 0 (j + 1)
        have hye := (hEdgeProps (stepX^[0] x₁₀) (bwdX₂ (stepX^[0] x₁₀)) (stepY^[j + 1] y₁₀)
          (bwdY₂ (stepY^[j + 1] y₁₀)) z_start hz.1).2.1
        rw [hbwd_succY j] at hye
        have hb1 : bwdY₁ (fwdY₂ (stepY^[j] y₁₀)) = stepY^[j] y₁₀ :=
          (hY1p _ (hyMem j)).2.2.2.1
        have hf1 : fwdY₁ (fwdY₂ (stepY^[j] y₁₀)) = stepY^[j + 1] y₁₀ := by
          rw [Function.iterate_succ_apply']
        dsimp only [v00]
        rw [hbwd_succY j]
        have hrev : signFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀), stepY^[j + 1] y₁₀,
            fwdY₂ (stepY^[j] y₁₀), z_start) =
            signFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀), stepY^[j] y₁₀,
              fwdY₂ (stepY^[j] y₁₀), z_start) := by
          calc signFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀), stepY^[j + 1] y₁₀,
                fwdY₂ (stepY^[j] y₁₀), z_start)
              = signFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀),
                  fwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start) := by
                rw [hf1]
            _ = signFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀),
                  bwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start) := hye
            _ = signFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀), stepY^[j] y₁₀,
                  fwdY₂ (stepY^[j] y₁₀), z_start) := by rw [hb1]
        exact hrev.trans h01
    have hcol : ∀ i j, signFun (v00 i j) = 0 := fun i j ↦ by
      induction i with
      | zero => exact hrow j
      | succ i ih =>
        have h10 := (hcell i j ih).2.1
        have hz := hv_nz (i + 1) j
        have hxe := (hEdgeProps (stepX^[i + 1] x₁₀) (bwdX₂ (stepX^[i + 1] x₁₀)) (stepY^[j] y₁₀)
          (bwdY₂ (stepY^[j] y₁₀)) z_start hz.1).2.2.2.1
        have hb1 : bwdX₁ (fwdX₂ (stepX^[i] x₁₀)) = stepX^[i] x₁₀ :=
          (hX1p _ (hxMem i)).2.2.2.1
        have hf1 : fwdX₁ (fwdX₂ (stepX^[i] x₁₀)) = stepX^[i + 1] x₁₀ := by
          rw [Function.iterate_succ_apply']
        dsimp only [v00]
        rw [hbwd_succX i]
        have hrev : signFun (stepX^[i + 1] x₁₀, fwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀,
            bwdY₂ (stepY^[j] y₁₀), z_start) =
            signFun (stepX^[i] x₁₀, fwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀,
              bwdY₂ (stepY^[j] y₁₀), z_start) := by
          calc signFun (stepX^[i + 1] x₁₀, fwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀,
                bwdY₂ (stepY^[j] y₁₀), z_start)
              = signFun (fwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀,
                  bwdY₂ (stepY^[j] y₁₀), z_start) := by rw [hf1]
            _ = signFun (bwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀,
                  bwdY₂ (stepY^[j] y₁₀), z_start) := by rw [← hbwd_succX i]; exact hxe
            _ = signFun (stepX^[i] x₁₀, fwdX₂ (stepX^[i] x₁₀), stepY^[j] y₁₀,
                  bwdY₂ (stepY^[j] y₁₀), z_start) := by rw [hb1]
        exact hrev.trans h10
    exact fun i j ↦ hcell i j (hcol i j)
  -- Analyze Type 11 faces at every `(i, j)`
  have hface11 : ∀ i j, ∃ t : Fin D.numTiles,
      (lblFun (v00 i j)).1 / 4 = t.1 ∧ (lblFun (v01 i j)).1 / 4 = t.1 ∧
      (lblFun (v10 i j)).1 / 4 = t.1 ∧ (lblFun (v11 i j)).1 / 4 = t.1 ∧
      isVertGroupPair ((lblFun (v00 i j)).1 % 4) ((lblFun (v01 i j)).1 % 4) = true ∧
      isVertGroupPair ((lblFun (v10 i j)).1 % 4) ((lblFun (v11 i j)).1 % 4) = true ∧
      isHorizGroupPair ((lblFun (v00 i j)).1 % 4) ((lblFun (v10 i j)).1 % 4) = true ∧
      isHorizGroupPair ((lblFun (v01 i j)).1 % 4) ((lblFun (v11 i j)).1 % 4) = true := by
    intro i j
    have hz := hv_nz i j
    have hs := hv_all_sign i j
    have hXne : fwdX₂ (stepX^[i] x₁₀) ≠ bwdX₂ (stepX^[i] x₁₀) :=
      (hX1p _ (hxMem i)).2.2.1
    have hYne : fwdY₂ (stepY^[j] y₁₀) ≠ bwdY₂ (stepY^[j] y₁₀) :=
      (hY1p _ (hyMem j)).2.2.1
    have hdist : v00 i j ≠ v01 i j ∧ v00 i j ≠ v10 i j ∧ v00 i j ≠ v11 i j ∧
        v01 i j ≠ v10 i j ∧ v01 i j ≠ v11 i j ∧ v10 i j ≠ v11 i j := by
      refine ⟨fun h ↦ hYne (congrArg (fun t ↦ t.2.2.2.1) h).symm,
        fun h ↦ hXne (congrArg (fun t ↦ t.2.1) h).symm,
        fun h ↦ hXne (congrArg (fun t ↦ t.2.1) h).symm,
        fun h ↦ hXne (congrArg (fun t ↦ t.2.1) h).symm,
        fun h ↦ hXne (congrArg (fun t ↦ t.2.1) h).symm,
        fun h ↦ hYne (congrArg (fun t ↦ t.2.2.2.1) h).symm⟩
    have hv0 := (hEdgeProps _ _ _ _ _ hz.1).2.2.2.2.2.1
    have hv1 := (hEdgeProps _ _ _ _ _ hz.2.1).2.2.2.2.2.1
    have hh0 := (hEdgeProps _ _ _ _ _ hz.1).2.2.2.2.2.2.2.1
    have hh1 := (hEdgeProps _ _ _ _ _ hz.2.2.1).2.2.2.2.2.2.2.1
    have hv0' : isVertGroupPair ((lblFun (v00 i j)).1 % 4) ((lblFun (v01 i j)).1 % 4) = true := by
      rw [isVertGroupPair_comm]; exact hv0
    have hv1' : isVertGroupPair ((lblFun (v10 i j)).1 % 4) ((lblFun (v11 i j)).1 % 4) = true := by
      rw [isVertGroupPair_comm]; exact hv1
    have hh0' : isHorizGroupPair ((lblFun (v00 i j)).1 % 4) ((lblFun (v10 i j)).1 % 4) = true := by
      rw [isHorizGroupPair_comm]; exact hh0
    have hh1' : isHorizGroupPair ((lblFun (v01 i j)).1 % 4) ((lblFun (v11 i j)).1 % 4) = true := by
      rw [isHorizGroupPair_comm]; exact hh1
    obtain ⟨t₀, t₁, t₂, t₃, hquad, hmatch⟩ :=
      face_quad_of_sat hBc hCold iF iV iVb hF_law hrel wFun hW_fun hW_repr
        (fun t ↦ (t.1, t.2.2.1, t.2.2.2.2)) rfl
        (fun a b c d habcd ↦ (hI11 a b c d habcd).1)
        (v00 i j) (v01 i j) (v10 i j) (v11 i j) hz.1 hz.2.2.1 hz.2.1 hz.2.2.2
        hs.1 hs.2.2.1 hs.2.1 hs.2.2.2 rfl rfl rfl hdist hv0' hv1' hh0' hh1' hSF11
    rw [inD11Quad_def, decide_eq_true_eq] at hquad
    obtain ⟨rfl, rfl, rfl⟩ := hquad
    have hdiv : ∀ c ∈ ({v00 i j, v01 i j, v10 i j, v11 i j} : Finset _),
        (lblFun c).1 / 4 = t₀.1 := fun c hc ↦ by
      have hm := hmatch c hc; split at hm <;> exact hm
    exact ⟨t₀, hdiv _ (by simp), hdiv _ (by simp), hdiv _ (by simp), hdiv _ (by simp),
      hv0', hv1', hh0', hh1'⟩
  -- Define tile at `(i, j)`
  let tileAt : ℕ → ℕ → Fin D.numTiles := fun i j ↦ ⟨(lblFun (v00 i j)).1 / 4, by omega⟩
  have htileAt_eq : ∀ i j,
      (lblFun (v00 i j)).1 / 4 = (tileAt i j).1 ∧
      (lblFun (v01 i j)).1 / 4 = (tileAt i j).1 ∧
      (lblFun (v10 i j)).1 / 4 = (tileAt i j).1 ∧
      (lblFun (v11 i j)).1 / 4 = (tileAt i j).1 := fun i j ↦ by
    obtain ⟨t, h0, h1, h2, h3, _⟩ := hface11 i j
    have ht : t = tileAt i j := Fin.ext (h0.symm)
    subst ht; exact ⟨h0, h1, h2, h3⟩
  have htileAt_modX : ∀ i j, tileAt (i % K) j = tileAt i j := fun i j ↦ by
    apply Fin.ext; dsimp only [tileAt, v00]; rw [hxPer_mod]
  have htileAt_modY : ∀ i j, tileAt i (j % L) = tileAt i j := fun i j ↦ by
    apply Fin.ext; dsimp only [tileAt, v00]; rw [hyPer_mod]
  have htile_00 : tileAt 0 0 = ⟨lbl₀.1 / 4, by omega⟩ := by
    apply Fin.ext
    have hdiv := htileAt_eq 0 0
    rcases hx2_0 with hxe | hxe <;> rcases hy2_0 with hye | hye
    · rw [← hdiv.2.2.2]; dsimp [v11]; rw [← hxe, ← hye, hlbl0_eq]
    · rw [← hdiv.2.2.1]; dsimp [v10]; rw [← hxe, ← hye, hlbl0_eq]
    · rw [← hdiv.2.1]; dsimp [v01]; rw [← hxe, ← hye, hlbl0_eq]
    · rw [← hdiv.1]; dsimp [v00]; rw [← hxe, ← hye, hlbl0_eq]
  -- Check orientation invariants across the grid
  let revX : Bool := decide ((lblFun (v10 0 0)).1 % 4 = 0 ∨ (lblFun (v10 0 0)).1 % 4 = 1)
  let revY : Bool := decide ((lblFun (v01 0 0)).1 % 4 = 0 ∨ (lblFun (v01 0 0)).1 % 4 = 3)
  have horientX : ∀ i j,
      ((lblFun (v10 i j)).1 % 4 = 0 ∨ (lblFun (v10 i j)).1 % 4 = 1) ↔ revX = true := by
    have hinv_row : ∀ j,
        ((lblFun (v10 0 j)).1 % 4 = 0 ∨ (lblFun (v10 0 j)).1 % 4 = 1) ↔
        ((lblFun (v10 0 0)).1 % 4 = 0 ∨ (lblFun (v10 0 0)).1 % 4 = 1) := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← ih]
        obtain ⟨_, _, _, _, _, _, h10_11, _, _⟩ := hface11 0 j
        have h11_01 : isVertGroupPair ((lblFun (v11 0 j)).1 % 4)
            ((lblFun (v10 0 (j + 1))).1 % 4) = true := by
          have hz := hv_nz 0 (j + 1)
          have hve := (hEdgeProps (stepX^[0] x₁₀) (fwdX₂ (stepX^[0] x₁₀)) (stepY^[j + 1] y₁₀)
            (bwdY₂ (stepY^[j + 1] y₁₀)) z_start hz.2.1).2.2.2.2.2.2.1
          rw [hbwd_succY j] at hve
          have hb1 : bwdY₁ (fwdY₂ (stepY^[j] y₁₀)) = stepY^[j] y₁₀ :=
            (hY1p _ (hyMem j)).2.2.2.1
          have hf1 : fwdY₁ (fwdY₂ (stepY^[j] y₁₀)) = stepY^[j + 1] y₁₀ := by
            rw [Function.iterate_succ_apply']
          dsimp only [v11, v10]
          rw [hbwd_succY j]
          calc isVertGroupPair ((lblFun (stepX^[0] x₁₀, fwdX₂ (stepX^[0] x₁₀),
                  stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
                ((lblFun (stepX^[0] x₁₀, fwdX₂ (stepX^[0] x₁₀),
                  stepY^[j + 1] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
              = isVertGroupPair ((lblFun (stepX^[0] x₁₀, fwdX₂ (stepX^[0] x₁₀),
                  bwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
                ((lblFun (stepX^[0] x₁₀, fwdX₂ (stepX^[0] x₁₀),
                  fwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4) := by
                rw [hb1, hf1]
            _ = true := by rw [isVertGroupPair_comm]; exact hve
        exact vert_chain_zero_one h10_11 h11_01
    have hinv_col : ∀ i j,
        ((lblFun (v10 i j)).1 % 4 = 0 ∨ (lblFun (v10 i j)).1 % 4 = 1) ↔
        ((lblFun (v10 0 j)).1 % 4 = 0 ∨ (lblFun (v10 0 j)).1 % 4 = 1) := fun i j ↦ by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← ih]
        have hz_i1 := hv_nz (i + 1) j
        have h10_00 : isHorizGroupPair ((lblFun (v10 i j)).1 % 4)
            ((lblFun (v00 (i + 1) j)).1 % 4) = true := by
          have hhe := (hEdgeProps (stepX^[i + 1] x₁₀) (bwdX₂ (stepX^[i + 1] x₁₀)) (stepY^[j] y₁₀)
            (bwdY₂ (stepY^[j] y₁₀)) z_start hz_i1.1).2.2.2.2.2.2.2.2
          rw [hbwd_succX i] at hhe
          have hb1 : bwdX₁ (fwdX₂ (stepX^[i] x₁₀)) = stepX^[i] x₁₀ :=
            (hX1p _ (hxMem i)).2.2.2.1
          have hf1 : fwdX₁ (fwdX₂ (stepX^[i] x₁₀)) = stepX^[i + 1] x₁₀ := by
            rw [Function.iterate_succ_apply']
          dsimp only [v10, v00]
          rw [hbwd_succX i]
          calc isHorizGroupPair ((lblFun (stepX^[i] x₁₀, fwdX₂ (stepX^[i] x₁₀),
                  stepY^[j] y₁₀, bwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
                ((lblFun (stepX^[i + 1] x₁₀, fwdX₂ (stepX^[i] x₁₀),
                  stepY^[j] y₁₀, bwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
              = isHorizGroupPair ((lblFun (bwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀),
                  stepY^[j] y₁₀, bwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
                ((lblFun (fwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀),
                  stepY^[j] y₁₀, bwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4) := by
                rw [hb1, hf1]
            _ = true := by rw [isHorizGroupPair_comm]; exact hhe
        obtain ⟨_, _, _, _, _, _, _, hh0', _⟩ := hface11 (i + 1) j
        rw [horiz_pair_unique_left h10_00 hh0']
    intro i j
    rw [hinv_col i j, hinv_row j]
    simp [revX]
  have horientY : ∀ i j,
      ((lblFun (v01 i j)).1 % 4 = 0 ∨ (lblFun (v01 i j)).1 % 4 = 3) ↔ revY = true := by
    have hinv_row : ∀ j,
        ((lblFun (v01 0 j)).1 % 4 = 0 ∨ (lblFun (v01 0 j)).1 % 4 = 3) ↔
        ((lblFun (v01 0 0)).1 % 4 = 0 ∨ (lblFun (v01 0 0)).1 % 4 = 3) := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← ih]
        have hz_j1 := hv_nz 0 (j + 1)
        have h01_00 : isVertGroupPair ((lblFun (v01 0 j)).1 % 4)
            ((lblFun (v00 0 (j + 1))).1 % 4) = true := by
          have hve := (hEdgeProps (stepX^[0] x₁₀) (bwdX₂ (stepX^[0] x₁₀)) (stepY^[j + 1] y₁₀)
            (bwdY₂ (stepY^[j + 1] y₁₀)) z_start hz_j1.1).2.2.2.2.2.2.1
          rw [hbwd_succY j] at hve
          have hb1 : bwdY₁ (fwdY₂ (stepY^[j] y₁₀)) = stepY^[j] y₁₀ :=
            (hY1p _ (hyMem j)).2.2.2.1
          have hf1 : fwdY₁ (fwdY₂ (stepY^[j] y₁₀)) = stepY^[j + 1] y₁₀ := by
            rw [Function.iterate_succ_apply']
          dsimp only [v01, v00]
          rw [hbwd_succY j]
          calc isVertGroupPair ((lblFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀),
                  stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
                ((lblFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀),
                  stepY^[j + 1] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
              = isVertGroupPair ((lblFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀),
                  bwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
                ((lblFun (stepX^[0] x₁₀, bwdX₂ (stepX^[0] x₁₀),
                  fwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4) := by
                rw [hb1, hf1]
            _ = true := by rw [isVertGroupPair_comm]; exact hve
        obtain ⟨_, _, _, _, _, hv0', _, _, _⟩ := hface11 0 (j + 1)
        rw [vert_pair_unique_left h01_00 hv0']
    have hinv_col : ∀ i j,
        ((lblFun (v01 i j)).1 % 4 = 0 ∨ (lblFun (v01 i j)).1 % 4 = 3) ↔
        ((lblFun (v01 0 j)).1 % 4 = 0 ∨ (lblFun (v01 0 j)).1 % 4 = 3) := fun i j ↦ by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← ih]
        obtain ⟨_, _, _, _, _, _, _, _, h01_11⟩ := hface11 i j
        have h11_01 : isHorizGroupPair ((lblFun (v11 i j)).1 % 4)
            ((lblFun (v01 (i + 1) j)).1 % 4) = true := by
          have hz := hv_nz (i + 1) j
          have hhe := (hEdgeProps (stepX^[i + 1] x₁₀) (bwdX₂ (stepX^[i + 1] x₁₀)) (stepY^[j] y₁₀)
            (fwdY₂ (stepY^[j] y₁₀)) z_start hz.2.2.1).2.2.2.2.2.2.2.2
          rw [hbwd_succX i] at hhe
          have hb1 : bwdX₁ (fwdX₂ (stepX^[i] x₁₀)) = stepX^[i] x₁₀ :=
            (hX1p _ (hxMem i)).2.2.2.1
          have hf1 : fwdX₁ (fwdX₂ (stepX^[i] x₁₀)) = stepX^[i + 1] x₁₀ := by
            rw [Function.iterate_succ_apply']
          dsimp only [v11, v01]
          rw [hbwd_succX i]
          calc isHorizGroupPair ((lblFun (stepX^[i] x₁₀, fwdX₂ (stepX^[i] x₁₀),
                  stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
                ((lblFun (stepX^[i + 1] x₁₀, fwdX₂ (stepX^[i] x₁₀),
                  stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
              = isHorizGroupPair ((lblFun (bwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀),
                  stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
                ((lblFun (fwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀),
                  stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4) := by
                rw [hb1, hf1]
            _ = true := by rw [isHorizGroupPair_comm]; exact hhe
        rw [horiz_pair_unique_left h01_11 h11_01]
    intro i j
    rw [hinv_col i j, hinv_row j]
    simp [revY]
  -- Extract horizontal compatibility between `(i, j)` and `(i + 1, j)`
  have hhoriz_step : ∀ i j,
      if revX then D.horiz (tileAt (i + 1) j) (tileAt i j) = true
      else D.horiz (tileAt i j) (tileAt (i + 1) j) = true := fun i j ↦ by
    have hz1 := hv_nz i j
    have hz2 := hv_nz (i + 1) j
    have hs1 := hv_all_sign i j
    have hs2 := hv_all_sign (i + 1) j
    have hXne : fwdX₁ (fwdX₂ (stepX^[i] x₁₀)) ≠ bwdX₁ (fwdX₂ (stepX^[i] x₁₀)) :=
      (hX2p (fwdX₂ (stepX^[i] x₁₀)) (hX1p _ (hxMem i)).1).2.2.1
    have hYne : fwdY₂ (stepY^[j] y₁₀) ≠ bwdY₂ (stepY^[j] y₁₀) := (hY1p _ (hyMem j)).2.2.1
    have hb1 : bwdX₁ (fwdX₂ (stepX^[i] x₁₀)) = stepX^[i] x₁₀ := (hX1p _ (hxMem i)).2.2.2.1
    have hf1 : fwdX₁ (fwdX₂ (stepX^[i] x₁₀)) = stepX^[i + 1] x₁₀ := by
      rw [Function.iterate_succ_apply']
    have hXne' : stepX^[i + 1] x₁₀ ≠ stepX^[i] x₁₀ := by
      rw [← hf1]; conv_rhs => rw [← hb1]
      exact hXne
    have hdist : v10 i j ≠ v11 i j ∧ v10 i j ≠ v00 (i + 1) j ∧ v10 i j ≠ v01 (i + 1) j ∧
        v11 i j ≠ v00 (i + 1) j ∧ v11 i j ≠ v01 (i + 1) j ∧ v00 (i + 1) j ≠ v01 (i + 1) j :=
      ⟨fun h ↦ hYne (congrArg (fun t ↦ t.2.2.2.1) h).symm,
       fun h ↦ hXne' (congrArg Prod.fst h).symm,
       fun h ↦ hXne' (congrArg Prod.fst h).symm,
       fun h ↦ hXne' (congrArg Prod.fst h).symm,
       fun h ↦ hXne' (congrArg Prod.fst h).symm,
       fun h ↦ hYne (congrArg (fun t ↦ t.2.2.2.1) h).symm⟩
    obtain ⟨_, _, _, _, _, _, hv_left, _, _⟩ := hface11 i j
    obtain ⟨_, _, _, _, _, hv_right, _, _, _⟩ := hface11 (i + 1) j
    have hh_bot : isHorizGroupPair ((lblFun (v10 i j)).1 % 4)
        ((lblFun (v00 (i + 1) j)).1 % 4) = true := by
      have hhe := (hEdgeProps (stepX^[i + 1] x₁₀) (bwdX₂ (stepX^[i + 1] x₁₀)) (stepY^[j] y₁₀)
        (bwdY₂ (stepY^[j] y₁₀)) z_start hz2.1).2.2.2.2.2.2.2.2
      rw [hbwd_succX i] at hhe
      dsimp only [v10, v00]; rw [hbwd_succX i]
      calc isHorizGroupPair _ _
          = isHorizGroupPair ((lblFun (bwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀),
              stepY^[j] y₁₀, bwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
            ((lblFun (fwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀),
              stepY^[j] y₁₀, bwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4) := by rw [hb1, hf1]
        _ = true := by rw [isHorizGroupPair_comm]; exact hhe
    have hh_top : isHorizGroupPair ((lblFun (v11 i j)).1 % 4)
        ((lblFun (v01 (i + 1) j)).1 % 4) = true := by
      have hhe := (hEdgeProps (stepX^[i + 1] x₁₀) (bwdX₂ (stepX^[i + 1] x₁₀)) (stepY^[j] y₁₀)
        (fwdY₂ (stepY^[j] y₁₀)) z_start hz2.2.2.1).2.2.2.2.2.2.2.2
      rw [hbwd_succX i] at hhe
      dsimp only [v11, v01]; rw [hbwd_succX i]
      calc isHorizGroupPair _ _
          = isHorizGroupPair ((lblFun (bwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀),
              stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
            ((lblFun (fwdX₁ (fwdX₂ (stepX^[i] x₁₀)), fwdX₂ (stepX^[i] x₁₀),
              stepY^[j] y₁₀, fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4) := by rw [hb1, hf1]
        _ = true := by rw [isHorizGroupPair_comm]; exact hhe
    have hf0 : (v00 (i + 1) j).2.1 = (v10 i j).2.1 ∧
        (v00 (i + 1) j).2.2.1 = (v10 i j).2.2.1 ∧
        (v00 (i + 1) j).2.2.2.2 = (v10 i j).2.2.2.2 := by
      refine ⟨hbwd_succX i, rfl, rfl⟩
    have hf1' : (v01 (i + 1) j).2.1 = (v10 i j).2.1 ∧
        (v01 (i + 1) j).2.2.1 = (v10 i j).2.2.1 ∧
        (v01 (i + 1) j).2.2.2.2 = (v10 i j).2.2.2.2 := by
      refine ⟨hbwd_succX i, rfl, rfl⟩
    obtain ⟨t₀, t₁, t₂, t₃, hquad, hmatch⟩ :=
      face_quad_of_sat hBc hCold iF iV iVb hF_law hrel wFun hW_fun hW_repr
        (fun t ↦ (t.2.1, t.2.2.1, t.2.2.2.2)) rfl
        (fun a b c d habcd ↦ (hI21 a b c d habcd).1)
        (v10 i j) (v11 i j) (v00 (i + 1) j) (v01 (i + 1) j)
        hz1.2.1 hz1.2.2.2 hz2.1 hz2.2.2.1
        hs1.2.1 hs1.2.2.2 hs2.1 hs2.2.2.1
        rfl (Prod.ext hf0.1 (Prod.ext hf0.2.1 hf0.2.2))
        (Prod.ext hf1'.1 (Prod.ext hf1'.2.1 hf1'.2.2))
        hdist hv_left hv_right hh_bot hh_top hSF21
    rw [inD21Quad_def, decide_eq_true_eq] at hquad
    obtain ⟨rfl, rfl, hh⟩ := hquad
    have hm_left := hmatch (v10 i j) (by simp)
    have hm_right := hmatch (v00 (i + 1) j) (by simp)
    have ht_l := (htileAt_eq i j).2.2.1
    have ht_r := (htileAt_eq (i + 1) j).1
    have ho := horientX i j
    rw [isHorizGroupPair_def, decide_eq_true_eq] at hh_bot
    by_cases hrev : revX = true
    · rw [ite_eq_left hrev]
      have hl01 := ho.2 hrev
      rcases hl01 with h0 | h1
      · rw [h0] at hm_left hh_bot
        have hr3 : (lblFun (v00 (i + 1) j)).1 % 4 = 3 := by omega
        rw [hr3] at hm_right
        have heq1 : tileAt i j = t₀ := Fin.ext (ht_l.symm.trans hm_left)
        have heq2 : tileAt (i + 1) j = t₂ := Fin.ext (ht_r.symm.trans hm_right)
        rw [heq1, heq2]; exact hh
      · rw [h1] at hm_left hh_bot
        have hr2 : (lblFun (v00 (i + 1) j)).1 % 4 = 2 := by omega
        rw [hr2] at hm_right
        have heq1 : tileAt i j = t₀ := Fin.ext (ht_l.symm.trans hm_left)
        have heq2 : tileAt (i + 1) j = t₂ := Fin.ext (ht_r.symm.trans hm_right)
        rw [heq1, heq2]; exact hh
    · have hrf : revX = false := Bool.eq_false_iff.2 hrev
      rw [ite_eq_right hrev]
      have hl23 : ¬ ((lblFun (v10 i j)).1 % 4 = 0 ∨ (lblFun (v10 i j)).1 % 4 = 1) := by
        rw [ho]; simp [hrf]
      have hltl := (vert_pair_lt_four hv_left).1
      rcases show (lblFun (v10 i j)).1 % 4 = 2 ∨ (lblFun (v10 i j)).1 % 4 = 3 by omega with h2 | h3
      · rw [h2] at hm_left hh_bot
        have hr1 : (lblFun (v00 (i + 1) j)).1 % 4 = 1 := by omega
        rw [hr1] at hm_right
        have heq1 : tileAt i j = t₂ := Fin.ext (ht_l.symm.trans hm_left)
        have heq2 : tileAt (i + 1) j = t₀ := Fin.ext (ht_r.symm.trans hm_right)
        rw [heq1, heq2]; exact hh
      · rw [h3] at hm_left hh_bot
        have hr0 : (lblFun (v00 (i + 1) j)).1 % 4 = 0 := by omega
        rw [hr0] at hm_right
        have heq1 : tileAt i j = t₂ := Fin.ext (ht_l.symm.trans hm_left)
        have heq2 : tileAt (i + 1) j = t₀ := Fin.ext (ht_r.symm.trans hm_right)
        rw [heq1, heq2]; exact hh
  -- Extract vertical compatibility between `(i, j)` and `(i, j + 1)`
  have hvert_step : ∀ i j,
      if revY then D.vert (tileAt i (j + 1)) (tileAt i j) = true
      else D.vert (tileAt i j) (tileAt i (j + 1)) = true := fun i j ↦ by
    have hz1 := hv_nz i j
    have hz2 := hv_nz i (j + 1)
    have hs1 := hv_all_sign i j
    have hs2 := hv_all_sign i (j + 1)
    have hXne : fwdX₂ (stepX^[i] x₁₀) ≠ bwdX₂ (stepX^[i] x₁₀) := (hX1p _ (hxMem i)).2.2.1
    have hYne : fwdY₁ (fwdY₂ (stepY^[j] y₁₀)) ≠ bwdY₁ (fwdY₂ (stepY^[j] y₁₀)) :=
      (hY2p (fwdY₂ (stepY^[j] y₁₀)) (hY1p _ (hyMem j)).1).2.2.1
    have hb1 : bwdY₁ (fwdY₂ (stepY^[j] y₁₀)) = stepY^[j] y₁₀ := (hY1p _ (hyMem j)).2.2.2.1
    have hf1 : fwdY₁ (fwdY₂ (stepY^[j] y₁₀)) = stepY^[j + 1] y₁₀ := by
      rw [Function.iterate_succ_apply']
    have hYne' : stepY^[j + 1] y₁₀ ≠ stepY^[j] y₁₀ := by
      rw [← hf1]; conv_rhs => rw [← hb1]
      exact hYne
    have hdist : v01 i j ≠ v00 i (j + 1) ∧ v01 i j ≠ v11 i j ∧ v01 i j ≠ v10 i (j + 1) ∧
        v00 i (j + 1) ≠ v11 i j ∧ v00 i (j + 1) ≠ v10 i (j + 1) ∧ v11 i j ≠ v10 i (j + 1) :=
      ⟨fun h ↦ hYne' (congrArg (fun t ↦ t.2.2.1) h).symm,
       fun h ↦ hXne (congrArg (fun t ↦ t.2.1) h).symm,
       fun h ↦ hXne (congrArg (fun t ↦ t.2.1) h).symm,
       fun h ↦ hXne (congrArg (fun t ↦ t.2.1) h).symm,
       fun h ↦ hXne (congrArg (fun t ↦ t.2.1) h).symm,
       fun h ↦ hYne' (congrArg (fun t ↦ t.2.2.1) h).symm⟩
    have hv_left : isVertGroupPair ((lblFun (v01 i j)).1 % 4)
        ((lblFun (v00 i (j + 1))).1 % 4) = true := by
      have hve := (hEdgeProps (stepX^[i] x₁₀) (bwdX₂ (stepX^[i] x₁₀)) (stepY^[j + 1] y₁₀)
        (bwdY₂ (stepY^[j + 1] y₁₀)) z_start hz2.1).2.2.2.2.2.2.1
      rw [hbwd_succY j] at hve
      dsimp only [v01, v00]; rw [hbwd_succY j]
      calc isVertGroupPair _ _
          = isVertGroupPair ((lblFun (stepX^[i] x₁₀, bwdX₂ (stepX^[i] x₁₀),
              bwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
            ((lblFun (stepX^[i] x₁₀, bwdX₂ (stepX^[i] x₁₀),
              fwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4) := by
              rw [hb1, hf1]
        _ = true := by rw [isVertGroupPair_comm]; exact hve
    have hv_right : isVertGroupPair ((lblFun (v11 i j)).1 % 4)
        ((lblFun (v10 i (j + 1))).1 % 4) = true := by
      have hve := (hEdgeProps (stepX^[i] x₁₀) (fwdX₂ (stepX^[i] x₁₀)) (stepY^[j + 1] y₁₀)
        (bwdY₂ (stepY^[j + 1] y₁₀)) z_start hz2.2.1).2.2.2.2.2.2.1
      rw [hbwd_succY j] at hve
      dsimp only [v11, v10]; rw [hbwd_succY j]
      calc isVertGroupPair _ _
          = isVertGroupPair ((lblFun (stepX^[i] x₁₀, fwdX₂ (stepX^[i] x₁₀),
              bwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4)
            ((lblFun (stepX^[i] x₁₀, fwdX₂ (stepX^[i] x₁₀),
              fwdY₁ (fwdY₂ (stepY^[j] y₁₀)), fwdY₂ (stepY^[j] y₁₀), z_start)).1 % 4) := by
              rw [hb1, hf1]
        _ = true := by rw [isVertGroupPair_comm]; exact hve
    obtain ⟨_, _, _, _, _, _, _, _, hh_bot⟩ := hface11 i j
    obtain ⟨_, _, _, _, _, _, _, hh_top, _⟩ := hface11 i (j + 1)
    have hf0 : (v00 i (j + 1)).1 = (v01 i j).1 ∧
        (v00 i (j + 1)).2.2.2.1 = (v01 i j).2.2.2.1 ∧
        (v00 i (j + 1)).2.2.2.2 = (v01 i j).2.2.2.2 := by
      refine ⟨rfl, hbwd_succY j, rfl⟩
    have hf1' : (v10 i (j + 1)).1 = (v01 i j).1 ∧
        (v10 i (j + 1)).2.2.2.1 = (v01 i j).2.2.2.1 ∧
        (v10 i (j + 1)).2.2.2.2 = (v01 i j).2.2.2.2 := by
      refine ⟨rfl, hbwd_succY j, rfl⟩
    obtain ⟨t₀, t₁, t₂, t₃, hquad, hmatch⟩ :=
      face_quad_of_sat hBc hCold iF iV iVb hF_law hrel wFun hW_fun hW_repr
        (fun t ↦ (t.1, t.2.2.2.1, t.2.2.2.2)) rfl
        (fun a b c d habcd ↦ (hI12 a b c d habcd).1)
        (v01 i j) (v00 i (j + 1)) (v11 i j) (v10 i (j + 1))
        hz1.2.2.1 hz2.1 hz1.2.2.2 hz2.2.1
        hs1.2.2.1 hs2.1 hs1.2.2.2 hs2.2.1
        (Prod.ext hf0.1 (Prod.ext hf0.2.1 hf0.2.2)) rfl
        (Prod.ext hf1'.1 (Prod.ext hf1'.2.1 hf1'.2.2))
        hdist hv_left hv_right hh_bot hh_top hSF12
    rw [inD12Quad_def, decide_eq_true_eq] at hquad
    obtain ⟨rfl, rfl, hv⟩ := hquad
    have hm_bot := hmatch (v01 i j) (by simp)
    have hm_top := hmatch (v00 i (j + 1)) (by simp)
    have ht_b := (htileAt_eq i j).2.1
    have ht_t := (htileAt_eq i (j + 1)).1
    have ho := horientY i j
    rw [isVertGroupPair_def, decide_eq_true_eq] at hv_left
    by_cases hrev : revY = true
    · rw [ite_eq_left hrev]
      have hl03 := ho.2 hrev
      rcases hl03 with h0 | h3
      · rw [h0] at hm_bot hv_left
        have ht1 : (lblFun (v00 i (j + 1))).1 % 4 = 1 := by omega
        rw [ht1] at hm_top
        have heq1 : tileAt i j = t₀ := Fin.ext (ht_b.symm.trans hm_bot)
        have heq2 : tileAt i (j + 1) = t₁ := Fin.ext (ht_t.symm.trans hm_top)
        rw [heq1, heq2]; exact hv
      · rw [h3] at hm_bot hv_left
        have ht2 : (lblFun (v00 i (j + 1))).1 % 4 = 2 := by omega
        rw [ht2] at hm_top
        have heq1 : tileAt i j = t₀ := Fin.ext (ht_b.symm.trans hm_bot)
        have heq2 : tileAt i (j + 1) = t₁ := Fin.ext (ht_t.symm.trans hm_top)
        rw [heq1, heq2]; exact hv
    · have hrf : revY = false := Bool.eq_false_iff.2 hrev
      rw [ite_eq_right hrev]
      have hl12 : ¬ ((lblFun (v01 i j)).1 % 4 = 0 ∨ (lblFun (v01 i j)).1 % 4 = 3) := by
        rw [ho]; simp [hrf]
      have hltb := (horiz_pair_lt_four hh_bot).1
      rcases show (lblFun (v01 i j)).1 % 4 = 1 ∨ (lblFun (v01 i j)).1 % 4 = 2 by omega with h1 | h2
      · rw [h1] at hm_bot hv_left
        have ht0 : (lblFun (v00 i (j + 1))).1 % 4 = 0 := by omega
        rw [ht0] at hm_top
        have heq1 : tileAt i j = t₁ := Fin.ext (ht_b.symm.trans hm_bot)
        have heq2 : tileAt i (j + 1) = t₀ := Fin.ext (ht_t.symm.trans hm_top)
        rw [heq1, heq2]; exact hv
      · rw [h2] at hm_bot hv_left
        have ht3 : (lblFun (v00 i (j + 1))).1 % 4 = 3 := by omega
        rw [ht3] at hm_top
        have heq1 : tileAt i j = t₁ := Fin.ext (ht_b.symm.trans hm_bot)
        have heq2 : tileAt i (j + 1) = t₀ := Fin.ext (ht_t.symm.trans hm_top)
        rw [heq1, heq2]; exact hv
  -- Assemble the periodic grid keeping `(0, 0)` anchored at `tileAt 0 0`
  let xIdx : Fin K → ℕ := fun r ↦ if revX then (K - r.1) % K else r.1
  let yIdx : Fin L → ℕ := fun c ↦ if revY then (L - c.1) % L else c.1
  let grid : Fin K → Fin L → Fin D.numTiles := fun r c ↦ tileAt (xIdx r) (yIdx c)
  have hxIdx0 : xIdx ⟨0, by omega⟩ = 0 := by dsimp [xIdx]; split_ifs <;> simp
  have hyIdx0 : yIdx ⟨0, by omega⟩ = 0 := by dsimp [yIdx]; split_ifs <;> simp
  refine ⟨K, L, hK2, hKS, hL2, hLS, grid, ?_, by
    dsimp only [grid]; rw [hxIdx0, hyIdx0, htile_00]⟩
  rw [isPeriodicTiling_def, isValidTiling_def]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro m hm c
    dsimp only [grid]
    by_cases hrev : revX = true
    · have hh := hhoriz_step ((K - (m + 1)) % K) (yIdx c)
      rw [ite_eq_left hrev] at hh
      have hsub : xIdx ⟨m + 1, hm⟩ = (K - (m + 1)) % K := by
        dsimp [xIdx]; rw [ite_eq_left hrev]
      have hsucc : ((K - (m + 1)) % K + 1) % K = xIdx ⟨m, by omega⟩ := by
        dsimp [xIdx]; rw [ite_eq_left hrev]
        have h' := mod_sub_succ_eq hK2 ⟨m, by omega⟩
        simpa [Nat.mod_eq_of_lt hm] using h'
      rw [hsub, ← hsucc, htileAt_modX (((K - (m + 1)) % K) + 1) (yIdx c)]
      exact hh
    · have hh := hhoriz_step m (yIdx c)
      rw [ite_eq_right hrev] at hh
      have h0 : xIdx ⟨m, by omega⟩ = m := by dsimp [xIdx]; rw [ite_eq_right hrev]
      have h1 : xIdx ⟨m + 1, hm⟩ = m + 1 := by dsimp [xIdx]; rw [ite_eq_right hrev]
      rw [h0, h1]; exact hh
  · intro r m hm
    dsimp only [grid]
    by_cases hrev : revY = true
    · have hv := hvert_step (xIdx r) ((L - (m + 1)) % L)
      rw [ite_eq_left hrev] at hv
      have hsub : yIdx ⟨m + 1, hm⟩ = (L - (m + 1)) % L := by
        dsimp [yIdx]; rw [ite_eq_left hrev]
      have hsucc : ((L - (m + 1)) % L + 1) % L = yIdx ⟨m, by omega⟩ := by
        dsimp [yIdx]; rw [ite_eq_left hrev]
        have h' := mod_sub_succ_eq hL2 ⟨m, by omega⟩
        simpa [Nat.mod_eq_of_lt hm] using h'
      rw [hsub, ← hsucc, htileAt_modY (xIdx r) (((L - (m + 1)) % L) + 1)]
      exact hv
    · have hv := hvert_step (xIdx r) m
      rw [ite_eq_right hrev] at hv
      have h0 : yIdx ⟨m, by omega⟩ = m := by dsimp [yIdx]; rw [ite_eq_right hrev]
      have h1 : yIdx ⟨m + 1, hm⟩ = m + 1 := by dsimp [yIdx]; rw [ite_eq_right hrev]
      rw [h0, h1]; exact hv
  · intro _ c
    dsimp only [grid]
    by_cases hrev : revX = true
    · have hh := hhoriz_step 0 (yIdx c)
      rw [ite_eq_left hrev] at hh
      have h0 : xIdx ⟨K - 1, by omega⟩ = 1 := by
        dsimp [xIdx]; rw [ite_eq_left hrev, show K - (K - 1) = 1 by omega, Nat.mod_eq_of_lt hK2]
      have h1 : xIdx ⟨0, by omega⟩ = 0 := hxIdx0
      rw [h0, h1]; exact hh
    · have hh := hhoriz_step (K - 1) (yIdx c)
      rw [ite_eq_right hrev] at hh
      have h0 : xIdx ⟨K - 1, by omega⟩ = K - 1 := by dsimp [xIdx]; rw [ite_eq_right hrev]
      have h1 : xIdx ⟨0, by omega⟩ = 0 := hxIdx0
      rw [h0, h1]
      rw [show K - 1 + 1 = K by omega, ← htileAt_modX K (yIdx c), Nat.mod_self] at hh
      exact hh
  · intro r _
    dsimp only [grid]
    by_cases hrev : revY = true
    · have hv := hvert_step (xIdx r) 0
      rw [ite_eq_left hrev] at hv
      have h0 : yIdx ⟨L - 1, by omega⟩ = 1 := by
        dsimp [yIdx]; rw [ite_eq_left hrev, show L - (L - 1) = 1 by omega, Nat.mod_eq_of_lt hL2]
      have h1 : yIdx ⟨0, by omega⟩ = 0 := hyIdx0
      rw [h0, h1]; exact hv
    · have hv := hvert_step (xIdx r) (L - 1)
      rw [ite_eq_right hrev] at hv
      have h0 : yIdx ⟨L - 1, by omega⟩ = L - 1 := by dsimp [yIdx]; rw [ite_eq_right hrev]
      have h1 : yIdx ⟨0, by omega⟩ = 0 := hyIdx0
      rw [h0, h1]
      rw [show L - 1 + 1 = L by omega, ← htileAt_modY (xIdx r) L, Nat.mod_self] at hv
      exact hv


private lemma fin_two_cases_ttorus (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- "Only if" direction of Lemma (`Section 4.6`, line 1072): if `predTtori' D m n` holds, then
`D` admits a periodic tiling of size `K × L` with `2 ≤ K ≤ m` and `2 ≤ L ≤ n`. -/
theorem predTtori'_only_if {D : TilingSystem} {m n : ℕ} (h : predTtori' D m n) :
    ∃ (K L : ℕ), 2 ≤ K ∧ K ≤ m ∧ 2 ≤ L ∧ L ≤ n ∧
      ∃ grid : Fin K → Fin L → Fin D.numTiles, IsPeriodicTiling D grid := by
  classical
  rw [predTtori'_def] at h
  rcases h with ⟨Ω, _, p, B, X₁, X₂, Y₁, Y₂, Z, F, W, V, Vb,
    hBc, hX1b, _, hY1b, _, _, _, _, hBody⟩
  have hBody' := hBody
  rw [predTtori'Body_def] at hBody'
  have hOt := hBody'.1
  have hCt := hOt
  rw [predOtori'_def] at hCt
  have hCt1 := hCt.1
  rw [predCtori'_def] at hCt1
  have hTori := hCt1.1
  have hCold := hCt1.2
  have hCold' := hCold
  rw [predCold_def] at hCold'
  obtain ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, _, hMI_WF, hrel, _⟩ :=
    predCol'_sound hBc hCold'.1
  obtain ⟨gW, hgW⟩ := (condEntropyBits_eq_zero_iff_exists_fun p W _).1 hCold'.2.1
  let wFun := fun x i ↦ φW i (gW x i)
  have hW_fun : ∀ ω ∈ p.support,
      (fun i ↦ φW i (W ω i)) = wFun (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω) := fun ω hω ↦ by
    funext i; exact congrArg (φW i) (congrFun (hgW ω hω) i)
  obtain ⟨signFun, lblFun, z₀, z₁, _, _, _, _, _, _, _, _, _, hzsupp, _, _, _, _, _, _, _, _, _,
      hwrepr, hprops⟩ :=
    predOtori'_sound_with hBc hOt iF iW iV iVb hF_law hMI_WF hrel wFun hW_fun
  obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
  let x₁ := X₁ ω₀; let x₂ := X₂ ω₀; let y₁ := Y₁ ω₀; let y₂ := Y₂ ω₀
  have ht_supp : ∀ z, p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (x₁, x₂, y₁, y₂, z) ≠ 0 →
      p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (x₁, x₂, y₁, y₂, z₀) ≠ 0 ∧
      p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (x₁, x₂, y₁, y₂, z₁) ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hprod, hX, hY, _⟩ := predTori'_sound hBc hTori
    intro _ _
    have hZ0 := (hzsupp z₀).2 (Or.inl rfl)
    have hZ1 := (hzsupp z₁).2 (Or.inr rfl)
    have ht0 : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (x₁, x₂, y₁, y₂, Z ω₀) ≠ 0 :=
      ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω₀, hω₀, rfl⟩)
    rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at ht0
    refine ⟨?_, ?_⟩
    · rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]; exact ⟨ht0.1, hZ0⟩
    · rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]; exact ⟨ht0.1, hZ1⟩
  have hω0_nz : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (x₁, x₂, y₁, y₂, Z ω₀) ≠ 0 :=
    ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω₀, hω₀, rfl⟩)
  obtain ⟨htz0, htz1⟩ := ht_supp (Z ω₀) hω0_nz
  have hne_z := (hprops x₁ x₂ y₁ y₂ (Z ω₀) hω0_nz).2.2.2.2.1
  have hz_pos : ∃ z_start,
      p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (x₁, x₂, y₁, y₂, z_start) ≠ 0 ∧
      signFun (x₁, x₂, y₁, y₂, z_start) = 0 := by
    rcases fin_two_cases_ttorus (signFun (x₁, x₂, y₁, y₂, z₀)) with h0 | h1
    · exact ⟨z₀, htz0, h0⟩
    · rcases fin_two_cases_ttorus (signFun (x₁, x₂, y₁, y₂, z₁)) with h0' | h1'
      · exact ⟨z₁, htz1, h0'⟩
      · exfalso; exact hne_z (h1.trans h1'.symm)
  obtain ⟨z_start, htz, hsz⟩ := hz_pos
  have hrep := hwrepr (x₁, x₂, y₁, y₂, z_start) ((p.map _).mem_support_iff _ |>.2 htz)
  rw [hsz] at hrep
  obtain ⟨K, L, hK2, hKX, hL2, hLY, grid, hper, _⟩ :=
    predTtori'_sound_from hBc hBody iF iW iV iVb hF_law hMI_WF hrel wFun hW_fun
      x₁ x₂ y₁ y₂ z_start htz (lblFun (x₁, x₂, y₁, y₂, z_start)) hrep
  exact ⟨K, L, hK2, hKX.trans hX1b, hL2, hLY.trans hY1b, grid, hper⟩

end TtoriSoundness

end Papers.arxiv_2408_02550
