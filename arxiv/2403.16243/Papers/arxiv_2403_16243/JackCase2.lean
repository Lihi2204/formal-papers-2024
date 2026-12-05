module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16243.JackCases

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma A.3 (`lem:Jack Case 2`) and Unified Two-Column Jack Commutation

This module formalizes Lemma A.3 (`lem:Jack Case 2`) of Frieden and Schreier-Aigner
(`arXiv:2403.16243`), proving equality of the Jack-limit partial growth diagram probabilities
`jackCaseI` and `jackCaseII` when `μ ⋖ ρ ≺ λ ⊆ ν` and `|ν / λ| = 2`, together with the unified
commutation identity `jackCaseI_eq_jackCaseII` combining Lemmas A.1 and A.3 for arbitrary `λ, ν`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open YoungDiagram

/-- Local decidable equality on `YoungDiagram` for `JackCase2`. -/
local instance instDecidableEqYDJack2 : DecidableEq YoungDiagram := decidableEqYD

/-! ### 1. Combinatorial Helpers for Lemma A.3 -/

private theorem interlacedBy_of_le_right {rho pi nu : YoungDiagram}
    (h1 : rho ≤ pi) (h2 : pi ≤ nu) (hnu : nu.InterlacedBy rho) : pi.InterlacedBy rho :=
  interlacedBy_iff.mpr fun i =>
    ⟨le_trans (rowLen_le_of_le h2 (i + 1)) (hnu.rowLen_succ_le i), rowLen_le_of_le h1 i⟩

private theorem interlacedBy_of_le_left {mu rho lam : YoungDiagram}
    (h1 : mu ≤ rho) (h2 : rho ≤ lam) (hlam : lam.InterlacedBy mu) : lam.InterlacedBy rho :=
  interlacedBy_iff.mpr fun i =>
    ⟨le_trans (hlam.rowLen_succ_le i) (rowLen_le_of_le h1 i), rowLen_le_of_le h2 i⟩

private theorem addableCorners_subset_of_addCell {mu lam : YoungDiagram} {x : ℕ × ℕ}
    (hx : mu.IsAddable x) (hlam_rho : lam.InterlacedBy (mu.addCell x))
    (hlam_mu : lam.InterlacedBy mu) :
    addableCorners lam mu ⊆ addableCorners lam (mu.addCell x) ∧
    (∀ s ∈ addableCorners lam (mu.addCell x),
      s = (x.1 + 1, x.2) ∨ s ∈ addableCorners lam mu) ∧
    (x.1 + 1, x.2) ∉ addableCorners lam mu := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun hmem => ?_⟩
  · have hs' := isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hs)
    rw [mem_addableCorners, isAddableCorner_iff_rowLen]
    refine ⟨isCompatiblePair_of_interlacedBy hlam_rho, hs'.2.1, rowLen_le_of_le hlam_rho.le s.1,
      fun r' hr' => lt_of_lt_of_le (hs'.2.2.2 r' hr') (rowLen_le_of_le (le_addCell mu x) r')⟩
  · by_cases hxN : s = (x.1 + 1, x.2); · exact Or.inl hxN
    right
    have hs' := isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hs)
    rw [mem_addableCorners, isAddableCorner_iff_rowLen]
    refine ⟨isCompatiblePair_of_interlacedBy hlam_mu, hs'.2.1, rowLen_le_of_le hlam_mu.le s.1,
      fun r' hr' => ?_⟩
    have hprev := hs'.2.2.2 r' hr'
    rw [hx.rowLen_addCell] at hprev
    split_ifs at hprev with hxr
    · subst hxr
      have hne2 : s.2 ≠ x.2 := fun h2 => hxN (Prod.ext hr' h2)
      have := hx.snd_eq_rowLen; omega
    · exact hprev
  · have hprev := (isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hmem)).2.2.2 x.1 rfl
    have hs2 := (isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hmem)).2.1
    have := hx.snd_eq_rowLen; dsimp only at hprev hs2; omega

private theorem removableCorner_of_addCell_le {mu lam : YoungDiagram} {x : ℕ × ℕ}
    (hx : mu.IsAddable x) (hlam_mu : lam.InterlacedBy mu) (hle : mu.addCell x ≤ lam) :
    x ∈ removableCorners lam (mu.addCell x) := by
  rw [mem_removableCorners, isRemovableCorner_iff, inf_eq_right.mpr hle, hx.erase_addCell]
  exact ⟨hx.isCorner_addCell, hlam_mu, isVerticalStrip_addCell_self hx⟩

private theorem addCell_mem_interlacedBy_of_addableCorner {lam rho : YoungDiagram} {s : ℕ × ℕ}
    (hlam : lam.InterlacedBy rho) (hs : s ∈ addableCorners lam rho) :
    lam.IsAddable s ∧ (lam.addCell s).InterlacedBy rho := by
  have hadd : lam.IsAddable s := by
    simpa [sup_eq_left.mpr hlam.le] using (mem_addableCorners.mp hs).isAddable
  have hstrip := (nuOfCorners_strips (isCompatiblePair_of_interlacedBy hlam)
    (Finset.singleton_subset_iff.mpr hs)).2
  rw [nuOfCorners_singleton hs, sup_eq_left.mpr hlam.le] at hstrip
  exact ⟨hadd, hstrip⟩

private theorem card_sdiff_eq_two {lam nu : YoungDiagram}
    (hle : lam ≤ nu) (hcard : nu.card = lam.card + 2) :
    (nu.cells \ lam.cells).card = 2 := by
  have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr hle)
  change (nu.cells \ lam.cells).card + lam.card = nu.card at h; omega

private theorem addCell_eq_nu_of_sdiff_pair {lam nu : YoungDiagram} {a b : ℕ × ℕ}
    (hle : lam ≤ nu) (hdiff : nu.cells \ lam.cells = {a, b}) (hab : a ≠ b)
    (ha : lam.IsAddable a) :
    (lam.addCell a).IsAddable b ∧ nu = (lam.addCell a).addCell b := by
  have hsub : lam.addCell a ≤ nu := addCell_le_iff.mpr ⟨hle, by
    have : a ∈ nu.cells \ lam.cells := hdiff ▸ Finset.mem_insert_self a {b}
    exact (mem_cells _).mp (Finset.mem_sdiff.mp this).1⟩
  have hcard : nu.card = (lam.addCell a).card + 1 := by
    have h2 : (nu.cells \ lam.cells).card = 2 := by rw [hdiff, Finset.card_pair hab]
    have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr hle)
    change (nu.cells \ lam.cells).card + lam.card = nu.card at h
    rw [ha.card_addCell]; omega
  obtain ⟨c, hc_add, hnu_eq, hcsdiff⟩ := exists_addCell_of_le_card_add_one hsub hcard
  have hcb : c = b := by
    have hc_mem : c ∈ nu.cells \ lam.cells := by
      have h1 : c ∈ nu.cells \ (lam.addCell a).cells := hcsdiff ▸ Finset.mem_singleton_self c
      rw [Finset.mem_sdiff] at h1 ⊢
      exact ⟨h1.1, fun hl => h1.2 ((mem_cells _).mpr (le_addCell lam a ((mem_cells _).mp hl)))⟩
    rw [hdiff, Finset.mem_insert, Finset.mem_singleton] at hc_mem
    refine hc_mem.resolve_left fun hca => ?_
    exact hc_add.notMem (hca ▸ mem_addCell_self lam a)
  subst hcb; exact ⟨hc_add, hnu_eq⟩

private theorem mem_caseISet_iff_case2 {mu lam rho nu pi : YoungDiagram} {x : ℕ × ℕ}
    (hx : mu.IsAddable x) (hrho : rho = mu.addCell x)
    (hlam_rho : lam.InterlacedBy rho) (hnu_rho : nu.InterlacedBy rho)
    (hnu_card : nu.card = lam.card + 2) :
    pi ∈ caseISet mu lam rho nu ↔
      ∃ s ∈ addableCorners lam rho, lam.IsAddable s ∧ pi = lam.addCell s ∧ pi ≤ nu := by
  rw [mem_caseISet, inf_eq_right.mpr hlam_rho.le, hrho, card_sdiff_addCell_self hx, ← hrho,
    mem_USet, sup_eq_left.mpr hlam_rho.le, mem_USet]
  constructor
  · rintro ⟨⟨hvs1, hint1, hcard1⟩, ⟨hvs2, _, _⟩⟩
    have hpi_card : pi.card = lam.card + 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr hvs1.le)
      change (pi.cells \ lam.cells).card + lam.card = pi.card at h; omega
    obtain ⟨s, hs_add, rfl, _⟩ := exists_addCell_of_le_card_add_one hvs1.le hpi_card
    refine ⟨s, ?_, hs_add, rfl, hvs2.le⟩
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hlam_rho.le]
    exact ⟨hs_add, hvs1, hint1⟩
  · rintro ⟨s, hs, hs_add, rfl, hpi_le⟩
    have hpi_rho : rho ≤ lam.addCell s := le_trans hlam_rho.le (le_addCell lam s)
    have hnu_card' : nu.card = (lam.addCell s).card + 1 := by rw [hs_add.card_addCell]; omega
    obtain ⟨t, ht_add, hnu_eq, _⟩ := exists_addCell_of_le_card_add_one hpi_le hnu_card'
    rw [inf_eq_right.mpr hpi_rho, Finset.sdiff_self, Finset.card_empty, zero_add,
      sup_eq_left.mpr hpi_rho]
    exact ⟨⟨isVerticalStrip_addCell_self hs_add,
        interlacedBy_of_le_right hpi_rho hpi_le hnu_rho, card_sdiff_addCell_self hs_add⟩,
      hnu_eq ▸ isVerticalStrip_addCell_self ht_add, hnu_rho,
      hnu_eq ▸ card_sdiff_addCell_self ht_add⟩

private theorem mem_caseIISet_iff_case2 {mu lam rho nu pi : YoungDiagram} {x : ℕ × ℕ}
    (hx : mu.IsAddable x) (hrho : rho = mu.addCell x)
    (hlam_rho : lam.InterlacedBy rho) (hlam_mu : lam.InterlacedBy mu)
    (hnu_rho : nu.InterlacedBy rho) (hnu_card : nu.card = lam.card + 2) :
    pi ∈ caseIISet mu lam rho nu ↔
      ∃ s ∈ addableCorners lam mu, lam.IsAddable s ∧ pi = lam.addCell s ∧ pi ≤ nu := by
  rw [mem_caseIISet, inf_eq_right.mpr hlam_mu.le, Finset.sdiff_self, Finset.card_empty, zero_add,
    mem_USet, sup_eq_left.mpr hlam_mu.le, mem_USet]
  constructor
  · rintro ⟨⟨hvs1, hint1, hcard1⟩, ⟨hvs2, _, _⟩⟩
    have hpi_card : pi.card = lam.card + 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr hvs1.le)
      change (pi.cells \ lam.cells).card + lam.card = pi.card at h; omega
    obtain ⟨s, hs_add, rfl, _⟩ := exists_addCell_of_le_card_add_one hvs1.le hpi_card
    refine ⟨s, ?_, hs_add, rfl, hvs2.le⟩
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hlam_mu.le]
    exact ⟨hs_add, hvs1, hint1⟩
  · rintro ⟨s, hs, hs_add, rfl, hpi_le⟩
    have hpi_rho : rho ≤ lam.addCell s := le_trans hlam_rho.le (le_addCell lam s)
    have hnu_card' : nu.card = (lam.addCell s).card + 1 := by rw [hs_add.card_addCell]; omega
    obtain ⟨t, ht_add, hnu_eq, _⟩ := exists_addCell_of_le_card_add_one hpi_le hnu_card'
    rw [inf_eq_right.mpr hpi_rho, hrho, card_sdiff_addCell_self hx, ← hrho,
      sup_eq_left.mpr hpi_rho]
    have hpi_mu := (addCell_mem_interlacedBy_of_addableCorner hlam_mu hs).2
    exact ⟨⟨isVerticalStrip_addCell_self hs_add, hpi_mu, card_sdiff_addCell_self hs_add⟩,
      hnu_eq ▸ isVerticalStrip_addCell_self ht_add, hnu_rho,
      hnu_eq ▸ card_sdiff_addCell_self ht_add⟩

/-! ### 2. The Three Algebraic Cases of Lemma A.3 -/

private theorem rowBound_setup {mu rho nu : YoungDiagram} {x : ℕ × ℕ} {M : ℕ}
    (hM : nu.colLen 0 + 1 = M) (hrho : rho = mu.addCell x) (hnu_rho : nu.InterlacedBy rho) :
    rho.colLen 0 ≤ M ∧ mu.colLen 0 ≤ M ∧ x.1 < M := by
  subst hM
  have hM_rho : rho.colLen 0 ≤ nu.colLen 0 + 1 :=
    le_trans (colLen_zero_le_of_le hnu_rho.le) (Nat.le_succ _)
  have hM_mu : mu.colLen 0 ≤ nu.colLen 0 + 1 :=
    le_trans (colLen_zero_le_of_le (hrho ▸ le_addCell mu x)) hM_rho
  have hxM : x.1 < nu.colLen 0 + 1 := by
    have : x.1 < rho.colLen 0 := mem_iff_lt_colLen.mp
      (rho.up_left_mem le_rfl (Nat.zero_le x.2) (hrho ▸ mem_addCell_self mu x))
    omega
  exact ⟨hM_rho, hM_mu, hxM⟩

/-- Case 3 of Lemma A.3: `ν` is obtained by adding `s₁ ∈ addableCorners lam mu` and `s₁^W`. -/
private theorem jack_case2_case3 {α : ℝ} (hα : 0 < α) {mu lam rho nu : YoungDiagram}
    {x s₁ : ℕ × ℕ} (hx : mu.IsAddable x) (hrho : rho = mu.addCell x)
    (hlam_rho : lam.InterlacedBy rho) (hlam_mu : lam.InterlacedBy mu)
    (hnu_rho : nu.InterlacedBy rho) (hs₁_lm : s₁ ∈ addableCorners lam mu)
    (hs₁_add : lam.IsAddable s₁) (hs₁W_add : (lam.addCell s₁).IsAddable (s₁.1, s₁.2 + 1))
    (hnu_eq : nu = (lam.addCell s₁).addCell (s₁.1, s₁.2 + 1))
    (hIset : caseISet mu lam rho nu = {lam.addCell s₁})
    (hIIset : caseIISet mu lam rho nu = {lam.addCell s₁}) :
    jackCaseI α mu lam rho nu = jackCaseII α mu lam rho nu := by
  set la1 := lam.addCell s₁ with hla1_def
  set M := nu.colLen 0 + 1
  obtain ⟨hM_rho, hM_mu, hxM⟩ := rowBound_setup (M := M) rfl hrho hnu_rho
  have hs₁M : s₁.1 < M + 1 := by
    have : s₁.1 < nu.colLen 0 := mem_iff_lt_colLen.mp (nu.up_left_mem le_rfl (Nat.zero_le s₁.2)
      (hnu_eq ▸ le_addCell la1 _ (mem_addCell_self lam s₁)))
    omega
  have hs₁_lr : s₁ ∈ addableCorners lam rho :=
    hrho ▸ (addableCorners_subset_of_addCell hx (hrho ▸ hlam_rho) hlam_mu).1 hs₁_lm
  have hla1_rho : la1.InterlacedBy rho :=
    interlacedBy_of_le_right (le_trans hlam_rho.le (le_addCell lam s₁))
      (hnu_eq ▸ le_addCell la1 _) hnu_rho
  have hla1_mu : la1.InterlacedBy mu :=
    (addCell_mem_interlacedBy_of_addableCorner hlam_mu hs₁_lm).2
  have hx_rem_lr : x ∈ removableCorners lam rho :=
    hrho ▸ removableCorner_of_addCell_le hx hlam_mu (hrho ▸ hlam_rho.le)
  have hx_rem_la1 : x ∈ removableCorners la1 rho :=
    hrho ▸ removableCorner_of_addCell_le hx hla1_mu (le_trans (hrho ▸ hlam_rho.le) (le_addCell _ _))
  have hs₁W_lr : (s₁.1, s₁.2 + 1) ∈ addableCorners la1 rho := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hla1_rho.le]
    exact ⟨hs₁W_add, isVerticalStrip_addCell_self hs₁W_add, hnu_eq ▸ hnu_rho⟩
  have hmu_er : mu = rho.erase x := by rw [hrho, hx.erase_addCell]
  have hrowI := rowI_addCell (M := M) hx hxM
  have hrowO := rowO_addCell (M := M) hs₁_add hs₁M
  have hIrho_er : (rowI rho M).erase (ptUL x) = (rowI mu M).erase (ptLR (x.1 + 1, x.2)) := by
    rw [hrho, hrowI.1, Finset.erase_insert hrowI.2.1]
  have hOla1_er : (rowO la1 M).erase (ptLR (s₁.1, s₁.2 + 1)) = (rowO lam M).erase (ptLR s₁) := by
    rw [hla1_def, hrowO.1, Finset.erase_insert hrowO.2.1]
  rw [jackCaseI_def, jackCaseII_def, hIset, hIIset, Finset.sum_singleton, Finset.sum_singleton,
    hmu_er, hnu_eq,
    jackFwdProb_singleton_singleton_rowSet hα hlam_rho hx_rem_lr hs₁_lr hM_rho,
    jackFwdProb_empty_singleton_rowSet hα hla1_rho hs₁W_lr hM_rho,
    ← hmu_er, jackFwdProb_empty_singleton_rowSet hα hlam_mu hs₁_lm hM_mu,
    hmu_er, jackFwdProb_singleton_singleton_rowSet hα hla1_rho hx_rem_la1 hs₁W_lr hM_rho,
    ← hmu_er, hIrho_er, hOla1_er]
  have hI_rho_s₁W : ∏ p ∈ rowI rho M, (jackCoord α (ptLR (s₁.1, s₁.2 + 1)) - jackCoord α p) =
      (jackCoord α (ptLR (s₁.1, s₁.2 + 1)) - jackCoord α (ptUL x)) *
      ∏ p ∈ (rowI mu M).erase (ptLR (x.1 + 1, x.2)),
        (jackCoord α (ptLR (s₁.1, s₁.2 + 1)) - jackCoord α p) := by
    rw [hrho, hrowI.1, Finset.prod_insert hrowI.2.1]
  have hI_mu_s₁ := (Finset.mul_prod_erase (rowI mu M)
    (fun p => jackCoord α (ptLR s₁) - jackCoord α p) hrowI.2.2).symm
  rw [hI_rho_s₁W, hI_mu_s₁,
    show jackCoord α (ptLR (s₁.1, s₁.2 + 1)) - jackCoord α (ptUL x) =
      jackCoord α (ptLR s₁) - jackCoord α (ptLR (x.1 + 1, x.2)) by
      rw [jackCoord_ptLR_W, jackCoord_ptUL_eq_ptLR, jackCoord_ptLR_N]; ring]
  ring

/-- Case 2 of Lemma A.3: `ν` is obtained by adding `s₁ ∈ addableCorners lam mu` and `x^N`. -/
private theorem jack_case2_case2 {α : ℝ} (hα : 0 < α) {mu lam rho nu : YoungDiagram}
    {x s₁ : ℕ × ℕ} (hx : mu.IsAddable x) (hrho : rho = mu.addCell x)
    (hlam_rho : lam.InterlacedBy rho) (hlam_mu : lam.InterlacedBy mu)
    (hnu_rho : nu.InterlacedBy rho)
    (hs₁_lm : s₁ ∈ addableCorners lam mu) (hxN_lr : (x.1 + 1, x.2) ∈ addableCorners lam rho)
    (hne : s₁ ≠ (x.1 + 1, x.2))
    (hs₁_add : lam.IsAddable s₁) (hxN_add : lam.IsAddable (x.1 + 1, x.2))
    (hs₁_xN_add : (lam.addCell s₁).IsAddable (x.1 + 1, x.2))
    (hxN_s₁_add : (lam.addCell (x.1 + 1, x.2)).IsAddable s₁)
    (hnu1 : nu = (lam.addCell s₁).addCell (x.1 + 1, x.2))
    (hnu2 : nu = (lam.addCell (x.1 + 1, x.2)).addCell s₁)
    (hIset : caseISet mu lam rho nu = {lam.addCell s₁, lam.addCell (x.1 + 1, x.2)})
    (hIIset : caseIISet mu lam rho nu = {lam.addCell s₁}) :
    jackCaseI α mu lam rho nu = jackCaseII α mu lam rho nu := by
  set xN : ℕ × ℕ := (x.1 + 1, x.2)
  set la1 := lam.addCell s₁ with hla1_def
  set laN := lam.addCell xN with hlaN_def
  have hla_ne : la1 ≠ laN := fun h => hs₁_xN_add.notMem (h ▸ mem_addCell_self lam xN)
  set M := nu.colLen 0 + 1
  obtain ⟨hM_rho, hM_mu, hxM⟩ := rowBound_setup (M := M) rfl hrho hnu_rho
  have hs₁M : s₁.1 < M + 1 := by
    have : s₁.1 < nu.colLen 0 := mem_iff_lt_colLen.mp (nu.up_left_mem le_rfl (Nat.zero_le s₁.2)
      (hnu1 ▸ le_addCell la1 _ (mem_addCell_self lam s₁)))
    omega
  have hs₁_lr : s₁ ∈ addableCorners lam rho :=
    hrho ▸ (addableCorners_subset_of_addCell hx (hrho ▸ hlam_rho) hlam_mu).1 hs₁_lm
  have hla1_rho : la1.InterlacedBy rho :=
    interlacedBy_of_le_right (le_trans hlam_rho.le (le_addCell lam s₁))
      (hnu1 ▸ le_addCell la1 _) hnu_rho
  have hlaN_rho : laN.InterlacedBy rho :=
    interlacedBy_of_le_right (le_trans hlam_rho.le (le_addCell lam xN))
      (hnu2 ▸ le_addCell laN _) hnu_rho
  have hla1_mu : la1.InterlacedBy mu :=
    (addCell_mem_interlacedBy_of_addableCorner hlam_mu hs₁_lm).2
  have hx_rem_lr : x ∈ removableCorners lam rho :=
    hrho ▸ removableCorner_of_addCell_le hx hlam_mu (hrho ▸ hlam_rho.le)
  have hx_rem_la1 : x ∈ removableCorners la1 rho :=
    hrho ▸ removableCorner_of_addCell_le hx hla1_mu (le_trans (hrho ▸ hlam_rho.le) (le_addCell _ _))
  have hxN_la1 : xN ∈ addableCorners la1 rho := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hla1_rho.le]
    exact ⟨hs₁_xN_add, isVerticalStrip_addCell_self hs₁_xN_add, hnu1 ▸ hnu_rho⟩
  have hs₁_laN : s₁ ∈ addableCorners laN rho := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hlaN_rho.le]
    exact ⟨hxN_s₁_add, isVerticalStrip_addCell_self hxN_s₁_add, hnu2 ▸ hnu_rho⟩
  have hmu_er : mu = rho.erase x := by rw [hrho, hx.erase_addCell]
  have hrowI := rowI_addCell (M := M) hx hxM
  have hrowO1 := rowO_addCell (M := M) hs₁_add hs₁M
  have hrowON := rowO_addCell (M := M) hxN_add (show x.1 + 1 < M + 1 by omega)
  set I0' := (rowI mu M).erase (ptLR xN)
  have hIrho_eq : rowI rho M = insert (ptUL x) I0' := hrho ▸ hrowI.1
  have hUL_notI : ptUL x ∉ I0' := hrowI.2.1
  have hIrho_er : (rowI rho M).erase (ptUL x) = I0' := by
    rw [hIrho_eq, Finset.erase_insert hUL_notI]
  have hImu_eq : rowI mu M = insert (ptLR xN) I0' := (Finset.insert_erase hrowI.2.2).symm
  have hxN_notI : ptLR xN ∉ I0' := Finset.notMem_erase _ _
  have hpt_ne : ptLR s₁ ≠ ptLR xN := fun h => hne (ptLR_injective h)
  set O0'' := ((rowO lam M).erase (ptLR xN)).erase (ptLR s₁)
  have hOlam_xN : (rowO lam M).erase (ptLR xN) = insert (ptLR s₁) O0'' :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨hpt_ne, hrowO1.2.2⟩)).symm
  have hOlam_s₁ : (rowO lam M).erase (ptLR s₁) = insert (ptLR xN) O0'' := by
    have hcomm : ((rowO lam M).erase (ptLR s₁)).erase (ptLR xN) = O0'' := Finset.erase_right_comm
    rw [← hcomm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hpt_ne.symm, hrowON.2.2⟩)]
  have hs₁_notO : ptLR s₁ ∉ O0'' := Finset.notMem_erase _ _
  have hxN_notO : ptLR xN ∉ O0'' := fun h => (Finset.notMem_erase _ _) (Finset.mem_of_mem_erase h)
  have hs₁W_ne_xN : ptLR (s₁.1, s₁.2 + 1) ≠ ptLR xN := fun h =>
    hrowO1.2.1 (h ▸ Finset.mem_erase.mpr ⟨hpt_ne.symm, hrowON.2.2⟩)
  have hs₁W_notO : ptLR (s₁.1, s₁.2 + 1) ∉ O0'' := fun h => by
    have h1 : ptLR (s₁.1, s₁.2 + 1) ∈ (rowO lam M).erase (ptLR s₁) := by
      rw [hOlam_s₁]; exact Finset.mem_insert_of_mem h
    exact hrowO1.2.1 h1
  have hOla1_xN : (rowO la1 M).erase (ptLR xN) = insert (ptLR (s₁.1, s₁.2 + 1)) O0'' := by
    rw [hla1_def, hrowO1.1, Finset.erase_insert_of_ne hs₁W_ne_xN, hOlam_s₁,
      Finset.erase_insert hxN_notO]
  have hpt_xNW : ptLR (xN.1, xN.2 + 1) = ptUL x :=
    Prod.ext (by simp [xN, ptLR_def, ptUL_def]; omega) (by simp [xN, ptLR_def, ptUL_def])
  have hUL_notO_xN : ptUL x ∉ (rowO lam M).erase (ptLR xN) := hpt_xNW ▸ hrowON.2.1
  have hUL_ne_s₁ : ptUL x ≠ ptLR s₁ := fun h =>
    hUL_notO_xN (h ▸ Finset.mem_erase.mpr ⟨hpt_ne, hrowO1.2.2⟩)
  have hUL_notO : ptUL x ∉ O0'' := fun h => hUL_notO_xN (Finset.mem_of_mem_erase h)
  have hOlaN_s₁ : (rowO laN M).erase (ptLR s₁) = insert (ptUL x) O0'' := by
    rw [hlaN_def, hrowON.1, hpt_xNW, Finset.erase_insert_of_ne hUL_ne_s₁]
  have h4 := ptLt_addableCorners_four hs₁_lr hxN_lr hne
  have hne_s₁xN : jackCoord α (ptLR s₁) - jackCoord α (ptLR xN) ≠ 0 :=
    h4.elim (fun h => jackCoord_sub_ne_zero_of_ptLt hα h.1)
      (fun h => jackCoord_sub_ne_zero_of_ptLt_symm hα h.1)
  have hne_xNs₁ : jackCoord α (ptLR xN) - jackCoord α (ptLR s₁) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr hne_s₁xN
  have hne_xNs₁W : jackCoord α (ptLR xN) - jackCoord α (ptLR (s₁.1, s₁.2 + 1)) ≠ 0 :=
    h4.elim (fun h => jackCoord_sub_ne_zero_of_ptLt_symm hα h.2.2.1)
      (fun h => jackCoord_sub_ne_zero_of_ptLt hα h.2.2.1)
  have hne_s₁UL : jackCoord α (ptLR s₁) - jackCoord α (ptUL x) ≠ 0 :=
    jackCoord_sub_ne_zero_of_mem_rowI_add hα hs₁_lr (hIrho_eq ▸ Finset.mem_insert_self _ _)
  have hne_Os₁ : ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hs₁_lr
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
  have hne_OxN : ∏ p ∈ O0'', (jackCoord α (ptLR xN) - jackCoord α p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hxN_lr
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp))
  have hne_Ix : ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by
      have hp' : p ∈ (rowI rho M).erase (ptUL x) := hIrho_er.symm ▸ hp
      exact jackCoord_sub_ne_zero_of_mem_rowI_rem hα hlam_rho.le hx_rem_lr
        (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp')
  rw [jackCaseI_def, jackCaseII_def, hIset, hIIset, Finset.sum_pair hla_ne, Finset.sum_singleton]
  have hIa : jackFwdProb α lam rho mu la1 * jackFwdProb α la1 rho rho nu =
      (((∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p)) /
        ((jackCoord α (ptLR s₁) - jackCoord α (ptLR xN)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p))) *
       (((jackCoord α (ptLR x) - jackCoord α (ptLR xN)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p)) /
        ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p))) *
      (((jackCoord α (ptLR xN) - jackCoord α (ptUL x)) *
          ∏ p ∈ I0', (jackCoord α (ptLR xN) - jackCoord α p)) /
       ((jackCoord α (ptLR xN) - jackCoord α (ptLR (s₁.1, s₁.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR xN) - jackCoord α p))) := by
    rw [hmu_er, hla1_def,
      jackFwdProb_singleton_singleton_rowSet hα hlam_rho hx_rem_lr hs₁_lr hM_rho,
      ← hla1_def, hnu1, jackFwdProb_empty_singleton_rowSet hα hla1_rho hxN_la1 hM_rho,
      hIrho_er, hIrho_eq, hOlam_s₁, hOla1_xN, Finset.prod_insert hxN_notO,
      Finset.prod_insert hxN_notO, Finset.prod_insert hUL_notI, Finset.prod_insert hs₁W_notO]
  have hIb : jackFwdProb α lam rho mu laN * jackFwdProb α laN rho rho nu =
      (((∏ p ∈ I0', (jackCoord α (ptLR xN) - jackCoord α p)) /
        ((jackCoord α (ptLR xN) - jackCoord α (ptLR s₁)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR xN) - jackCoord α p))) *
       (((jackCoord α (ptLR x) - jackCoord α (ptLR s₁)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p)) /
        ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p))) *
      (((jackCoord α (ptLR s₁) - jackCoord α (ptUL x)) *
          ∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p)) /
       ((jackCoord α (ptLR s₁) - jackCoord α (ptUL x)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p))) := by
    rw [hmu_er, hlaN_def,
      jackFwdProb_singleton_singleton_rowSet hα hlam_rho hx_rem_lr hxN_lr hM_rho,
      ← hlaN_def, hnu2, jackFwdProb_empty_singleton_rowSet hα hlaN_rho hs₁_laN hM_rho,
      hIrho_er, hIrho_eq, hOlam_xN, hOlaN_s₁, Finset.prod_insert hs₁_notO,
      Finset.prod_insert hs₁_notO, Finset.prod_insert hUL_notI, Finset.prod_insert hUL_notO]
  have hII : jackFwdProb α lam mu mu la1 * jackFwdProb α la1 rho mu nu =
      (((jackCoord α (ptLR s₁) - jackCoord α (ptLR xN)) *
          ∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p)) /
       ((jackCoord α (ptLR s₁) - jackCoord α (ptLR xN)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p))) *
      (((∏ p ∈ I0', (jackCoord α (ptLR xN) - jackCoord α p)) /
        ((jackCoord α (ptLR xN) - jackCoord α (ptLR (s₁.1, s₁.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR xN) - jackCoord α p))) *
       (((jackCoord α (ptLR x) - jackCoord α (ptLR (s₁.1, s₁.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p)) /
        ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p))) := by
    rw [hla1_def, jackFwdProb_empty_singleton_rowSet hα hlam_mu hs₁_lm hM_mu, ← hla1_def,
      hmu_er, hnu1,
      jackFwdProb_singleton_singleton_rowSet hα hla1_rho hx_rem_la1 hxN_la1 hM_rho, ← hmu_er,
      hImu_eq, hIrho_er, hOlam_s₁, hOla1_xN, Finset.prod_insert hxN_notI,
      Finset.prod_insert hxN_notO, Finset.prod_insert hs₁W_notO, Finset.prod_insert hs₁W_notO]
  rw [hIa, hIb, hII]
  have hxN_val : jackCoord α (ptLR xN) = jackCoord α (ptLR x) + 1 := jackCoord_ptLR_N α x
  rw [hxN_val, jackCoord_ptLR_W] at hne_xNs₁W
  rw [hxN_val] at hne_s₁xN hne_xNs₁
  rw [jackCoord_ptUL_eq_ptLR] at hne_s₁UL
  rw [hxN_val, jackCoord_ptUL_eq_ptLR, jackCoord_ptLR_W]
  generalize ∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p) = pI1
  generalize ∏ p ∈ I0', (jackCoord α (ptLR x) + 1 - jackCoord α p) = pIxN
  generalize ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p) = pOx
  field_simp; ring

/-- Case 1 of Lemma A.3: `ν` is obtained by adding two distinct `s₁, s₂ ∈ addableCorners lam mu`.
-/
private theorem jack_case2_case1 {α : ℝ} (hα : 0 < α) {mu lam rho nu : YoungDiagram}
    {x s₁ s₂ : ℕ × ℕ} (hx : mu.IsAddable x) (hrho : rho = mu.addCell x)
    (hlam_rho : lam.InterlacedBy rho) (hlam_mu : lam.InterlacedBy mu)
    (hnu_rho : nu.InterlacedBy rho)
    (hs₁_lm : s₁ ∈ addableCorners lam mu) (hs₂_lm : s₂ ∈ addableCorners lam mu) (hne : s₁ ≠ s₂)
    (hs₁_add : lam.IsAddable s₁) (hs₂_add : lam.IsAddable s₂)
    (hs₁₂_add : (lam.addCell s₁).IsAddable s₂) (hs₂₁_add : (lam.addCell s₂).IsAddable s₁)
    (hnu1 : nu = (lam.addCell s₁).addCell s₂) (hnu2 : nu = (lam.addCell s₂).addCell s₁)
    (hIset : caseISet mu lam rho nu = {lam.addCell s₁, lam.addCell s₂})
    (hIIset : caseIISet mu lam rho nu = {lam.addCell s₁, lam.addCell s₂}) :
    jackCaseI α mu lam rho nu = jackCaseII α mu lam rho nu := by
  set la1 := lam.addCell s₁ with hla1_def
  set la2 := lam.addCell s₂ with hla2_def
  have hla_ne : la1 ≠ la2 := fun h => hs₁₂_add.notMem (h ▸ mem_addCell_self lam s₂)
  set M := nu.colLen 0 + 1
  obtain ⟨hM_rho, hM_mu, hxM⟩ := rowBound_setup (M := M) rfl hrho hnu_rho
  have hs₁M : s₁.1 < M + 1 := by
    have : s₁.1 < nu.colLen 0 := mem_iff_lt_colLen.mp (nu.up_left_mem le_rfl (Nat.zero_le s₁.2)
      (hnu1 ▸ le_addCell la1 _ (mem_addCell_self lam s₁)))
    omega
  have hs₂M : s₂.1 < M + 1 := by
    have : s₂.1 < nu.colLen 0 := mem_iff_lt_colLen.mp (nu.up_left_mem le_rfl (Nat.zero_le s₂.2)
      (hnu2 ▸ le_addCell la2 _ (mem_addCell_self lam s₂)))
    omega
  have hs₁_lr : s₁ ∈ addableCorners lam rho :=
    hrho ▸ (addableCorners_subset_of_addCell hx (hrho ▸ hlam_rho) hlam_mu).1 hs₁_lm
  have hs₂_lr : s₂ ∈ addableCorners lam rho :=
    hrho ▸ (addableCorners_subset_of_addCell hx (hrho ▸ hlam_rho) hlam_mu).1 hs₂_lm
  have hla1_rho : la1.InterlacedBy rho :=
    interlacedBy_of_le_right (le_trans hlam_rho.le (le_addCell lam s₁))
      (hnu1 ▸ le_addCell la1 _) hnu_rho
  have hla2_rho : la2.InterlacedBy rho :=
    interlacedBy_of_le_right (le_trans hlam_rho.le (le_addCell lam s₂))
      (hnu2 ▸ le_addCell la2 _) hnu_rho
  have hla1_mu : la1.InterlacedBy mu :=
    (addCell_mem_interlacedBy_of_addableCorner hlam_mu hs₁_lm).2
  have hla2_mu : la2.InterlacedBy mu :=
    (addCell_mem_interlacedBy_of_addableCorner hlam_mu hs₂_lm).2
  have hx_rem_lr : x ∈ removableCorners lam rho :=
    hrho ▸ removableCorner_of_addCell_le hx hlam_mu (hrho ▸ hlam_rho.le)
  have hx_rem_la1 : x ∈ removableCorners la1 rho :=
    hrho ▸ removableCorner_of_addCell_le hx hla1_mu (le_trans (hrho ▸ hlam_rho.le) (le_addCell _ _))
  have hx_rem_la2 : x ∈ removableCorners la2 rho :=
    hrho ▸ removableCorner_of_addCell_le hx hla2_mu (le_trans (hrho ▸ hlam_rho.le) (le_addCell _ _))
  have hs₂_la1 : s₂ ∈ addableCorners la1 rho := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hla1_rho.le]
    exact ⟨hs₁₂_add, isVerticalStrip_addCell_self hs₁₂_add, hnu1 ▸ hnu_rho⟩
  have hs₁_la2 : s₁ ∈ addableCorners la2 rho := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hla2_rho.le]
    exact ⟨hs₂₁_add, isVerticalStrip_addCell_self hs₂₁_add, hnu2 ▸ hnu_rho⟩
  have hmu_er : mu = rho.erase x := by rw [hrho, hx.erase_addCell]
  have hrowI := rowI_addCell (M := M) hx hxM
  have hrowO1 := rowO_addCell (M := M) hs₁_add hs₁M
  have hrowO2 := rowO_addCell (M := M) hs₂_add hs₂M
  set I0' := (rowI mu M).erase (ptLR (x.1 + 1, x.2))
  have hIrho_eq : rowI rho M = insert (ptUL x) I0' := hrho ▸ hrowI.1
  have hUL_notI : ptUL x ∉ I0' := hrowI.2.1
  have hIrho_er : (rowI rho M).erase (ptUL x) = I0' := by
    rw [hIrho_eq, Finset.erase_insert hUL_notI]
  have hImu_eq : rowI mu M = insert (ptLR (x.1 + 1, x.2)) I0' :=
    (Finset.insert_erase hrowI.2.2).symm
  have hxN_notI : ptLR (x.1 + 1, x.2) ∉ I0' := Finset.notMem_erase _ _
  have hpt_ne : ptLR s₁ ≠ ptLR s₂ := fun h => hne (ptLR_injective h)
  set O0'' := ((rowO lam M).erase (ptLR s₂)).erase (ptLR s₁)
  have hOlam_s₂ : (rowO lam M).erase (ptLR s₂) = insert (ptLR s₁) O0'' :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨hpt_ne, hrowO1.2.2⟩)).symm
  have hOlam_s₁ : (rowO lam M).erase (ptLR s₁) = insert (ptLR s₂) O0'' := by
    have hcomm : ((rowO lam M).erase (ptLR s₁)).erase (ptLR s₂) = O0'' := Finset.erase_right_comm
    rw [← hcomm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hpt_ne.symm, hrowO2.2.2⟩)]
  have hs₁_notO : ptLR s₁ ∉ O0'' := Finset.notMem_erase _ _
  have hs₂_notO : ptLR s₂ ∉ O0'' := fun h => (Finset.notMem_erase _ _) (Finset.mem_of_mem_erase h)
  have hs₁W_ne_s₂ : ptLR (s₁.1, s₁.2 + 1) ≠ ptLR s₂ := fun h =>
    hrowO1.2.1 (h ▸ Finset.mem_erase.mpr ⟨hpt_ne.symm, hrowO2.2.2⟩)
  have hs₁W_notO : ptLR (s₁.1, s₁.2 + 1) ∉ O0'' := fun h =>
    hrowO1.2.1 (hOlam_s₁.symm ▸ Finset.mem_insert_of_mem h)
  have hs₂W_ne_s₁ : ptLR (s₂.1, s₂.2 + 1) ≠ ptLR s₁ := fun h =>
    hrowO2.2.1 (h ▸ Finset.mem_erase.mpr ⟨hpt_ne, hrowO1.2.2⟩)
  have hs₂W_notO : ptLR (s₂.1, s₂.2 + 1) ∉ O0'' := fun h =>
    hrowO2.2.1 (hOlam_s₂.symm ▸ Finset.mem_insert_of_mem h)
  have hOla1_s₂ : (rowO la1 M).erase (ptLR s₂) = insert (ptLR (s₁.1, s₁.2 + 1)) O0'' := by
    rw [hla1_def, hrowO1.1, Finset.erase_insert_of_ne hs₁W_ne_s₂, hOlam_s₁,
      Finset.erase_insert hs₂_notO]
  have hOla2_s₁ : (rowO la2 M).erase (ptLR s₁) = insert (ptLR (s₂.1, s₂.2 + 1)) O0'' := by
    rw [hla2_def, hrowO2.1, Finset.erase_insert_of_ne hs₂W_ne_s₁, hOlam_s₂,
      Finset.erase_insert hs₁_notO]
  have h4_12 := ptLt_addableCorners_four hs₁_lm hs₂_lm hne
  have h4_21 := ptLt_addableCorners_four hs₂_lm hs₁_lm hne.symm
  have hne_12 : jackCoord α (ptLR s₁) - jackCoord α (ptLR s₂) ≠ 0 :=
    h4_12.elim (fun h => jackCoord_sub_ne_zero_of_ptLt hα h.1)
      (fun h => jackCoord_sub_ne_zero_of_ptLt_symm hα h.1)
  have hne_21 : jackCoord α (ptLR s₂) - jackCoord α (ptLR s₁) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr hne_12
  have hne_2_1W : jackCoord α (ptLR s₂) - jackCoord α (ptLR (s₁.1, s₁.2 + 1)) ≠ 0 :=
    h4_12.elim (fun h => jackCoord_sub_ne_zero_of_ptLt_symm hα h.2.2.1)
      (fun h => jackCoord_sub_ne_zero_of_ptLt hα h.2.2.1)
  have hne_1_2W : jackCoord α (ptLR s₁) - jackCoord α (ptLR (s₂.1, s₂.2 + 1)) ≠ 0 :=
    h4_21.elim (fun h => jackCoord_sub_ne_zero_of_ptLt_symm hα h.2.2.1)
      (fun h => jackCoord_sub_ne_zero_of_ptLt hα h.2.2.1)
  have hne_Os₁ : ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hs₁_lm
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
  have hne_Os₂ : ∏ p ∈ O0'', (jackCoord α (ptLR s₂) - jackCoord α p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hs₂_lm
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp))
  have hne_Ix : ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by
      have hp' : p ∈ (rowI rho M).erase (ptUL x) := hIrho_er.symm ▸ hp
      exact jackCoord_sub_ne_zero_of_mem_rowI_rem hα hlam_rho.le hx_rem_lr
        (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp')
  rw [jackCaseI_def, jackCaseII_def, hIset, hIIset, Finset.sum_pair hla_ne, Finset.sum_pair hla_ne]
  have hIa : jackFwdProb α lam rho mu la1 * jackFwdProb α la1 rho rho nu =
      (((∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p)) /
        ((jackCoord α (ptLR s₁) - jackCoord α (ptLR s₂)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p))) *
       (((jackCoord α (ptLR x) - jackCoord α (ptLR s₂)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p)) /
        ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p))) *
      (((jackCoord α (ptLR s₂) - jackCoord α (ptUL x)) *
          ∏ p ∈ I0', (jackCoord α (ptLR s₂) - jackCoord α p)) /
       ((jackCoord α (ptLR s₂) - jackCoord α (ptLR (s₁.1, s₁.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₂) - jackCoord α p))) := by
    rw [hmu_er, hla1_def,
      jackFwdProb_singleton_singleton_rowSet hα hlam_rho hx_rem_lr hs₁_lr hM_rho,
      ← hla1_def, hnu1, jackFwdProb_empty_singleton_rowSet hα hla1_rho hs₂_la1 hM_rho,
      hIrho_er, hIrho_eq, hOlam_s₁, hOla1_s₂, Finset.prod_insert hs₂_notO,
      Finset.prod_insert hs₂_notO, Finset.prod_insert hUL_notI, Finset.prod_insert hs₁W_notO]
  have hIb : jackFwdProb α lam rho mu la2 * jackFwdProb α la2 rho rho nu =
      (((∏ p ∈ I0', (jackCoord α (ptLR s₂) - jackCoord α p)) /
        ((jackCoord α (ptLR s₂) - jackCoord α (ptLR s₁)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₂) - jackCoord α p))) *
       (((jackCoord α (ptLR x) - jackCoord α (ptLR s₁)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p)) /
        ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p))) *
      (((jackCoord α (ptLR s₁) - jackCoord α (ptUL x)) *
          ∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p)) /
       ((jackCoord α (ptLR s₁) - jackCoord α (ptLR (s₂.1, s₂.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p))) := by
    rw [hmu_er, hla2_def,
      jackFwdProb_singleton_singleton_rowSet hα hlam_rho hx_rem_lr hs₂_lr hM_rho,
      ← hla2_def, hnu2, jackFwdProb_empty_singleton_rowSet hα hla2_rho hs₁_la2 hM_rho,
      hIrho_er, hIrho_eq, hOlam_s₂, hOla2_s₁, Finset.prod_insert hs₁_notO,
      Finset.prod_insert hs₁_notO, Finset.prod_insert hUL_notI, Finset.prod_insert hs₂W_notO]
  have hIIa : jackFwdProb α lam mu mu la1 * jackFwdProb α la1 rho mu nu =
      (((jackCoord α (ptLR s₁) - jackCoord α (ptLR (x.1 + 1, x.2))) *
          ∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p)) /
       ((jackCoord α (ptLR s₁) - jackCoord α (ptLR s₂)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p))) *
      (((∏ p ∈ I0', (jackCoord α (ptLR s₂) - jackCoord α p)) /
        ((jackCoord α (ptLR s₂) - jackCoord α (ptLR (s₁.1, s₁.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₂) - jackCoord α p))) *
       (((jackCoord α (ptLR x) - jackCoord α (ptLR (s₁.1, s₁.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p)) /
        ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p))) := by
    rw [hla1_def, jackFwdProb_empty_singleton_rowSet hα hlam_mu hs₁_lm hM_mu, ← hla1_def,
      hmu_er, hnu1,
      jackFwdProb_singleton_singleton_rowSet hα hla1_rho hx_rem_la1 hs₂_la1 hM_rho, ← hmu_er,
      hImu_eq, hIrho_er, hOlam_s₁, hOla1_s₂, Finset.prod_insert hxN_notI,
      Finset.prod_insert hs₂_notO, Finset.prod_insert hs₁W_notO, Finset.prod_insert hs₁W_notO]
  have hIIb : jackFwdProb α lam mu mu la2 * jackFwdProb α la2 rho mu nu =
      (((jackCoord α (ptLR s₂) - jackCoord α (ptLR (x.1 + 1, x.2))) *
          ∏ p ∈ I0', (jackCoord α (ptLR s₂) - jackCoord α p)) /
       ((jackCoord α (ptLR s₂) - jackCoord α (ptLR s₁)) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₂) - jackCoord α p))) *
      (((∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p)) /
        ((jackCoord α (ptLR s₁) - jackCoord α (ptLR (s₂.1, s₂.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR s₁) - jackCoord α p))) *
       (((jackCoord α (ptLR x) - jackCoord α (ptLR (s₂.1, s₂.2 + 1))) *
          ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p)) /
        ∏ p ∈ I0', (jackCoord α (ptLR x) - jackCoord α p))) := by
    rw [hla2_def, jackFwdProb_empty_singleton_rowSet hα hlam_mu hs₂_lm hM_mu, ← hla2_def,
      hmu_er, hnu2,
      jackFwdProb_singleton_singleton_rowSet hα hla2_rho hx_rem_la2 hs₁_la2 hM_rho, ← hmu_er,
      hImu_eq, hIrho_er, hOlam_s₂, hOla2_s₁, Finset.prod_insert hxN_notI,
      Finset.prod_insert hs₁_notO, Finset.prod_insert hs₂W_notO, Finset.prod_insert hs₂W_notO]
  rw [hIa, hIb, hIIa, hIIb]
  rw [jackCoord_ptLR_W] at hne_2_1W hne_1_2W
  rw [jackCoord_ptUL_eq_ptLR, jackCoord_ptLR_N, jackCoord_ptLR_W, jackCoord_ptLR_W]
  generalize ∏ p ∈ I0', (jackCoord α (ptLR s₁) - jackCoord α p) = pI1
  generalize ∏ p ∈ I0', (jackCoord α (ptLR s₂) - jackCoord α p) = pI2
  generalize ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p) = pOx
  field_simp; ring

/-! ### 3. Lemma A.3 (`lem:Jack Case 2`) and Unified Commutation Identity -/

/-- Lemma A.3 (`lem:Jack Case 2`): for partitions `μ ⋖ ρ ≺ λ ⊆ ν` with `|ν / λ| = 2`, the
Jack-limit probabilities of obtaining `ν` in partial growth diagrams I and II are equal. -/
theorem jack_case2 {α : ℝ} (hα : 0 < α) {mu lam rho nu : YoungDiagram}
    (hmu_le : mu ≤ rho) (hmu_card : rho.card = mu.card + 1)
    (hlam_rho : lam.InterlacedBy rho) (hlam_nu : lam ≤ nu) (hnu_card : nu.card = lam.card + 2) :
    jackCaseI α mu lam rho nu = jackCaseII α mu lam rho nu := by
  by_cases hlam_mu : lam.InterlacedBy mu
  · by_cases hnu_rho : nu.InterlacedBy rho
    · obtain ⟨x, hx, rfl, _⟩ := exists_addCell_of_le_card_add_one hmu_le hmu_card
      set rho := mu.addCell x with hrho_def
      obtain ⟨a, b, hab, hdiff⟩ := Finset.card_eq_two.mp (card_sdiff_eq_two hlam_nu hnu_card)
      have ha_mem : a ∈ nu ∧ a ∉ lam := by
        have h := Finset.mem_sdiff.mp (hdiff ▸ Finset.mem_insert_self a {b})
        exact ⟨(mem_cells _).mp h.1, fun hl => h.2 ((mem_cells _).mpr hl)⟩
      have hb_mem : b ∈ nu ∧ b ∉ lam := by
        have h := Finset.mem_sdiff.mp
          (hdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        exact ⟨(mem_cells _).mp h.1, fun hl => h.2 ((mem_cells _).mpr hl)⟩
      have hcol_ne : a.2 ≠ b.2 := fun hcol => by
        rcases lt_or_gt_of_ne (fun hrow => hab (Prod.ext hrow hcol)) with hlt | hgt
        · exact ha_mem.2 (hlam_rho.le (hnu_rho.mem_of_lt hlt (hcol ▸ hb_mem.1)))
        · exact hb_mem.2 (hlam_rho.le (hnu_rho.mem_of_lt hgt (hcol.symm ▸ ha_mem.1)))
      have hsub := addableCorners_subset_of_addCell hx (hrho_def ▸ hlam_rho) hlam_mu
      have hI_iff := fun pi => mem_caseISet_iff_case2 hx hrho_def hlam_rho hnu_rho hnu_card
        (pi := pi)
      have hII_iff := fun pi => mem_caseIISet_iff_case2 hx hrho_def hlam_rho hlam_mu hnu_rho
        hnu_card (pi := pi)
      by_cases hrow_eq : a.1 = b.1
      · -- Case 3: `a` and `b` lie in the same row
        have hcase3 : ∀ s₁ t : ℕ × ℕ, nu.cells \ lam.cells = {s₁, t} → s₁.1 = t.1 → s₁.2 < t.2 →
            jackCaseI α mu lam rho nu = jackCaseII α mu lam rho nu := by
          intro s₁ t hst hreq hclt
          have hst_ne : s₁ ≠ t := fun h => by subst h; omega
          have hs₁_in : s₁ ∈ nu ∧ s₁ ∉ lam := by
            have h := Finset.mem_sdiff.mp (hst ▸ Finset.mem_insert_self s₁ {t})
            exact ⟨(mem_cells _).mp h.1, fun hl => h.2 ((mem_cells _).mpr hl)⟩
          have ht_in : t ∈ nu ∧ t ∉ lam := by
            have h := Finset.mem_sdiff.mp
              (hst ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
            exact ⟨(mem_cells _).mp h.1, fun hl => h.2 ((mem_cells _).mpr hl)⟩
          have hs₁_add : lam.IsAddable s₁ := (isAddable_def lam s₁).mpr ⟨hs₁_in.2, fun d hd => by
            by_contra hdn
            have hdm : d ∈ nu.cells \ lam.cells := Finset.mem_sdiff.mpr
              ⟨(mem_cells _).mpr (nu.isLowerSet (le_of_lt hd) hs₁_in.1),
               fun hm => hdn ((mem_cells _).mp hm)⟩
            rw [hst, Finset.mem_insert, Finset.mem_singleton] at hdm
            rcases hdm with rfl | rfl
            · exact (ne_of_lt hd) rfl
            · have : d.2 ≤ s₁.2 := (le_of_lt hd).2; omega⟩
          have ht_eq : t = (s₁.1, s₁.2 + 1) := by
            have hmem_next : (s₁.1, s₁.2 + 1) ∈ nu.cells \ lam.cells := Finset.mem_sdiff.mpr
              ⟨(mem_cells _).mpr (nu.up_left_mem (by omega) (by omega) ht_in.1), fun hm =>
                hs₁_in.2 (lam.up_left_mem le_rfl (Nat.le_succ _) ((mem_cells _).mp hm))⟩
            rw [hst, Finset.mem_insert, Finset.mem_singleton] at hmem_next
            exact (hmem_next.resolve_left fun h => by
              have := congrArg Prod.snd h; dsimp at this; omega).symm
          obtain ⟨ht_add, hnu_eq⟩ := addCell_eq_nu_of_sdiff_pair hlam_nu hst hst_ne hs₁_add
          have hs₁_lr : s₁ ∈ addableCorners lam rho := by
            rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hlam_rho.le]
            exact ⟨hs₁_add, isVerticalStrip_addCell_self hs₁_add,
              interlacedBy_of_le_right (le_trans hlam_rho.le (le_addCell lam s₁))
                (hnu_eq ▸ le_addCell _ _) hnu_rho⟩
          have hs₁_ne_xN : s₁ ≠ (x.1 + 1, x.2) := fun heq => by
            have ht_nu : (x.1 + 1, x.2 + 1) ∈ nu := by
              rw [heq] at ht_eq; exact ht_eq ▸ ht_in.1
            have hxW_rho : (x.1, x.2 + 1) ∈ rho := hnu_rho.mem_of_lt (Nat.lt_succ_self x.1) ht_nu
            have h1 := mem_iff_lt_rowLen.mp hxW_rho
            rw [hrho_def, hx.rowLen_addCell, ite_eq_left_iff.mpr fun h => absurd rfl h,
              ← hx.snd_eq_rowLen] at h1
            omega
          have hs₁_lm : s₁ ∈ addableCorners lam mu := (hsub.2.1 s₁ hs₁_lr).resolve_left hs₁_ne_xN
          have ht_not_add : ¬ lam.IsAddable t := fun h => by
            have hm := h.mem_left (j := s₁.2) (by rw [ht_eq])
            rw [← hreq] at hm; exact hs₁_in.2 hm
          have hmem_s₁ : ∀ s, lam.IsAddable s → lam.addCell s ≤ nu → s = s₁ := fun s hs hle => by
            have hsm : s ∈ nu.cells \ lam.cells := Finset.mem_sdiff.mpr
              ⟨(mem_cells _).mpr (hle (mem_addCell_self lam s)),
               fun hm => hs.notMem ((mem_cells _).mp hm)⟩
            rw [hst, Finset.mem_insert, Finset.mem_singleton] at hsm
            exact hsm.resolve_right fun hst' => ht_not_add (hst' ▸ hs)
          have hIset : caseISet mu lam rho nu = {lam.addCell s₁} := by
            ext pi; rw [hI_iff, Finset.mem_singleton]
            exact ⟨fun ⟨s, _, hsa, hpeq, hle⟩ =>
                hpeq.trans (congrArg _ (hmem_s₁ s hsa (hpeq ▸ hle))),
              fun h => h ▸ ⟨s₁, hs₁_lr, hs₁_add, rfl, hnu_eq ▸ le_addCell _ _⟩⟩
          have hIIset : caseIISet mu lam rho nu = {lam.addCell s₁} := by
            ext pi; rw [hII_iff, Finset.mem_singleton]
            exact ⟨fun ⟨s, _, hsa, hpeq, hle⟩ =>
                hpeq.trans (congrArg _ (hmem_s₁ s hsa (hpeq ▸ hle))),
              fun h => h ▸ ⟨s₁, hs₁_lm, hs₁_add, rfl, hnu_eq ▸ le_addCell _ _⟩⟩
          exact jack_case2_case3 hα hx hrho_def hlam_rho hlam_mu hnu_rho hs₁_lm hs₁_add
            (ht_eq ▸ ht_add) (ht_eq ▸ hnu_eq) hIset hIIset
        rcases lt_or_gt_of_ne hcol_ne with hlt | hgt
        · exact hcase3 a b hdiff hrow_eq hlt
        · exact hcase3 b a (hdiff.trans (Finset.pair_comm a b)) hrow_eq.symm hgt
      · -- Cases 1 and 2: `a` and `b` lie in different rows and different columns
        have hadd_both : ∀ p q : ℕ × ℕ, nu.cells \ lam.cells = {p, q} →
            p.1 ≠ q.1 → p.2 ≠ q.2 → lam.IsAddable p := by
          intro p q hpq hr hc
          have hp_in : p ∈ nu ∧ p ∉ lam := by
            have h := Finset.mem_sdiff.mp (hpq ▸ Finset.mem_insert_self p {q})
            exact ⟨(mem_cells _).mp h.1, fun hl => h.2 ((mem_cells _).mpr hl)⟩
          refine (isAddable_def lam p).mpr ⟨hp_in.2, fun d hd => ?_⟩
          by_contra hdn
          have hdm : d ∈ nu.cells \ lam.cells := Finset.mem_sdiff.mpr
            ⟨(mem_cells _).mpr (nu.isLowerSet (le_of_lt hd) hp_in.1),
             fun hm => hdn ((mem_cells _).mp hm)⟩
          rw [hpq, Finset.mem_insert, Finset.mem_singleton] at hdm
          rcases hdm with rfl | rfl
          · exact (ne_of_lt hd) rfl
          · have hd1 : d.1 < p.1 := lt_of_le_of_ne (le_of_lt hd).1 hr.symm
            have hd2 : d.2 < p.2 := lt_of_le_of_ne (le_of_lt hd).2 hc.symm
            have hmid_nu : (d.1, p.2) ∈ nu := nu.up_left_mem (le_of_lt hd1) le_rfl hp_in.1
            have hmid_lam : (d.1, p.2) ∈ lam := by
              by_contra hmn
              have hm : (d.1, p.2) ∈ nu.cells \ lam.cells :=
                Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hmid_nu, fun h => hmn ((mem_cells _).mp h)⟩
              rw [hpq, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h2
              · have := congrArg Prod.fst h1; dsimp at this; omega
              · have := congrArg Prod.snd h2; dsimp at this; omega
            exact hdn (lam.up_left_mem le_rfl (le_of_lt hd2) hmid_lam)
        have ha_add := hadd_both a b hdiff hrow_eq hcol_ne
        have hb_add := hadd_both b a (hdiff.trans (Finset.pair_comm a b))
          (Ne.symm hrow_eq) hcol_ne.symm
        obtain ⟨hab_add, hnu_ab⟩ := addCell_eq_nu_of_sdiff_pair hlam_nu hdiff hab ha_add
        obtain ⟨hba_add, hnu_ba⟩ := addCell_eq_nu_of_sdiff_pair hlam_nu
          (hdiff.trans (Finset.pair_comm a b)) hab.symm hb_add
        have ha_lr : a ∈ addableCorners lam rho := by
          rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hlam_rho.le]
          exact ⟨ha_add, isVerticalStrip_addCell_self ha_add,
            interlacedBy_of_le_right (le_trans hlam_rho.le (le_addCell lam a))
              (hnu_ab ▸ le_addCell _ _) hnu_rho⟩
        have hb_lr : b ∈ addableCorners lam rho := by
          rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hlam_rho.le]
          exact ⟨hb_add, isVerticalStrip_addCell_self hb_add,
            interlacedBy_of_le_right (le_trans hlam_rho.le (le_addCell lam b))
              (hnu_ba ▸ le_addCell _ _) hnu_rho⟩
        have hmem_ab : ∀ s, lam.IsAddable s → lam.addCell s ≤ nu → s = a ∨ s = b := fun s hs hle =>
          by
            have hsm : s ∈ nu.cells \ lam.cells := Finset.mem_sdiff.mpr
              ⟨(mem_cells _).mpr (hle (mem_addCell_self lam s)),
               fun hm => hs.notMem ((mem_cells _).mp hm)⟩
            rwa [hdiff, Finset.mem_insert, Finset.mem_singleton] at hsm
        have hIset_ab : caseISet mu lam rho nu = {lam.addCell a, lam.addCell b} := by
          ext pi; rw [hI_iff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨s, _, hsa, hpeq, hle⟩ => ?_, fun h => ?_⟩
          · rcases hmem_ab s hsa (hpeq ▸ hle) with rfl | rfl
            · exact Or.inl hpeq
            · exact Or.inr hpeq
          · rcases h with rfl | rfl
            · exact ⟨a, ha_lr, ha_add, rfl, hnu_ab ▸ le_addCell _ _⟩
            · exact ⟨b, hb_lr, hb_add, rfl, hnu_ba ▸ le_addCell _ _⟩
        rcases hsub.2.1 a ha_lr with rfl | ha_lm
        · -- Case 2 with `a = x^N`, `b ∈ addableCorners lam mu`
          have hb_lm : b ∈ addableCorners lam mu := (hsub.2.1 b hb_lr).resolve_left hab.symm
          have hIIset : caseIISet mu lam rho nu = {lam.addCell b} := by
            ext pi; rw [hII_iff, Finset.mem_singleton]
            refine ⟨fun ⟨s, hslm, hsa, hpeq, hle⟩ => ?_,
              fun heq => heq ▸ ⟨b, hb_lm, hb_add, rfl, hnu_ba ▸ le_addCell _ _⟩⟩
            rcases hmem_ab s hsa (hpeq ▸ hle) with rfl | rfl
            · exact absurd hslm hsub.2.2
            · exact hpeq
          exact jack_case2_case2 hα hx hrho_def hlam_rho hlam_mu hnu_rho hb_lm ha_lr hab.symm
            hb_add ha_add hba_add hab_add hnu_ba hnu_ab
            (hIset_ab.trans (Finset.pair_comm _ _)) hIIset
        · rcases hsub.2.1 b hb_lr with rfl | hb_lm
          · -- Case 2 with `a ∈ addableCorners lam mu`, `b = x^N`
            have hIIset : caseIISet mu lam rho nu = {lam.addCell a} := by
              ext pi; rw [hII_iff, Finset.mem_singleton]
              refine ⟨fun ⟨s, hslm, hsa, hpeq, hle⟩ => ?_,
                fun heq => heq ▸ ⟨a, ha_lm, ha_add, rfl, hnu_ab ▸ le_addCell _ _⟩⟩
              rcases hmem_ab s hsa (hpeq ▸ hle) with rfl | rfl
              · exact hpeq
              · exact absurd hslm hsub.2.2
            exact jack_case2_case2 hα hx hrho_def hlam_rho hlam_mu hnu_rho ha_lm hb_lr hab
              ha_add hb_add hab_add hba_add hnu_ab hnu_ba hIset_ab hIIset
          · -- Case 1 with `a, b ∈ addableCorners lam mu`
            have hIIset : caseIISet mu lam rho nu = {lam.addCell a, lam.addCell b} := by
              ext pi; rw [hII_iff, Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun ⟨s, _, hsa, hpeq, hle⟩ => ?_, fun h => ?_⟩
              · rcases hmem_ab s hsa (hpeq ▸ hle) with rfl | rfl
                · exact Or.inl hpeq
                · exact Or.inr hpeq
              · rcases h with rfl | rfl
                · exact ⟨a, ha_lm, ha_add, rfl, hnu_ab ▸ le_addCell _ _⟩
                · exact ⟨b, hb_lm, hb_add, rfl, hnu_ba ▸ le_addCell _ _⟩
            exact jack_case2_case1 hα hx hrho_def hlam_rho hlam_mu hnu_rho ha_lm hb_lm hab
              ha_add hb_add hab_add hba_add hnu_ab hnu_ba hIset_ab hIIset
    · rw [jackCaseI_eq_zero_of_not_interlacedBy_right α hnu_rho,
        jackCaseII_eq_zero_of_not_interlacedBy_right α hnu_rho]
  · rw [jackCaseI_eq_zero_of_not_interlacedBy_left α hlam_mu,
      jackCaseII_eq_zero_of_not_interlacedBy_left α hlam_mu]

private theorem lam_le_nu_and_card_of_mem_caseI {mu lam rho nu pi : YoungDiagram} {x : ℕ × ℕ}
    (hx : mu.IsAddable x) (hrho : rho = mu.addCell x) (hlam_mu : lam.InterlacedBy mu)
    (hpi : pi ∈ caseISet mu lam rho nu) : lam ≤ nu ∧ nu.card = lam.card + 2 := by
  obtain ⟨h1, h2⟩ := mem_caseISet.mp hpi
  rw [mem_USet] at h1 h2
  have hpi_le_nu : pi ≤ nu := h2.1.le
  have hlam_le_pi : lam ≤ pi := h1.1.le
  have hrho_le_pi : rho ≤ pi := h1.2.1.le
  have hnu_pi : nu.card = pi.card + 1 := by
    have hc := h2.2.2
    rw [inf_eq_right.mpr hrho_le_pi, Finset.sdiff_self, Finset.card_empty, zero_add,
      sup_eq_left.mpr hrho_le_pi] at hc
    have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr hpi_le_nu)
    change (nu.cells \ pi.cells).card + pi.card = nu.card at h; omega
  have hpi_lam : pi.card = lam.card + 1 := by
    have h1c := h1.2.2
    have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr (sup_le h1.1.le h1.2.1.le))
    change (pi.cells \ (lam ⊔ rho).cells).card + (lam ⊔ rho).card = pi.card at h
    by_cases hxl : x ∈ lam
    · have hrl : rho ≤ lam := hrho ▸ addCell_le_iff.mpr ⟨hlam_mu.le, hxl⟩
      rw [inf_eq_right.mpr hrl, hrho, card_sdiff_addCell_self hx, ← hrho] at h1c
      rw [sup_eq_left.mpr hrl] at h h1c; omega
    · have hinf : lam ⊓ rho = mu := by
        ext d; rw [mem_cells, mem_cells, mem_inf, hrho, hx.mem_addCell_iff]
        exact ⟨fun ⟨hd1, hd2⟩ => hd2.elim id fun hdx => absurd (hdx ▸ hd1) hxl,
          fun hd => ⟨hlam_mu.le hd, Or.inl hd⟩⟩
      have hsup_card : (lam ⊔ rho).card = lam.card + 1 := by
        have hcells : (lam ⊔ rho).cells = insert x lam.cells := by
          ext d; simp only [mem_cells, YoungDiagram.mem_sup, hrho, hx.mem_addCell_iff,
            Finset.mem_insert]
          exact ⟨fun h => h.elim Or.inr fun h2 => h2.elim (fun hm => Or.inr (hlam_mu.le hm)) Or.inl,
            fun h => h.elim (fun hdx => Or.inr (Or.inr hdx)) Or.inl⟩
        change (lam ⊔ rho).cells.card = lam.cells.card + 1
        rw [hcells, Finset.card_insert_of_notMem (fun hm => hxl ((mem_cells _).mp hm))]
      rw [hinf, Finset.sdiff_self, Finset.card_empty] at h1c; omega
  exact ⟨le_trans hlam_le_pi hpi_le_nu, by omega⟩

private theorem lam_le_nu_and_card_of_mem_caseII {mu lam rho nu pi : YoungDiagram} {x : ℕ × ℕ}
    (hx : mu.IsAddable x) (hrho : rho = mu.addCell x) (hlam_mu : lam.InterlacedBy mu)
    (hpi : pi ∈ caseIISet mu lam rho nu) : lam ≤ nu ∧ nu.card = lam.card + 2 := by
  obtain ⟨h1, h2⟩ := mem_caseIISet.mp hpi
  rw [inf_eq_right.mpr hlam_mu.le, Finset.sdiff_self, Finset.card_empty, zero_add, mem_USet,
    sup_eq_left.mpr hlam_mu.le] at h1
  rw [mem_USet] at h2
  have hpi_lam : pi.card = lam.card + 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr h1.1.le)
    change (pi.cells \ lam.cells).card + lam.card = pi.card at h; omega
  have hmu_le_pi : mu ≤ pi := le_trans hlam_mu.le h1.1.le
  have hnu_pi : nu.card = pi.card + 1 := by
    have h2c := h2.2.2
    have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr (sup_le h2.1.le h2.2.1.le))
    change (nu.cells \ (pi ⊔ rho).cells).card + (pi ⊔ rho).card = nu.card at h
    by_cases hxp : x ∈ pi
    · have hrp : rho ≤ pi := hrho ▸ addCell_le_iff.mpr ⟨hmu_le_pi, hxp⟩
      rw [inf_eq_right.mpr hrp, hrho, card_sdiff_addCell_self hx, ← hrho] at h2c
      rw [sup_eq_left.mpr hrp] at h h2c; omega
    · have hinf : pi ⊓ rho = mu := by
        ext d; rw [mem_cells, mem_cells, mem_inf, hrho, hx.mem_addCell_iff]
        exact ⟨fun ⟨hd1, hd2⟩ => hd2.elim id fun hdx => absurd (hdx ▸ hd1) hxp,
          fun hd => ⟨hmu_le_pi hd, Or.inl hd⟩⟩
      have hsup_card : (pi ⊔ rho).card = pi.card + 1 := by
        have hcells : (pi ⊔ rho).cells = insert x pi.cells := by
          ext d; simp only [mem_cells, YoungDiagram.mem_sup, hrho, hx.mem_addCell_iff,
            Finset.mem_insert]
          exact ⟨fun h => h.elim Or.inr fun h2 => h2.elim (fun hm => Or.inr (hmu_le_pi hm)) Or.inl,
            fun h => h.elim (fun hdx => Or.inr (Or.inr hdx)) Or.inl⟩
        change (pi ⊔ rho).cells.card = pi.cells.card + 1
        rw [hcells, Finset.card_insert_of_notMem (fun hm => hxp ((mem_cells _).mp hm))]
      rw [hinf, Finset.sdiff_self, Finset.card_empty] at h2c; omega
  exact ⟨le_trans h1.1.le h2.1.le, by omega⟩

/-- Unified Jack two-column commutation identity combining Lemmas A.1 and A.3: for any `α > 0`,
`μ ⋖ ρ`, and arbitrary partitions `λ, ν`, the Jack-limit partial growth diagram probabilities in
configurations I and II are equal. -/
theorem jackCaseI_eq_jackCaseII {α : ℝ} (hα : 0 < α) {mu rho : YoungDiagram}
    (hmu_le : mu ≤ rho) (hmu_card : rho.card = mu.card + 1) (lam nu : YoungDiagram) :
    jackCaseI α mu lam rho nu = jackCaseII α mu lam rho nu := by
  by_cases hlam_mu : lam.InterlacedBy mu
  · by_cases hnu_rho : nu.InterlacedBy rho
    · obtain ⟨x, hx, rfl, _⟩ := exists_addCell_of_le_card_add_one hmu_le hmu_card
      by_cases hcond : lam ≤ nu ∧ nu.card = lam.card + 2
      · by_cases hxl : x ∈ lam
        · have hrl : mu.addCell x ≤ lam := addCell_le_iff.mpr ⟨hlam_mu.le, hxl⟩
          exact jack_case2 hα hmu_le hmu_card
            (interlacedBy_of_le_left hmu_le hrl hlam_mu) hcond.1 hcond.2
        · have hinf : lam ⊓ mu.addCell x = mu := by
            ext d; rw [mem_cells, mem_cells, mem_inf, hx.mem_addCell_iff]
            exact ⟨fun ⟨hd1, hd2⟩ => hd2.elim id fun hdx => absurd (hdx ▸ hd1) hxl,
              fun hd => ⟨hlam_mu.le hd, Or.inl hd⟩⟩
          exact jack_case1 hα hmu_le hmu_card hnu_rho hlam_mu hcond.1 hinf hcond.2
      · have hI : caseISet mu lam (mu.addCell x) nu = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          fun pi hpi => hcond (lam_le_nu_and_card_of_mem_caseI hx rfl hlam_mu hpi)
        have hII : caseIISet mu lam (mu.addCell x) nu = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          fun pi hpi => hcond (lam_le_nu_and_card_of_mem_caseII hx rfl hlam_mu hpi)
        rw [jackCaseI_def, jackCaseII_def, hI, hII, Finset.sum_empty, Finset.sum_empty]
    · rw [jackCaseI_eq_zero_of_not_interlacedBy_right α hnu_rho,
        jackCaseII_eq_zero_of_not_interlacedBy_right α hnu_rho]
  · rw [jackCaseI_eq_zero_of_not_interlacedBy_left α hlam_mu,
      jackCaseII_eq_zero_of_not_interlacedBy_left α hlam_mu]

end Papers.arxiv_2403_16243
