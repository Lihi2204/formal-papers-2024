module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio J. Calderón Martín and José M. Sánchez Delgado, "On the Structure of Graded Lie
Superalgebras", arXiv:2403.08494 (v1, 2024-03-13; DOI 10.1142/S0217732312501428),
https://arxiv.org/abs/2403.08494. Original paper copyright (c) 2012/2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2403.08494/README.md. -/

public import Papers.arxiv_2403_08494.MaximalLength
public import Mathlib.Data.Set.Card

/-!
# Gr-Simple Structure for Connected Supports with `|Σ_G| > 2`

This module formalizes the `|Σ_G| > 2` structure theory in Section 3 of Antonio J. Calderón Martín
and José M. Sánchez Delgado, *On the Structure of Graded Lie Superalgebras* (`arXiv:2403.08494v1`,
`main.tex`), establishing unsplit parity pieces, orthogonality of
ideal complements, and the dichotomy between gr-simplicity and direct sums of two commuting
gr-simple graded ideals (`\label{lema4I}`).

## Main declarations

- `Papers.arxiv_2403_08494.idealSupport`,
  `Papers.arxiv_2403_08494.idealComplement`,
  `Papers.arxiv_2403_08494.piece_le_of_piece_parity_le` (`\label{noparte}`),
  `Papers.arxiv_2403_08494.piece_le_or_inv_le_of_encard_gt_two` (`\label{casifinal}`),
  `Papers.arxiv_2403_08494.one_le_of_encard_gt_two` (`\label{eq1}`),
  `Papers.arxiv_2403_08494.eq_one_sup_idealSupport_of_encard_gt_two` (`\label{semeolvida}`).
- `Papers.arxiv_2403_08494.bracket_one_notMem_idealSupport_eq_bot`,
  `Papers.arxiv_2403_08494.bracket_notMem_idealSupport_le_complement`,
  `Papers.arxiv_2403_08494.bracket_mem_notMem_idealSupport_eq_bot` (`\label{lemahafa}`).
- `Papers.arxiv_2403_08494.bracket_mem_inv_notMem_idealSupport_eq_bot`
  (`\label{lemahamuchafa}`).
- `Papers.arxiv_2403_08494.eq_top_of_mem_and_inv_mem_idealSupport` (`\label{lema_util}`).
- `Papers.arxiv_2403_08494.isGrSimple_or_eq_sup_grSimple_of_encard_gt_two`
  (`\label{lema4I}`).

## Source correspondence

- `main.tex`, Section 3 (lines 766–1298):
  `\label{noparte}`, `\label{casifinal}`, `\label{eq1}`, `\label{semeolvida}`,
  `\label{lemahafa}`, `\label{lemahamuchafa}`, `\label{lema_util}`, `\label{lema4I}`.
-/

@[expose] public section

namespace Papers.arxiv_2403_08494

open Superalgebra

/-! ### Ideal structure for connected supports with `|Σ_G| > 2` -/

section IdealSupportDefs

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable (𝔏 : G → Submodule K L)

/-- The full-piece ideal support `Σ_I = {g ∈ Σ_G | 𝔏 g ≤ I}`. -/
def idealSupport (I : Submodule K L) : Set G :=
  {g ∈ support 𝔏 | 𝔏 g ≤ I}

theorem idealSupport_def (I : Submodule K L) :
    idealSupport 𝔏 I = {g ∈ support 𝔏 | 𝔏 g ≤ I} := rfl

@[simp, grind =]
theorem mem_idealSupport_iff {I : Submodule K L} {g : G} :
    g ∈ idealSupport 𝔏 I ↔ g ∈ support 𝔏 ∧ 𝔏 g ≤ I := Iff.rfl

/-- The complementary subspace `J = ⨆ g' ∈ Σ_G \ Σ_I, 𝔏 g'` (`\label{J}`). -/
def idealComplement (I : Submodule K L) : Submodule K L :=
  ⨆ g' ∈ support 𝔏 \ idealSupport 𝔏 I, 𝔏 g'

theorem idealComplement_def (I : Submodule K L) :
    idealComplement 𝔏 I = ⨆ g' ∈ support 𝔏 \ idealSupport 𝔏 I, 𝔏 g' := rfl

/-- Helper: if `(support 𝔏).encard > 2`, then for any `g₀ ∈ G` there exists `g' ∈ support 𝔏` with
`g' ≠ g₀` and `g' ≠ g₀⁻¹`. -/
private lemma exists_mem_support_ne_self_ne_inv {𝔏 : G → Submodule K L}
    (hcard : 2 < (support 𝔏).encard) (g₀ : G) :
    ∃ g' ∈ support 𝔏, g' ≠ g₀ ∧ g' ≠ g₀⁻¹ := by
  by_contra hnot
  push Not at hnot
  have hsub : support 𝔏 ⊆ ({g₀, g₀⁻¹} : Set G) := fun x hx ↦ by
    by_cases hx0 : x = g₀
    · exact Or.inl hx0
    · exact Or.inr (hnot x hx hx0)
  have hle : (support 𝔏).encard ≤ ({g₀, g₀⁻¹} : Set G).encard := Set.encard_le_encard hsub
  have hpair : ({g₀, g₀⁻¹} : Set G).encard ≤ 2 := by
    refine (Set.encard_insert_le {g₀⁻¹} g₀).trans ?_
    rw [Set.encard_singleton]
    rfl
  exact lt_irrefl (2 : ENat) (hcard.trans_le (hle.trans hpair))

end IdealSupportDefs

section PieceGradedHelper

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable {ℒ : ZMod 2 → Submodule K L} {𝔏 : G → Submodule K L}
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [IsGroupGraded ℒ 𝔏]

/-- Helper: a single parity component `𝔏 g ⊓ ℒ i` is a `ZMod 2`-graded submodule of `(L, ℒ)`. -/
private lemma isGradedSubmodule_piece (g : G) (i : ZMod 2) :
    Superalgebra.IsGradedSubmodule ℒ (𝔏 g ⊓ ℒ i) := fun p x hx ↦
  ⟨IsGroupGraded.graded_piece g p x hx.1, by
    by_cases hp : p = i
    · subst hp; rw [proj_of_mem_same ℒ hx.2]; exact hx.2
    · rw [proj_of_mem_ne ℒ hx.2 (Ne.symm hp)]; exact zero_mem _⟩

end PieceGradedHelper

section PropagateHelper

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable {ℒ : ZMod 2 → Submodule K L} {𝔏 : G → Submodule K L}
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]
variable [IsGroupGraded ℒ 𝔏] [IsMaximalLength ℒ 𝔏] [IsSupportMultiplicative ℒ 𝔏]

/-- Shared-parity-shift ideal propagation along any `Σ_G`-connection `gs` starting at `g₀`. -/
private lemma ideal_propagate_connection {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {g₀ g' : G} {gs : List G} (hconn : IsConnectionSeq (support 𝔏) g₀ g' gs)
    (hprod_sup : gs.prod ∈ support 𝔏) :
    ∃ p : ZMod 2, ∀ i₀ : ZMod 2,
      g₀ ∈ paritySupport ℒ 𝔏 i₀ → 𝔏 g₀ ⊓ ℒ i₀ ≤ I →
        gs.prod ∈ paritySupport ℒ 𝔏 (i₀ + p) ∧ 𝔏 gs.prod ⊓ ℒ (i₀ + p) ≤ I := by
  rcases hconn with ⟨hne, hmem, hhead, hpref, _⟩
  cases gs with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : a = g₀ := by simpa using hhead
    subst ha
    have ht_mem : ∀ x ∈ t, x ∈ support 𝔏 := fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)
    have ht_pref : ∀ k : ℕ, 1 ≤ k → k ≤ t.length →
        ((a :: t).take (k + 1)).prod ∈ support 𝔏 := by
      intro k hk1 hklen
      by_cases hkeq : k = t.length
      · subst hkeq
        simpa [List.take_length] using hprod_sup
      · exact hpref (k + 1) (by omega) (by simp only [List.length_cons]; omega)
    have hrec : ∀ (s : List G) (x₀ : G),
        (∀ x ∈ s, x ∈ support 𝔏) →
        (∀ k : ℕ, 1 ≤ k → k ≤ s.length → ((x₀ :: s).take (k + 1)).prod ∈ support 𝔏) →
        ∃ p : ZMod 2, ∀ i₀ : ZMod 2,
          x₀ ∈ paritySupport ℒ 𝔏 i₀ → 𝔏 x₀ ⊓ ℒ i₀ ≤ I →
            (x₀ :: s).prod ∈ paritySupport ℒ 𝔏 (i₀ + p) ∧
              𝔏 (x₀ :: s).prod ⊓ ℒ (i₀ + p) ≤ I := by
      intro s
      induction s with
      | nil =>
        intro x₀ _ _
        exact ⟨0, fun i₀ hx₀ hle ↦ ⟨by simpa using hx₀, by simpa using hle⟩⟩
      | cons b u ih =>
        intro x₀ hsm hsp
        obtain ⟨jb, hjb⟩ := exists_mem_paritySupport_of_mem_support (ℒ := ℒ)
          (hsm b List.mem_cons_self)
        have hmul_sup : x₀ * b ∈ support 𝔏 := by simpa using hsp 1 le_rfl (by simp)
        have hu_mem : ∀ x ∈ u, x ∈ support 𝔏 := fun x hx ↦ hsm x (List.mem_cons_of_mem b hx)
        have hu_pref : ∀ k : ℕ, 1 ≤ k → k ≤ u.length →
            ((x₀ * b :: u).take (k + 1)).prod ∈ support 𝔏 := by
          intro k hk1 hklen
          have h2 := hsp (k + 1) (by omega) (by simp only [List.length_cons]; omega)
          simpa [List.take_succ_cons, List.prod_cons, mul_assoc] using h2
        obtain ⟨p', hp'⟩ := ih (x₀ * b) hu_mem hu_pref
        refine ⟨jb + p', fun i₀ hx₀ hle₀ ↦ ?_⟩
        obtain ⟨heq_step, hstep_par⟩ := bracketSubmodule_piece_eq_of_mul_mem hx₀ hjb hmul_sup
        have hstep_le : 𝔏 (x₀ * b) ⊓ ℒ (i₀ + jb) ≤ I := by
          rw [← heq_step, bracketSubmodule_le_iff]
          intro x hx y _
          exact hI.bracket_mem_right (hle₀ hx) y
        obtain ⟨hend_par, hend_le⟩ := hp' (i₀ + jb) hstep_par hstep_le
        simpa [List.prod_cons, mul_assoc, add_assoc] using And.intro hend_par hend_le
    exact hrec t a ht_mem ht_pref

end PropagateHelper

section ConnectedGtTwo

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable {ℒ : ZMod 2 → Submodule K L} {𝔏 : G → Submodule K L}
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]
variable [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
variable [IsMaximalLength ℒ 𝔏] [IsSupportMultiplicative ℒ 𝔏]

/-- Unsplit parity property (`\label{noparte}`): when `2 < (support 𝔏).encard` and `Σ_G` is
connected, if `g₀ ∈ paritySupport ℒ 𝔏 i` satisfies `𝔏 g₀ ⊓ ℒ i ≤ I` for a graded ideal `I`, then
`𝔏 g₀ ≤ I`. -/
theorem piece_le_of_piece_parity_le
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard) {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {g₀ : G} {i : ZMod 2} (hg₀ : g₀ ∈ paritySupport ℒ 𝔏 i) (hle : 𝔏 g₀ ⊓ ℒ i ≤ I) :
    𝔏 g₀ ≤ I := by
  have hg₀_sup : g₀ ∈ support 𝔏 := paritySupport_subset_support ℒ 𝔏 i hg₀
  rcases forall_finrank_eq_one_or_forall_eq_two (ℒ := ℒ) hconn with hdim1 | hdim2
  · have hboth_not : g₀ ∉ paritySupport ℒ 𝔏 0 ∩ paritySupport ℒ 𝔏 1 := by
      rcases finrank_piece_eq_one_or_two (ℒ := ℒ) hg₀_sup with ⟨hnot, _, _⟩ | ⟨_, h2, _⟩
      · exact hnot
      · have h1 := hdim1 g₀ hg₀_sup; omega
    rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g₀]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · have h1bot : 𝔏 g₀ ⊓ ℒ 1 = ⊥ := by
        by_contra hne
        exact hboth_not ⟨hg₀, hg₀_sup.1, hne⟩
      rw [h1bot, sup_bot_eq]; exact hle
    · have h0bot : 𝔏 g₀ ⊓ ℒ 0 = ⊥ := by
        by_contra hne
        exact hboth_not ⟨⟨hg₀_sup.1, hne⟩, hg₀⟩
      rw [h0bot, bot_sup_eq]; exact hle
  · have hall_both : ∀ h ∈ support 𝔏, h ∈ paritySupport ℒ 𝔏 0 ∩ paritySupport ℒ 𝔏 1 := by
      intro h hh
      rcases finrank_piece_eq_one_or_two (ℒ := ℒ) hh with ⟨_, h1, _⟩ | ⟨hb, _, _⟩
      · have h2 := hdim2 h hh; omega
      · exact hb
    obtain ⟨g₁, hg₁_sup, hg₁_ne, hg₁_ne_inv⟩ := exists_mem_support_ne_self_ne_inv hcard g₀
    obtain ⟨_, _, gs, hgs⟩ := hconn g₀ hg₀_sup g₁ hg₁_sup
    have hgs_prod_sup : gs.prod ∈ support 𝔏 := by
      rcases hgs.2.2.2.2 with hp | hp
      · exact hp ▸ hg₁_sup
      · exact hp ▸ IsSymmetricSupport.inv_mem_support ℒ hg₁_sup
    let ξ := gs.prod
    have hξ_ne : ξ ≠ g₀ ∧ ξ ≠ g₀⁻¹ := by
      dsimp only [ξ]
      rcases hgs.2.2.2.2 with hp | hp
      · rw [hp]
        exact ⟨hg₁_ne, hg₁_ne_inv⟩
      · rw [hp]
        exact ⟨fun h ↦ hg₁_ne_inv (by rw [← inv_inv g₁, h]),
          fun h ↦ hg₁_ne (inv_injective h)⟩
    rcases hgs with ⟨hne_gs, hmem_gs, hhead_gs, hpref_gs, _⟩
    cases gs with
    | nil => exact absurd rfl hne_gs
    | cons a t =>
      have ha : a = g₀ := by simpa using hhead_gs
      subst ha
      cases t with
      | nil =>
        simp only [ξ, List.prod_cons, List.prod_nil, mul_one] at hξ_ne
        exact absurd rfl hξ_ne.1
      | cons b s =>
        have hb_sup : b ∈ support 𝔏 :=
          hmem_gs b (List.mem_cons_of_mem a List.mem_cons_self)
        have hb_both := hall_both b hb_sup
        have hmul_b : a * b ∈ support 𝔏 := by
          by_cases hs : s = []
          · subst hs
            simpa [ξ] using hgs_prod_sup
          · have h2 := hpref_gs 2 (by omega) (by
              simp only [List.length_cons]
              have hpos := List.length_pos_of_ne_nil hs
              omega)
            simpa using h2
        have hstep0 := bracketSubmodule_piece_eq_of_mul_mem hg₀ hb_both.1 hmul_b
        have hstep1 := bracketSubmodule_piece_eq_of_mul_mem hg₀ hb_both.2 hmul_b
        have hgb0_le : 𝔏 (a * b) ⊓ ℒ (i + 0) ≤ I := by
          rw [← hstep0.1, bracketSubmodule_le_iff]
          intro x hx y _
          exact hI.bracket_mem_right (hle hx) y
        have hgb1_le : 𝔏 (a * b) ⊓ ℒ (i + 1) ≤ I := by
          rw [← hstep1.1, bracketSubmodule_le_iff]
          intro x hx y _
          exact hI.bracket_mem_right (hle hx) y
        have hgb_le : 𝔏 (a * b) ≤ I := by
          rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) (a * b)]
          rcases eq_zero_or_eq_one i with rfl | rfl
          · simpa using sup_le hgb0_le hgb1_le
          · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [add_zero] at hgb0_le
            rw [h11] at hgb1_le
            exact sup_le hgb1_le hgb0_le
        have hbi_both := hall_both b⁻¹ (IsSymmetricSupport.inv_mem_support ℒ hb_sup)
        have hgb_both := hall_both (a * b) hmul_b
        have hmul_back : (a * b) * b⁻¹ ∈ support 𝔏 := by
          simpa [mul_assoc] using hg₀_sup
        have hback0 := bracketSubmodule_piece_eq_of_mul_mem hgb_both.1 hbi_both.1 hmul_back
        have hback1 := bracketSubmodule_piece_eq_of_mul_mem hgb_both.2 hbi_both.1 hmul_back
        have hg0_le0 : 𝔏 a ⊓ ℒ 0 ≤ I := by
          have heq : bracketSubmodule ℒ (𝔏 (a * b) ⊓ ℒ 0) (𝔏 b⁻¹ ⊓ ℒ 0) = 𝔏 a ⊓ ℒ 0 := by
            simpa [mul_assoc] using hback0.1
          rw [← heq, bracketSubmodule_le_iff]
          intro x hx y _
          exact hI.bracket_mem_right (hgb_le hx.1) y
        have hg0_le1 : 𝔏 a ⊓ ℒ 1 ≤ I := by
          have heq : bracketSubmodule ℒ (𝔏 (a * b) ⊓ ℒ 1) (𝔏 b⁻¹ ⊓ ℒ 0) = 𝔏 a ⊓ ℒ 1 := by
            simpa [mul_assoc] using hback1.1
          rw [← heq, bracketSubmodule_le_iff]
          intro x hx y _
          exact hI.bracket_mem_right (hgb_le hx.1) y
        rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) a]
        exact sup_le hg0_le0 hg0_le1

/-- Dichotomy for nonzero graded ideals when `|Σ_G| > 2` (`\label{casifinal}`): for every
`g ∈ Σ_G`, either `𝔏 g ≤ I` or `𝔏 g⁻¹ ≤ I`. -/
theorem piece_le_or_inv_le_of_encard_gt_two
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥)
    {g : G} (hg : g ∈ support 𝔏) :
    𝔏 g ≤ I ∨ 𝔏 g⁻¹ ≤ I := by
  have hnot_le1 : ¬ I ≤ 𝔏 1 := fun hle1 ↦
    hIne (eq_bot_of_isGradedIdeal_le_one ℒ 𝔏 hZ hone hI hle1)
  have hex_par : ∃ (i₀ : ZMod 2) (g₀ : G), g₀ ∈ idealParitySupport ℒ 𝔏 I i₀ := by
    by_contra hemp
    push Not at hemp
    apply hnot_le1
    rw [eq_one_sup_idealParitySupport hI]
    have h0 : (⨆ h ∈ idealParitySupport ℒ 𝔏 I 0, 𝔏 h ⊓ ℒ 0) = ⊥ := by
      rw [eq_bot_iff]; exact iSup₂_le fun h hh ↦ (hemp 0 h hh).elim
    have h1 : (⨆ h ∈ idealParitySupport ℒ 𝔏 I 1, 𝔏 h ⊓ ℒ 1) = ⊥ := by
      rw [eq_bot_iff]; exact iSup₂_le fun h hh ↦ (hemp 1 h hh).elim
    rw [h0, h1, sup_bot_eq, sup_bot_eq]
    exact sup_le (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)
  rcases hex_par with ⟨i₀, g₀, hg₀_mem⟩
  obtain ⟨hg₀_par, hg₀_ne⟩ := (mem_idealParitySupport_iff ℒ 𝔏).mp hg₀_mem
  have hg₀_sup : g₀ ∈ support 𝔏 := paritySupport_subset_support ℒ 𝔏 i₀ hg₀_par
  have hg₀_le : 𝔏 g₀ ⊓ ℒ i₀ ≤ I := by
    have heq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hg₀_sup hg₀_ne inf_le_right
    exact heq.symm.le.trans inf_le_left
  obtain ⟨_, _, gs, hgs⟩ := hconn g₀ hg₀_sup g hg
  have hprod_sup : gs.prod ∈ support 𝔏 := by
    rcases hgs.2.2.2.2 with hp | hp
    · exact hp ▸ hg
    · exact hp ▸ IsSymmetricSupport.inv_mem_support ℒ hg
  obtain ⟨p, hp⟩ := ideal_propagate_connection hI hgs hprod_sup
  obtain ⟨hprod_par, hprod_le⟩ := hp i₀ hg₀_par hg₀_le
  have hprod_full : 𝔏 gs.prod ≤ I :=
    piece_le_of_piece_parity_le hconn hcard hI hprod_par hprod_le
  rcases hgs.2.2.2.2 with hpeq | hpeq
  · exact Or.inl (hpeq ▸ hprod_full)
  · exact Or.inr (hpeq ▸ hprod_full)

/-- Every nonzero graded ideal contains `𝔏 1` when `|Σ_G| > 2` (`\label{eq1}`). -/
theorem one_le_of_encard_gt_two
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥) :
    𝔏 1 ≤ I := by
  rw [hone, supportOneSubmodule_def]
  refine iSup₂_le fun g hg ↦ ?_
  rcases piece_le_or_inv_le_of_encard_gt_two hZ hone hconn hcard hI hIne hg with hle | hle
  · exact (bracketSubmodule_mono ℒ hle le_rfl).trans (hI.bracketSubmodule_le_left _)
  · exact (bracketSubmodule_mono ℒ le_rfl hle).trans (hI.bracketSubmodule_le_right _)

/-- Disjointness `I ⊓ 𝔏 g' = ⊥` for `g' ∈ Σ_G \ Σ_I` when `|Σ_G| > 2`. -/
theorem inf_piece_eq_bot_of_notMem_idealSupport
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {g' : G} (hg' : g' ∈ support 𝔏 \ idealSupport 𝔏 I) :
    I ⊓ 𝔏 g' = ⊥ := by
  by_contra hne
  apply hg'.2
  refine ⟨hg'.1, ?_⟩
  have hsplit : I ⊓ 𝔏 g' = (I ⊓ 𝔏 g' ⊓ ℒ 0) ⊔ (I ⊓ 𝔏 g' ⊓ ℒ 1) := by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    intro x hx
    rw [← proj_zero_add_proj_one ℒ x]
    exact Submodule.add_mem_sup
      ⟨⟨hI.isGradedSubmodule 0 x hx.1, IsGroupGraded.graded_piece g' 0 x hx.2⟩, proj_mem ℒ 0 x⟩
      ⟨⟨hI.isGradedSubmodule 1 x hx.1, IsGroupGraded.graded_piece g' 1 x hx.2⟩, proj_mem ℒ 1 x⟩
  have hex : ∃ i : ZMod 2, I ⊓ (𝔏 g' ⊓ ℒ i) ≠ ⊥ := by
    by_contra h01
    push Not at h01
    apply hne
    rw [hsplit, inf_assoc, h01 0, inf_assoc, h01 1, sup_idem]
  rcases hex with ⟨i, hi⟩
  have hpg' : g' ∈ paritySupport ℒ 𝔏 i :=
    ⟨hg'.1.1, fun hb ↦ hi (by rw [hb, inf_bot_eq])⟩
  have heq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hg'.1 hi inf_le_right
  exact piece_le_of_piece_parity_le hconn hcard hI hpg' (heq.symm.le.trans inf_le_left)

/-- Decomposition `I = 𝔏 1 ⊔ ⨆ g ∈ Σ_I, 𝔏 g` for any nonzero graded ideal when `|Σ_G| > 2`
(`\label{semeolvida}`). -/
theorem eq_one_sup_idealSupport_of_encard_gt_two
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥) :
    I = 𝔏 1 ⊔ ⨆ g ∈ idealSupport 𝔏 I, 𝔏 g := by
  refine le_antisymm ?_ (sup_le (one_le_of_encard_gt_two hZ hone hconn hcard hI hIne)
    (iSup₂_le fun g hg ↦ hg.2))
  conv_lhs => rw [hI.eq_iSup_pieces]
  refine iSup_le fun g ↦ ?_
  have hle_Ig : (I ⊓ 𝔏 g ⊓ ℒ 0) ⊔ (I ⊓ 𝔏 g ⊓ ℒ 1) ≤ I ⊓ 𝔏 g :=
    sup_le inf_le_left inf_le_left
  refine hle_Ig.trans ?_
  by_cases hg1 : g = 1
  · subst hg1
    exact inf_le_right.trans le_sup_left
  · by_cases hbot : 𝔏 g = ⊥
    · rw [hbot, inf_bot_eq]; exact bot_le
    · have hgsup : g ∈ support 𝔏 := ⟨hg1, hbot⟩
      by_cases hgI : g ∈ idealSupport 𝔏 I
      · exact inf_le_right.trans (le_sup_of_le_right (le_iSup₂_of_le g hgI le_rfl))
      · rw [inf_piece_eq_bot_of_notMem_idealSupport hconn hcard hI ⟨hgsup, hgI⟩]
        exact bot_le

/-! ### Orthogonality of ideal complements (`\label{lemahafa}`, `\label{lemahamuchafa}`) -/

/-- Vanishing of `[𝔏 1, 𝔏 g' ⊓ ℒ i]` for `g' ∈ Σ_G \ Σ_I` when `2 < (support 𝔏).encard`
(`\label{lemahafa}`). -/
theorem bracket_one_notMem_idealSupport_eq_bot
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥)
    {g' : G} (hg' : g' ∈ support 𝔏 \ idealSupport 𝔏 I) (i : ZMod 2) :
    bracketSubmodule ℒ (𝔏 1) (𝔏 g' ⊓ ℒ i) = ⊥ := by
  by_contra hne
  have h1split : 𝔏 1 = (𝔏 1 ⊓ ℒ 0) ⊔ (𝔏 1 ⊓ ℒ 1) :=
    (IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) 1).symm
  have hex : ∃ k : ZMod 2, bracketSubmodule ℒ (𝔏 1 ⊓ ℒ k) (𝔏 g' ⊓ ℒ i) ≠ ⊥ := by
    by_contra h01
    push Not at h01
    apply hne
    rw [h1split, bracketSubmodule_sup_left, h01 0, h01 1, sup_idem]
  rcases hex with ⟨k, hk⟩
  have hle_piece : bracketSubmodule ℒ (𝔏 1 ⊓ ℒ k) (𝔏 g' ⊓ ℒ i) ≤ 𝔏 g' ⊓ ℒ (k + i) := by
    simpa only [one_mul] using bracketSubmodule_piece_le ℒ 𝔏 1 g' k i
  have heq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hg'.1 hk hle_piece
  have h1leI : 𝔏 1 ≤ I := one_le_of_encard_gt_two hZ hone hconn hcard hI hIne
  have hleI : 𝔏 g' ⊓ ℒ (k + i) ≤ I := by
    rw [← heq]
    exact (bracketSubmodule_mono ℒ (inf_le_left.trans h1leI) le_rfl).trans
      (hI.bracketSubmodule_le_left _)
  have hpg' : g' ∈ paritySupport ℒ 𝔏 (k + i) :=
    ⟨hg'.1.1, fun hb ↦ hk (heq.trans hb)⟩
  exact hg'.2 ⟨hg'.1, piece_le_of_piece_parity_le hconn hcard hI hpg' hleI⟩

/-- Closure of `idealComplement 𝔏 I` under `[𝔏 g' ⊓ ℒ i, 𝔏 g'' ⊓ ℒ j]` for `g', g'' ∈ Σ_G \ Σ_I`
when `2 < (support 𝔏).encard` (`\label{lemahafa}`). -/
theorem bracket_notMem_idealSupport_le_complement
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥)
    {g' g'' : G} (hg' : g' ∈ support 𝔏 \ idealSupport 𝔏 I)
    (hg'' : g'' ∈ support 𝔏 \ idealSupport 𝔏 I) (i j : ZMod 2) :
    bracketSubmodule ℒ (𝔏 g' ⊓ ℒ i) (𝔏 g'' ⊓ ℒ j) ≤ idealComplement 𝔏 I := by
  by_cases hne : bracketSubmodule ℒ (𝔏 g' ⊓ ℒ i) (𝔏 g'' ⊓ ℒ j) = ⊥
  · rw [hne]; exact bot_le
  · have hle_piece := bracketSubmodule_piece_le ℒ 𝔏 g' g'' i j
    have hg'_par : g' ∈ paritySupport ℒ 𝔏 i :=
      ⟨hg'.1.1, fun hb ↦ hne (by rw [hb, bracketSubmodule_bot_left])⟩
    have hg''_par : g'' ∈ paritySupport ℒ 𝔏 j :=
      ⟨hg''.1.1, fun hb ↦ hne (by rw [hb, bracketSubmodule_bot_right])⟩
    have hg''_inv_par : g''⁻¹ ∈ paritySupport ℒ 𝔏 j :=
      IsSymmetricSupport.inv_mem_paritySupport hg''_par
    have hne1 : g' * g'' ≠ 1 := by
      intro h1
      have heq_inv : g'' = g'⁻¹ := eq_inv_of_mul_eq_one_right h1
      rcases piece_le_or_inv_le_of_encard_gt_two hZ hone hconn hcard hI hIne hg'.1 with hle | hle
      · exact hg'.2 ⟨hg'.1, hle⟩
      · exact hg''.2 ⟨hg''.1, heq_inv ▸ hle⟩
    have hmul_sup : g' * g'' ∈ support 𝔏 :=
      ⟨hne1, fun hb ↦ hne (le_bot_iff.mp (hle_piece.trans (inf_le_left.trans hb.le)))⟩
    have heq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hmul_sup hne hle_piece
    have hmul_par : g' * g'' ∈ paritySupport ℒ 𝔏 (i + j) :=
      ⟨hne1, fun hb ↦ hne (heq.trans hb)⟩
    have hnot_I : g' * g'' ∉ idealSupport 𝔏 I := by
      intro hmemI
      have hback_sup : (g' * g'') * g''⁻¹ ∈ support 𝔏 := by simpa [mul_assoc] using hg'.1
      obtain ⟨hback_eq, _⟩ := bracketSubmodule_piece_eq_of_mul_mem hmul_par hg''_inv_par hback_sup
      have hij : i + j + j = i := by
        rw [add_assoc]
        rcases eq_zero_or_eq_one j with rfl | rfl
        · simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [h11, add_zero]
      have hg'_leI : 𝔏 g' ⊓ ℒ i ≤ I := by
        have hrew : bracketSubmodule ℒ (𝔏 (g' * g'') ⊓ ℒ (i + j)) (𝔏 g''⁻¹ ⊓ ℒ j) =
            𝔏 g' ⊓ ℒ i := by
          simpa [mul_assoc, hij] using hback_eq
        rw [← hrew, bracketSubmodule_le_iff]
        intro x hx y _
        exact hI.bracket_mem_right (hmemI.2 hx.1) y
      exact hg'.2 ⟨hg'.1, piece_le_of_piece_parity_le hconn hcard hI hg'_par hg'_leI⟩
    exact hle_piece.trans (inf_le_left.trans (le_iSup₂_of_le (g' * g'') ⟨hmul_sup, hnot_I⟩ le_rfl))

/-- Vanishing of `[𝔏 g ⊓ ℒ i, 𝔏 g' ⊓ ℒ j]` for `g ∈ Σ_I` and `g' ∈ Σ_G \ Σ_I` with `g' ≠ g⁻¹`
when `2 < (support 𝔏).encard` (`\label{lemahafa}`). -/
theorem bracket_mem_notMem_idealSupport_eq_bot
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {g g' : G} (hg : g ∈ idealSupport 𝔏 I) (hg' : g' ∈ support 𝔏 \ idealSupport 𝔏 I)
    (hne_inv : g' ≠ g⁻¹) (i j : ZMod 2) :
    bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g' ⊓ ℒ j) = ⊥ := by
  by_contra hne
  have hle_piece := bracketSubmodule_piece_le ℒ 𝔏 g g' i j
  have hne1 : g * g' ≠ 1 := fun h1 ↦ hne_inv (eq_inv_of_mul_eq_one_right h1)
  have hmul_sup : g * g' ∈ support 𝔏 :=
    ⟨hne1, fun hb ↦ hne (le_bot_iff.mp (hle_piece.trans (inf_le_left.trans hb.le)))⟩
  have heq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hmul_sup hne hle_piece
  have hmul_par : g * g' ∈ paritySupport ℒ 𝔏 (i + j) :=
    ⟨hne1, fun hb ↦ hne (heq.trans hb)⟩
  have hmul_leI : 𝔏 (g * g') ⊓ ℒ (i + j) ≤ I := by
    rw [← heq, bracketSubmodule_le_iff]
    intro x hx y _
    exact hI.bracket_mem_right (hg.2 hx.1) y
  have hmul_memI : g * g' ∈ idealSupport 𝔏 I :=
    ⟨hmul_sup, piece_le_of_piece_parity_le hconn hcard hI hmul_par hmul_leI⟩
  have hg_par : g ∈ paritySupport ℒ 𝔏 i :=
    ⟨hg.1.1, fun hb ↦ hne (by rw [hb, bracketSubmodule_bot_left])⟩
  have hgi_par : g⁻¹ ∈ paritySupport ℒ 𝔏 i :=
    IsSymmetricSupport.inv_mem_paritySupport hg_par
  have hback_sup : (g * g') * g⁻¹ ∈ support 𝔏 := by
    simpa [mul_comm g g', mul_assoc] using hg'.1
  obtain ⟨hback_eq, _⟩ := bracketSubmodule_piece_eq_of_mul_mem hmul_par hgi_par hback_sup
  have hij : i + j + i = j := by
    rw [add_right_comm]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zero_add]
  have hg'_par : g' ∈ paritySupport ℒ 𝔏 j :=
    ⟨hg'.1.1, fun hb ↦ hne (by rw [hb, bracketSubmodule_bot_right])⟩
  have hg'_leI : 𝔏 g' ⊓ ℒ j ≤ I := by
    have hrew : bracketSubmodule ℒ (𝔏 (g * g') ⊓ ℒ (i + j)) (𝔏 g⁻¹ ⊓ ℒ i) = 𝔏 g' ⊓ ℒ j := by
      have hg_comm : g * g' * g⁻¹ = g' := by rw [mul_right_comm, mul_inv_cancel, one_mul]
      simpa [hg_comm, hij] using hback_eq
    rw [← hrew, bracketSubmodule_le_iff]
    intro x hx y _
    exact hI.bracket_mem_right (hmul_memI.2 hx.1) y
  exact hg'.2 ⟨hg'.1, piece_le_of_piece_parity_le hconn hcard hI hg'_par hg'_leI⟩

/-- Vanishing of `[𝔏 g, 𝔏 g']` for `g ∈ Σ_I` and `g' ∈ Σ_G \ Σ_I` with `g' ≠ g⁻¹` when
`2 < (support 𝔏).encard`. -/
theorem bracket_piece_mem_notMem_idealSupport_eq_bot
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {g g' : G} (hg : g ∈ idealSupport 𝔏 I) (hg' : g' ∈ support 𝔏 \ idealSupport 𝔏 I)
    (hne_inv : g' ≠ g⁻¹) :
    bracketSubmodule ℒ (𝔏 g) (𝔏 g') = ⊥ := by
  rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g,
    ← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g']
  simp only [bracketSubmodule_sup_left, bracketSubmodule_sup_right,
    bracket_mem_notMem_idealSupport_eq_bot hconn hcard hI hg hg' hne_inv, sup_idem]

/-- Helper step (`\label{valecero}`) for `bracket_mem_inv_notMem_idealSupport_eq_bot`. -/
private lemma bracket_pair_not_self_eq_bot
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥)
    {g : G} (hg : g ∈ idealSupport 𝔏 I) (hgi : g⁻¹ ∈ support 𝔏 \ idealSupport 𝔏 I)
    (i j : ZMod 2) {h : G} (hh : h ∈ support 𝔏) (hneg : h ≠ g) (k : ZMod 2) :
    bracketSubmodule ℒ (bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g⁻¹ ⊓ ℒ j)) (𝔏 h ⊓ ℒ k) = ⊥ := by
  have hB_le1 : bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g⁻¹ ⊓ ℒ j) ≤ 𝔏 1 :=
    (bracketSubmodule_piece_le ℒ 𝔏 g g⁻¹ i j).trans (by rw [mul_inv_cancel]; exact inf_le_left)
  by_cases hhI : h ∈ idealSupport 𝔏 I
  · rw [eq_bot_iff]
    refine (bracketSubmodule_jacobi_right_le ℒ (isGradedSubmodule_piece g i)
      (isGradedSubmodule_piece g⁻¹ j) (𝔏 h ⊓ ℒ k)).trans (sup_le ?_ ?_)
    · have hgi_ne : g⁻¹ ≠ h⁻¹ := fun heq ↦ hneg (inv_injective heq).symm
      rw [bracketSubmodule_comm ℒ (isGradedSubmodule_piece g⁻¹ j) (isGradedSubmodule_piece h k),
        bracket_mem_notMem_idealSupport_eq_bot hconn hcard hI hhI hgi hgi_ne,
        bracketSubmodule_bot_right]
    · by_cases hgh_bot : bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 h ⊓ ℒ k) = ⊥
      · rw [hgh_bot, bracketSubmodule_bot_right]
      · have hle_gh := bracketSubmodule_piece_le ℒ 𝔏 g h i k
        have hgh_ne1 : g * h ≠ 1 := fun h1 ↦ hgi.2 (eq_inv_of_mul_eq_one_right h1 ▸ hhI)
        have hgh_sup : g * h ∈ support 𝔏 :=
          ⟨hgh_ne1, fun hb ↦ hgh_bot (le_bot_iff.mp (hle_gh.trans (inf_le_left.trans hb.le)))⟩
        have hgh_eq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hgh_sup hgh_bot hle_gh
        have hgh_par : g * h ∈ paritySupport ℒ 𝔏 (i + k) :=
          ⟨hgh_ne1, fun hb ↦ hgh_bot (hgh_eq.trans hb)⟩
        have hgh_leI : 𝔏 (g * h) ⊓ ℒ (i + k) ≤ I := by
          rw [← hgh_eq, bracketSubmodule_le_iff]
          intro x hx y _
          exact hI.bracket_mem_right (hg.2 hx.1) y
        have hghI : g * h ∈ idealSupport 𝔏 I :=
          ⟨hgh_sup, piece_le_of_piece_parity_le hconn hcard hI hgh_par hgh_leI⟩
        have hne_inv2 : g⁻¹ ≠ (g * h)⁻¹ := fun heq ↦
          hh.1 (mul_left_cancel ((inv_injective heq).symm.trans (mul_one g).symm))
        rw [hgh_eq, bracketSubmodule_comm ℒ (isGradedSubmodule_piece g⁻¹ j)
          (isGradedSubmodule_piece (g * h) (i + k)),
          bracket_mem_notMem_idealSupport_eq_bot hconn hcard hI hghI hgi hne_inv2]
  · rw [eq_bot_iff]
    exact (bracketSubmodule_mono ℒ hB_le1 le_rfl).trans
      (bracket_one_notMem_idealSupport_eq_bot hZ hone hconn hcard hI hIne ⟨hh, hhI⟩ k).le

/-- Vanishing of `[𝔏 g ⊓ ℒ i, 𝔏 g⁻¹ ⊓ ℒ j]` when `g ∈ Σ_I`, `g⁻¹ ∈ Σ_G \ Σ_I`, and
`2 < (support 𝔏).encard` (`\label{lemahamuchafa}`). -/
theorem bracket_mem_inv_notMem_idealSupport_eq_bot
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥)
    {g : G} (hg : g ∈ idealSupport 𝔏 I) (hgi : g⁻¹ ∈ support 𝔏 \ idealSupport 𝔏 I)
    (i j : ZMod 2) :
    bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g⁻¹ ⊓ ℒ j) = ⊥ := by
  let B := bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g⁻¹ ⊓ ℒ j)
  have hB_grad : Superalgebra.IsGradedSubmodule ℒ B :=
    isGradedSubmodule_bracketSubmodule ℒ
      (isGradedSubmodule_piece g i) (isGradedSubmodule_piece g⁻¹ j)
  have hvalecero : ∀ h ∈ support 𝔏, h ≠ g → ∀ k : ZMod 2,
      bracketSubmodule ℒ B (𝔏 h ⊓ ℒ k) = ⊥ :=
    fun h hh hneg k ↦ bracket_pair_not_self_eq_bot hZ hone hconn hcard hI hIne hg hgi i j hh hneg k
  by_contra hB_ne
  have hex_hk : ∃ h ∈ support 𝔏, ∃ k : ZMod 2, bracketSubmodule ℒ B (𝔏 h ⊓ ℒ k) ≠ ⊥ := by
    by_contra hall0
    push Not at hall0
    have hBg : ∀ h ∈ support 𝔏, bracketSubmodule ℒ B (𝔏 h) = ⊥ := fun h hh ↦ by
      rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) h, bracketSubmodule_sup_right,
        hall0 h hh 0, hall0 h hh 1, sup_idem]
    have hB1 : bracketSubmodule ℒ B (𝔏 1) = ⊥ := by
      rw [eq_bot_iff, hone, supportOneSubmodule_def, bracketSubmodule_iSup_right]
      refine iSup_le fun h ↦ ?_
      rw [bracketSubmodule_iSup_right]
      refine iSup_le fun hh ↦ ?_
      refine (bracketSubmodule_jacobi_le ℒ hB_grad (IsGroupGraded.graded_piece h)
        (𝔏 h⁻¹)).trans (sup_le ?_ ?_)
      · rw [hBg h hh, bracketSubmodule_bot_left]
      · rw [hBg h⁻¹ (IsSymmetricSupport.inv_mem_support ℒ hh), bracketSubmodule_bot_right]
    obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB_ne
    apply hb0
    have hbZ : b ∈ LieSuperalgebra.centerSubmodule ℒ := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      have hker : (⨆ m : G, 𝔏 m) ≤ LinearMap.ker (LieSuperalgebra.bracket ℒ b) := by
        refine iSup_le fun m z hz ↦ ?_
        change LieSuperalgebra.bracket ℒ b z = 0
        by_cases hm1 : m = 1
        · subst hm1
          exact (Submodule.mem_bot K).mp (hB1 ▸ bracket_mem_bracketSubmodule ℒ hbB hz)
        · by_cases hmbot : 𝔏 m = ⊥
          · rw [hmbot] at hz
            rw [(Submodule.mem_bot K).mp hz, map_zero]
          · exact (Submodule.mem_bot K).mp (hBg m ⟨hm1, hmbot⟩ ▸
              bracket_mem_bracketSubmodule ℒ hbB hz)
      have htop := DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)
      exact hker (htop ▸ trivial)
    exact (Submodule.mem_bot K).mp (hZ ▸ hbZ)
  rcases hex_hk with ⟨h₀, hh₀, k, hBk_ne⟩
  have hh₀_eq : g = h₀ := by
    by_contra hne_g
    exact hBk_ne (hvalecero h₀ hh₀ (Ne.symm hne_g) k)
  subst hh₀_eq
  have hBk_le : bracketSubmodule ℒ B (𝔏 g ⊓ ℒ k) ≤ 𝔏 g ⊓ ℒ (i + j + k) := by
    refine (bracketSubmodule_mono ℒ (bracketSubmodule_piece_le ℒ 𝔏 g g⁻¹ i j) le_rfl).trans ?_
    simpa only [mul_inv_cancel, one_mul] using bracketSubmodule_piece_le ℒ 𝔏 1 g (i + j) k
  have hBk_eq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hg.1 hBk_ne hBk_le
  let t := i + j + k
  have hgt_par : g ∈ paritySupport ℒ 𝔏 t := ⟨hg.1.1, fun hb ↦ hBk_ne (hBk_eq.trans hb)⟩
  have hprizero : ∀ l ∈ support 𝔏, ∀ s : ZMod 2,
      bracketSubmodule ℒ (bracketSubmodule ℒ B (𝔏 l ⊓ ℒ s)) (𝔏 g ⊓ ℒ k) = ⊥ := by
    intro l hl s
    by_cases hlg : l = g
    · subst hlg
      by_contra hne_gg
      have hle1 : bracketSubmodule ℒ B (𝔏 l ⊓ ℒ s) ≤ 𝔏 l ⊓ ℒ (i + j + s) := by
        refine (bracketSubmodule_mono ℒ (bracketSubmodule_piece_le ℒ 𝔏 l l⁻¹ i j) le_rfl).trans ?_
        simpa only [mul_inv_cancel, one_mul] using bracketSubmodule_piece_le ℒ 𝔏 1 l (i + j) s
      have hle2 : bracketSubmodule ℒ (bracketSubmodule ℒ B (𝔏 l ⊓ ℒ s)) (𝔏 l ⊓ ℒ k) ≤
          𝔏 (l * l) ⊓ ℒ (i + j + s + k) :=
        (bracketSubmodule_mono ℒ hle1 le_rfl).trans (bracketSubmodule_piece_le ℒ 𝔏 l l _ k)
      have hll_ne1 : l * l ≠ 1 := fun h1 ↦ hgi.2 (eq_inv_of_mul_eq_one_right h1 ▸ hg)
      have hll_sup : l * l ∈ support 𝔏 :=
        ⟨hll_ne1, fun hb ↦ hne_gg (le_bot_iff.mp (hle2.trans (inf_le_left.trans hb.le)))⟩
      have hll_eq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hll_sup hne_gg hle2
      have hll_par : l * l ∈ paritySupport ℒ 𝔏 (i + j + s + k) :=
        ⟨hll_ne1, fun hb ↦ hne_gg (hll_eq.trans hb)⟩
      have hll_leI : 𝔏 (l * l) ⊓ ℒ (i + j + s + k) ≤ I := by
        rw [← hll_eq]
        exact (bracketSubmodule_mono ℒ le_rfl (inf_le_left.trans hg.2)).trans
          (hI.bracketSubmodule_le_right _)
      have hllI : l * l ∈ idealSupport 𝔏 I :=
        ⟨hll_sup, piece_le_of_piece_parity_le hconn hcard hI hll_par hll_leI⟩
      have hgi_ne_ll : l⁻¹ ≠ (l * l)⁻¹ := fun heq ↦
        hl.1 (mul_left_cancel ((inv_injective heq).symm.trans (mul_one l).symm))
      have hgi_par : l⁻¹ ∈ paritySupport ℒ 𝔏 j :=
        ⟨hgi.1.1, fun hb ↦ hB_ne (by
          change bracketSubmodule ℒ (𝔏 l ⊓ ℒ i) (𝔏 l⁻¹ ⊓ ℒ j) = ⊥
          rw [hb, bracketSubmodule_bot_right])⟩
      have hmul_back : (l * l) * l⁻¹ ∈ support 𝔏 := by simpa [mul_assoc] using hg.1
      exact IsSupportMultiplicative.bracket_ne_bot hll_par hgi_par hmul_back
        (bracket_mem_notMem_idealSupport_eq_bot hconn hcard hI hllI hgi hgi_ne_ll _ _)
    · rw [hvalecero l hl hlg s, bracketSubmodule_bot_left]
  have hmuuu : ∀ l ∈ support 𝔏, l ≠ g⁻¹ → ∀ s : ZMod 2,
      bracketSubmodule ℒ (bracketSubmodule ℒ (𝔏 g ⊓ ℒ k) (𝔏 l ⊓ ℒ s)) B = ⊥ := by
    intro l hl hne_gi s
    have hgl_ne1 : g * l ≠ 1 := fun h1 ↦ hne_gi (eq_inv_of_mul_eq_one_right h1)
    by_cases hgl_bot : 𝔏 (g * l) ⊓ ℒ (k + s) = ⊥
    · rw [eq_bot_iff]
      refine (bracketSubmodule_mono ℒ (bracketSubmodule_piece_le ℒ 𝔏 g l k s) le_rfl).trans ?_
      rw [hgl_bot, bracketSubmodule_bot_left]
    · have hgl_sup : g * l ∈ support 𝔏 :=
        ⟨hgl_ne1, fun hb ↦ hgl_bot (by rw [hb, bot_inf_eq])⟩
      have hgl_ne_g : g * l ≠ g := fun heq ↦
        hl.1 (mul_left_cancel (heq.trans (mul_one g).symm))
      rw [eq_bot_iff]
      refine (bracketSubmodule_mono ℒ (bracketSubmodule_piece_le ℒ 𝔏 g l k s) le_rfl).trans ?_
      rw [bracketSubmodule_comm ℒ (isGradedSubmodule_piece (g * l) (k + s)) hB_grad,
        hvalecero (g * l) hgl_sup hgl_ne_g (k + s)]
  have hcasi : ∀ l ∈ support 𝔏, l ≠ g⁻¹ → ∀ s : ZMod 2,
      bracketSubmodule ℒ (𝔏 g ⊓ ℒ t) (𝔏 l ⊓ ℒ s) = ⊥ := by
    intro l hl hne_gi s
    rw [eq_bot_iff, ← hBk_eq]
    refine (bracketSubmodule_jacobi_right_le ℒ hB_grad (isGradedSubmodule_piece g k)
      (𝔏 l ⊓ ℒ s)).trans (sup_le ?_ ?_)
    · rw [bracketSubmodule_comm ℒ hB_grad (isGradedSubmodule_bracketSubmodule ℒ
        (isGradedSubmodule_piece g k) (isGradedSubmodule_piece l s)), hmuuu l hl hne_gi s]
    · rw [bracketSubmodule_comm ℒ (isGradedSubmodule_piece g k)
        (isGradedSubmodule_bracketSubmodule ℒ hB_grad (isGradedSubmodule_piece l s)),
        hprizero l hl s]
  obtain ⟨h₁, hh₁_sup, hh₁_ne_g, hh₁_ne_gi⟩ := exists_mem_support_ne_self_ne_inv hcard g
  obtain ⟨_, _, gs, hne_gs, hmem_gs, hhead_gs, hpref_gs, hprod_gs⟩ := hconn g hg.1 h₁ hh₁_sup
  cases gs with
  | nil => exact absurd rfl hne_gs
  | cons a rest =>
    have ha : a = g := by simpa using hhead_gs
    subst ha
    cases rest with
    | nil =>
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod_gs
      rcases hprod_gs with hp | hp
      · exact hh₁_ne_g hp.symm
      · exact hh₁_ne_gi (inv_injective (by rw [inv_inv]; exact hp.symm))
    | cons g₂ tail =>
      have hg₂_sup : g₂ ∈ support 𝔏 :=
        hmem_gs g₂ (List.mem_cons_of_mem a List.mem_cons_self)
      have hmul_g₂ : a * g₂ ∈ support 𝔏 := by
        by_cases htail : tail = []
        · subst htail
          simp only [List.prod_cons, List.prod_nil, mul_one] at hprod_gs
          rcases hprod_gs with hp | hp
          · exact hp ▸ hh₁_sup
          · exact hp ▸ IsSymmetricSupport.inv_mem_support ℒ hh₁_sup
        · have h2 := hpref_gs 2 (by omega) (by
            simp only [List.length_cons]
            have hpos := List.length_pos_of_ne_nil htail
            omega)
          simpa using h2
      have hg₂_ne_gi : g₂ ≠ a⁻¹ := fun heq ↦ hmul_g₂.1 (by rw [heq, mul_inv_cancel])
      obtain ⟨p, hp⟩ := exists_mem_paritySupport_of_mem_support (ℒ := ℒ) hg₂_sup
      exact IsSupportMultiplicative.bracket_ne_bot hgt_par hp hmul_g₂
        (hcasi g₂ hg₂_sup hg₂_ne_gi p)

/-- If both `g ∈ Σ_I` and `g⁻¹ ∈ Σ_I` for some `g ∈ Σ_G` when `2 < (support 𝔏).encard`, then
`I = ⊤` (`\label{lema_util}`). -/
theorem eq_top_of_mem_and_inv_mem_idealSupport
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {g : G} (hg : g ∈ idealSupport 𝔏 I) (hgi : g⁻¹ ∈ idealSupport 𝔏 I) :
    I = ⊤ := by
  have hIne : I ≠ ⊥ := fun hb ↦ hg.1.2 (le_bot_iff.mp (hb ▸ hg.2))
  have hall_sup : ∀ g' ∈ support 𝔏, 𝔏 g' ≤ I := by
    intro g' hg'
    have hinv : ∀ x ∈ support 𝔏, x⁻¹ ∈ support 𝔏 :=
      fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx
    obtain ⟨_, _, gs, hne_gs, hmem_gs, hhead_gs, hpref_gs, hprod_gs⟩ := hconn g' hg' g hg.1
    let ξ := gs.prod
    have hξ_I : ξ ∈ idealSupport 𝔏 I := by
      dsimp only [ξ]
      rcases hprod_gs with hp | hp
      · rw [hp]; exact hg
      · rw [hp]; exact hgi
    let rev := ξ :: gs.tail.reverse.map (·⁻¹)
    have hrev_conn : IsConnectionSeq (support 𝔏) ξ g' rev ∧ rev.prod = g' := by
      have hlen_pos : 1 ≤ gs.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne_gs)
      have hprod_eq : rev.prod = g' := by
        have hlen_rev : rev.length = gs.length := by
          cases gs with
          | nil => exact absurd rfl hne_gs
          | cons a t => simp [rev]
        have htake := take_tail_reverse_inv_eq gs hlen_pos le_rfl
        rw [← List.take_length (l := rev), hlen_rev]
        dsimp only [rev, ξ]
        rw [htake]
        cases gs with
        | nil => exact absurd rfl hne_gs
        | cons a t =>
          have ha : a = g' := by simpa using hhead_gs
          subst ha
          simp
      refine ⟨⟨List.cons_ne_nil _ _, ?_, rfl, ?_, Or.inl hprod_eq⟩, hprod_eq⟩
      · intro x hx
        simp only [rev, List.mem_cons, List.mem_map, List.mem_reverse] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact hξ_I.1
        · exact hinv y (hmem_gs y (List.mem_of_mem_tail hy))
      · intro k hk1 hklen
        have hglen : k ≤ gs.length := by
          cases gs with
          | nil => exact absurd rfl hne_gs
          | cons a t =>
            simp only [rev, List.length_cons, List.length_map, List.length_reverse,
              List.length_tail] at hklen ⊢
            omega
        have htake := take_tail_reverse_inv_eq gs hk1 hglen
        dsimp only [rev, ξ]
        rw [htake]
        by_cases hk1' : k = 1
        · subst hk1'
          simpa using hξ_I.1
        · exact hpref_gs (gs.length + 1 - k) (by omega) (by omega)
    obtain ⟨i₀, hi₀⟩ := exists_mem_paritySupport_of_mem_support (ℒ := ℒ) hξ_I.1
    obtain ⟨p, hp⟩ := ideal_propagate_connection (ℒ := ℒ) hI hrev_conn.1 (hrev_conn.2 ▸ hg')
    obtain ⟨hprod_par, hprod_le⟩ := hp i₀ hi₀ (inf_le_left.trans hξ_I.2)
    rw [hrev_conn.2] at hprod_par hprod_le
    exact piece_le_of_piece_parity_le hconn hcard hI hprod_par hprod_le
  rw [eq_top_iff,
    ← DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)]
  refine iSup_le fun h ↦ ?_
  by_cases hh1 : h = 1
  · subst hh1
    exact one_le_of_encard_gt_two hZ hone hconn hcard hI hIne
  · by_cases hbot : 𝔏 h = ⊥
    · rw [hbot]; exact bot_le
    · exact hall_sup h ⟨hh1, hbot⟩

/-- When `Σ_I ≠ Σ_G` for a nonzero graded ideal `I` under `|Σ_G| > 2`, the complementary
subspace `J = idealComplement 𝔏 I` is a nonzero graded ideal of `(L, ℒ, 𝔏)` satisfying
`I ⊔ J = ⊤`, `Disjoint I J`, `[I, J] = ⊥`, and `𝔏 1 = ⊥` (`\label{J}`, `\label{summands}`,
`\label{dosober}`). -/
private lemma idealComplement_properties
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥)
    (hItop : I ≠ ⊤) :
    let J := idealComplement 𝔏 I
    J ≠ ⊥ ∧ IsGradedIdeal ℒ 𝔏 J ∧ I ⊔ J = ⊤ ∧ Disjoint I J ∧
      bracketSubmodule ℒ I J = ⊥ ∧ 𝔏 1 = ⊥ := by
  intro J
  have hex_out : ∃ h ∈ support 𝔏, h ∉ idealSupport 𝔏 I := by
    by_contra hall_in
    push Not at hall_in
    apply hItop
    rw [eq_top_iff,
      ← DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)]
    refine iSup_le fun m ↦ ?_
    by_cases hm1 : m = 1
    · subst hm1
      exact one_le_of_encard_gt_two hZ hone hconn hcard hI hIne
    · by_cases hmbot : 𝔏 m = ⊥
      · rw [hmbot]; exact bot_le
      · exact (hall_in m ⟨hm1, hmbot⟩).2
  have hJne : J ≠ ⊥ := by
    rcases hex_out with ⟨h, hh_sup, hh_not⟩
    intro hbot
    have hh_mem : h ∈ support 𝔏 \ idealSupport 𝔏 I := ⟨hh_sup, hh_not⟩
    exact hh_sup.2 (le_bot_iff.mp ((le_iSup₂_of_le h hh_mem le_rfl).trans hbot.le))
  have hinv_out : ∀ g ∈ idealSupport 𝔏 I, g⁻¹ ∈ support 𝔏 \ idealSupport 𝔏 I := fun g hg ↦
    ⟨IsSymmetricSupport.inv_mem_support ℒ hg.1,
      fun hgi ↦ hItop (eq_top_of_mem_and_inv_mem_idealSupport hZ hone hconn hcard hI hg hgi)⟩
  have hinv_in : ∀ h ∈ support 𝔏 \ idealSupport 𝔏 I, h⁻¹ ∈ idealSupport 𝔏 I := fun h hh ↦ by
    rcases piece_le_or_inv_le_of_encard_gt_two hZ hone hconn hcard hI hIne hh.1 with h1 | h2
    · exact absurd ⟨hh.1, h1⟩ hh.2
    · exact ⟨IsSymmetricSupport.inv_mem_support ℒ hh.1, h2⟩
  have hone_bot : 𝔏 1 = ⊥ := by
    rw [hone, supportOneSubmodule_def, eq_bot_iff]
    refine iSup₂_le fun g hg ↦ ?_
    have hbr_piece : ∀ g₀ ∈ idealSupport 𝔏 I, bracketSubmodule ℒ (𝔏 g₀) (𝔏 g₀⁻¹) = ⊥ := by
      intro g₀ hg₀
      rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g₀,
        ← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g₀⁻¹]
      simp only [bracketSubmodule_sup_left, bracketSubmodule_sup_right,
        bracket_mem_inv_notMem_idealSupport_eq_bot hZ hone hconn hcard hI hIne hg₀
          (hinv_out g₀ hg₀), sup_idem]
    by_cases hgI : g ∈ idealSupport 𝔏 I
    · rw [hbr_piece g hgI]
    · have hgiI : g⁻¹ ∈ idealSupport 𝔏 I := hinv_in g ⟨hg, hgI⟩
      rw [bracketSubmodule_comm ℒ (IsGroupGraded.graded_piece g) (IsGroupGraded.graded_piece g⁻¹)]
      simpa using (hbr_piece g⁻¹ hgiI).le
  have hJ_Z : Superalgebra.IsGradedSubmodule ℒ J := by
    intro i
    change J ≤ J.comap (proj ℒ i)
    refine iSup₂_le fun g' hg' x hx ↦ ?_
    change proj ℒ i x ∈ J
    exact Submodule.mem_iSup_of_mem g' <| Submodule.mem_iSup_of_mem hg' <|
      IsGroupGraded.graded_piece g' i x hx
  have hJ_G : DirectSum.SetLike.IsHomogeneous 𝔏 J := by
    intro k x hx
    let homK : Submodule K L :=
      { carrier := {z : L | (DirectSum.decompose 𝔏 z k : L) ∈ J}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by simpa [DirectSum.decompose_add] using add_mem ha hb
        smul_mem' := fun r z hz ↦ by
          change (DirectSum.decompose 𝔏 (r • z) k : L) ∈ J
          rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
          exact Submodule.smul_mem _ r hz }
    have hle : J ≤ homK := by
      refine iSup₂_le fun g' hg' z hz ↦ ?_
      change (DirectSum.decompose 𝔏 z k : L) ∈ J
      by_cases hgk : g' = k
      · subst hgk
        rw [DirectSum.decompose_of_mem_same 𝔏 hz]
        exact Submodule.mem_iSup_of_mem g' <| Submodule.mem_iSup_of_mem hg' hz
      · rw [DirectSum.decompose_of_mem_ne 𝔏 hz hgk]
        exact zero_mem _
    exact hle hx
  have hIJ_bot : bracketSubmodule ℒ I J = ⊥ := by
    rw [eq_one_sup_idealSupport_of_encard_gt_two hZ hone hconn hcard hI hIne, hone_bot,
      bot_sup_eq, eq_bot_iff, bracketSubmodule_iSup_left]
    refine iSup_le fun g ↦ ?_
    rw [bracketSubmodule_iSup_left]
    refine iSup_le fun hg ↦ ?_
    dsimp only [J]
    rw [idealComplement_def, bracketSubmodule_iSup_right]
    refine iSup_le fun g' ↦ ?_
    rw [bracketSubmodule_iSup_right]
    refine iSup_le fun hg' ↦ ?_
    by_cases hginv : g' = g⁻¹
    · subst hginv
      rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g,
        ← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g⁻¹]
      simp only [bracketSubmodule_sup_left, bracketSubmodule_sup_right,
        bracket_mem_inv_notMem_idealSupport_eq_bot hZ hone hconn hcard hI hIne hg hg', sup_idem,
        le_rfl]
    · rw [bracket_piece_mem_notMem_idealSupport_eq_bot hconn hcard hI hg hg' hginv]
  have hJ_ideal : IsGradedIdeal ℒ 𝔏 J := by
    refine isGradedIdeal_of_bracketSubmodule_grading_le (ℒ := ℒ) (𝔏 := 𝔏) hJ_G hJ_Z fun k ↦ ?_
    by_cases hk1 : k = 1
    · subst hk1; rw [hone_bot, bracketSubmodule_bot_right]; exact bot_le
    · by_cases hkbot : 𝔏 k = ⊥
      · rw [hkbot, bracketSubmodule_bot_right]; exact bot_le
      · have hksup : k ∈ support 𝔏 := ⟨hk1, hkbot⟩
        by_cases hkI : k ∈ idealSupport 𝔏 I
        · have hcomm_JI : bracketSubmodule ℒ J (𝔏 k) ≤ bracketSubmodule ℒ J I :=
            bracketSubmodule_mono ℒ le_rfl hkI.2
          rw [bracketSubmodule_comm ℒ hJ_Z hI.isGradedSubmodule, hIJ_bot] at hcomm_JI
          exact hcomm_JI.trans bot_le
        · dsimp only [J]
          rw [idealComplement_def, bracketSubmodule_iSup_left]
          refine iSup_le fun g' ↦ ?_
          rw [bracketSubmodule_iSup_left]
          refine iSup_le fun hg' ↦ ?_
          rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g',
            ← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) k,
            bracketSubmodule_sup_left, bracketSubmodule_sup_right, bracketSubmodule_sup_right]
          exact sup_le
            (sup_le (bracket_notMem_idealSupport_le_complement hZ hone hconn hcard hI hIne
                hg' ⟨hksup, hkI⟩ 0 0)
              (bracket_notMem_idealSupport_le_complement hZ hone hconn hcard hI hIne
                hg' ⟨hksup, hkI⟩ 0 1))
            (sup_le (bracket_notMem_idealSupport_le_complement hZ hone hconn hcard hI hIne
                hg' ⟨hksup, hkI⟩ 1 0)
              (bracket_notMem_idealSupport_le_complement hZ hone hconn hcard hI hIne
                hg' ⟨hksup, hkI⟩ 1 1))
  have hsup_top : I ⊔ J = ⊤ := by
    rw [eq_top_iff,
      ← DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)]
    refine iSup_le fun k ↦ ?_
    by_cases hk1 : k = 1
    · subst hk1; rw [hone_bot]; exact bot_le
    · by_cases hkbot : 𝔏 k = ⊥
      · rw [hkbot]; exact bot_le
      · have hksup : k ∈ support 𝔏 := ⟨hk1, hkbot⟩
        by_cases hkI : k ∈ idealSupport 𝔏 I
        · exact hkI.2.trans le_sup_left
        · have hk_out : k ∈ support 𝔏 \ idealSupport 𝔏 I := ⟨hksup, hkI⟩
          have hk_le_J : 𝔏 k ≤ J := by
            dsimp only [J]
            rw [idealComplement_def]
            exact le_iSup₂_of_le k hk_out le_rfl
          exact hk_le_J.trans le_sup_right
  have hdisj : Disjoint I J := by
    rw [Submodule.disjoint_def]
    intro x hxI hxJ
    have hxZ : x ∈ LieSuperalgebra.centerSubmodule ℒ := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      have hy : y ∈ I ⊔ J := hsup_top ▸ trivial
      rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
      rw [map_add]
      have hJI_bot : bracketSubmodule ℒ J I = ⊥ := by
        rw [bracketSubmodule_comm ℒ hJ_Z hI.isGradedSubmodule, hIJ_bot]
      have h1 : LieSuperalgebra.bracket ℒ x a = 0 :=
        (Submodule.mem_bot K).mp (hJI_bot ▸ bracket_mem_bracketSubmodule ℒ hxJ ha)
      have h2 : LieSuperalgebra.bracket ℒ x b = 0 :=
        (Submodule.mem_bot K).mp (hIJ_bot ▸ bracket_mem_bracketSubmodule ℒ hxI hb)
      rw [h1, h2, add_zero]
    exact (Submodule.mem_bot K).mp (hZ ▸ hxZ)
  exact ⟨hJne, hJ_ideal, hsup_top, hdisj, hIJ_bot, hone_bot⟩

/-- Connectedness of `idealSupport 𝔏 I` inside itself when `L = I ⊕ J` with `I ≠ ⊥`, `I ≠ ⊤`,
and `2 < (support 𝔏).encard` (`\label{lema4I}`). -/
theorem isConnected_idealSupport_of_ne_top
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hItop : I ≠ ⊤)
    {g g₀ : G} (hg_I : g ∈ idealSupport 𝔏 I) (hg₀_I : g₀ ∈ idealSupport 𝔏 I) :
    ∃ gs : List G, IsConnectionSeq (idealSupport 𝔏 I) g g₀ gs ∧ gs.prod = g₀ := by
  have hinv : ∀ x ∈ support 𝔏, x⁻¹ ∈ support 𝔏 :=
    fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx
  obtain ⟨_, _, gs, hne_gs, hmem_gs, hhead_gs, hpref_gs, hprod_gs⟩ :=
    hconn g hg_I.1 g₀ hg₀_I.1
  have hprod_sup : gs.prod ∈ support 𝔏 := by
    rcases hprod_gs with hp | hp
    · exact hp ▸ hg₀_I.1
    · exact hp ▸ hinv g₀ hg₀_I.1
  have hall_step : ∀ k : ℕ, 1 ≤ k → k ≤ gs.length →
      (gs.take k).prod ∈ idealSupport 𝔏 I ∧
        (∀ h : k - 1 < gs.length, gs[k - 1]'h ∈ idealSupport 𝔏 I) := by
    intro k hk1 hklen
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        cases gs with
        | nil => exact absurd rfl hne_gs
        | cons a t =>
          have ha : a = g := by simpa using hhead_gs
          subst ha
          exact ⟨by simpa using hg_I, fun _ ↦ hg_I⟩
      · obtain ⟨hm_in, _⟩ := ih (by omega) (by omega)
        have htake_succ : (gs.take (m + 1)).prod = (gs.take m).prod * gs[m] := by
          rw [List.take_succ_eq_append_getElem (by omega), List.prod_append,
            List.prod_singleton]
        have hgm_sup : gs[m] ∈ support 𝔏 := hmem_gs gs[m] (List.getElem_mem _)
        have hnext_sup : (gs.take (m + 1)).prod ∈ support 𝔏 := by
          by_cases hmeq : m + 1 = gs.length
          · rw [hmeq, List.take_length]; exact hprod_sup
          · exact hpref_gs (m + 1) (by omega) (by omega)
        rw [htake_succ] at hnext_sup ⊢
        obtain ⟨ix, hix⟩ := exists_mem_paritySupport_of_mem_support (ℒ := ℒ) hm_in.1
        obtain ⟨iy, hiy⟩ := exists_mem_paritySupport_of_mem_support (ℒ := ℒ) hgm_sup
        obtain ⟨heq, hxy_par⟩ := bracketSubmodule_piece_eq_of_mul_mem hix hiy hnext_sup
        have hxy_le : 𝔏 ((gs.take m).prod * gs[m]) ⊓ ℒ (ix + iy) ≤ I := by
          rw [← heq, bracketSubmodule_le_iff]
          intro u hu v _
          exact hI.bracket_mem_right (hm_in.2 hu.1) v
        have hnext_I : (gs.take m).prod * gs[m] ∈ idealSupport 𝔏 I :=
          ⟨hnext_sup, piece_le_of_piece_parity_le hconn hcard hI hxy_par hxy_le⟩
        have hgm_I : gs[m] ∈ idealSupport 𝔏 I := by
          by_contra hnot_gm
          have hne_inv : gs[m] ≠ ((gs.take m).prod)⁻¹ :=
            fun heq_inv ↦ hnext_sup.1 (by rw [heq_inv, mul_inv_cancel])
          exact IsSupportMultiplicative.bracket_ne_bot hix hiy hnext_sup
            (bracket_mem_notMem_idealSupport_eq_bot hconn hcard hI hm_in ⟨hgm_sup, hnot_gm⟩
              hne_inv ix iy)
        exact ⟨hnext_I, fun _ ↦ hgm_I⟩
  have hlen_pos : 1 ≤ gs.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne_gs)
  have hprod_in_I : gs.prod ∈ idealSupport 𝔏 I := by
    simpa [List.take_length] using (hall_step gs.length hlen_pos le_rfl).1
  have hprod_eq_g₀ : gs.prod = g₀ := by
    rcases hprod_gs with hp | hp
    · exact hp
    · exfalso
      exact hItop (eq_top_of_mem_and_inv_mem_idealSupport hZ hone hconn hcard hI hg₀_I
        (hp ▸ hprod_in_I))
  refine ⟨gs, ⟨hne_gs, ?_, hhead_gs, ?_, Or.inl hprod_eq_g₀⟩, hprod_eq_g₀⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hstep := (hall_step (i + 1) (by omega) (by omega)).2
    simpa using hstep hi
  · intro k hk1 hklen
    exact (hall_step k hk1 hklen.le).1

/-- Helper for `isGrSimple_or_eq_sup_grSimple_of_encard_gt_two`: when `L = I ⊕ J` as in
`idealComplement_properties`, `I` is gr-simple as a group-graded Lie superalgebra. -/
private lemma isGrSimple_subalgebra_of_split
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard)
    {I J : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIne : I ≠ ⊥) (hItop : I ≠ ⊤)
    (hsup : I ⊔ J = ⊤) (hIJ_bot : bracketSubmodule ℒ I J = ⊥)
    (hone_bot : 𝔏 1 = ⊥)
    (hI_eq : I = ⨆ g ∈ idealSupport 𝔏 I, 𝔏 g) :
    let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
    let _ := decompositionSubGroupGrading 𝔏 hI.isHomogeneous
    let hbr : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
      fun _ hx y _ ↦ hI.bracket_mem_right hx y
    let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
    IsGrSimple (Superalgebra.subGrading ℒ I) (subGroupGrading 𝔏 I) := by
  let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
  let _ := decompositionSubGroupGrading 𝔏 hI.isHomogeneous
  let hbr : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
    fun _ hx y _ ↦ hI.bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
  have hZI : LieSuperalgebra.centerSubmodule (Superalgebra.subGrading ℒ I) = ⊥ :=
    centerSubmodule_subalgebra_eq_bot ℒ 𝔏 hI hsup hIJ_bot hZ
  refine ⟨?_, fun K_sub hK_sub ↦ ?_⟩
  · intro hder
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
    apply hx0
    have hxZ : (⟨x, hxI⟩ : ↥I) ∈
        LieSuperalgebra.centerSubmodule (Superalgebra.subGrading ℒ I) := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      have hm := LieSuperalgebra.bracket_mem_derivedSubmodule (Superalgebra.subGrading ℒ I)
        ⟨x, hxI⟩ y
      exact (Submodule.mem_bot K).mp (hder ▸ hm)
    have hxI0 : (⟨x, hxI⟩ : ↥I) = 0 := (Submodule.mem_bot K).mp (hZI ▸ hxZ)
    exact congrArg Subtype.val hxI0
  · by_cases hKbot : K_sub = ⊥
    · exact Or.inl hKbot
    · right
      let K' : Submodule K L := K_sub.map I.subtype
      have hK'_ideal : IsGradedIdeal ℒ 𝔏 K' :=
        isGradedIdeal_map_subtype_of_bracket_eq_bot ℒ 𝔏 hI hsup hIJ_bot hK_sub
      have hK'_le_I : K' ≤ I := Submodule.map_subtype_le I K_sub
      have hK'_ne : K' ≠ ⊥ := by
        obtain ⟨⟨x, hxI⟩, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKbot
        intro hb
        apply hx0
        have hm : x ∈ K' := Submodule.mem_map.mpr ⟨⟨x, hxI⟩, hxK, rfl⟩
        exact Subtype.ext ((Submodule.mem_bot K).mp (hb ▸ hm))
      have hex_g₀ : ∃ g₀ ∈ idealSupport 𝔏 K', True := by
        have hK'_eq := eq_one_sup_idealSupport_of_encard_gt_two hZ hone hconn hcard hK'_ideal hK'_ne
        rw [hone_bot, bot_sup_eq] at hK'_eq
        by_contra hemp
        push Not at hemp
        apply hK'_ne
        rw [hK'_eq, eq_bot_iff]
        exact iSup₂_le fun g hg ↦ (hemp g hg).elim
      rcases hex_g₀ with ⟨g₀, hg₀_K, _⟩
      have hg₀_I : g₀ ∈ idealSupport 𝔏 I := ⟨hg₀_K.1, hg₀_K.2.trans hK'_le_I⟩
      have hall_I_in_K : ∀ g ∈ idealSupport 𝔏 I, 𝔏 g ≤ K' := by
        intro g hg_I
        have hinv : ∀ x ∈ support 𝔏, x⁻¹ ∈ support 𝔏 :=
          fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx
        obtain ⟨gs, ⟨hne_gs, hmem_gs, hhead_gs, hpref_gs, _⟩, hprod_eq_g₀⟩ :=
          isConnected_idealSupport_of_ne_top hZ hone hconn hcard hI hItop hg_I hg₀_I
        have hlen_pos : 1 ≤ gs.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne_gs)
        let rev := g₀ :: gs.tail.reverse.map (·⁻¹)
        have hrev_conn : IsConnectionSeq (support 𝔏) g₀ g rev ∧ rev.prod = g := by
          have hlen_rev : rev.length = gs.length := by
            cases gs with
            | nil => exact absurd rfl hne_gs
            | cons a t => simp [rev]
          have htake := take_tail_reverse_inv_eq gs hlen_pos le_rfl
          have hrev_prod : rev.prod = g := by
            rw [← List.take_length (l := rev), hlen_rev]
            dsimp only [rev]
            rw [← hprod_eq_g₀, htake]
            cases gs with
            | nil => exact absurd rfl hne_gs
            | cons a t =>
              have ha : a = g := by simpa using hhead_gs
              subst ha
              simp
          refine ⟨⟨List.cons_ne_nil _ _, ?_, rfl, ?_, Or.inl hrev_prod⟩, hrev_prod⟩
          · intro x hx
            simp only [rev, List.mem_cons, List.mem_map, List.mem_reverse] at hx
            rcases hx with rfl | ⟨y, hy, rfl⟩
            · exact hg₀_I.1
            · exact hinv y (hmem_gs y (List.mem_of_mem_tail hy)).1
          · intro k hk1 hklen
            have hglen : k ≤ gs.length := by
              cases gs with
              | nil => exact absurd rfl hne_gs
              | cons a t =>
                simp only [rev, List.length_cons, List.length_map, List.length_reverse,
                  List.length_tail] at hklen ⊢
                omega
            have htake_k := take_tail_reverse_inv_eq gs hk1 hglen
            dsimp only [rev]
            rw [← hprod_eq_g₀, htake_k]
            by_cases hk1' : k = 1
            · subst hk1'
              simpa [hprod_eq_g₀] using hg₀_I.1
            · exact (hpref_gs (gs.length + 1 - k) (by omega) (by omega)).1
        obtain ⟨i₀, hi₀⟩ := exists_mem_paritySupport_of_mem_support (ℒ := ℒ) hg₀_K.1
        obtain ⟨p, hp⟩ := ideal_propagate_connection (ℒ := ℒ) hK'_ideal hrev_conn.1
          (hrev_conn.2 ▸ hg_I.1)
        obtain ⟨hprod_par, hprod_le⟩ := hp i₀ hi₀ (inf_le_left.trans hg₀_K.2)
        rw [hrev_conn.2] at hprod_par hprod_le
        exact piece_le_of_piece_parity_le hconn hcard hK'_ideal hprod_par hprod_le
      have hI_le_K' : I ≤ K' := by
        rw [hI_eq]
        exact iSup₂_le fun g hg ↦ hall_I_in_K g hg
      rw [eq_top_iff]
      intro ⟨x, hxI⟩ _
      rcases Submodule.mem_map.mp (hI_le_K' hxI) with ⟨y, hyK, hyx⟩
      have hy_eq : y = ⟨x, hxI⟩ := Subtype.ext hyx
      exact hy_eq ▸ hyK

/-- Dichotomy for connected supports with `2 < (support 𝔏).encard` (`\label{lema4I}`): let
`(L, ℒ, 𝔏)` be a symmetric group-graded Lie superalgebra over a field `K` of maximal length,
`Σ_G`-multiplicative, with `centerSubmodule ℒ = ⊥`, `𝔏 1 = ∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]`,
`2 < (support 𝔏).encard`, and `Σ_G` connected. Then either:
1. `(L, ℒ, 𝔏)` is gr-simple, or
2. `L = I ⊕ J` (`I ⊔ J = ⊤`, `Disjoint I J`) where `I` and `J` are nonzero commuting graded ideals
   of `(L, ℒ, 𝔏)` (`[I, J] = ⊥`) with `𝔏 1 = ⊥`, `I = ⨆ g ∈ Σ_I, 𝔏 g`, `J = ⨆ g ∈ Σ_J, 𝔏 g`,
   that are each gr-simple with respect to their induced gradings. -/
theorem isGrSimple_or_eq_sup_grSimple_of_encard_gt_two
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g')
    (hcard : 2 < (support 𝔏).encard) :
    IsGrSimple ℒ 𝔏 ∨
      ∃ I J : Submodule K L,
        ∃ (hI : IsGradedIdeal ℒ 𝔏 I) (hJ : IsGradedIdeal ℒ 𝔏 J),
          I ≠ ⊥ ∧ J ≠ ⊥ ∧ I ⊔ J = ⊤ ∧ Disjoint I J ∧ bracketSubmodule ℒ I J = ⊥ ∧
            𝔏 1 = ⊥ ∧
            I = (⨆ g ∈ idealSupport 𝔏 I, 𝔏 g) ∧
            J = (⨆ g ∈ idealSupport 𝔏 J, 𝔏 g) ∧
            (let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
             let _ := decompositionSubGroupGrading 𝔏 hI.isHomogeneous
             let hbrI : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
               fun _ hx y _ ↦ hI.bracket_mem_right hx y
             let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbrI
             IsGrSimple (Superalgebra.subGrading ℒ I) (subGroupGrading 𝔏 I)) ∧
            (let _ := Superalgebra.decompositionSubGrading ℒ hJ.isGradedSubmodule
             let _ := decompositionSubGroupGrading 𝔏 hJ.isHomogeneous
             let hbrJ : ∀ x ∈ J, ∀ y ∈ J, LieSuperalgebra.bracket ℒ x y ∈ J :=
               fun _ hx y _ ↦ hJ.bracket_mem_right hx y
             let _ := LieSuperalgebra.subalgebra ℒ hJ.isGradedSubmodule hbrJ
             IsGrSimple (Superalgebra.subGrading ℒ J) (subGroupGrading 𝔏 J)) := by
  have hsup_ne : (support 𝔏).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.encard_empty] at hcard
    exact not_lt_zero hcard
  have hder_ne : LieSuperalgebra.derivedSubmodule ℒ ≠ ⊥ := by
    intro hder
    rcases hsup_ne with ⟨g₀, hg₀⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg₀.2
    apply hx0
    have hxZ : x ∈ LieSuperalgebra.centerSubmodule ℒ := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      exact (Submodule.mem_bot K).mp
        (hder ▸ LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y)
    exact (Submodule.mem_bot K).mp (hZ ▸ hxZ)
  by_cases hex_prop : ∃ I : Submodule K L, IsGradedIdeal ℒ 𝔏 I ∧ I ≠ ⊥ ∧ I ≠ ⊤
  · right
    rcases hex_prop with ⟨I, hI, hIne, hItop⟩
    let J := idealComplement 𝔏 I
    obtain ⟨hJne, hJ, hsup, hdisj, hIJ_bot, hone_bot⟩ :=
      idealComplement_properties hZ hone hconn hcard hI hIne hItop
    have hI_eq : I = ⨆ g ∈ idealSupport 𝔏 I, 𝔏 g := by
      have heq := eq_one_sup_idealSupport_of_encard_gt_two hZ hone hconn hcard hI hIne
      rwa [hone_bot, bot_sup_eq] at heq
    have hJtop : J ≠ ⊤ := by
      intro hJt
      apply hIne
      have hdisj' : Disjoint I ⊤ := hJt ▸ hdisj
      exact disjoint_top.mp hdisj'
    have hJ_eq : J = ⨆ g ∈ idealSupport 𝔏 J, 𝔏 g := by
      have heq := eq_one_sup_idealSupport_of_encard_gt_two hZ hone hconn hcard hJ hJne
      rwa [hone_bot, bot_sup_eq] at heq
    have hJI_bot : bracketSubmodule ℒ J I = ⊥ := by
      rw [bracketSubmodule_comm ℒ hJ.isGradedSubmodule hI.isGradedSubmodule, hIJ_bot]
    refine ⟨I, J, hI, hJ, hIne, hJne, hsup, hdisj, hIJ_bot, hone_bot, hI_eq, hJ_eq, ?_, ?_⟩
    · exact isGrSimple_subalgebra_of_split hZ hone hconn hcard hI hIne hItop hsup hIJ_bot
        hone_bot hI_eq
    · exact isGrSimple_subalgebra_of_split hZ hone hconn hcard hJ hJne hJtop
        (sup_comm I J ▸ hsup) hJI_bot hone_bot hJ_eq
  · left
    push Not at hex_prop
    refine ⟨hder_ne, fun I hI ↦ ?_⟩
    by_cases hIb : I = ⊥
    · exact Or.inl hIb
    · exact Or.inr (hex_prop I hI hIb)

end ConnectedGtTwo

end Papers.arxiv_2403_08494
