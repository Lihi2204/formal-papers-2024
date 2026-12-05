module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Werner, "Robust Statistics meets
   elicitability: When fair model validation breaks down", arXiv:2405.09943,
   https://arxiv.org/abs/2405.09943v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09943.MeasureElicitability
public import PaperLib.Statistics.Dependence.Concordance.KendallTauB
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2405_09943.Errata
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Quantile

import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Distributions.Dirac

/-!
# Ranking Validation Losses and Modified Median Elicitability

Formalization of ranking validation metrics (Sections 5.3.1 and 5.4.1) and the modified
median-elicitability counterexamples (Section 6) from Tino Werner, *Robust Statistics meets
elicitability: When fair model validation breaks down* (`arXiv:2405.09943`).

## Main declarations

- Hard ranking validation loss on score vectors (Sec. 5.3.1): `hardRankingLossScore`,
  `hardRankingLossPerm`, `hardRankingLossPerm_eq_hardRankingLoss`,
  `hardRankingLossScore_le_half`, `hardRankingLossPerm_eq_zero_iff`,
  `kendallConcordanceDiff_eq_of_injective`, `kendallTauB_eq_one_sub_four_mul_hardRankingLossScore`.
- Weak ranking validation loss for top-`M` identification (Sec. 5.4.1): `weakRankingLoss`,
  `weakRankingLoss_le_one`, `weakRankingLoss_eq_zero_iff`,
  `weakRankingLoss_eq_zero_iff_preimage`, `weakRankingLoss_fin4_witness`.
- Modified median-elicitability (Sec. 6): `IsMeasureMedianConsistent`,
  `IsMeasureMedianStrictlyConsistent`, `squaredLoss_not_isMeasureMedianConsistent_mean`,
  `medianOptimal_ideal_suboptimal_under_contamination`,
  `exists_medianStrictlyConsistent_contaminated_suboptimal`.

## Source correspondence

From `RobElic.tex`: Sec. 5.3.1 (discordant-pair score-vector and
permutation forms, bridged to `ProbabilityTheory.kendallTauB`), Sec. 5.4.1 (weak ranking loss),
and Sec. 6.

## Formalization Notes

The concordant-sign typo in the displayed hard ranking loss formula of Sec. 5.3.1 is formalized
separately in `Papers.arxiv_2405_09943.Errata`; here we formalize the discordant-pair score
version and connect its permutation specialization directly to `hardRankingLoss`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2405_09943

private lemma card_fin_filter_ge' (n c : ℕ) :
    (Finset.univ.filter fun a : Fin n ↦ c ≤ a.val).card = n - c := by
  have hbij : (Finset.univ.filter fun a : Fin n ↦ c ≤ a.val).card = (Finset.Ico c n).card := by
    refine Finset.card_bij (fun a _ ↦ a.val)
      (fun a ha ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ha).2, a.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_)
    rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
    exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-! ### Section 1: Hard and Weak Ranking Validation Losses -/

section RankingLosses

/-- Discordant-pair ranking validation loss on score vectors `r rHat : Fin K → ℝ`:
`(K * (K - 1))⁻¹ * #{(k, l) | k ≠ l ∧ r k < r l ∧ rHat l < rHat k}` (totalized to `0` if
`K ≤ 1`). -/
noncomputable def hardRankingLossScore {K : ℕ} (r rHat : Fin K → ℝ) : ℝ :=
  ((Finset.univ.filter fun p : Fin K × Fin K ↦
      p.1 ≠ p.2 ∧ r p.1 < r p.2 ∧ rHat p.2 < rHat p.1).card : ℝ) / ((K * (K - 1) : ℕ) : ℝ)

theorem hardRankingLossScore_def {K : ℕ} (r rHat : Fin K → ℝ) :
    hardRankingLossScore r rHat = ((Finset.univ.filter fun p : Fin K × Fin K ↦
      p.1 ≠ p.2 ∧ r p.1 < r p.2 ∧ rHat p.2 < rHat p.1).card : ℝ) /
      ((K * (K - 1) : ℕ) : ℝ) := rfl

/-- Permutation-indexed specialization of `hardRankingLossScore`. -/
noncomputable def hardRankingLossPerm {K : ℕ} (σ σHat : Equiv.Perm (Fin K)) : ℝ :=
  hardRankingLossScore (fun k ↦ (σ k : ℝ)) (fun k ↦ (σHat k : ℝ))

theorem hardRankingLossPerm_def {K : ℕ} (σ σHat : Equiv.Perm (Fin K)) :
    hardRankingLossPerm σ σHat =
      hardRankingLossScore (fun k ↦ (σ k : ℝ)) (fun k ↦ (σHat k : ℝ)) := rfl

/-- `hardRankingLossPerm` coincides with the repaired permutation ranking loss `hardRankingLoss`.
-/
theorem hardRankingLossPerm_eq_hardRankingLoss {K : ℕ} (σ σHat : Equiv.Perm (Fin K)) :
    hardRankingLossPerm σ σHat = hardRankingLoss K σ σHat := by
  rw [hardRankingLossPerm_def, hardRankingLossScore_def, hardRankingLoss_def, div_eq_inv_mul]
  congr 1
  have hsum :
      ∑ p : Fin K × Fin K, (if p.1 ≠ p.2 ∧ (σ p.1 : ℝ) < (σ p.2 : ℝ) ∧
        (σHat p.2 : ℝ) < (σHat p.1 : ℝ) then (1 : ℝ) else 0) =
      ∑ k : Fin K, ∑ l : Fin K, (if σ k < σ l ∧ σHat l < σHat k then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hkl : σ k < σ l ∧ σHat l < σHat k
    · have hne : k ≠ l := fun h ↦ by subst h; exact lt_irrefl _ hkl.1
      have h1 : (σ k : ℝ) < (σ l : ℝ) := by exact_mod_cast hkl.1
      have h2 : (σHat l : ℝ) < (σHat k : ℝ) := by exact_mod_cast hkl.2
      simp [hkl, hne, h1, h2]
    · have hnot : ¬ (k ≠ l ∧ (σ k : ℝ) < (σ l : ℝ) ∧ (σHat l : ℝ) < (σHat k : ℝ)) := by
        rintro ⟨_, h1, h2⟩
        exact hkl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      simp only [hkl, ↓reduceIte, ite_eq_right_iff]
      intro hbad
      exact (hnot hbad).elim
  rw [← hsum, Finset.sum_boole]

/-- Nonnegativity of `hardRankingLossScore`. -/
theorem hardRankingLossScore_nonneg {K : ℕ} (r rHat : Fin K → ℝ) :
    0 ≤ hardRankingLossScore r rHat :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Self-loss vanishes for `hardRankingLossScore`. -/
@[simp]
theorem hardRankingLossScore_self {K : ℕ} (r : Fin K → ℝ) : hardRankingLossScore r r = 0 := by
  have h : Finset.univ.filter (fun p : Fin K × Fin K ↦
      p.1 ≠ p.2 ∧ r p.1 < r p.2 ∧ r p.2 < r p.1) = ∅ := by
    ext ⟨k, l⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro ⟨_, h1, h2⟩; exact lt_irrefl _ (h1.trans h2)
  rw [hardRankingLossScore_def, h, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma offDiag_card_fin (K : ℕ) :
    ((Finset.univ : Finset (Fin K)).offDiag).card = K * (K - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rcases K with _ | m <;> [simp; rw [Nat.succ_sub_one, Nat.mul_succ, Nat.add_sub_cancel]]

private lemma discordantPairs_subset_offDiag {K : ℕ} (r rHat : Fin K → ℝ) :
    Finset.univ.filter (fun p : Fin K × Fin K ↦
        p.1 ≠ p.2 ∧ r p.1 < r p.2 ∧ rHat p.2 < rHat p.1) ⊆
      (Finset.univ : Finset (Fin K)).offDiag := fun _ hp ↦
  Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩

private lemma discordantPairs_disjoint_swap {K : ℕ} (r rHat : Fin K → ℝ) :
    let D := Finset.univ.filter fun p : Fin K × Fin K ↦
      p.1 ≠ p.2 ∧ r p.1 < r p.2 ∧ rHat p.2 < rHat p.1
    Disjoint D (D.image Prod.swap) := by
  intro D; rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
  obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp h2
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  exact lt_irrefl _ ((Finset.mem_filter.mp h1).2.2.1.trans (Finset.mem_filter.mp hcd).2.2.1)

/-- Unconditional upper bound `hardRankingLossScore r rHat ≤ 1 / 2`. -/
theorem hardRankingLossScore_le_half {K : ℕ} (r rHat : Fin K → ℝ) :
    hardRankingLossScore r rHat ≤ 1 / 2 := by
  let D := Finset.univ.filter fun p : Fin K × Fin K ↦
    p.1 ≠ p.2 ∧ r p.1 < r p.2 ∧ rHat p.2 < rHat p.1
  let O := (Finset.univ : Finset (Fin K)).offDiag
  by_cases hK : K ≤ 1
  · have : Subsingleton (Fin K) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hD0 : D = ∅ := Finset.filter_eq_empty_iff.mpr fun ⟨a, b⟩ _ h ↦ h.1 (Subsingleton.elim a b)
    rw [hardRankingLossScore_def, show Finset.univ.filter _ = D from rfl, hD0, Finset.card_empty,
      Nat.cast_zero, zero_div]; norm_num
  · have hDO : D ⊆ O := discordantPairs_subset_offDiag r rHat
    have hD'O : D.image Prod.swap ⊆ O := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_filter.mp hq).2.1.symm⟩
    have hdisj : Disjoint D (D.image Prod.swap) := discordantPairs_disjoint_swap r rHat
    have h2D : 2 * D.card ≤ K * (K - 1) := by
      have hunion := Finset.card_le_card (Finset.union_subset hDO hD'O)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective D Prod.swap_injective, offDiag_card_fin] at hunion
      omega
    rw [hardRankingLossScore_def,
      div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))) (by norm_num)]
    exact_mod_cast (by linarith : D.card * 2 ≤ 1 * (K * (K - 1)))

/-- For `K ≥ 2`, `hardRankingLossScore r rHat = 0` iff `rHat` weakly preserves every strict order
of `r`. -/
theorem hardRankingLossScore_eq_zero_iff {K : ℕ} (hK : 2 ≤ K) (r rHat : Fin K → ℝ) :
    hardRankingLossScore r rHat = 0 ↔ ∀ k l : Fin K, r k < r l → rHat k ≤ rHat l := by
  have hden : (0 : ℝ) < ((K * (K - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [hardRankingLossScore_def, div_eq_zero_iff, or_iff_left hden.ne', Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h k l hkl ↦ ?_, fun h ⟨k, l⟩ _ ⟨_, h1, h2⟩ ↦ absurd (h k l h1) (not_le_of_gt h2)⟩
  by_contra hgt; push Not at hgt
  exact h (Finset.mem_univ (k, l))
    ⟨fun heq ↦ lt_irrefl (r l) (by dsimp at heq; rw [heq] at hkl; exact hkl), hkl, hgt⟩

private lemma perm_eq_one_of_monotone {K : ℕ} (τ : Equiv.Perm (Fin K))
    (h : ∀ a b : Fin K, a < b → τ a ≤ τ b) : τ = 1 := by
  have hstrict : StrictMono τ := fun a b hab ↦
    lt_of_le_of_ne (h a b hab) (fun heq ↦ absurd (τ.injective heq) hab.ne)
  have hle : ∀ i : Fin K, i.val ≤ (τ i).val := fun ⟨i, hi⟩ ↦ by
    induction i with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hi))
        (hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
  have hsymm_strict : StrictMono τ.symm := fun a b hab ↦ by
    by_contra hba; push Not at hba; exact absurd (hstrict.monotone hba) (by simp [hab.not_ge])
  have hle_symm : ∀ i : Fin K, i.val ≤ (τ.symm i).val := fun ⟨i, hi⟩ ↦ by
    induction i with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hi))
        (hsymm_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
  ext i; exact le_antisymm (by simpa using hle_symm (τ i)) (hle i)

/-- `hardRankingLossPerm σ σHat = 0` if and only if `σHat = σ`. -/
theorem hardRankingLossPerm_eq_zero_iff {K : ℕ} (σ σHat : Equiv.Perm (Fin K)) :
    hardRankingLossPerm σ σHat = 0 ↔ σHat = σ := by
  by_cases hK : 2 ≤ K
  · rw [hardRankingLossPerm_def, hardRankingLossScore_eq_zero_iff hK]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact fun _ _ hkl ↦ hkl.le⟩
    have hmono : ∀ a b : Fin K, a < b → (σHat * σ.symm) a ≤ (σHat * σ.symm) b := fun a b hab ↦ by
      exact_mod_cast h (σ.symm a) (σ.symm b) (by simpa using (Nat.cast_lt (α := ℝ)).mpr hab)
    calc σHat = (σHat * σ.symm) * σ := (Equiv.Perm.ext fun x ↦ by simp).symm
      _ = 1 * σ := by rw [perm_eq_one_of_monotone _ hmono]
      _ = σ := one_mul σ
  · have : Subsingleton (Fin K) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have : Subsingleton (Equiv.Perm (Fin K)) := inferInstance
    simp [Subsingleton.elim σHat σ, hardRankingLossPerm_def]

/-- Total reversal achieves the maximum loss `1 / 2` for `K ≥ 2`. -/
theorem hardRankingLossPerm_rev {K : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    hardRankingLossPerm σ (Fin.revPerm * σ) = 1 / 2 := by
  let revσ : Equiv.Perm (Fin K) := Fin.revPerm * σ
  let D := Finset.univ.filter fun p : Fin K × Fin K ↦
    p.1 ≠ p.2 ∧ (σ p.1 : ℝ) < (σ p.2 : ℝ) ∧ (revσ p.2 : ℝ) < (revσ p.1 : ℝ)
  let O := (Finset.univ : Finset (Fin K)).offDiag
  have hpart : D ∪ D.image Prod.swap = O := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, Finset.mem_offDiag, D, O]
    refine ⟨fun h ↦ by rcases h with ⟨hab, _⟩ | ⟨_, _, ⟨hcd, _⟩, rfl, rfl⟩; exacts [hab, hcd.symm],
      fun hab ↦ ?_⟩
    rcases lt_or_gt_of_ne (fun heq ↦ hab (σ.injective (Fin.ext heq))) with hlt | hgt
    · refine Or.inl ⟨hab, (Nat.cast_lt (α := ℝ)).mpr hlt, ?_⟩
      simp only [revσ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
      exact (Nat.cast_lt (α := ℝ)).mpr (by omega)
    · refine Or.inr ⟨b, a, ⟨hab.symm, (Nat.cast_lt (α := ℝ)).mpr hgt, ?_⟩, rfl, rfl⟩
      simp only [revσ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
      exact (Nat.cast_lt (α := ℝ)).mpr (by omega)
  have hdisj : Disjoint D (D.image Prod.swap) :=
    discordantPairs_disjoint_swap (fun k ↦ (σ k : ℝ)) (fun k ↦ (revσ k : ℝ))
  have h2D : 2 * D.card = K * (K - 1) := by
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective D Prod.swap_injective,
      offDiag_card_fin] at hcard
    linarith
  rw [hardRankingLossPerm_def, hardRankingLossScore_def]
  change (D.card : ℝ) / ((K * (K - 1) : ℕ) : ℝ) = 1 / 2
  rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))).ne' (by norm_num)]
  exact_mod_cast (by linarith : D.card * 2 = 1 * (K * (K - 1)))

/-- Exact correspondence between `kendallConcordanceDiff` and `hardRankingLossScore` for injective
rankings on `Fin K`. -/
theorem kendallConcordanceDiff_eq_of_injective {K : ℕ} {r rHat : Fin K → ℝ}
    (hr : Function.Injective r) (hrHat : Function.Injective rHat) :
    ProbabilityTheory.kendallConcordanceDiff r rHat =
      ((K * (K - 1) : ℕ) : ℝ) * (1 - 4 * hardRankingLossScore r rHat) := by
  let D := Finset.univ.filter fun p : Fin K × Fin K ↦
    p.1 ≠ p.2 ∧ r p.1 < r p.2 ∧ rHat p.2 < rHat p.1
  let D' := D.image Prod.swap
  let O := (Finset.univ : Finset (Fin K)).offDiag
  have hDO : D ⊆ O := discordantPairs_subset_offDiag r rHat
  have hD'O : D' ⊆ O := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      (Finset.mem_filter.mp hq).2.1.symm⟩
  have hsum_eq : ProbabilityTheory.kendallConcordanceDiff r rHat =
      ∑ p ∈ O, (1 - 2 * if p ∈ D ∪ D' then (1 : ℝ) else 0) := by
    rw [ProbabilityTheory.kendallConcordanceDiff_def, ← Fintype.sum_prod_type']
    have hdiag : ∀ p : Fin K × Fin K, p ∉ O →
        Real.sign (r p.1 - r p.2) * Real.sign (rHat p.1 - rHat p.2) = 0 := fun ⟨a, b⟩ hp ↦ by
      have hab : a = b := by_contra fun hne ↦
        hp (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
      subst hab; simp
    rw [← Finset.sum_subset (Finset.subset_univ O) (fun p _ hp ↦ hdiag p hp)]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    have h1ne : r a ≠ r b := fun h ↦ hne (hr h)
    have h2ne : rHat a ≠ rHat b := fun h ↦ hne (hrHat h)
    split_ifs with hmem
    · norm_num
      rcases Finset.mem_union.mp hmem with hD | hD'
      · obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hD).2
        rw [Real.sign_of_neg (sub_neg.mpr h1), Real.sign_of_pos (sub_pos.mpr h2)]; norm_num
      · obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp hD'
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hcd).2
        rw [Real.sign_of_pos (sub_pos.mpr h1), Real.sign_of_neg (sub_neg.mpr h2)]; norm_num
    · norm_num
      rcases lt_or_gt_of_ne h1ne with h1 | h1
      · have h2 : rHat a < rHat b := lt_of_le_of_ne (not_lt.mp fun hgt ↦ hmem
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h1, hgt⟩))) h2ne
        rw [Real.sign_of_neg (sub_neg.mpr h1), Real.sign_of_neg (sub_neg.mpr h2)]; norm_num
      · have h2 : rHat b < rHat a := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hmem
          (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, h1, hlt⟩, rfl⟩)))
          h2ne.symm
        rw [Real.sign_of_pos (sub_pos.mpr h1), Real.sign_of_pos (sub_pos.mpr h2)]; norm_num
  have hboole : ∑ p ∈ O, (if p ∈ D ∪ D' then (1 : ℝ) else 0) = ((D ∪ D').card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.union_subset hDO hD'O)]
  rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, hboole, Finset.card_union_of_disjoint (discordantPairs_disjoint_swap r rHat),
    Finset.card_image_of_injective D Prod.swap_injective, offDiag_card_fin,
    hardRankingLossScore_def]
  change ((K * (K - 1) : ℕ) : ℝ) - 2 * (((D.card + D.card : ℕ) : ℝ)) =
    ((K * (K - 1) : ℕ) : ℝ) * (1 - 4 * ((D.card : ℝ) / ((K * (K - 1) : ℕ) : ℝ)))
  by_cases hK : K * (K - 1) = 0
  · simp [hK, show D.card = 0 by
      have := (Finset.card_le_card hDO).trans_eq (offDiag_card_fin K); omega]
  · rcases Nat.mul_ne_zero_iff.mp hK with ⟨hK1, hK2⟩
    push_cast; field_simp [Nat.cast_ne_zero.mpr hK1, Nat.cast_ne_zero.mpr hK2]; ring

/-- For `K ≥ 2` and injective rankings `r, rHat`, Kendall's `τ_b` equals
`1 - 4 * hardRankingLossScore r rHat`. -/
theorem kendallTauB_eq_one_sub_four_mul_hardRankingLossScore {K : ℕ} (hK : 2 ≤ K)
    {r rHat : Fin K → ℝ} (hr : Function.Injective r) (hrHat : Function.Injective rHat) :
    ProbabilityTheory.kendallTauB r rHat = 1 - 4 * hardRankingLossScore r rHat := by
  have hnt : ∀ f : Fin K → ℝ, Function.Injective f →
      ProbabilityTheory.kendallPairNonTies f = ((K * (K - 1) : ℕ) : ℝ) := fun f hf ↦ by
    rw [ProbabilityTheory.kendallPairNonTies_def, ← Fintype.sum_prod_type']
    have hdiag : ∀ p : Fin K × Fin K, p ∉ (Finset.univ : Finset (Fin K)).offDiag →
        (Real.sign (f p.1 - f p.2)) ^ 2 = 0 := fun ⟨a, b⟩ hp ↦ by
      have hab : a = b := by_contra fun hne ↦
        hp (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
      subst hab; simp
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ hdiag p hp)]
    have h1 : ∀ p ∈ (Finset.univ : Finset (Fin K)).offDiag,
        (Real.sign (f p.1 - f p.2)) ^ 2 = 1 := fun ⟨a, b⟩ hp ↦ by
      rcases lt_or_gt_of_ne (fun h ↦ (Finset.mem_offDiag.mp hp).2.2 (hf h)) with h | h <;>
        [rw [Real.sign_of_neg (sub_neg.mpr h)]; rw [Real.sign_of_pos (sub_pos.mpr h)]] <;> norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, offDiag_card_fin]
  have hden : (0 : ℝ) < ((K * (K - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [ProbabilityTheory.kendallTauB_def, hnt r hr, hnt rHat hrHat,
    Real.sqrt_mul_self hden.le, kendallConcordanceDiff_eq_of_injective hr hrHat,
    mul_div_cancel_left₀ _ hden.ne']

/-- Weak ranking validation loss for top-`M` identification on `Fin K`:
`(2 / K) * #{k ∈ bestM | M ≤ (rHat k : ℕ)}`. -/
noncomputable def weakRankingLoss (K M : ℕ) (bestM : Finset (Fin K)) (rHat : Equiv.Perm (Fin K)) :
    ℝ := (2 / (K : ℝ)) * ((bestM.filter fun k ↦ M ≤ (rHat k : ℕ)).card : ℝ)

theorem weakRankingLoss_def (K M : ℕ) (bestM : Finset (Fin K)) (rHat : Equiv.Perm (Fin K)) :
    weakRankingLoss K M bestM rHat =
      (2 / (K : ℝ)) * ((bestM.filter fun k ↦ M ≤ (rHat k : ℕ)).card : ℝ) := rfl

/-- Nonnegativity of `weakRankingLoss`. -/
theorem weakRankingLoss_nonneg (K M : ℕ) (bestM : Finset (Fin K)) (rHat : Equiv.Perm (Fin K)) :
    0 ≤ weakRankingLoss K M bestM rHat :=
  mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- When `bestM.card = M`, `weakRankingLoss` always lies in `[0, 1]`. -/
theorem weakRankingLoss_le_one (K M : ℕ) (bestM : Finset (Fin K)) (hcard : bestM.card = M)
    (rHat : Equiv.Perm (Fin K)) : weakRankingLoss K M bestM rHat ≤ 1 := by
  let missed := bestM.filter fun k ↦ M ≤ (rHat k : ℕ)
  have h1 : missed.card ≤ M := (Finset.card_filter_le _ _).trans_eq hcard
  have h2 : missed.card ≤ K - M := by
    have himg : missed.image rHat ⊆ Finset.univ.filter fun i : Fin K ↦ M ≤ (i : ℕ) := fun i hi ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    calc missed.card = (missed.image rHat).card :=
          (Finset.card_image_of_injective missed rHat.injective).symm
      _ ≤ (Finset.univ.filter fun i : Fin K ↦ M ≤ (i : ℕ)).card := Finset.card_le_card himg
      _ = K - M := card_fin_filter_ge' K M
  have h2K : 2 * missed.card ≤ K := by omega
  rw [weakRankingLoss_def, div_mul_eq_mul_div]
  change (2 * (missed.card : ℝ)) / (K : ℝ) ≤ 1
  by_cases hK : K = 0
  · subst hK; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))]; exact_mod_cast h2K

/-- Vanishing characterization of `weakRankingLoss` for `0 < K`. -/
theorem weakRankingLoss_eq_zero_iff {K M : ℕ} (hK : 0 < K) (bestM : Finset (Fin K))
    (rHat : Equiv.Perm (Fin K)) :
    weakRankingLoss K M bestM rHat = 0 ↔ ∀ k ∈ bestM, (rHat k : ℕ) < M := by
  rw [weakRankingLoss_def, mul_eq_zero,
    or_iff_right (div_pos (by norm_num) (Nat.cast_pos.mpr hK) : (0 : ℝ) < _).ne',
    Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- Exact preimage characterization of zero `weakRankingLoss` when `bestM.card = M`. -/
theorem weakRankingLoss_eq_zero_iff_preimage {K M : ℕ} (hK : 0 < K) (hM : M ≤ K)
    {bestM : Finset (Fin K)} (hcard : bestM.card = M) (rHat : Equiv.Perm (Fin K)) :
    weakRankingLoss K M bestM rHat = 0 ↔
      Finset.univ.filter (fun k : Fin K ↦ (rHat k : ℕ) < M) = bestM := by
  rw [weakRankingLoss_eq_zero_iff hK bestM rHat]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ by rw [← h] at hk; exact (Finset.mem_filter.mp hk).2⟩
  have hsub : bestM ⊆ Finset.univ.filter (fun k : Fin K ↦ (rHat k : ℕ) < M) :=
    fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h k hk⟩
  have hcard_pre : (Finset.univ.filter fun k : Fin K ↦ (rHat k : ℕ) < M).card = M := by
    have hbij : (Finset.univ.filter fun k : Fin K ↦ (rHat k : ℕ) < M).card =
        (Finset.range M).card := Finset.card_bij (fun k _ ↦ (rHat k : ℕ))
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ rHat.injective (Fin.ext h)) (fun x hx ↦
        ⟨rHat.symm ⟨x, (Finset.mem_range.mp hx).trans_le hM⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using Finset.mem_range.mp hx⟩, by simp⟩)
    rw [hbij, Finset.card_range]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_pre])).symm

/-- Benchmark witness on `Fin 4` (`M = 2`): `weakRankingLoss` achieves `0` on exact identification
and `1` on total reversal. -/
theorem weakRankingLoss_fin4_witness :
    let best2 : Finset (Fin 4) := {0, 1}
    weakRankingLoss 4 2 best2 1 = 0 ∧ weakRankingLoss 4 2 best2 Fin.revPerm = 1 := by
  intro best2
  refine ⟨(weakRankingLoss_eq_zero_iff (by norm_num) best2 1).mpr fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk1 <;> [norm_num;
      (rw [Finset.mem_singleton.mp hk1]; norm_num)], ?_⟩
  have hfilt : (({0, 1} : Finset (Fin 4)).filter fun k ↦ 2 ≤ (Fin.revPerm k).val) = {0, 1} := by
    decide
  change (2 / (4 : ℝ)) *
    ((({0, 1} : Finset (Fin 4)).filter fun k ↦ 2 ≤ (Fin.revPerm k).val).card : ℝ) = 1
  rw [hfilt, show ({0, 1} : Finset (Fin 4)).card = 2 by decide]; norm_num

end RankingLosses

/-! ### Section 2: Modified Median-Elicitability -/

section ModifiedMedianElicitability

/-- Modified median-consistency for a set-valued functional `T` on measure family `ℱ`:
`med_P(s(t, Y)) ≤ med_P(s(x, Y))` for all `P ∈ ℱ`, `x : β`, `t ∈ T P`. -/
def IsMeasureMedianConsistent {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ℱ : Set (Measure α)) (T : Measure α → Set β) (s : β × α → ℝ) : Prop :=
  Measurable s ∧ ∀ P ∈ ℱ, ∀ x : β, ∀ t ∈ T P,
    (P.map fun y ↦ s (t, y)).quantile (1 / 2) ≤ (P.map fun y ↦ s (x, y)).quantile (1 / 2)

theorem isMeasureMedianConsistent_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ℱ : Set (Measure α)) (T : Measure α → Set β) (s : β × α → ℝ) :
    IsMeasureMedianConsistent ℱ T s ↔ Measurable s ∧ ∀ P ∈ ℱ, ∀ x : β, ∀ t ∈ T P,
      (P.map fun y ↦ s (t, y)).quantile (1 / 2) ≤ (P.map fun y ↦ s (x, y)).quantile (1 / 2) :=
  Iff.rfl

@[simp, grind =]
theorem isMeasureMedianConsistent_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ℱ : Set (Measure α)} {T : Measure α → Set β} {s : β × α → ℝ} :
    IsMeasureMedianConsistent ℱ T s ↔ Measurable s ∧ ∀ P ∈ ℱ, ∀ x : β, ∀ t ∈ T P,
      (P.map fun y ↦ s (t, y)).quantile (1 / 2) ≤ (P.map fun y ↦ s (x, y)).quantile (1 / 2) :=
  Iff.rfl

/-- Modified strict median-consistency: `med_P(s(t, Y)) < med_P(s(x, Y))` whenever `t ∈ T P` and
`x ∉ T P`. -/
def IsMeasureMedianStrictlyConsistent {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ℱ : Set (Measure α)) (T : Measure α → Set β) (s : β × α → ℝ) : Prop :=
  Measurable s ∧ ∀ P ∈ ℱ, ∀ x : β, ∀ t ∈ T P,
    (P.map fun y ↦ s (t, y)).quantile (1 / 2) ≤ (P.map fun y ↦ s (x, y)).quantile (1 / 2) ∧
      ((P.map fun y ↦ s (x, y)).quantile (1 / 2) =
        (P.map fun y ↦ s (t, y)).quantile (1 / 2) → x ∈ T P)

theorem isMeasureMedianStrictlyConsistent_def {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ℱ : Set (Measure α)) (T : Measure α → Set β) (s : β × α → ℝ) :
    IsMeasureMedianStrictlyConsistent ℱ T s ↔ Measurable s ∧ ∀ P ∈ ℱ, ∀ x : β, ∀ t ∈ T P,
      (P.map fun y ↦ s (t, y)).quantile (1 / 2) ≤ (P.map fun y ↦ s (x, y)).quantile (1 / 2) ∧
        ((P.map fun y ↦ s (x, y)).quantile (1 / 2) =
          (P.map fun y ↦ s (t, y)).quantile (1 / 2) → x ∈ T P) := Iff.rfl

@[simp, grind =]
theorem isMeasureMedianStrictlyConsistent_iff {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ℱ : Set (Measure α)} {T : Measure α → Set β} {s : β × α → ℝ} :
    IsMeasureMedianStrictlyConsistent ℱ T s ↔ Measurable s ∧ ∀ P ∈ ℱ, ∀ x : β, ∀ t ∈ T P,
      (P.map fun y ↦ s (t, y)).quantile (1 / 2) ≤ (P.map fun y ↦ s (x, y)).quantile (1 / 2) ∧
        ((P.map fun y ↦ s (x, y)).quantile (1 / 2) =
          (P.map fun y ↦ s (t, y)).quantile (1 / 2) → x ∈ T P) := Iff.rfl

/-- Strict median-consistency implies median-consistency. -/
theorem IsMeasureMedianStrictlyConsistent.isMeasureMedianConsistent {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ℱ : Set (Measure α)} {T : Measure α → Set β}
    {s : β × α → ℝ} (hs : IsMeasureMedianStrictlyConsistent ℱ T s) :
    IsMeasureMedianConsistent ℱ T s := ⟨hs.1, fun P hP x t ht ↦ (hs.2 P hP x t ht).1⟩

/-- Strict median-consistency yields strict inequality `med_P(s(t, Y)) < med_P(s(x, Y))` whenever
`t ∈ T P` and `x ∉ T P`. -/
theorem IsMeasureMedianStrictlyConsistent.median_lt {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ℱ : Set (Measure α)} {T : Measure α → Set β} {s : β × α → ℝ}
    (hs : IsMeasureMedianStrictlyConsistent ℱ T s) {P : Measure α} (hP : P ∈ ℱ) {t x : β}
    (ht : t ∈ T P) (hx : x ∉ T P) :
    (P.map fun y ↦ s (t, y)).quantile (1 / 2) < (P.map fun y ↦ s (x, y)).quantile (1 / 2) :=
  lt_of_le_of_ne (hs.2 P hP x t ht).1 fun h_eq ↦ hx ((hs.2 P hP x t ht).2 h_eq.symm)

private lemma quantile_half_eq_of_gt_half {P : Measure ℝ} [IsProbabilityMeasure P] {a : ℝ}
    (ha : 1 / 2 < P.real {a}) : P.quantile (1 / 2) = a := by
  have hle : P.quantile (1 / 2) ≤ a := by
    rw [Measure.quantile_le_iff P (by norm_num) (by norm_num), cdf_eq_real]
    exact ha.le.trans (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl)))
  have hnotlt : ¬ P.quantile (1 / 2) < a := fun hlt ↦ by
    have hcdf : cdf P (P.quantile (1 / 2)) < 1 / 2 := by
      rw [cdf_eq_real]
      have hsub : Set.Iic (P.quantile (1 / 2)) ⊆ ({a} : Set ℝ)ᶜ := fun y hy hya ↦ by
        have hy' : y ≤ P.quantile (1 / 2) := hy
        rw [Set.mem_singleton_iff.mp hya] at hy'; linarith
      calc P.real (Set.Iic (P.quantile (1 / 2))) ≤ P.real ({a}ᶜ) := measureReal_mono hsub
        _ = 1 - P.real {a} := by rw [measureReal_compl (measurableSet_singleton a), probReal_univ]
        _ < 1 / 2 := by linarith
    exact lt_irrefl _ ((Measure.lt_quantile_iff P (by norm_num) (by norm_num)).mpr hcdf)
  exact le_antisymm hle (not_lt.mp hnotlt)

/-- Squared error is strictly `ℱ`-consistent for the mean on `Statistics.meanMeasureSet`, yet
fails modified median-consistency on the very same family. -/
theorem squaredLoss_not_isMeasureMedianConsistent_mean :
    let ℱmean : Set (Measure ℝ) :=
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y ^ 2) P}
    let sSq : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) ^ 2
    Statistics.IsMeasureStrictlyConsistent ℱmean Statistics.meanMeasureSet sSq ∧
      ¬ IsMeasureMedianConsistent ℱmean Statistics.meanMeasureSet sSq := by
  intro ℱmean sSq
  refine ⟨Statistics.squaredLoss_isMeasureStrictlyConsistent_mean, fun hmed ↦ ?_⟩
  let w : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let P : Measure ℝ := (Measure.dirac (4 : ℝ)).atomMixture 0 w
  have hP_mem : P ∈ ℱmean := ⟨inferInstance, by
    rw [show P = (Measure.dirac (4 : ℝ)).atomMixture 0 w from rfl, Measure.atomMixture_def]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)⟩
  have hmean : (1 : ℝ) ∈ Statistics.meanMeasureSet P := by
    rw [Statistics.mem_meanMeasureSet_iff, Measure.integral_id_atomMixture _ 0 w
      (integrable_dirac (by simp))]
    simp only [integral_dirac]; dsimp [w]; norm_num
  have hP0 : P.real {0} = 3 / 4 := by simp [P, w]
  have hq1 : (P.map fun y ↦ sSq (1, y)).quantile (1 / 2) = 1 := by
    refine quantile_half_eq_of_gt_half ?_
    rw [Measure.real_def, Measure.map_apply (by fun_prop) (measurableSet_singleton 1)]
    have hle := measureReal_mono (μ := P) (show ({0} : Set ℝ) ⊆ (fun y ↦ sSq (1, y)) ⁻¹' {1}
      from fun y hy ↦ by simp [Set.mem_singleton_iff.mp hy, sSq])
    rw [hP0, Measure.real_def] at hle; exact (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le hle
  have hq0 : (P.map fun y ↦ sSq (0, y)).quantile (1 / 2) = 0 := by
    refine quantile_half_eq_of_gt_half ?_
    rw [Measure.real_def, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have hle := measureReal_mono (μ := P) (show ({0} : Set ℝ) ⊆ (fun y ↦ sSq (0, y)) ⁻¹' {0}
      from fun y hy ↦ by simp [Set.mem_singleton_iff.mp hy, sSq])
    rw [hP0, Measure.real_def] at hle; exact (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le hle
  have hle := hmed.2 P hP_mem 0 1 hmean
  rw [hq1, hq0] at hle; norm_num at hle

/-- Even when `s` is median-strictly-consistent for `T` on `ℱ`, any contamination shifting the
target value (`tIdeal ∉ T F_t`) makes the ideal-optimal `tIdeal` strictly median-suboptimal under
`F_t`. -/
theorem medianOptimal_ideal_suboptimal_under_contamination {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ℱ : Set (Measure α)} {T : Measure α → Set β} {s : β × α → ℝ}
    (hs : IsMeasureMedianStrictlyConsistent ℱ T s) {F_t : Measure α} (hFt : F_t ∈ ℱ)
    {tIdeal tCont : β} (htCont : tCont ∈ T F_t) (htNotIdeal : tIdeal ∉ T F_t) :
    (F_t.map fun y ↦ s (tCont, y)).quantile (1 / 2) <
      (F_t.map fun y ↦ s (tIdeal, y)).quantile (1 / 2) := hs.median_lt hFt htCont htNotIdeal

/-- Non-vacuous convex-contamination witness for `IsMeasureMedianStrictlyConsistent`: absolute error
is median-strictly-consistent for the median on
`{P | IsProbabilityMeasure P ∧ ∃ a, 1/2 < P.real {a}}`, yet for `F = (3/4) δ_0 + (1/4) N(0, 1)`
and `F_t = (1 - t) F + t δ_4` (`t = 3/4`), the ideal median `0` is strictly suboptimal under `F_t`.
-/
theorem exists_medianStrictlyConsistent_contaminated_suboptimal :
    let ℱ : Set (Measure ℝ) :=
      {P : Measure ℝ | IsProbabilityMeasure P ∧ ∃ a : ℝ, 1 / 2 < P.real {a}}
    let T : Measure ℝ → Set ℝ := fun P ↦ {P.quantile (1 / 2)}
    let sAbs : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2|
    let F : Measure ℝ := (gaussianReal 0 1).atomMixture 0 ⟨3 / 4, by constructor <;> norm_num⟩
    let t : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    let F_t : Measure ℝ := F.atomMixture 4 t
    IsMeasureMedianStrictlyConsistent ℱ T sAbs ∧
      F ∈ ℱ ∧ F_t ∈ ℱ ∧ (0 : ℝ) ∈ T F ∧ (4 : ℝ) ∈ T F_t ∧
        (F_t.map fun y ↦ sAbs (4, y)).quantile (1 / 2) <
          (F_t.map fun y ↦ sAbs (0, y)).quantile (1 / 2) := by
  intro ℱ T sAbs F t F_t
  have hstrict : IsMeasureMedianStrictlyConsistent ℱ T sAbs := by
    refine ⟨(continuous_fst.sub continuous_snd).abs.measurable, fun P hP x u hu ↦ ?_⟩
    rcases hP with ⟨hprobP, a, ha⟩
    have hqP : P.quantile (1 / 2) = a := quantile_half_eq_of_gt_half ha
    simp only [T, Set.mem_singleton_iff] at hu; rw [hqP] at hu; subst hu
    have hq_self : (P.map fun y ↦ sAbs (u, y)).quantile (1 / 2) = 0 := by
      refine quantile_half_eq_of_gt_half ?_
      rw [Measure.real_def, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
      exact ha.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr (by simp [sAbs])))
    have hq_nonneg : ∀ z : ℝ, 0 ≤ (P.map fun y ↦ sAbs (z, y)).quantile (1 / 2) := fun z ↦ by
      by_contra hlt; push Not at hlt
      have hcdf : cdf (P.map fun y ↦ sAbs (z, y))
          ((P.map fun y ↦ sAbs (z, y)).quantile (1 / 2)) = 0 := by
        rw [cdf_eq_real, Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
        have hempty : (fun y ↦ sAbs (z, y)) ⁻¹'
            Set.Iic ((P.map fun y ↦ sAbs (z, y)).quantile (1 / 2)) = ∅ := by
          ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
            not_le]
          exact hlt.trans_le (abs_nonneg _)
        rw [hempty, measure_empty, ENNReal.toReal_zero]
      have hge := Measure.le_cdf_quantile (P.map fun y ↦ sAbs (z, y)) (t := 1 / 2) (by norm_num)
      linarith
    refine ⟨hq_self.symm ▸ hq_nonneg x, fun heq ↦ ?_⟩
    rw [hq_self] at heq; by_contra hxne
    have hx_not_u : x ≠ u := by
      dsimp [T] at hxne; rw [Set.mem_singleton_iff, hqP] at hxne; exact hxne
    have hpos : 0 < |x - u| := abs_pos.mpr (sub_ne_zero.mpr hx_not_u)
    have hhalf_lt : |x - u| / 2 < (P.map fun y ↦ sAbs (x, y)).quantile (1 / 2) := by
      rw [Measure.lt_quantile_iff _ (by norm_num) (by norm_num), cdf_eq_real,
        Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
      have hsub : (fun y ↦ sAbs (x, y)) ⁻¹' Set.Iic (|x - u| / 2) ⊆ ({u} : Set ℝ)ᶜ :=
        fun y hy hyu ↦ by
          have hy' : sAbs (x, y) ≤ |x - u| / 2 := hy
          rw [Set.mem_singleton_iff.mp hyu] at hy'; dsimp [sAbs] at hy'; linarith
      calc P.real ((fun y ↦ sAbs (x, y)) ⁻¹' Set.Iic (|x - u| / 2))
          ≤ P.real ({u}ᶜ) := measureReal_mono hsub
        _ = 1 - P.real {u} := by rw [measureReal_compl (measurableSet_singleton u), probReal_univ]
        _ < 1 / 2 := by linarith
    linarith [heq, hhalf_lt, half_pos hpos]
  have hF0 : (1 / 2 : ℝ) < F.real {0} := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    dsimp [F]; rw [Measure.atomMixture_real_singleton, Measure.real_def, measure_singleton]
    norm_num
  have hFt4 : (1 / 2 : ℝ) < F_t.real {4} := by
    dsimp [F_t]; rw [Measure.atomMixture_real_singleton]
    have hnn : 0 ≤ F.real {4} := measureReal_nonneg; dsimp [t]; nlinarith [unitInterval.le_one t]
  have h0_mem : (0 : ℝ) ∈ T F := by
    change (0 : ℝ) ∈ {F.quantile (1 / 2)}; rw [quantile_half_eq_of_gt_half hF0]; simp
  have h4_mem : (4 : ℝ) ∈ T F_t := by
    change (4 : ℝ) ∈ {F_t.quantile (1 / 2)}; rw [quantile_half_eq_of_gt_half hFt4]; simp
  exact ⟨hstrict, ⟨inferInstance, 0, hF0⟩, ⟨inferInstance, 4, hFt4⟩, h0_mem, h4_mem,
    medianOptimal_ideal_suboptimal_under_contamination hstrict ⟨inferInstance, 4, hFt4⟩ h4_mem
      (by change (0 : ℝ) ∉ {F_t.quantile (1 / 2)}; rw [quantile_half_eq_of_gt_half hFt4]; norm_num)⟩

end ModifiedMedianElicitability

end Papers.arxiv_2405_09943
