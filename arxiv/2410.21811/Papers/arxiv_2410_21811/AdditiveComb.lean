module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2410_21811.NearlyLinearSubset
public import Papers.arxiv_2410_21811.PFR

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Modified BSG (Appendix C) and Dense Subspace Extraction (Theorem 19)

This module formalizes Appendix C (Modified Balog–Szemerédi–Gowers theorem,
`main.tex:1011-1019, 1120-1183`) and Theorem 19 (`thm:tol_test_main`, `main.tex:619-631`) of
arXiv:2410.21811.

## Main results

* `Papers.arxiv_2410_21811.modified_bsg` and
  `Papers.arxiv_2410_21811.modified_bsg_gamma_div_six` (Appendix C, `main.tex:1011-1031,
  1120-1183`): modified Balog–Szemerédi–Gowers theorem with restored constant `2048 ε⁻⁶`
  (and verbatim specialization `(36/γ)⁶` at `ε = γ/6`), together with the arithmetic witness
  `Papers.arxiv_2410_21811.bsg_appendix_c_factor_witness`.
* `Papers.arxiv_2410_21811.tol_test_main_explicit` and
  `Papers.arxiv_2410_21811.tol_test_main` (`thm:tol_test_main`, `main.tex:619-631`): existence
  of a subspace `V ≤ 𝔽₂^{2n}` with `∑_{x ∈ V} ⟨ψ|W_x|ψ⟩² ≥ C₁ γ⁵⁵ |V|` and `≥ C₂ γ⁵⁷ 2ⁿ`,
  proved directly via `entropic_bsg`, `entropic_pfr`, and `sum_charDist_coset_le_subspace`.
-/

public section

noncomputable section

open scoped Finset BigOperators Pointwise
open Cslib.Probability.PMF

namespace Papers.arxiv_2410_21811

section ModifiedBSG

/-- **Modified Balog–Szemerédi–Gowers Theorem (Appendix C, `main.tex:1011-1019, 1120-1183`)** with
the mathematically restored doubling constant `2048 ε⁻⁶` (preserving the exact Appendix C
dependent-random-choice proof and restoring the `(1/16)² = 1/256` factor omitted between
`main.tex:1175` and `main.tex:1176`). -/
theorem modified_bsg {n : ℕ} {S : Finset (PhaseSpace n)} (hS : S.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hlin : additiveLinearity S ≥ ε) :
    ∃ S' : Finset (PhaseSpace n), S' ⊆ S ∧ S'.Nonempty ∧
      (S'.card : ℝ) ≥ (ε / (2 * Real.sqrt 2)) * (S.card : ℝ) ∧
      ((S' + S').card : ℝ) / (S'.card : ℝ) ≤ 2048 * (1 / ε) ^ 6 := by
  classical
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  let r : PhaseSpace n → ℕ := fun x ↦ ((S ×ˢ S).filter fun p ↦ p.1 + p.2 = x).card
  have hsum_r : (∑ z ∈ S, (r z : ℝ)) ≥ ε * (S.card : ℝ) ^ 2 := by
    have hcard_eq : (∑ z ∈ S, r z) = ((S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, b⟩; simp [Finset.mem_biUnion, Finset.mem_filter]; tauto
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hmul := mul_le_mul_of_nonneg_right hlin (sq_nonneg (S.card : ℝ))
    rw [additiveLinearity_mul_sq_card hS] at hmul
    have hcast : (∑ z ∈ S, (r z : ℝ)) = (((S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S).card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith
  let B : PhaseSpace n → Finset (PhaseSpace n) := fun z ↦ S.filter fun a ↦ a + z ∈ S
  have hB_card : ∀ z : PhaseSpace n, (B z).card = r z := fun z ↦ by
    refine Finset.card_bij (fun a _ ↦ (a, a + z)) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ by
      simpa using congrArg Prod.fst h) (fun ⟨a, b⟩ hab ↦ ?_)
    · rcases Finset.mem_filter.mp ha with ⟨haS, hazS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haS, hazS⟩, ?_⟩
      rw [← add_assoc, phaseSpace_add_self, zero_add]
    · rcases Finset.mem_filter.mp hab with ⟨habS, hsum⟩
      rcases Finset.mem_product.mp habS with ⟨haS, hbS⟩
      have hbz : b = a + z := by
        rw [← hsum, ← add_assoc, phaseSpace_add_self, zero_add]
      exact ⟨a, Finset.mem_filter.mpr ⟨haS, hbz ▸ hbS⟩, Prod.ext rfl hbz.symm⟩
  let c : ℝ := 1 / 16
  let Bad : Finset (PhaseSpace n × PhaseSpace n) :=
    (S ×ˢ S).filter fun p ↦ (r (p.1 + p.2) : ℝ) < c * ε ^ 2 * (S.card : ℝ)
  have hsum_B : (∑ z ∈ S, ((B z).card : ℝ)) ≥ ε * (S.card : ℝ) ^ 2 := by
    simpa only [hB_card] using hsum_r
  have hsum_Bsq : (∑ z ∈ S, ((B z).card : ℝ) ^ 2) ≥ ε ^ 2 * (S.card : ℝ) ^ 3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun z ↦ ((B z).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hnn : 0 ≤ ∑ z ∈ S, ((B z).card : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsq : (ε * (S.card : ℝ) ^ 2) ^ 2 ≤ (∑ z ∈ S, ((B z).card : ℝ)) ^ 2 :=
      sq_le_sq' (by nlinarith) hsum_B
    have hle : ε ^ 2 * (S.card : ℝ) ^ 4 ≤ (S.card : ℝ) * ∑ z ∈ S, ((B z).card : ℝ) ^ 2 := by
      nlinarith
    have hcancel : (S.card : ℝ) * (ε ^ 2 * (S.card : ℝ) ^ 3) = ε ^ 2 * (S.card : ℝ) ^ 4 := by ring
    nlinarith
  have hsum_bad : (∑ z ∈ S, (((B z ×ˢ B z) ∩ Bad).card : ℝ)) ≤ c * ε ^ 2 * (S.card : ℝ) ^ 3 := by
    have hdouble : (∑ z ∈ S, ((B z ×ˢ B z) ∩ Bad).card) =
        ∑ p ∈ Bad, (S.filter fun z ↦ p.1 + z ∈ S ∧ p.2 + z ∈ S).card := by
      calc ∑ z ∈ S, ((B z ×ˢ B z) ∩ Bad).card
          = ∑ z ∈ S, ∑ p ∈ Bad, if p ∈ B z ×ˢ B z then 1 else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.inter_comm, Finset.card_eq_sum_ones, ← Finset.sum_filter]
            rfl
        _ = ∑ p ∈ Bad, ∑ z ∈ S, if p ∈ B z ×ˢ B z then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ Bad, (S.filter fun z ↦ p.1 + z ∈ S ∧ p.2 + z ∈ S).card := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun z _ ↦ by
              simp [B, Finset.mem_product, hp1, hp2]
    have hcount_le : ∀ p ∈ Bad, (S.filter fun z ↦ p.1 + z ∈ S ∧ p.2 + z ∈ S).card ≤
        r (p.1 + p.2) := fun p _ ↦ by
      refine Finset.card_le_card_of_injOn (fun z ↦ (p.1 + z, p.2 + z)) (fun z hz ↦ ?_)
        (fun z₁ _ z₂ _ h ↦ ?_)
      · rcases Finset.mem_filter.mp hz with ⟨_, h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
        calc (p.1 + z) + (p.2 + z) = (p.1 + p.2) + (z + z) := by abel
          _ = p.1 + p.2 := by rw [phaseSpace_add_self, add_zero]
      · have h1 : p.1 + z₁ = p.1 + z₂ := congrArg Prod.fst h
        exact add_left_cancel h1
    have hcast : (∑ z ∈ S, (((B z ×ˢ B z) ∩ Bad).card : ℝ)) =
        ∑ p ∈ Bad, ((S.filter fun z ↦ p.1 + z ∈ S ∧ p.2 + z ∈ S).card : ℝ) := by
      exact_mod_cast hdouble
    rw [hcast]
    calc ∑ p ∈ Bad, ((S.filter fun z ↦ p.1 + z ∈ S ∧ p.2 + z ∈ S).card : ℝ)
        ≤ ∑ p ∈ Bad, (r (p.1 + p.2) : ℝ) :=
          Finset.sum_le_sum fun p hp ↦ by exact_mod_cast hcount_le p hp
      _ ≤ ∑ _p ∈ Bad, (c * ε ^ 2 * (S.card : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2.le
      _ = (Bad.card : ℝ) * (c * ε ^ 2 * (S.card : ℝ)) := by simp
      _ ≤ (S.card : ℝ) ^ 2 * (c * ε ^ 2 * (S.card : ℝ)) := by
          have hBcard : (Bad.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
            have hle : Bad.card ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
            have hprod : ((S ×ˢ S).card : ℝ) = (S.card : ℝ) ^ 2 := by
              rw [Finset.card_product, Nat.cast_mul, sq]
            exact (show (Bad.card : ℝ) ≤ (S ×ˢ S).card by exact_mod_cast hle).trans_eq hprod
          exact mul_le_mul_of_nonneg_right hBcard (by positivity)
      _ = c * ε ^ 2 * (S.card : ℝ) ^ 3 := by ring
  have hsum_comb : (∑ z ∈ S, (2 * c * ((B z).card : ℝ) ^ 2 -
      (((B z ×ˢ B z) ∩ Bad).card : ℝ))) ≥ c * ε ^ 2 * (S.card : ℝ) ^ 3 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsum_Bsq (by norm_num [c] : 0 ≤ 2 * c)
    linarith
  have hex_z : ∃ z ∈ S, 2 * c * ((B z).card : ℝ) ^ 2 -
      (((B z ×ˢ B z) ∩ Bad).card : ℝ) ≥ c * ε ^ 2 * (S.card : ℝ) ^ 2 := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hS hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    have heq : (S.card : ℝ) * (c * ε ^ 2 * (S.card : ℝ) ^ 2) = c * ε ^ 2 * (S.card : ℝ) ^ 3 := by
      ring
    linarith
  obtain ⟨z, _, hz_good⟩ := hex_z
  set B₀ : Finset (PhaseSpace n) := B z
  have hB₀_sq : ((B₀.card : ℝ) ^ 2) ≥ (ε ^ 2 / 2) * (S.card : ℝ) ^ 2 := by
    have hbad_nn : (0 : ℝ) ≤ (((B₀ ×ˢ B₀) ∩ Bad).card : ℝ) := Nat.cast_nonneg _
    have hcpos : (0 : ℝ) < c := by norm_num [c]
    nlinarith
  have hB₀_card : (B₀.card : ℝ) ≥ (ε / Real.sqrt 2) * (S.card : ℝ) := by
    have hsq : ((ε / Real.sqrt 2) * (S.card : ℝ)) ^ 2 = (ε ^ 2 / 2) * (S.card : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hnn : 0 ≤ (ε / Real.sqrt 2) * (S.card : ℝ) := by positivity
    nlinarith [sq_nonneg ((B₀.card : ℝ) - (ε / Real.sqrt 2) * (S.card : ℝ))]
  have hB₀_pos : (0 : ℝ) < B₀.card := lt_of_lt_of_le (by positivity) hB₀_card
  have hB₀_bad : (((B₀ ×ˢ B₀) ∩ Bad).card : ℝ) ≤ 2 * c * (B₀.card : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ c * ε ^ 2 * (S.card : ℝ) ^ 2 := by positivity
    linarith
  let E : Finset (PhaseSpace n × PhaseSpace n) :=
    (B₀ ×ˢ B₀).filter fun p ↦ (r (p.1 + p.2) : ℝ) ≥ c * ε ^ 2 * (S.card : ℝ)
  have hE_compl : E.card + ((B₀ ×ˢ B₀) ∩ Bad).card = B₀.card * B₀.card := by
    have hpart : (B₀ ×ˢ B₀) ∩ Bad = (B₀ ×ˢ B₀).filter fun p ↦
        ¬ ((r (p.1 + p.2) : ℝ) ≥ c * ε ^ 2 * (S.card : ℝ)) := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_filter, Bad, not_le]
      constructor
      · rintro ⟨hpB, _, hlt⟩; exact ⟨hpB, hlt⟩
      · rintro ⟨hpB, hlt⟩
        rcases Finset.mem_product.mp hpB with ⟨h1, h2⟩
        exact ⟨hpB, Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1,
          (Finset.mem_filter.mp h2).1⟩, hlt⟩
    rw [hpart]
    have hsum1 := Finset.sum_filter_add_sum_filter_not (B₀ ×ˢ B₀)
      (fun p ↦ (r (p.1 + p.2) : ℝ) ≥ c * ε ^ 2 * (S.card : ℝ)) (fun _ ↦ (1 : ℕ))
    simpa [E, Finset.card_product] using hsum1
  have hE_ge : (E.card : ℝ) ≥ (7 / 8) * (B₀.card : ℝ) ^ 2 := by
    have hcast : (E.card : ℝ) + (((B₀ ×ˢ B₀) ∩ Bad).card : ℝ) = (B₀.card : ℝ) ^ 2 := by
      have := congrArg (fun k : ℕ ↦ (k : ℝ)) hE_compl
      push_cast at this; linarith
    norm_num [c] at hB₀_bad; linarith
  let deg : PhaseSpace n → ℕ := fun a ↦ (B₀.filter fun x ↦ (a, x) ∈ E).card
  have hsum_deg : (∑ a ∈ B₀, deg a) = E.card := by
    calc ∑ a ∈ B₀, (B₀.filter fun x ↦ (a, x) ∈ E).card
        = ∑ a ∈ B₀, ∑ x ∈ B₀, if (a, x) ∈ E then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ p ∈ B₀ ×ˢ B₀, if p ∈ E then 1 else 0 := (Finset.sum_product' _ _ _).symm
      _ = E.card := by
          rw [← Finset.card_filter]
          congr 1; ext p
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h ↦ (Finset.mem_filter.mp h).1
  let S' : Finset (PhaseSpace n) := B₀.filter fun a ↦ (deg a : ℝ) ≥ (3 / 4) * (B₀.card : ℝ)
  have hS'_sub : S' ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hS'_card_B₀ : (S'.card : ℝ) ≥ (1 / 2) * (B₀.card : ℝ) := by
    have hsplit : (∑ a ∈ B₀, (deg a : ℝ)) =
        (∑ a ∈ S', (deg a : ℝ)) +
          ∑ a ∈ B₀.filter (fun a ↦ ¬ ((deg a : ℝ) ≥ (3 / 4) * (B₀.card : ℝ))), (deg a : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not B₀ _ _).symm
    have hdeg_le : ∀ a ∈ B₀, (deg a : ℝ) ≤ (B₀.card : ℝ) := fun a _ ↦ by
      exact_mod_cast Finset.card_filter_le B₀ _
    have h1 : (∑ a ∈ S', (deg a : ℝ)) ≤ (S'.card : ℝ) * (B₀.card : ℝ) := by
      calc ∑ a ∈ S', (deg a : ℝ)
          ≤ ∑ _a ∈ S', (B₀.card : ℝ) :=
            Finset.sum_le_sum fun a ha ↦ hdeg_le a (Finset.mem_filter.mp ha).1
        _ = (S'.card : ℝ) * (B₀.card : ℝ) := by simp
    have h2 : (∑ a ∈ B₀.filter (fun a ↦ ¬ ((deg a : ℝ) ≥ (3 / 4) * (B₀.card : ℝ))), (deg a : ℝ)) ≤
        ((B₀.card : ℝ) - (S'.card : ℝ)) * ((3 / 4) * (B₀.card : ℝ)) := by
      have hcard_not : ((B₀.filter (fun a ↦ ¬ ((deg a : ℝ) ≥ (3 / 4) * (B₀.card : ℝ)))).card : ℝ) =
          (B₀.card : ℝ) - (S'.card : ℝ) := by
        have h : S'.card +
            (B₀.filter fun a ↦ ¬ ((deg a : ℝ) ≥ (3 / 4) * (B₀.card : ℝ))).card = B₀.card := by
          have hsum1 := Finset.sum_filter_add_sum_filter_not B₀
            (fun a ↦ (deg a : ℝ) ≥ (3 / 4) * (B₀.card : ℝ)) (fun _ ↦ (1 : ℕ))
          simpa [S'] using hsum1
        have hc := congrArg (fun k : ℕ ↦ (k : ℝ)) h
        push_cast at hc; linarith
      calc ∑ a ∈ B₀.filter (fun a ↦ ¬ ((deg a : ℝ) ≥ (3 / 4) * (B₀.card : ℝ))), (deg a : ℝ)
          ≤ ∑ _a ∈ B₀.filter (fun a ↦ ¬ ((deg a : ℝ) ≥ (3 / 4) * (B₀.card : ℝ))),
              ((3 / 4) * (B₀.card : ℝ)) :=
            Finset.sum_le_sum fun a ha ↦ le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2)
        _ = ((B₀.card : ℝ) - (S'.card : ℝ)) * ((3 / 4) * (B₀.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_not]
    have hsum_cast : (∑ a ∈ B₀, (deg a : ℝ)) = (E.card : ℝ) := by exact_mod_cast hsum_deg
    nlinarith
  have hS'_card : (S'.card : ℝ) ≥ (ε / (2 * Real.sqrt 2)) * (S.card : ℝ) := by
    have heq : (1 / 2 : ℝ) * ((ε / Real.sqrt 2) * (S.card : ℝ)) =
        (ε / (2 * Real.sqrt 2)) * (S.card : ℝ) := by ring
    linarith
  have hS'_pos : (0 : ℝ) < S'.card := lt_of_lt_of_le (by positivity) hS'_card
  have hS'_ne : S'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS'_pos)
  have hcommon : ∀ a ∈ S', ∀ b ∈ S',
      ((B₀.filter fun x ↦ (a, x) ∈ E ∧ (b, x) ∈ E).card : ℝ) ≥ (1 / 2) * (B₀.card : ℝ) := by
    intro a ha b hb
    let Na := B₀.filter fun x ↦ (a, x) ∈ E
    let Nb := B₀.filter fun x ↦ (b, x) ∈ E
    have hcup : (Na ∪ Nb).card ≤ B₀.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hinc := Finset.card_union_add_card_inter Na Nb
    have hinter : Na ∩ Nb = B₀.filter fun x ↦ (a, x) ∈ E ∧ (b, x) ∈ E := by
      ext x; simp only [Na, Nb, Finset.mem_inter, Finset.mem_filter]; tauto
    have ha_deg : (Na.card : ℝ) ≥ (3 / 4) * (B₀.card : ℝ) := (Finset.mem_filter.mp ha).2
    have hb_deg : (Nb.card : ℝ) ≥ (3 / 4) * (B₀.card : ℝ) := (Finset.mem_filter.mp hb).2
    have hcast1 : ((Na ∪ Nb).card : ℝ) + ((Na ∩ Nb).card : ℝ) = (Na.card : ℝ) + (Nb.card : ℝ) := by
      exact_mod_cast hinc
    have hcast2 : ((Na ∪ Nb).card : ℝ) ≤ (B₀.card : ℝ) := by exact_mod_cast hcup
    rw [← hinter]; linarith
  have hex_rep : ∀ u : PhaseSpace n, u ∈ S' + S' → ∃ p : PhaseSpace n × PhaseSpace n,
      p.1 ∈ S' ∧ p.2 ∈ S' ∧ p.1 + p.2 = u := fun u hu ↦ by
    rcases Finset.mem_add.mp hu with ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), ha, hb, hab⟩
  choose rep hrep_mem using fun u : { u // u ∈ S' + S' } ↦ hex_rep u.1 u.2
  let Q : Finset ((PhaseSpace n × PhaseSpace n) × (PhaseSpace n × PhaseSpace n)) :=
    (S ×ˢ S) ×ˢ (S ×ˢ S)
  have hQ_card : (Q.card : ℝ) = (S.card : ℝ) ^ 4 := by
    simp only [Q, Finset.card_product, Nat.cast_mul]; ring
  let fiber : { u // u ∈ S' + S' } → PhaseSpace n →
      Finset ((PhaseSpace n × PhaseSpace n) × (PhaseSpace n × PhaseSpace n)) :=
    fun u x ↦ ((S ×ˢ S).filter fun p ↦ p.1 + p.2 = (rep u).1 + x) ×ˢ
      ((S ×ˢ S).filter fun q ↦ q.1 + q.2 = (rep u).2 + x)
  have hfiber_sub : ∀ u x, fiber u x ⊆ Q := fun u x ↦
    Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hfiber_disj : Set.PairwiseDisjoint
      ((Finset.univ ×ˢ B₀ : Finset ({ u // u ∈ S' + S' } × PhaseSpace n)) :
        Set ({ u // u ∈ S' + S' } × PhaseSpace n))
      (fun ux ↦ fiber ux.1 ux.2) := by
    rintro ⟨u₁, x₁⟩ _ ⟨u₂, x₂⟩ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨⟨s₁, s₂⟩, ⟨s₃, s₄⟩⟩ h1 h2
    rcases Finset.mem_product.mp h1 with ⟨hp1, hq1⟩
    rcases Finset.mem_product.mp h2 with ⟨hp2, hq2⟩
    have hsum1 : s₁ + s₂ = (rep u₁).1 + x₁ := (Finset.mem_filter.mp hp1).2
    have hsum2 : s₃ + s₄ = (rep u₁).2 + x₁ := (Finset.mem_filter.mp hq1).2
    have hsum1' : s₁ + s₂ = (rep u₂).1 + x₂ := (Finset.mem_filter.mp hp2).2
    have hsum2' : s₃ + s₄ = (rep u₂).2 + x₂ := (Finset.mem_filter.mp hq2).2
    have hu_eq : u₁.1 = u₂.1 := by
      have hL : (s₁ + s₂) + (s₃ + s₄) = u₁.1 := by
        rw [hsum1, hsum2]
        calc (rep u₁).1 + x₁ + ((rep u₁).2 + x₁)
            = ((rep u₁).1 + (rep u₁).2) + (x₁ + x₁) := by abel
          _ = u₁.1 := by rw [(hrep_mem u₁).2.2, phaseSpace_add_self, add_zero]
      have hR : (s₁ + s₂) + (s₃ + s₄) = u₂.1 := by
        rw [hsum1', hsum2']
        calc (rep u₂).1 + x₂ + ((rep u₂).2 + x₂)
            = ((rep u₂).1 + (rep u₂).2) + (x₂ + x₂) := by abel
          _ = u₂.1 := by rw [(hrep_mem u₂).2.2, phaseSpace_add_self, add_zero]
      exact hL.symm.trans hR
    have hu_sub : u₁ = u₂ := Subtype.ext hu_eq
    subst hu_sub
    have hx_eq : x₁ = x₂ := add_left_cancel (hsum1.symm.trans hsum1')
    exact hne (Prod.ext rfl hx_eq)
  have hquad_le : (∑ u : { u // u ∈ S' + S' }, ∑ x ∈ B₀,
      (r ((rep u).1 + x) : ℝ) * (r ((rep u).2 + x) : ℝ)) ≤ (S.card : ℝ) ^ 4 := by
    have hcard_le : ((Finset.univ ×ˢ B₀).biUnion fun ux ↦ fiber ux.1 ux.2).card ≤ Q.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun ux _ ↦ hfiber_sub ux.1 ux.2)
    rw [Finset.card_biUnion hfiber_disj, Finset.sum_product] at hcard_le
    have hcast : (∑ u : { u // u ∈ S' + S' }, ∑ x ∈ B₀, ((fiber u x).card : ℝ)) ≤
        (Q.card : ℝ) := by exact_mod_cast hcard_le
    rw [hQ_card] at hcast
    refine (le_of_eq ?_).trans hcast
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [fiber, r, Finset.card_product, Nat.cast_mul]
  have hquad_ge : ((S' + S').card : ℝ) * ((1 / 2) * (B₀.card : ℝ)) *
      (c * ε ^ 2 * (S.card : ℝ)) ^ 2 ≤
      ∑ u : { u // u ∈ S' + S' }, ∑ x ∈ B₀,
        (r ((rep u).1 + x) : ℝ) * (r ((rep u).2 + x) : ℝ) := by
    have hinner : ∀ u : { u // u ∈ S' + S' },
        ((1 / 2) * (B₀.card : ℝ)) * (c * ε ^ 2 * (S.card : ℝ)) ^ 2 ≤
          ∑ x ∈ B₀, (r ((rep u).1 + x) : ℝ) * (r ((rep u).2 + x) : ℝ) := fun u ↦ by
      let C := B₀.filter fun x ↦ ((rep u).1, x) ∈ E ∧ ((rep u).2, x) ∈ E
      have hC_ge := hcommon (rep u).1 (hrep_mem u).1 (rep u).2 (hrep_mem u).2.1
      calc ((1 / 2) * (B₀.card : ℝ)) * (c * ε ^ 2 * (S.card : ℝ)) ^ 2
          ≤ (C.card : ℝ) * (c * ε ^ 2 * (S.card : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)
        _ = ∑ _x ∈ C, (c * ε ^ 2 * (S.card : ℝ)) ^ 2 := by simp
        _ ≤ ∑ x ∈ C, (r ((rep u).1 + x) : ℝ) * (r ((rep u).2 + x) : ℝ) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
            have hr1 : (r ((rep u).1 + x) : ℝ) ≥ c * ε ^ 2 * (S.card : ℝ) :=
              (Finset.mem_filter.mp h1).2
            have hr2 : (r ((rep u).2 + x) : ℝ) ≥ c * ε ^ 2 * (S.card : ℝ) :=
              (Finset.mem_filter.mp h2).2
            rw [sq]
            exact mul_le_mul hr1 hr2 (by positivity) (Nat.cast_nonneg _)
        _ ≤ ∑ x ∈ B₀, (r ((rep u).1 + x) : ℝ) * (r ((rep u).2 + x) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc ((S' + S').card : ℝ) * ((1 / 2) * (B₀.card : ℝ)) * (c * ε ^ 2 * (S.card : ℝ)) ^ 2
        = ∑ _u : { u // u ∈ S' + S' },
            ((1 / 2) * (B₀.card : ℝ)) * (c * ε ^ 2 * (S.card : ℝ)) ^ 2 := by
          simp [mul_assoc]
      _ ≤ ∑ u : { u // u ∈ S' + S' }, ∑ x ∈ B₀,
            (r ((rep u).1 + x) : ℝ) * (r ((rep u).2 + x) : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ hinner u
  have hmain := hquad_ge.trans hquad_le
  refine ⟨S', hS'_sub, hS'_ne, hS'_card, ?_⟩
  rw [div_le_iff₀ hS'_pos]
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : ((S' + S').card : ℝ) * ((1 / (512 * Real.sqrt 2)) * ε ^ 5 * (S.card : ℝ) ^ 3) ≤
      (S.card : ℝ) ^ 4 := by
    have hcoeff : (1 / (512 * Real.sqrt 2)) * ε ^ 5 * (S.card : ℝ) ^ 3 ≤
        ((1 / 2) * (B₀.card : ℝ)) * (c * ε ^ 2 * (S.card : ℝ)) ^ 2 := by
      have hB : (1 / 2) * ((ε / Real.sqrt 2) * (S.card : ℝ)) ≤ (1 / 2) * (B₀.card : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right hB (sq_nonneg (c * ε ^ 2 * (S.card : ℝ)))
      have heq : (1 / 2) * ((ε / Real.sqrt 2) * (S.card : ℝ)) *
          (c * ε ^ 2 * (S.card : ℝ)) ^ 2 =
          (1 / (512 * Real.sqrt 2)) * ε ^ 5 * (S.card : ℝ) ^ 3 := by
        simp only [c]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg ((S' + S').card))
    linarith
  have h2 : ((S' + S').card : ℝ) ≤ (512 * Real.sqrt 2) * (1 / ε) ^ 5 * (S.card : ℝ) := by
    have hfac_pos : 0 < (1 / (512 * Real.sqrt 2)) * ε ^ 5 * (S.card : ℝ) ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hfac_pos.le)
    have hL : ((S' + S').card : ℝ) * ((1 / (512 * Real.sqrt 2)) * ε ^ 5 * (S.card : ℝ) ^ 3) *
        ((1 / (512 * Real.sqrt 2)) * ε ^ 5 * (S.card : ℝ) ^ 3)⁻¹ = ((S' + S').card : ℝ) := by
      rw [mul_assoc, mul_inv_cancel₀ hfac_pos.ne', mul_one]
    have hR : (S.card : ℝ) ^ 4 * ((1 / (512 * Real.sqrt 2)) * ε ^ 5 * (S.card : ℝ) ^ 3)⁻¹ =
        (512 * Real.sqrt 2) * (1 / ε) ^ 5 * (S.card : ℝ) := by
      field_simp [hsqrt2_pos.ne', hε0.ne', hSpos.ne']
    linarith
  have hS_le : (S.card : ℝ) ≤ (2 * Real.sqrt 2) * (1 / ε) * (S'.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hS'_card
      (by positivity : 0 ≤ (2 * Real.sqrt 2) * (1 / ε))
    have heq : (2 * Real.sqrt 2) * (1 / ε) * ((ε / (2 * Real.sqrt 2)) * (S.card : ℝ)) =
        (S.card : ℝ) := by field_simp [hsqrt2_pos.ne', hε0.ne']
    linarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))
  have hcoeff_eq : (512 * Real.sqrt 2) * (1 / ε) ^ 5 *
      ((2 * Real.sqrt 2) * (1 / ε) * (S'.card : ℝ)) =
      2048 * (1 / ε) ^ 6 * (S'.card : ℝ) := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (512 * Real.sqrt 2) * (1 / ε) ^ 5 * ((2 * Real.sqrt 2) * (1 / ε) * (S'.card : ℝ))
        = (1024 * (Real.sqrt 2 * Real.sqrt 2)) * ((1 / ε) ^ 5 * (1 / ε)) * (S'.card : ℝ) := by
          ring
      _ = 2048 * (1 / ε) ^ 6 * (S'.card : ℝ) := by rw [hsq2]; ring
  linarith

/-- Specialization of `modified_bsg` at `ε = γ / 6` (`main.tex:1031`): the verbatim bound
`|S'| ≥ (γ / 18) |S|` and `|S' + S'| / |S'| ≤ (36 / γ)^6` holds despite the restored `2048`
factor since `2048 ≤ 6^6 = 46656`. -/
theorem modified_bsg_gamma_div_six {n : ℕ} {S : Finset (PhaseSpace n)} (hS : S.Nonempty)
    {γ : ℝ} (hγ0 : 0 < γ) (hlin : additiveLinearity S ≥ γ / 6) :
    ∃ S' : Finset (PhaseSpace n), S' ⊆ S ∧ S'.Nonempty ∧
      (S'.card : ℝ) ≥ (γ / 18) * (S.card : ℝ) ∧
      ((S' + S').card : ℝ) / (S'.card : ℝ) ≤ (36 / γ) ^ 6 := by
  obtain ⟨S', hsub, hne, hcard, hdoub⟩ := modified_bsg hS (by positivity : 0 < γ / 6) hlin
  refine ⟨S', hsub, hne, ?_, ?_⟩
  · have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
      have := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at this
    have hden_pos : 0 < 2 * Real.sqrt 2 := by positivity
    have h1 : γ / 18 ≤ (γ / 6) / (2 * Real.sqrt 2) := by
      rw [le_div_iff₀ hden_pos]; nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg S.card)).trans hcard
  · have hstep : 2048 * (1 / (γ / 6)) ^ 6 ≤ (36 / γ) ^ 6 := by
      have h1 : 2048 * (1 / (γ / 6)) ^ 6 = 2048 * 6 ^ 6 * (1 / γ) ^ 6 := by
        rw [one_div_div, div_pow, one_div, inv_pow]; ring
      have h2 : (36 / γ) ^ 6 = 36 ^ 6 * (1 / γ) ^ 6 := by
        rw [div_pow, one_div, inv_pow]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hdoub.trans hstep

/-- Compiling arithmetic witness for the Appendix C factor note (`main.tex:1175-1176`):
`(1/2)(1/√2)(1/16)² = 1 / (512 √2)` (yielding `2048 ε⁻⁶` rather than `8 ε⁻⁶`), and at
`ε = γ / 6` we still have `2048 * 6⁶ ≤ 36⁶`. -/
theorem bsg_appendix_c_factor_witness :
    (1 / 2 : ℝ) * (1 / Real.sqrt 2) * (1 / 16 : ℝ) ^ 2 = 1 / (512 * Real.sqrt 2) ∧
      (2048 : ℝ) * 6 ^ 6 ≤ 36 ^ 6 := by
  constructor
  · have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hpos.ne']; ring
  · norm_num

end ModifiedBSG

section TolerantTestingMainSubspace

private theorem entropy_le_logb_card_of_support_subset {α : Type*} [Finite α]
    (p : PMF α) {S : Finset α} (hS : S.Nonempty) (hsupp : p.support ⊆ (S : Set α)) :
    entropy p ≤ Real.logb 2 (S.card : ℝ) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have : Nonempty S := hS.to_subtype
  let q : PMF S := PMF.ofFintype (fun x : S ↦ p x.1) (by
    calc ∑ x : S, p x.1 = ∑ x ∈ S, p x := Finset.sum_coe_sort S fun x ↦ p x
      _ = ∑ x : α, p x := by
          refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
          by_contra hne
          exact hx (hsupp ((PMF.mem_support_iff p x).mpr hne))
      _ = 1 := by rw [← p.tsum_coe, tsum_fintype])
  have hmap : q.map Subtype.val = p := by
    ext x
    rw [PMF.map_apply]
    by_cases hx : x ∈ S
    · rw [tsum_eq_single (⟨x, hx⟩ : S)]
      · simp [q]
      · intro y hy; simp [Subtype.coe_ne_coe.mpr (Ne.symm hy)]
    · have h0 : p x = 0 := by
        by_contra hne
        exact hx (hsupp ((PMF.mem_support_iff p x).mpr hne))
      rw [h0]
      refine tsum_eq_zero_iff.mpr fun y ↦ ?_
      have hne : x ≠ y.1 := fun h ↦ hx (h ▸ y.2)
      simp [hne]
  rw [← hmap, entropy_map_of_injective q Subtype.val_injective]
  simpa [Fintype.card_coe] using entropy_le_log_card q

private theorem exists_max_prob_ge_two_pow_neg_entropy {α : Type*} [Finite α] [Nonempty α]
    (p : PMF α) : ∃ y : α, (2 : ℝ) ^ (-entropy p) ≤ (p y).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨y₀, _, hy₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset α)
    (fun y ↦ (p y).toReal) Finset.univ_nonempty
  have hy₀_pos : 0 < (p y₀).toReal := by
    by_contra hle
    push Not at hle
    have hall0 : ∀ y : α, (p y).toReal = 0 := fun y ↦
      le_antisymm ((hy₀_max y (Finset.mem_univ y)).trans hle) ENNReal.toReal_nonneg
    have hsum : (∑ y : α, (p y).toReal) = 1 := sum_toReal p
    simp [hall0] at hsum
  have hy₀_supp : y₀ ∈ p.support := by
    rw [PMF.mem_support_iff]
    intro h0; rw [h0, ENNReal.toReal_zero] at hy₀_pos; exact lt_irrefl 0 hy₀_pos
  have hent_ge : surprisal p y₀ ≤ entropy p := by
    rw [entropy_eq_sum_surprisal]
    calc surprisal p y₀
        = (∑ y : α, (p y).toReal) * surprisal p y₀ := by rw [sum_toReal p, one_mul]
      _ = ∑ y : α, (p y).toReal * surprisal p y₀ := Finset.sum_mul _ _ _
      _ ≤ ∑ y : α, (p y).toReal * surprisal p y := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : (p y).toReal = 0
          · simp [hy]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hy_pos : 0 < (p y).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy)
            have hle : (p y).toReal ≤ (p y₀).toReal := hy₀_max y (Finset.mem_univ y)
            simp only [surprisal]
            have hlog : Real.logb 2 (p y).toReal ≤ Real.logb 2 (p y₀).toReal :=
              Real.logb_le_logb_of_le (by norm_num) hy_pos hle
            linarith
  exact ⟨y₀, (surprisal_le_iff_mass_ge p y₀ hy₀_supp).mp hent_ge⟩

/-- Convert an `AddSubgroup (PhaseSpace n)` into a `ZMod 2`-submodule. -/
private def addSubgroupToSubmodule {n : ℕ} (H : AddSubgroup (PhaseSpace n)) :
    Submodule (ZMod 2) (PhaseSpace n) where
  carrier := H
  add_mem' := H.add_mem'
  zero_mem' := H.zero_mem'
  smul_mem' := fun c _ hx ↦ by
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h2 c with rfl | rfl
    · simp
    · simpa using hx

private theorem pmf_map_congr_on_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  classical
  ext y
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : p x = 0
  · simp [hx]
  · rw [h x ((PMF.mem_support_iff p x).mpr hx)]

/-- Direct entropic BSG + entropic PFR extraction of a dense subspace `V ≤ 𝔽₂^{2n}` from any
large nearly linear subset `S ⊆ 𝔽₂^{2n}`. -/
private theorem exists_dense_subspace_of_nearly_linear {n : ℕ} {ψ : QubitState n}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {S : Finset (PhaseSpace n)} (hS_card : (S.card : ℝ) ≥ (γ / 2) * (2 : ℝ) ^ n)
    (hS_mass : ∀ x ∈ S, (2 : ℝ) ^ n * charDist ψ x ≥ γ / 4)
    (hS_lin : additiveLinearity S ≥ γ / 6) :
    ∃ V : Submodule (ZMod 2) (PhaseSpace n),
      let _ : DecidablePred (· ∈ V) := Classical.decPred _
      (∑ x : V, (weylExp ψ x.1) ^ 2) ≥ (1 / (4 * 6 ^ 31)) * γ ^ 55 * (Nat.card V : ℝ) ∧
      (∑ x : V, (weylExp ψ x.1) ^ 2) ≥ (1 / (8 * 6 ^ 31)) * γ ^ 57 * (2 : ℝ) ^ n := by
  classical
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hS_card
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hSpos)
  -- Step 1: Uniform distribution `ν` on `E = {(a, b) ∈ S × S : a + b ∈ S}`.
  let E : Finset (PhaseSpace n × PhaseSpace n) :=
    (S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S
  have hE_card_ge : (E.card : ℝ) ≥ (γ / 6) * (S.card : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hS_lin (sq_nonneg (S.card : ℝ))
    rwa [additiveLinearity_mul_sq_card hS_ne] at hmul
  have hE_pos : (0 : ℝ) < E.card := lt_of_lt_of_le (by positivity) hE_card_ge
  have hE_ne : E.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hE_pos)
  have : Nonempty E := hE_ne.to_subtype
  let ν : PMF (PhaseSpace n × PhaseSpace n) := (uniformOfFintype E).map Subtype.val
  have hν_ent : entropy ν = Real.logb 2 (E.card : ℝ) := by
    dsimp only [ν]
    rw [entropy_map_of_injective _ Subtype.val_injective, entropy_uniform, Fintype.card_coe]
  let L_eps : ℝ := Real.logb 2 (6 / γ)
  have hν_ent_ge : 2 * Real.logb 2 (S.card : ℝ) - L_eps ≤ entropy ν := by
    rw [hν_ent]
    have hlog_ge : Real.logb 2 ((γ / 6) * (S.card : ℝ) ^ 2) ≤ Real.logb 2 (E.card : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hE_card_ge
    have hrew : Real.logb 2 ((γ / 6) * (S.card : ℝ) ^ 2) =
        2 * Real.logb 2 (S.card : ℝ) - L_eps := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      have hinv : Real.logb 2 (γ / 6) = -L_eps := by
        simp only [L_eps, ← Real.logb_inv, inv_div]
      rw [hinv]; push_cast; ring
    linarith
  have hsupp_fst : (ν.map Prod.fst).support ⊆ (S : Set (PhaseSpace n)) := by
    intro a ha
    rw [PMF.mem_support_map_iff] at ha
    rcases ha with ⟨p, hp, rfl⟩
    dsimp only [ν] at hp
    rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨e, _, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
  have hsupp_snd : (ν.map Prod.snd).support ⊆ (S : Set (PhaseSpace n)) := by
    intro b hb
    rw [PMF.mem_support_map_iff] at hb
    rcases hb with ⟨p, hp, rfl⟩
    dsimp only [ν] at hp
    rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨e, _, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2
  let addFn : PhaseSpace n × PhaseSpace n → PhaseSpace n := fun ab ↦ ab.1 + ab.2
  have hsupp_sum : (ν.map addFn).support ⊆ (S : Set (PhaseSpace n)) := by
    intro z hz
    rw [PMF.mem_support_map_iff] at hz
    rcases hz with ⟨p, hp, rfl⟩
    dsimp only [ν] at hp
    rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨e, _, rfl⟩
    exact (Finset.mem_filter.mp e.2).2
  have hH_fst : entropy (ν.map Prod.fst) ≤ Real.logb 2 (S.card : ℝ) :=
    entropy_le_logb_card_of_support_subset _ hS_ne hsupp_fst
  have hH_snd : entropy (ν.map Prod.snd) ≤ Real.logb 2 (S.card : ℝ) :=
    entropy_le_logb_card_of_support_subset _ hS_ne hsupp_snd
  have hH_sum : entropy (ν.map addFn) ≤ Real.logb 2 (S.card : ℝ) :=
    entropy_le_logb_card_of_support_subset _ hS_ne hsupp_sum
  -- Step 2: Entropic BSG on `ν` + conditional entropy chain rule.
  let νSum : PMF (PhaseSpace n × (PhaseSpace n × PhaseSpace n)) :=
    ν.map fun ab ↦ (addFn ab, ab)
  have hνSum_fst : νSum.map Prod.fst = ν.map addFn := by rw [PMF.map_comp]; rfl
  have hbsg : sharedCondRuzsaDist νSum ≤ 3 * L_eps := by
    have h1 := entropic_bsg (phaseSpace_add_self (k := n)) ν
    dsimp only at h1
    have hmi : mutualInfo ν =
        entropy (ν.map Prod.fst) + entropy (ν.map Prod.snd) - entropy ν := by
      rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, conditionalEntropy]; ring
    linarith
  have hcond_ent : (∑ z : PhaseSpace n, ((ν.map addFn) z).toReal *
      (Real.logb 2 (S.card : ℝ) - entropy (conditionalSnd νSum z))) ≤ L_eps := by
    have hce := conditionalEntropy_eq_sum νSum
    rw [hνSum_fst] at hce
    have hent_νSum : entropy νSum = entropy ν :=
      entropy_map_of_injective ν fun _ _ h ↦ (Prod.mk.inj h).2
    have hce_val : conditionalEntropy νSum = entropy ν - entropy (ν.map addFn) := by
      rw [conditionalEntropy, hνSum_fst, hent_νSum]
    have hsum_eq : (∑ z : PhaseSpace n, ((ν.map addFn) z).toReal *
        (Real.logb 2 (S.card : ℝ) - entropy (conditionalSnd νSum z))) =
        Real.logb 2 (S.card : ℝ) - conditionalEntropy νSum := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul, hce]
    linarith
  -- Step 3: Average `10 d[A|Z=z; B|Z=z] + (log₂|S| - H(A,B | Z=z)) ≤ 31 L_eps` and pick `z₀`.
  have havg_comb : (∑ z : PhaseSpace n, ((ν.map addFn) z).toReal *
      (10 * ruzsaDist ((conditionalSnd νSum z).map Prod.fst)
          ((conditionalSnd νSum z).map Prod.snd) +
        (Real.logb 2 (S.card : ℝ) - entropy (conditionalSnd νSum z)))) ≤ 31 * L_eps := by
    have h1 : (∑ z : PhaseSpace n, ((ν.map addFn) z).toReal *
        (10 * ruzsaDist ((conditionalSnd νSum z).map Prod.fst)
            ((conditionalSnd νSum z).map Prod.snd) +
          (Real.logb 2 (S.card : ℝ) - entropy (conditionalSnd νSum z)))) =
        10 * sharedCondRuzsaDist νSum +
          ∑ z : PhaseSpace n, ((ν.map addFn) z).toReal *
            (Real.logb 2 (S.card : ℝ) - entropy (conditionalSnd νSum z)) := by
      simp only [sharedCondRuzsaDist_eq_sum, hνSum_fst, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    linarith
  have hex_z₀ : ∃ z₀ : PhaseSpace n, (ν.map addFn) z₀ ≠ 0 ∧
      10 * ruzsaDist ((conditionalSnd νSum z₀).map Prod.fst)
          ((conditionalSnd νSum z₀).map Prod.snd) +
        (Real.logb 2 (S.card : ℝ) - entropy (conditionalSnd νSum z₀)) ≤ 31 * L_eps := by
    by_contra hall
    push Not at hall
    have hgt : 31 * L_eps < ∑ z : PhaseSpace n, ((ν.map addFn) z).toReal *
        (10 * ruzsaDist ((conditionalSnd νSum z).map Prod.fst)
            ((conditionalSnd νSum z).map Prod.snd) +
          (Real.logb 2 (S.card : ℝ) - entropy (conditionalSnd νSum z))) := by
      have hex_supp : ∃ z : PhaseSpace n, (ν.map addFn) z ≠ 0 := by
        by_contra h0
        push Not at h0
        have := sum_toReal (ν.map addFn)
        simp [h0] at this
      obtain ⟨z₁, hz₁⟩ := hex_supp
      calc 31 * L_eps = ∑ z : PhaseSpace n, ((ν.map addFn) z).toReal * (31 * L_eps) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
        _ < ∑ z : PhaseSpace n, ((ν.map addFn) z).toReal *
              (10 * ruzsaDist ((conditionalSnd νSum z).map Prod.fst)
                  ((conditionalSnd νSum z).map Prod.snd) +
                (Real.logb 2 (S.card : ℝ) - entropy (conditionalSnd νSum z))) := by
            refine Finset.sum_lt_sum (fun z _ ↦ ?_) ⟨z₁, Finset.mem_univ z₁, ?_⟩
            · by_cases hz : (ν.map addFn) z = 0
              · simp [hz]
              · exact mul_le_mul_of_nonneg_left (hall z hz).le ENNReal.toReal_nonneg
            · have hpos : 0 < ((ν.map addFn) z₁).toReal :=
                ENNReal.toReal_pos hz₁ (PMF.apply_ne_top _ _)
              exact mul_lt_mul_of_pos_left (hall z₁ hz₁) hpos
    linarith
  obtain ⟨z₀, hz₀_ne, hz₀_bound⟩ := hex_z₀
  -- Step 4: Identify `conditionalSnd νSum z₀` as uniform on `S₀ = {a ∈ S : a + z₀ ∈ S}`.
  let S₀ : Finset (PhaseSpace n) := S.filter fun a ↦ a + z₀ ∈ S
  have hS₀_sub : S₀ ⊆ S := Finset.filter_subset _ _
  have hS₀_ne : S₀.Nonempty := by
    have hmem : z₀ ∈ (ν.map addFn).support := (PMF.mem_support_iff _ _).mpr hz₀_ne
    rw [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨ab, hab, habz⟩
    dsimp only [ν] at hab
    rw [PMF.mem_support_map_iff] at hab
    rcases hab with ⟨e, _, rfl⟩
    rcases Finset.mem_filter.mp e.2 with ⟨heS, _⟩
    rcases Finset.mem_product.mp heS with ⟨haS, hbS⟩
    have haz : e.1.1 + z₀ = e.1.2 := by
      rw [← habz]; simp only [addFn]
      rw [← add_assoc, phaseSpace_add_self, zero_add]
    exact ⟨e.1.1, Finset.mem_filter.mpr ⟨haS, haz ▸ hbS⟩⟩
  have : Nonempty S₀ := hS₀_ne.to_subtype
  have hS₀_pos : (0 : ℝ) < S₀.card := Nat.cast_pos.mpr hS₀_ne.card_pos
  let pS₀ : PMF (PhaseSpace n) := (uniformOfFintype S₀).map Subtype.val
  have hcond_eq_pS₀ : (conditionalSnd νSum z₀).map Prod.fst = pS₀ := by
    have hpos_z₀ : z₀ ∈ (νSum.map Prod.fst).support := by
      rw [hνSum_fst, PMF.mem_support_iff]; exact hz₀_ne
    have hν_val : ∀ ab : PhaseSpace n × PhaseSpace n,
        ν ab = if ab ∈ E then (E.card : ENNReal)⁻¹ else 0 := fun ab ↦ by
      dsimp only [ν]
      rw [PMF.map_apply]
      by_cases hab : ab ∈ E
      · rw [ite_eq_left hab, tsum_eq_single (⟨ab, hab⟩ : E)]
        · simp [uniformOfFintype_apply, Fintype.card_coe]
        · intro e he; simp [Subtype.coe_ne_coe.mpr (Ne.symm he)]
      · rw [ite_eq_right hab]
        refine tsum_eq_zero_iff.mpr fun e ↦ ?_
        have hne : ab ≠ e.1 := fun h ↦ hab (h ▸ e.2)
        simp [hne]
    have hνSum_val : ∀ ab : PhaseSpace n × PhaseSpace n,
        νSum (z₀, ab) = if ab ∈ E ∧ ab.1 + ab.2 = z₀ then (E.card : ENNReal)⁻¹ else 0 := fun ab ↦ by
      dsimp only [νSum]
      rw [PMF.map_apply, tsum_eq_single ab]
      · simp only [Prod.mk.injEq, and_true, addFn, hν_val]
        by_cases h1 : z₀ = ab.1 + ab.2 <;> by_cases h2 : ab ∈ E <;> simp [h1, h2, eq_comm]
      · intro x hx; simp [Ne.symm hx]
    have hmarg_val : (ν.map addFn) z₀ = (S₀.card : ENNReal) * (E.card : ENNReal)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype]
      trans (∑ ab ∈ E.filter (fun ab ↦ ab.1 + ab.2 = z₀), (E.card : ENNReal)⁻¹)
      · rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun ab hab ↦ ?_
          rcases Finset.mem_filter.mp hab with ⟨h1, h2⟩
          simp [addFn, h2, hν_val, h1]
        · intro ab _ hnot
          by_cases h1 : ab ∈ E
          · have h2 : ab.1 + ab.2 ≠ z₀ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨h1, h⟩)
            simp [addFn, Ne.symm h2]
          · simp [addFn, hν_val, h1]
      · rw [Finset.sum_const, nsmul_eq_mul]
        congr 2
        refine Finset.card_bij (fun ab _ ↦ ab.1) (fun ab hab ↦ ?_) (fun p₁ hp1 p₂ hp2 h ↦ ?_)
          (fun a ha ↦ ?_)
        · rcases Finset.mem_filter.mp hab with ⟨hE', hsum⟩
          rcases Finset.mem_filter.mp hE' with ⟨hSS, _⟩
          rcases Finset.mem_product.mp hSS with ⟨haS, hbS⟩
          have haz : ab.1 + z₀ = ab.2 := by
            rw [← hsum, ← add_assoc, phaseSpace_add_self, zero_add]
          exact Finset.mem_filter.mpr ⟨haS, haz ▸ hbS⟩
        · have h1 : p₁.1 + p₁.2 = z₀ := (Finset.mem_filter.mp hp1).2
          have h2 : p₂.1 + p₂.2 = z₀ := (Finset.mem_filter.mp hp2).2
          exact Prod.ext h (add_left_cancel (h ▸ h1.trans h2.symm))
        · rcases Finset.mem_filter.mp ha with ⟨haS, hazS⟩
          refine ⟨(a, a + z₀), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨haS, hazS⟩, ?_⟩, ?_⟩, rfl⟩
          · have : a + (a + z₀) = z₀ := by rw [← add_assoc, phaseSpace_add_self, zero_add]
            rw [this]
            have hmem : z₀ ∈ (ν.map addFn).support := (PMF.mem_support_iff _ _).mpr hz₀_ne
            exact hsupp_sum hmem
          · rw [← add_assoc, phaseSpace_add_self, zero_add]
    ext a
    dsimp only [pS₀]
    rw [PMF.map_apply, PMF.map_apply, tsum_prod', tsum_eq_single a]
    · simp only [↓reduceIte]
      have hcond_b : ∀ b : PhaseSpace n, conditionalSnd νSum z₀ (a, b) =
          if (a, b) ∈ E ∧ a + b = z₀ then (S₀.card : ENNReal)⁻¹ else 0 := fun b ↦ by
        rw [conditionalSnd_apply _ _ hpos_z₀, hνSum_val, hνSum_fst, hmarg_val]
        by_cases h : (a, b) ∈ E ∧ a + b = z₀
        · rw [ite_eq_left h, ite_eq_left h]
          have hE_ne0 : (E.card : ENNReal)⁻¹ ≠ 0 :=
            ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
          have hE_top : (E.card : ENNReal)⁻¹ ≠ ⊤ :=
            ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hE_ne.card_pos.ne')
          simpa [one_div] using
            ENNReal.mul_div_mul_right (1 : ENNReal) (S₀.card : ENNReal) hE_ne0 hE_top
        · rw [ite_eq_right h, ite_eq_right h, ENNReal.zero_div]
      simp_rw [hcond_b]
      by_cases ha : a ∈ S₀
      · rw [tsum_eq_single (a + z₀)]
        · have haE : (a, a + z₀) ∈ E ∧ a + (a + z₀) = z₀ := by
            rcases Finset.mem_filter.mp ha with ⟨haS, hazS⟩
            have hsum : a + (a + z₀) = z₀ := by rw [← add_assoc, phaseSpace_add_self, zero_add]
            have hzS : z₀ ∈ S := hsupp_sum ((PMF.mem_support_iff _ _).mpr hz₀_ne)
            have hmemE : (a, a + z₀) ∈ E := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨haS, hazS⟩, by dsimp only; rw [hsum]; exact hzS⟩
            exact ⟨hmemE, hsum⟩
          rw [ite_eq_left haE]
          symm
          rw [tsum_eq_single (⟨a, ha⟩ : S₀)]
          · simp [uniformOfFintype_apply, Fintype.card_coe]
          · intro x hx; simp [Subtype.coe_ne_coe.mpr (Ne.symm hx)]
        · intro b hb
          have hne : a + b ≠ z₀ := fun h ↦ hb (by
            rw [← h, ← add_assoc, phaseSpace_add_self, zero_add])
          simp [hne]
      · have hL0 : (∑' b : PhaseSpace n,
            if (a, b) ∈ E ∧ a + b = z₀ then (S₀.card : ENNReal)⁻¹ else 0) = 0 := by
          refine tsum_eq_zero_iff.mpr fun b ↦ ?_
          have hnot : ¬ ((a, b) ∈ E ∧ a + b = z₀) := by
            rintro ⟨hE', hsum⟩
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hE').1 with ⟨haS, hbS⟩
            have hbz : a + z₀ = b := by rw [← hsum, ← add_assoc, phaseSpace_add_self, zero_add]
            exact ha (Finset.mem_filter.mpr ⟨haS, hbz.symm ▸ hbS⟩)
          simp [hnot]
        rw [hL0]
        symm
        refine tsum_eq_zero_iff.mpr fun x ↦ ?_
        have hne : a ≠ x.1 := fun h ↦ ha (h ▸ x.2)
        simp [hne]
    · intro a' ha'; refine tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha']
  have hcond_snd : (conditionalSnd νSum z₀).map Prod.snd = pS₀.map (· + z₀) := by
    rw [← hcond_eq_pS₀, PMF.map_comp]
    refine pmf_map_congr_on_support _ _ _ fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = z₀ :=
      eq_of_mem_support_conditionalSnd_map ν addFn hz₀_ne hab
    simp only [Function.comp_apply]
    rw [← hsum, ← add_assoc, phaseSpace_add_self, zero_add]
  have hcond_ent_eq : entropy (conditionalSnd νSum z₀) = Real.logb 2 (S₀.card : ℝ) := by
    have hinj : Set.InjOn Prod.fst (conditionalSnd νSum z₀).support := by
      intro p₁ hp1 p₂ hp2 hfst
      have h1 : p₁.1 + p₁.2 = z₀ := eq_of_mem_support_conditionalSnd_map ν addFn hz₀_ne hp1
      have h2 : p₂.1 + p₂.2 = z₀ := eq_of_mem_support_conditionalSnd_map ν addFn hz₀_ne hp2
      exact Prod.ext hfst (add_left_cancel (hfst ▸ h1.trans h2.symm))
    rw [← entropy_map_of_injOn _ hinj, hcond_eq_pS₀]
    dsimp only [pS₀]
    rw [entropy_map_of_injective _ Subtype.val_injective, entropy_uniform, Fintype.card_coe]
  have hruzsa_eq : ruzsaDist ((conditionalSnd νSum z₀).map Prod.fst)
      ((conditionalSnd νSum z₀).map Prod.snd) = ruzsaDist pS₀ pS₀ := by
    rw [hcond_eq_pS₀, hcond_snd]
    have hs := ruzsaDist_map_add_const pS₀ pS₀ 0 z₀
    have hp0 : pS₀.map (· + 0) = pS₀ := by
      rw [show (fun x : PhaseSpace n ↦ x + 0) = id from funext add_zero, PMF.map_id]
    rwa [hp0] at hs
  rw [hruzsa_eq, hcond_ent_eq] at hz₀_bound
  -- Step 5: Apply `entropic_pfr` to `(pS₀, pS₀)` to get a subgroup `H` (`V : Submodule`).
  obtain ⟨H, hH_pfr⟩ := entropic_pfr (phaseSpace_add_self (k := n)) pS₀ pS₀
  let d : ℝ := ruzsaDist pS₀ (uniformSubgroupPMF H)
  have hd_le : 2 * d ≤ 10 * ruzsaDist pS₀ pS₀ := by simp only [d]; linarith
  let V : Submodule (ZMod 2) (PhaseSpace n) := addSubgroupToSubmodule H
  have hV_card_eq : Nat.card V = Nat.card H := rfl
  have hH_pos : (0 : ℝ) < Nat.card H := by
    have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hV_pos : (0 : ℝ) < Nat.card V := by rwa [hV_card_eq]
  -- Step 6: Pick a heavy coset `y₀ + V` from `Z = pmfConv pS₀ (uniformSubgroupPMF H)`.
  let Z : PMF (PhaseSpace n) := pmfConv pS₀ (uniformSubgroupPMF H)
  obtain ⟨y₀, hy₀_mass⟩ := exists_max_prob_ge_two_pow_neg_entropy Z
  let I : Finset (PhaseSpace n) := S₀.filter fun a ↦ a + y₀ ∈ V
  have hZ_val : (Z y₀).toReal = (I.card : ℝ) / ((S₀.card : ℝ) * (Nat.card V : ℝ)) := by
    have hH_val : ∀ h : PhaseSpace n, uniformSubgroupPMF H h =
        if h ∈ H then (Nat.card H : ENNReal)⁻¹ else 0 := fun h ↦ uniformSubgroupPMF_apply H h
    have hpS₀_val : ∀ a : PhaseSpace n, pS₀ a =
        if a ∈ S₀ then (S₀.card : ENNReal)⁻¹ else 0 := fun a ↦ by
      dsimp only [pS₀]
      rw [PMF.map_apply]
      by_cases ha : a ∈ S₀
      · rw [ite_eq_left ha, tsum_eq_single (⟨a, ha⟩ : S₀)]
        · simp [uniformOfFintype_apply, Fintype.card_coe]
        · intro x hx; simp [Subtype.coe_ne_coe.mpr (Ne.symm hx)]
      · rw [ite_eq_right ha]
        refine tsum_eq_zero_iff.mpr fun x ↦ ?_
        have hne : a ≠ x.1 := fun heq ↦ ha (heq ▸ x.2)
        simp [hne]
    have hZ_enn : Z y₀ = (I.card : ENNReal) * ((S₀.card : ENNReal) * (Nat.card H : ENNReal))⁻¹ := by
      dsimp only [Z]
      rw [pmfConv_eq_map_add, PMF.map_apply, tsum_prod']
      trans (∑' a : PhaseSpace n, pS₀ a * uniformSubgroupPMF H (a + y₀))
      · refine tsum_congr fun a ↦ ?_
        rw [tsum_eq_single (a + y₀)]
        · have hsum : a + (a + y₀) = y₀ := by rw [← add_assoc, phaseSpace_add_self, zero_add]
          simp [hsum, pmfProd_apply]
        · intro b hb
          have hne : y₀ ≠ a + b := fun h ↦ hb (by
            rw [h, ← add_assoc, phaseSpace_add_self, zero_add])
          simp [hne]
      · rw [tsum_fintype]
        calc ∑ a : PhaseSpace n, pS₀ a * uniformSubgroupPMF H (a + y₀)
            = ∑ a ∈ I, ((S₀.card : ENNReal) * (Nat.card H : ENNReal))⁻¹ := by
              rw [← Finset.sum_subset (Finset.subset_univ I)]
              · refine Finset.sum_congr rfl fun a ha ↦ ?_
                rcases Finset.mem_filter.mp ha with ⟨haS, haV⟩
                have haH : a + y₀ ∈ H := haV
                simp only [hpS₀_val, hH_val, haS, haH, ↓reduceIte, ENNReal.mul_inv (Or.inl
                  (Nat.cast_ne_zero.mpr hS₀_ne.card_pos.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
              · intro a _ hnot
                by_cases haS : a ∈ S₀
                · have haH : a + y₀ ∉ H := fun h ↦ hnot (Finset.mem_filter.mpr ⟨haS, h⟩)
                  simp [hpS₀_val, hH_val, haS, haH]
                · simp [hpS₀_val, haS]
          _ = (I.card : ENNReal) * ((S₀.card : ENNReal) * (Nat.card H : ENNReal))⁻¹ := by simp
    rw [hZ_enn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, hV_card_eq, div_eq_mul_inv]
  have hZ_ent : entropy Z = (Real.logb 2 (S₀.card : ℝ) + Real.logb 2 (Nat.card V : ℝ)) / 2 + d := by
    have hpS₀_ent : entropy pS₀ = Real.logb 2 (S₀.card : ℝ) := by
      dsimp only [pS₀]
      rw [entropy_map_of_injective _ Subtype.val_injective, entropy_uniform, Fintype.card_coe]
    have hH_ent : entropy (uniformSubgroupPMF H) = Real.logb 2 (Nat.card V : ℝ) := by
      rw [entropy_uniformSubgroupPMF, hV_card_eq]
    simp only [Z, d, ruzsaDist_eq_sub, hpS₀_ent, hH_ent]; ring
  have hI_sq : (I.card : ℝ) ^ 2 ≥
      (2 : ℝ) ^ (-2 * d) * ((S₀.card : ℝ) * (Nat.card V : ℝ)) := by
    rw [hZ_val, hZ_ent] at hy₀_mass
    have hI_ge : (I.card : ℝ) ≥
        ((S₀.card : ℝ) * (Nat.card V : ℝ)) *
          (2 : ℝ) ^ (-((Real.logb 2 (S₀.card : ℝ) + Real.logb 2 (Nat.card V : ℝ)) / 2 + d)) := by
      rwa [le_div_iff₀ (mul_pos hS₀_pos hV_pos), mul_comm] at hy₀_mass
    have hsq := sq_le_sq' (by
      have : 0 ≤ ((S₀.card : ℝ) * (Nat.card V : ℝ)) *
          (2 : ℝ) ^ (-((Real.logb 2 (S₀.card : ℝ) + Real.logb 2 (Nat.card V : ℝ)) / 2 + d)) := by
        positivity
      linarith [Nat.cast_nonneg (α := ℝ) I.card]) hI_ge
    have hrpow : (((S₀.card : ℝ) * (Nat.card V : ℝ)) *
        (2 : ℝ) ^ (-((Real.logb 2 (S₀.card : ℝ) + Real.logb 2 (Nat.card V : ℝ)) / 2 + d))) ^ 2 =
        (2 : ℝ) ^ (-2 * d) * ((S₀.card : ℝ) * (Nat.card V : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
      have hexp : -((Real.logb 2 (S₀.card : ℝ) + Real.logb 2 (Nat.card V : ℝ)) / 2 + d) *
          (2 : ℕ) = (-Real.logb 2 ((S₀.card : ℝ) * (Nat.card V : ℝ))) + (-2 * d) := by
        rw [Real.logb_mul hS₀_pos.ne' hV_pos.ne']; push_cast; ring
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (mul_pos hS₀_pos hV_pos)]
      have hne : (S₀.card : ℝ) * (Nat.card V : ℝ) ≠ 0 := (mul_pos hS₀_pos hV_pos).ne'
      field_simp [hne]
    linarith
  have hI_le_S₀ : (I.card : ℝ) ≤ (S₀.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le S₀ _
  have hI_le_V : (I.card : ℝ) ≤ (Nat.card V : ℝ) := by
    have hcard : I.card ≤ Fintype.card V := by
      let f : I → V := fun x ↦ ⟨x.1 + y₀, (Finset.mem_filter.mp x.2).2⟩
      have hinj : Function.Injective f := fun a b h ↦ by
        have hval : a.1 + y₀ = b.1 + y₀ := congrArg Subtype.val h
        exact Subtype.ext (add_right_cancel hval)
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
    rw [Nat.card_eq_fintype_card]; exact_mod_cast hcard
  have hnegL : -L_eps = Real.logb 2 (γ / 6) := by
    dsimp only [L_eps]
    rw [← Real.logb_inv, inv_div]
  have hpow31 : (γ / 6) ^ 31 = (2 : ℝ) ^ (-31 * L_eps) := by
    have hpos : (0 : ℝ) < γ / 6 := by positivity
    rw [show -31 * L_eps = (31 : ℕ) * Real.logb 2 (γ / 6) by push_cast; linarith,
      mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast]
  have hI_ge_V : (I.card : ℝ) ≥ (γ / 6) ^ 31 * (Nat.card V : ℝ) := by
    have hlog_nn : 0 ≤ Real.logb 2 (S.card : ℝ) - Real.logb 2 (S₀.card : ℝ) := by
      have hle : (S₀.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hS₀_sub
      linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hS₀_pos hle]
    have h2d_le : 2 * d ≤ 31 * L_eps := by linarith
    have hpow : (γ / 6) ^ 31 ≤ (2 : ℝ) ^ (-2 * d) := by
      rw [hpow31]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h1 : (S₀.card : ℝ) * ((γ / 6) ^ 31 * (Nat.card V : ℝ)) ≤ (S₀.card : ℝ) * (I.card : ℝ) := by
      have hsq_le : (I.card : ℝ) ^ 2 ≤ (S₀.card : ℝ) * (I.card : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hI_le_S₀ (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right hpow (mul_pos hS₀_pos hV_pos).le
      linarith
    exact le_of_mul_le_mul_left h1 hS₀_pos
  have hI_ge_S : (I.card : ℝ) ≥ (γ / 6) ^ 31 * (S.card : ℝ) := by
    have hexp_le : 2 * d + (Real.logb 2 (S.card : ℝ) - Real.logb 2 (S₀.card : ℝ)) ≤ 31 * L_eps := by
      linarith
    have hpow : (γ / 6) ^ 31 * (S.card : ℝ) ≤ (2 : ℝ) ^ (-2 * d) * (S₀.card : ℝ) := by
      have hS_rpow : (S.card : ℝ) = (2 : ℝ) ^ Real.logb 2 (S.card : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hSpos).symm
      have hS₀_rpow : (S₀.card : ℝ) = (2 : ℝ) ^ Real.logb 2 (S₀.card : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hS₀_pos).symm
      rw [hpow31, hS_rpow, hS₀_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h1 : (Nat.card V : ℝ) * ((γ / 6) ^ 31 * (S.card : ℝ)) ≤
        (Nat.card V : ℝ) * (I.card : ℝ) := by
      have hsq_le : (I.card : ℝ) ^ 2 ≤ (Nat.card V : ℝ) * (I.card : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hI_le_V (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right hpow hV_pos.le
      linarith
    exact le_of_mul_le_mul_left h1 hV_pos
  -- Step 7: Apply Corollary 4.11 (`sum_charDist_coset_le_subspace`) to convert `I` into `V`.
  have hsum_V_ge : (∑ x : V, (weylExp ψ x.1) ^ 2) ≥ (γ / 4) * (I.card : ℝ) := by
    have hcoset := sum_charDist_coset_le_subspace ψ V y₀
    have hmul := mul_le_mul_of_nonneg_left hcoset h2n_pos.le
    rw [Finset.mul_sum, Finset.mul_sum] at hmul
    simp_rw [two_pow_mul_charDist] at hmul
    have hcoset_ge : (γ / 4) * (I.card : ℝ) ≤ ∑ x : V, (weylExp ψ (x.1 + y₀)) ^ 2 := by
      let f : I → V := fun x ↦ ⟨x.1 + y₀, (Finset.mem_filter.mp x.2).2⟩
      have hinj : Function.Injective f := fun a b h ↦
        Subtype.ext (add_right_cancel (congrArg Subtype.val h))
      have himg : (∑ x ∈ Finset.univ.image f, (weylExp ψ (x.1 + y₀)) ^ 2) ≤
          ∑ x : V, (weylExp ψ (x.1 + y₀)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have heq : (∑ x ∈ Finset.univ.image f, (weylExp ψ (x.1 + y₀)) ^ 2) =
          ∑ x : I, (2 : ℝ) ^ n * charDist ψ x.1 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : (f x).1 + y₀ = x.1 := by
          simp only [f, add_assoc, phaseSpace_add_self, add_zero]
        rw [hx, two_pow_mul_charDist]
      have hge : (γ / 4) * (I.card : ℝ) ≤ ∑ x : I, (2 : ℝ) ^ n * charDist ψ x.1 := by
        calc (γ / 4) * (I.card : ℝ)
            = ∑ _x : I, (γ / 4) := by simp [mul_comm]
          _ ≤ ∑ x : I, (2 : ℝ) ^ n * charDist ψ x.1 :=
              Finset.sum_le_sum fun x _ ↦ hS_mass x.1 (hS₀_sub (Finset.mem_filter.mp x.2).1)
      linarith
    linarith
  refine ⟨V, ?_, ?_⟩
  · have hpow_le : γ ^ 55 ≤ γ ^ 32 := pow_le_pow_of_le_one hγ0.le hγ1 (by norm_num)
    have h1 : (γ / 4) * ((γ / 6) ^ 31 * (Nat.card V : ℝ)) =
        (1 / (4 * 6 ^ 31)) * γ ^ 32 * (Nat.card V : ℝ) := by ring
    have h2 : (1 / (4 * 6 ^ 31)) * γ ^ 55 * (Nat.card V : ℝ) ≤
        (1 / (4 * 6 ^ 31)) * γ ^ 32 * (Nat.card V : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hV_pos.le
    have h3 : (γ / 4) * ((γ / 6) ^ 31 * (Nat.card V : ℝ)) ≤ (γ / 4) * (I.card : ℝ) :=
      mul_le_mul_of_nonneg_left hI_ge_V (by positivity)
    linarith
  · have hpow_le : γ ^ 57 ≤ γ ^ 33 := pow_le_pow_of_le_one hγ0.le hγ1 (by norm_num)
    have hI_2n : (I.card : ℝ) ≥ (γ / 6) ^ 31 * ((γ / 2) * (2 : ℝ) ^ n) :=
      (mul_le_mul_of_nonneg_left hS_card (by positivity)).trans hI_ge_S
    have h1 : (γ / 4) * ((γ / 6) ^ 31 * ((γ / 2) * (2 : ℝ) ^ n)) =
        (1 / (8 * 6 ^ 31)) * γ ^ 33 * (2 : ℝ) ^ n := by ring
    have h2 : (1 / (8 * 6 ^ 31)) * γ ^ 57 * (2 : ℝ) ^ n ≤
        (1 / (8 * 6 ^ 31)) * γ ^ 33 * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) h2n_pos.le
    have h3 : (γ / 4) * ((γ / 6) ^ 31 * ((γ / 2) * (2 : ℝ) ^ n)) ≤ (γ / 4) * (I.card : ℝ) :=
      mul_le_mul_of_nonneg_left hI_2n (by positivity)
    linarith

/-- Explicit-constant form of **Theorem 19 (`thm:tol_test_main`, `main.tex:619-631`)**. -/
theorem tol_test_main_explicit {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : weylExpect ψ ≥ γ)
    (hn : (2 : ℝ) ^ n ≥ 120000 * Real.log (1000 / γ) / γ ^ 3) :
    ∃ V : Submodule (ZMod 2) (PhaseSpace n),
      let _ : DecidablePred (· ∈ V) := Classical.decPred _
      (∑ x : V, (weylExp ψ x.1) ^ 2) ≥ (1 / (4 * 6 ^ 31)) * γ ^ 55 * (Nat.card V : ℝ) ∧
      (∑ x : V, (weylExp ψ x.1) ^ 2) ≥ (1 / (8 * 6 ^ 31)) * γ ^ 57 * (2 : ℝ) ^ n := by
  classical
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · refine ⟨⊥, ?_, ?_⟩ <;> simp only [zero_pow (by norm_num : 55 ≠ 0),
      zero_pow (by norm_num : 57 ≠ 0), mul_zero, zero_mul] <;>
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · obtain ⟨S, hScard, hSmass, hSlin⟩ :=
      exists_nearly_linear_subset_explicit hψ hγ_pos hγ1 hE hn
    exact exists_dense_subspace_of_nearly_linear hγ_pos hγ1 hScard hSmass hSlin

/-- **Theorem 19 (`thm:tol_test_main`, `main.tex:619-631`)**:
there exist universal constants `C₁, C₂, C'', C''' > 0` such that for any `n`-qubit unit state
`|ψ⟩` with `E_{x ~ q_ψ}[2^n p_ψ(x)] ≥ γ` (`γ ∈ [0, 1]`) and `2^n ≥ C'' ln(C''' / γ) / γ^3`,
there exists a subspace `V ≤ 𝔽₂^{2n}` satisfying
`∑_{x ∈ V} |⟨ψ | W_x | ψ⟩|² ≥ C₁ γ⁵⁵ |V|` and `∑_{x ∈ V} |⟨ψ | W_x | ψ⟩|² ≥ C₂ γ⁵⁷ 2ⁿ`. -/
theorem tol_test_main :
    ∃ C₁ C₂ C'' C''' : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C'' ∧ 0 < C''' ∧
      ∀ (n : ℕ) (ψ : QubitState n) (γ : ℝ),
        ‖ψ‖ = 1 → 0 ≤ γ → γ ≤ 1 → weylExpect ψ ≥ γ →
        (2 : ℝ) ^ n ≥ C'' * Real.log (C''' / γ) / γ ^ 3 →
        ∃ V : Submodule (ZMod 2) (PhaseSpace n),
          let _ : DecidablePred (· ∈ V) := Classical.decPred _
          (∑ x : V, (weylExp ψ x.1) ^ 2) ≥ C₁ * γ ^ 55 * (Nat.card V : ℝ) ∧
          (∑ x : V, (weylExp ψ x.1) ^ 2) ≥ C₂ * γ ^ 57 * (2 : ℝ) ^ n :=
  ⟨1 / (4 * 6 ^ 31), 1 / (8 * 6 ^ 31), 120000, 1000,
    by positivity, by positivity, by norm_num, by norm_num,
    fun _ _ _ hψ hγ0 hγ1 hE hn ↦ tol_test_main_explicit hψ hγ0 hγ1 hE hn⟩

end TolerantTestingMainSubspace

end Papers.arxiv_2410_21811
