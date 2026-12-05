module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Soto, Victor Verdugo, "Prophet Upper
   Bounds for Online Matching and Auctions", arXiv:2410.12756, https://arxiv.org/abs/2410.12756.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12756.RollingParticle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prophet-Secretary Matching Upper Bound (Section 5, Theorem 2(a))

This module formalizes Theorem 2(a) (`thm:upper-bounds-matching`, `\ref{ro-ub-matching-a}`) of
José Soto and Victor Verdugo, *Prophet Upper Bounds for Online Matching and Auctions*
(`arXiv:2410.12756`), using the finite-`m` telescoping rolling-particle DP from `RollingParticle`.

## Main definitions

- `path4Graph`, `leftEdge`, `midEdge`, `rightEdge`: the 4-vertex path `P₄`.
- `psMatchDist`: the `(m + 2)`-agent single-minded prophet-secretary matching instance.
- `psMatchRatio`: the exact parametric ratio `(1 + √2 + 3 λ + 3 λ³) / (3 λ² (λ + 2))`.

## Main results

- `expectedOpt_psMatch_eq`: exact offline expected maximum matching weight.
- `theorem_2a_prophet_secretary_matching_parametric`: parametric random-order upper bound for all
  `λ ≥ 1 + 1 / √2` and `γ > psMatchRatio λ`.
- `theorem_2a_prophet_secretary_matching_upper_bound`: sharp numerical bound `0.6713554`.
- `psMatchRatio_gt_printed_six_decimals`: proves `0.671355 < psMatchRatio λ` for every `λ > 0`.
-/

public section

namespace Papers.arxiv_2410_12756

open scoped NNReal ENNReal

/-! ### Theorem 2(a): Prophet-Secretary Matching on `P₄` -/

section ProphetSecretaryMatching

/-- The 4-vertex path graph `P₄` (`0 — 1 — 2 — 3`, i.e., `a — b — c — d`) from Section 5
(`main.tex:467`). -/
@[expose] def path4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
             (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
             (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance instDecidableRelPath4Graph : DecidableRel path4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- The left edge `{a, b} = {0, 1}` of `path4Graph`. -/
@[expose] def leftEdge : path4Graph.edgeSet := ⟨s(0, 1), by decide⟩

/-- The middle edge `{b, c} = {1, 2}` of `path4Graph`. -/
@[expose] def midEdge : path4Graph.edgeSet := ⟨s(1, 2), by decide⟩

/-- The right edge `{c, d} = {2, 3}` of `path4Graph`. -/
@[expose] def rightEdge : path4Graph.edgeSet := ⟨s(2, 3), by decide⟩

/-- Every edge of `path4Graph` is one of `leftEdge`, `midEdge`, or `rightEdge`. -/
theorem path4Graph_edge_cases (e : path4Graph.edgeSet) :
    e = leftEdge ∨ e = midEdge ∨ e = rightEdge := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v
    all_goals first
      | (exfalso; revert hs; decide)
      | (left; apply Subtype.ext; change s(_, _) = s(0, 1); decide)
      | (right; left; apply Subtype.ext; change s(_, _) = s(1, 2); decide)
      | (right; right; apply Subtype.ext; change s(_, _) = s(2, 3); decide)

/-- The `(m + 2)`-agent prophet-secretary matching instance from Section 5 (`main.tex:467-474`):
agent `0` is lateral agent `L` (weight `1` on `{a, b}`), agent `1` is lateral agent `R`
(weight `1` on `{c, d}`), and agents `2, ..., m + 1` are `m` unlikely single-minded agents putting
weight `λ m` on `{b, c}` with probability `1 / m²` and `0` otherwise. -/
noncomputable def psMatchDist (m : ℕ) (hm : 1 ≤ m) (lam : ℝ≥0) :
    Fin (m + 2) → PMF (WeightFn path4Graph) :=
  let p : ℝ≥0 := 1 / ((m : ℝ≥0) ^ 2)
  have hp : p ≤ 1 := by
    dsimp only [p]; rw [← NNReal.coe_le_coe]; push_cast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_one (by positivity)]; nlinarith
  fun a ↦
    if a = 0 then PMF.pure (singleEdgeWeight leftEdge 1)
    else if a = 1 then PMF.pure (singleEdgeWeight rightEdge 1)
    else twoPointPMF p hp (singleEdgeWeight midEdge (lam * (m : ℝ≥0))) 0

/-- Every agent in `psMatchDist` is single-minded (matching the multigraph formulation with `m`
parallel copies of `{b, c}`). -/
theorem isSingleMinded_psMatchDist (m : ℕ) (hm : 1 ≤ m) (lam : ℝ≥0) :
    IsSingleMinded (psMatchDist m hm lam) := by
  intro a
  by_cases ha0 : a = 0
  · refine ⟨leftEdge, fun w hw e he ↦ ?_⟩
    simp only [psMatchDist, ha0, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact singleEdgeWeight_of_ne _ he
  · by_cases ha1 : a = 1
    · refine ⟨rightEdge, fun w hw e he ↦ ?_⟩
      subst ha1
      have h10 : (1 : Fin (m + 2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      simp only [psMatchDist, h10, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact singleEdgeWeight_of_ne _ he
    · refine ⟨midEdge, fun w hw e he ↦ ?_⟩
      simp only [psMatchDist, ha0, ha1, ↓reduceIte, mem_support_twoPointPMF_iff] at hw
      rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact singleEdgeWeight_of_ne _ he
      · rfl

private theorem psMatchDist_online_sub_le {m : ℕ} (hm : 1 ≤ m) {lam : ℝ≥0}
    (alg : OnlineAlgorithm path4Graph (Fin (m + 2))) (S : Finset (Fin (m + 2)))
    (hist : History path4Graph (Fin (m + 2))) :
    expectedWeightUniformSub (psMatchDist m hm lam) alg S hist ≤
      if VertUsed hist 1 ∧ VertUsed hist 2 then 0
      else if VertUsed hist 2 then (if (0 : Fin (m + 2)) ∈ S then 1 else 0)
      else if VertUsed hist 1 then (if (1 : Fin (m + 2)) ∈ S then 1 else 0)
      else if (0 : Fin (m + 2)) ∈ S ∧ (1 : Fin (m + 2)) ∈ S then
        ENNReal.ofReal (rpV2 m (lam : ℝ) 2 ((S.erase 0).erase 1).card)
      else if (0 : Fin (m + 2)) ∈ S ∨ (1 : Fin (m + 2)) ∈ S then
        ENNReal.ofReal (rpV1 m (lam : ℝ) ((S.erase 0).erase 1).card)
      else
        ENNReal.ofReal (rpV0 m (lam : ℝ) S.card) := by
  have hp : (1 : ℝ≥0) / ((m : ℝ≥0) ^ 2) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_one (by positivity)]; nlinarith
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  induction hn : S.card using Nat.strong_induction_on generalizing S hist with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [expectedWeightUniformSub_eq_step _ _ hne hist]
      have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hinv_coe : ((S.card : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (S.card : ℝ)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hScard_pos, ENNReal.ofReal_natCast]
      have havg_const : ∀ (B : ℝ≥0∞),
          (∀ a ∈ S, (∑' w, psMatchDist m hm lam a w *
            ∑' c, alg.choose hist a w c *
              (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                  ((a, w, c) :: hist))) ≤ B) →
          ((S.card : ℝ≥0∞)⁻¹) * ∑ a ∈ S,
            (∑' w, psMatchDist m hm lam a w *
              ∑' c, alg.choose hist a w c *
                (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                  expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                    ((a, w, c) :: hist))) ≤ B := by
        intro B hB
        calc
          _ ≤ ((S.card : ℝ≥0∞)⁻¹) * ∑ _a ∈ S, B := by gcongr with a ha; exact hB a ha
          _ = ((S.card : ℝ≥0∞)⁻¹) * ((S.card : ℝ≥0∞) * B) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = B := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel
                (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne))
                (ENNReal.natCast_ne_top _), one_mul]
      -- Case 1: Both vertices `1` and `2` are used — no edge of `P₄` is available.
      by_cases h12 : VertUsed hist 1 ∧ VertUsed hist 2
      · simp only [h12, ↓reduceIte]
        refine havg_const 0 fun a ha ↦ ?_
        have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
        calc
          _ ≤ ∑' w, psMatchDist m hm lam a w * (0 : ℝ≥0∞) := by
              refine tsum_le_tsum fun w ↦ ?_; gcongr
              refine tsum_choose_le alg hist a w _ 0 ?_ ?_
              · have hih := ih (S.erase a).card hcard (S.erase a) ((a, w, none) :: hist) rfl
                have h12' : VertUsed ((a, w, none) :: hist) 1 ∧ VertUsed ((a, w, none) :: hist) 2 :=
                  ⟨by simpa [vertUsed_cons] using h12.1, by simpa [vertUsed_cons] using h12.2⟩
                simpa [h12'] using hih
              · intro e he
                rcases path4Graph_edge_cases e with rfl | rfl | rfl
                · exact ((edgeAvailable_iff_not_vertUsed hist leftEdge).mp he 1
                    (by decide) h12.1).elim
                · exact ((edgeAvailable_iff_not_vertUsed hist midEdge).mp he 1
                    (by decide) h12.1).elim
                · exact ((edgeAvailable_iff_not_vertUsed hist rightEdge).mp he 2
                    (by decide) h12.2).elim
          _ = 0 := by simp
      · simp only [h12, ↓reduceIte]
        -- Case 2: Vertex `2` is used (and `1` is free) — only `leftEdge` is available.
        by_cases h2 : VertUsed hist 2
        · simp only [h2, ↓reduceIte]
          refine havg_const (if (0 : Fin (m + 2)) ∈ S then 1 else 0) fun a ha ↦ ?_
          have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
          have hstep : ∀ w ∈ (psMatchDist m hm lam a).support,
              (∑' c, alg.choose hist a w c *
                (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                  expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                    ((a, w, c) :: hist))) ≤ (if (0 : Fin (m + 2)) ∈ S then 1 else 0) := by
            intro w hw
            refine tsum_choose_le alg hist a w _ _ ?_ ?_
            · have hih := ih (S.erase a).card hcard (S.erase a) ((a, w, none) :: hist) rfl
              have h2' : VertUsed ((a, w, none) :: hist) 2 := by simpa [vertUsed_cons] using h2
              have h12' : ¬ (VertUsed ((a, w, none) :: hist) 1 ∧
                  VertUsed ((a, w, none) :: hist) 2) := by
                simpa [vertUsed_cons] using h12
              rw [ite_eq_right h12', ite_eq_left h2'] at hih
              refine le_trans hih ?_
              by_cases h0S : (0 : Fin (m + 2)) ∈ S
              · rw [ite_eq_left h0S]; split_ifs <;> simp
              · have h0er : (0 : Fin (m + 2)) ∉ S.erase a := fun h ↦ h0S (Finset.mem_of_mem_erase h)
                simp [h0S, h0er]
            · intro e he
              rcases path4Graph_edge_cases e with rfl | rfl | rfl
              · have hih := ih (S.erase a).card hcard (S.erase a)
                  ((a, w, some leftEdge) :: hist) rfl
                have h12' : VertUsed ((a, w, some leftEdge) :: hist) 1 ∧
                    VertUsed ((a, w, some leftEdge) :: hist) 2 :=
                  ⟨(vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨leftEdge, rfl, by decide⟩),
                   (vertUsed_cons _ _ _ _ _).mpr (Or.inr h2)⟩
                rw [ite_eq_left h12', nonpos_iff_eq_zero] at hih
                rw [hih, add_zero]
                by_cases ha0 : a = 0
                · subst ha0
                  simp only [ha, ↓reduceIte]
                  simp only [psMatchDist, ↓reduceIte, PMF.support_pure,
                    Set.mem_singleton_iff] at hw
                  subst hw; simp
                · have hw0 : w leftEdge = 0 := by
                    by_cases ha1 : a = 1
                    · subst ha1
                      simp only [psMatchDist, h01.symm, ↓reduceIte, PMF.support_pure,
                        Set.mem_singleton_iff] at hw
                      subst hw; exact singleEdgeWeight_of_ne _ (by decide)
                    · simp only [psMatchDist, ha0, ha1, ↓reduceIte,
                        mem_support_twoPointPMF_iff] at hw
                      rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
                      · exact singleEdgeWeight_of_ne _ (by decide)
                      · rfl
                  simp [hw0]
              · exact ((edgeAvailable_iff_not_vertUsed hist midEdge).mp he 2 (by decide) h2).elim
              · exact ((edgeAvailable_iff_not_vertUsed hist rightEdge).mp he 2 (by decide) h2).elim
          calc
            _ ≤ ∑' w, psMatchDist m hm lam a w * (if (0 : Fin (m + 2)) ∈ S then 1 else 0) := by
                refine tsum_le_tsum fun w ↦ ?_
                by_cases hw : psMatchDist m hm lam a w = 0
                · simp [hw]
                · gcongr; exact hstep w (by simpa [PMF.mem_support_iff] using hw)
            _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        · simp only [h2, ↓reduceIte]
          -- Case 3: Vertex `1` is used (and `2` is free) — only `rightEdge` is available.
          by_cases h1 : VertUsed hist 1
          · simp only [h1, ↓reduceIte]
            refine havg_const (if (1 : Fin (m + 2)) ∈ S then 1 else 0) fun a ha ↦ ?_
            have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
            have hstep : ∀ w ∈ (psMatchDist m hm lam a).support,
                (∑' c, alg.choose hist a w c *
                  (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                      ((a, w, c) :: hist))) ≤ (if (1 : Fin (m + 2)) ∈ S then 1 else 0) := by
              intro w hw
              refine tsum_choose_le alg hist a w _ _ ?_ ?_
              · have hih := ih (S.erase a).card hcard (S.erase a) ((a, w, none) :: hist) rfl
                have h1' : VertUsed ((a, w, none) :: hist) 1 := by simpa [vertUsed_cons] using h1
                have h2' : ¬ VertUsed ((a, w, none) :: hist) 2 := by simpa [vertUsed_cons] using h2
                have h12' : ¬ (VertUsed ((a, w, none) :: hist) 1 ∧
                    VertUsed ((a, w, none) :: hist) 2) := fun hc ↦ h2' hc.2
                rw [ite_eq_right h12', ite_eq_right h2', ite_eq_left h1'] at hih
                refine le_trans hih ?_
                by_cases h1S : (1 : Fin (m + 2)) ∈ S
                · rw [ite_eq_left h1S]; split_ifs <;> simp
                · have h1er : (1 : Fin (m + 2)) ∉ S.erase a :=
                    fun h ↦ h1S (Finset.mem_of_mem_erase h)
                  simp [h1S, h1er]
              · intro e he
                rcases path4Graph_edge_cases e with rfl | rfl | rfl
                · exact ((edgeAvailable_iff_not_vertUsed hist leftEdge).mp he 1 (by decide) h1).elim
                · exact ((edgeAvailable_iff_not_vertUsed hist midEdge).mp he 1 (by decide) h1).elim
                · have hih := ih (S.erase a).card hcard (S.erase a)
                    ((a, w, some rightEdge) :: hist) rfl
                  have h12' : VertUsed ((a, w, some rightEdge) :: hist) 1 ∧
                      VertUsed ((a, w, some rightEdge) :: hist) 2 :=
                    ⟨(vertUsed_cons _ _ _ _ _).mpr (Or.inr h1),
                     (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨rightEdge, rfl, by decide⟩)⟩
                  rw [ite_eq_left h12', nonpos_iff_eq_zero] at hih
                  rw [hih, add_zero]
                  by_cases ha1 : a = 1
                  · subst ha1
                    simp only [ha, ↓reduceIte]
                    simp only [psMatchDist, h01.symm, ↓reduceIte, PMF.support_pure,
                      Set.mem_singleton_iff] at hw
                    subst hw; simp
                  · have hw0 : w rightEdge = 0 := by
                      by_cases ha0 : a = 0
                      · subst ha0
                        simp only [psMatchDist, ↓reduceIte, PMF.support_pure,
                          Set.mem_singleton_iff] at hw
                        subst hw; exact singleEdgeWeight_of_ne _ (by decide)
                      · simp only [psMatchDist, ha0, ha1, ↓reduceIte,
                          mem_support_twoPointPMF_iff] at hw
                        rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
                        · exact singleEdgeWeight_of_ne _ (by decide)
                        · rfl
                    simp [hw0]
            calc
              _ ≤ ∑' w, psMatchDist m hm lam a w * (if (1 : Fin (m + 2)) ∈ S then 1 else 0) := by
                  refine tsum_le_tsum fun w ↦ ?_
                  by_cases hw : psMatchDist m hm lam a w = 0
                  · simp [hw]
                  · gcongr; exact hstep w (by simpa [PMF.mem_support_iff] using hw)
              _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          · simp only [h1, ↓reduceIte]
            -- Case 4: Neither vertex `1` nor `2` is used (`allFree`).
            -- Helper: taking any edge `e` from `allFree` leaves bounded future value.
            have htake_le : ∀ a ∈ S, ∀ w (e : path4Graph.edgeSet),
                expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                  ((a, w, some e) :: hist) ≤
                if e = midEdge then 0
                else if e = leftEdge then (if (1 : Fin (m + 2)) ∈ S.erase a then 1 else 0)
                else (if (0 : Fin (m + 2)) ∈ S.erase a then 1 else 0) := by
              intro a ha w e
              have hcard : (S.erase a).card < n := by
                rw [← hn]; exact Finset.card_erase_lt_of_mem ha
              have hih := ih (S.erase a).card hcard (S.erase a) ((a, w, some e) :: hist) rfl
              rcases path4Graph_edge_cases e with rfl | rfl | rfl
              · have hu1 : VertUsed ((a, w, some leftEdge) :: hist) 1 :=
                  (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨leftEdge, rfl, by decide⟩)
                have hu2 : ¬ VertUsed ((a, w, some leftEdge) :: hist) 2 := by
                  rw [vertUsed_cons]
                  rintro (⟨e', he', hm2⟩ | hu)
                  · cases he'; exact absurd hm2 (by decide)
                  · exact h2 hu
                have hu12 : ¬ (VertUsed ((a, w, some leftEdge) :: hist) 1 ∧
                    VertUsed ((a, w, some leftEdge) :: hist) 2) := fun hc ↦ hu2 hc.2
                rw [ite_eq_right hu12, ite_eq_right hu2, ite_eq_left hu1] at hih
                have hlm : leftEdge ≠ midEdge := by decide
                simpa [hlm] using hih
              · have hu12 : VertUsed ((a, w, some midEdge) :: hist) 1 ∧
                    VertUsed ((a, w, some midEdge) :: hist) 2 :=
                  ⟨(vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨midEdge, rfl, by decide⟩),
                   (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨midEdge, rfl, by decide⟩)⟩
                rw [ite_eq_left hu12] at hih
                simpa using hih
              · have hu2 : VertUsed ((a, w, some rightEdge) :: hist) 2 :=
                  (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨rightEdge, rfl, by decide⟩)
                have hu1 : ¬ VertUsed ((a, w, some rightEdge) :: hist) 1 := by
                  rw [vertUsed_cons]
                  rintro (⟨e', he', hm1⟩ | hu)
                  · cases he'; exact absurd hm1 (by decide)
                  · exact h1 hu
                have hu12 : ¬ (VertUsed ((a, w, some rightEdge) :: hist) 1 ∧
                    VertUsed ((a, w, some rightEdge) :: hist) 2) := fun hc ↦ hu1 hc.1
                rw [ite_eq_right hu12, ite_eq_left hu2] at hih
                have hrm : rightEdge ≠ midEdge := by decide
                have hrl : rightEdge ≠ leftEdge := by decide
                simpa [hrm, hrl] using hih
            -- Helper: taking any edge under `0` weight gives `≤ 1` (or `0` when no lateral in `S`).
            have hnone_free : ∀ a w,
                ¬ VertUsed ((a, w, none) :: hist) 1 ∧ ¬ VertUsed ((a, w, none) :: hist) 2 :=
              fun _ _ ↦ ⟨by simpa [vertUsed_cons] using h1, by simpa [vertUsed_cons] using h2⟩
            by_cases hboth : (0 : Fin (m + 2)) ∈ S ∧ (1 : Fin (m + 2)) ∈ S
            · rw [ite_eq_left hboth]
              set U := (S.erase 0).erase 1
              set u := U.card
              have hcardS : S.card = u + 2 := by
                have h1in : (1 : Fin (m + 2)) ∈ S.erase 0 :=
                  Finset.mem_erase.mpr ⟨h01.symm, hboth.2⟩
                have hc1 := Finset.card_erase_add_one h1in
                have hc0 := Finset.card_erase_add_one hboth.1
                change S.card = ((S.erase 0).erase 1).card + 2
                omega
              -- Bound lateral agent 0.
              have hlat0 :
                  (∑' w, psMatchDist m hm lam 0 w *
                    ∑' c, alg.choose hist 0 w c *
                      (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                        expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase 0)
                          ((0, w, c) :: hist))) ≤
                  ENNReal.ofReal (max 2 (rpV1 m (lam : ℝ) u)) := by
                have hd0 : psMatchDist m hm lam 0 = PMF.pure (singleEdgeWeight leftEdge 1) := by
                  simp [psMatchDist]
                rw [hd0, tsum_pure_mul]
                refine tsum_choose_le alg hist 0 _ _ _ ?_ ?_
                · have hcard : (S.erase 0).card < n := by
                    rw [← hn]; exact Finset.card_erase_lt_of_mem hboth.1
                  have hih := ih (S.erase 0).card hcard (S.erase 0)
                    ((0, singleEdgeWeight leftEdge 1, none) :: hist) rfl
                  have hnf := hnone_free 0 (singleEdgeWeight leftEdge 1)
                  have h0n : (0 : Fin (m + 2)) ∉ S.erase 0 := Finset.notMem_erase 0 S
                  have h1y : (1 : Fin (m + 2)) ∈ S.erase 0 :=
                    Finset.mem_erase.mpr ⟨h01.symm, hboth.2⟩
                  have her : ((S.erase 0).erase 0).erase 1 = U := by
                    rw [Finset.erase_idem]
                  simp only [hnf.1, hnf.2, and_false, h0n, h1y, false_and, false_or, her,
                    ↓reduceIte] at hih
                  exact le_trans hih (ENNReal.ofReal_le_ofReal (le_max_right _ _))
                · intro e _
                  have ht := htake_le 0 hboth.1 (singleEdgeWeight leftEdge 1) e
                  rcases path4Graph_edge_cases e with rfl | rfl | rfl
                  · have hlm : leftEdge ≠ midEdge := by decide
                    have h1y : (1 : Fin (m + 2)) ∈ S.erase 0 :=
                      Finset.mem_erase.mpr ⟨h01.symm, hboth.2⟩
                    simp only [hlm, h1y, ↓reduceIte] at ht
                    calc
                      _ ≤ (1 : ℝ≥0∞) + 1 := by
                        rw [singleEdgeWeight_self, ENNReal.coe_one]
                        exact add_le_add le_rfl ht
                      _ = ENNReal.ofReal 2 := by norm_num
                      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
                  · simp only [↓reduceIte, nonpos_iff_eq_zero] at ht
                    rw [ht, add_zero, singleEdgeWeight_of_ne _ (by decide)]
                    simp
                  · have hrm : rightEdge ≠ midEdge := by decide
                    have hrl : rightEdge ≠ leftEdge := by decide
                    have h0n : (0 : Fin (m + 2)) ∉ S.erase 0 := Finset.notMem_erase 0 S
                    simp only [hrm, hrl, h0n, ↓reduceIte, nonpos_iff_eq_zero] at ht
                    rw [ht, add_zero, singleEdgeWeight_of_ne _ (by decide)]
                    simp
              -- Bound lateral agent 1.
              have hlat1 :
                  (∑' w, psMatchDist m hm lam 1 w *
                    ∑' c, alg.choose hist 1 w c *
                      (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                        expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase 1)
                          ((1, w, c) :: hist))) ≤
                  ENNReal.ofReal (max 2 (rpV1 m (lam : ℝ) u)) := by
                have hd1 : psMatchDist m hm lam 1 = PMF.pure (singleEdgeWeight rightEdge 1) := by
                  simp [psMatchDist, h01.symm]
                rw [hd1, tsum_pure_mul]
                refine tsum_choose_le alg hist 1 _ _ _ ?_ ?_
                · have hcard : (S.erase 1).card < n := by
                    rw [← hn]; exact Finset.card_erase_lt_of_mem hboth.2
                  have hih := ih (S.erase 1).card hcard (S.erase 1)
                    ((1, singleEdgeWeight rightEdge 1, none) :: hist) rfl
                  have hnf := hnone_free 1 (singleEdgeWeight rightEdge 1)
                  have h1n : (1 : Fin (m + 2)) ∉ S.erase 1 := Finset.notMem_erase 1 S
                  have h0y : (0 : Fin (m + 2)) ∈ S.erase 1 :=
                    Finset.mem_erase.mpr ⟨h01, hboth.1⟩
                  have her : ((S.erase 1).erase 0).erase 1 = U := by
                    rw [Finset.erase_right_comm (a := 1) (b := 0), Finset.erase_idem]
                  simp only [hnf.1, hnf.2, and_false, h1n, h0y, and_false, true_or, her,
                    ↓reduceIte] at hih
                  exact le_trans hih (ENNReal.ofReal_le_ofReal (le_max_right _ _))
                · intro e _
                  have ht := htake_le 1 hboth.2 (singleEdgeWeight rightEdge 1) e
                  rcases path4Graph_edge_cases e with rfl | rfl | rfl
                  · have hlm : leftEdge ≠ midEdge := by decide
                    have h1n : (1 : Fin (m + 2)) ∉ S.erase 1 := Finset.notMem_erase 1 S
                    simp only [hlm, h1n, ↓reduceIte, nonpos_iff_eq_zero] at ht
                    rw [ht, add_zero, singleEdgeWeight_of_ne _ (by decide)]
                    simp
                  · simp only [↓reduceIte, nonpos_iff_eq_zero] at ht
                    rw [ht, add_zero, singleEdgeWeight_of_ne _ (by decide)]
                    simp
                  · have hrm : rightEdge ≠ midEdge := by decide
                    have hrl : rightEdge ≠ leftEdge := by decide
                    have h0y : (0 : Fin (m + 2)) ∈ S.erase 1 :=
                      Finset.mem_erase.mpr ⟨h01, hboth.1⟩
                    simp only [hrm, hrl, h0y, ↓reduceIte] at ht
                    calc
                      _ ≤ (1 : ℝ≥0∞) + 1 := by
                        rw [singleEdgeWeight_self, ENNReal.coe_one]
                        exact add_le_add le_rfl ht
                      _ = ENNReal.ofReal 2 := by norm_num
                      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
              have hS_decomp :
                  ∀ f : Fin (m + 2) → ℝ≥0∞,
                    (∑ a ∈ S, f a) = f 0 + f 1 + ∑ a ∈ U, f a := by
                intro f
                rw [← Finset.add_sum_erase _ _ hboth.1]
                have h1in : (1 : Fin (m + 2)) ∈ S.erase 0 :=
                  Finset.mem_erase.mpr ⟨h01.symm, hboth.2⟩
                rw [← Finset.add_sum_erase _ _ h1in, add_assoc]
              rw [hS_decomp]
              by_cases hu0 : u = 0
              · have hUempty : U = ∅ := Finset.card_eq_zero.mp hu0
                rw [hUempty, Finset.sum_empty, add_zero, hu0, rpV2_zero]
                have hV1_0 : rpV1 m (lam : ℝ) 0 = 1 := rpV1_zero m _
                have hmax2 : max (2 : ℝ) (rpV1 m (lam : ℝ) 0) = 2 := by
                  rw [hV1_0]; norm_num
                rw [hu0, hmax2] at hlat0 hlat1
                calc
                  ((S.card : ℝ≥0∞)⁻¹) * (_ + _)
                      ≤ ENNReal.ofReal (1 / (S.card : ℝ)) *
                          (ENNReal.ofReal 2 + ENNReal.ofReal 2) := by
                        rw [hinv_coe]; gcongr
                  _ = ENNReal.ofReal 2 := by
                        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
                          ← ENNReal.ofReal_mul (by positivity)]
                        congr 1; rw [hcardS, hu0]; norm_num
              · obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero hu0
                have hlatU : ∀ a ∈ U,
                    (∑' w, psMatchDist m hm lam a w *
                      ∑' c, alg.choose hist a w c *
                        (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                          expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                            ((a, w, c) :: hist))) ≤
                    ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV2 m (lam : ℝ) 2 u') := by
                  intro a haU
                  have ha1 : a ≠ 1 := (Finset.mem_erase.mp haU).1
                  have ha0' : a ∈ S.erase 0 := Finset.mem_of_mem_erase haU
                  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha0').1
                  have haS : a ∈ S := Finset.mem_of_mem_erase ha0'
                  have hcard : (S.erase a).card < n := by
                    rw [← hn]; exact Finset.card_erase_lt_of_mem haS
                  have hboth' : (0 : Fin (m + 2)) ∈ S.erase a ∧ (1 : Fin (m + 2)) ∈ S.erase a :=
                    ⟨Finset.mem_erase.mpr ⟨ha0.symm, hboth.1⟩,
                     Finset.mem_erase.mpr ⟨ha1.symm, hboth.2⟩⟩
                  have hcard_er : (((S.erase a).erase 0).erase 1).card = u' := by
                    have heq : ((S.erase a).erase 0).erase 1 = U.erase a := by
                      rw [Finset.erase_right_comm (a := a) (b := 0),
                        Finset.erase_right_comm (a := a) (b := 1)]
                    rw [heq, Finset.card_erase_of_mem haU]; omega
                  have hv2_ge2 : 2 ≤ rpV2 m (lam : ℝ) 2 u' := le_rpV2 lam.2 u'
                  have hda : psMatchDist m hm lam a =
                      twoPointPMF ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) hp
                        (singleEdgeWeight midEdge (lam * (m : ℝ≥0))) 0 := by
                    simp [psMatchDist, ha0, ha1]
                  rw [hda, tsum_twoPointPMF_mul]
                  refine unlikely_step_bound hm lam.2 (by linarith) hp ?_ ?_
                  · refine tsum_choose_le alg hist a _ _ _ ?_ ?_
                    · have hih := ih (S.erase a).card hcard (S.erase a)
                        ((a, singleEdgeWeight midEdge (lam * (m : ℝ≥0)), none) :: hist) rfl
                      have hnf := hnone_free a (singleEdgeWeight midEdge (lam * (m : ℝ≥0)))
                      simp only [hnf.1, hnf.2, and_false, hboth', hcard_er, ↓reduceIte] at hih
                      exact le_trans hih (ENNReal.ofReal_le_ofReal
                        (le_add_of_nonneg_left (mul_nonneg lam.2 (Nat.cast_nonneg m))))
                    · intro e _
                      have ht := htake_le a haS (singleEdgeWeight midEdge (lam * (m : ℝ≥0))) e
                      rcases path4Graph_edge_cases e with rfl | rfl | rfl
                      · rw [singleEdgeWeight_of_ne _ (by decide)]
                        have hle1 : expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                            ((a, singleEdgeWeight midEdge (lam * (m : ℝ≥0)),
                              some leftEdge) :: hist) ≤ 1 :=
                          le_trans ht (by split_ifs <;> simp)
                        calc
                          _ ≤ (0 : ℝ≥0∞) + 1 := by
                            simp only [ENNReal.coe_zero, zero_add]; exact hle1
                          _ = ENNReal.ofReal 1 := by simp
                          _ ≤ _ := ENNReal.ofReal_le_ofReal
                              (by linarith [mul_nonneg lam.2 (Nat.cast_nonneg m)])
                      · simp only [↓reduceIte, nonpos_iff_eq_zero] at ht
                        rw [ht, add_zero, singleEdgeWeight_self, ← ENNReal.ofReal_coe_nnreal]
                        simp only [NNReal.coe_mul, NNReal.coe_natCast]
                        exact ENNReal.ofReal_le_ofReal
                          (le_add_of_nonneg_right
                            (rpV2_nonneg (NNReal.coe_nonneg lam) (by norm_num) u'))
                      · rw [singleEdgeWeight_of_ne _ (by decide)]
                        have hle1 : expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                            ((a, singleEdgeWeight midEdge (lam * (m : ℝ≥0)),
                              some rightEdge) :: hist) ≤ 1 :=
                          le_trans ht (by split_ifs <;> simp)
                        calc
                          _ ≤ (0 : ℝ≥0∞) + 1 := by
                            simp only [ENNReal.coe_zero, zero_add]; exact hle1
                          _ = ENNReal.ofReal 1 := by simp
                          _ ≤ _ := ENNReal.ofReal_le_ofReal
                              (by linarith [mul_nonneg lam.2 (Nat.cast_nonneg m)])
                  · refine tsum_choose_le alg hist a 0 _ _ ?_ ?_
                    · have hih := ih (S.erase a).card hcard (S.erase a)
                        ((a, 0, none) :: hist) rfl
                      have hnf := hnone_free a 0
                      simp only [hnf.1, hnf.2, and_false, hboth', hcard_er, ↓reduceIte] at hih
                      exact hih
                    · intro e _
                      have ht := htake_le a haS 0 e
                      have hle1 : expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                          ((a, 0, some e) :: hist) ≤ 1 :=
                        le_trans ht (by split_ifs <;> simp)
                      calc
                        _ ≤ (0 : ℝ≥0∞) + 1 := by
                          simp only [Pi.zero_apply, ENNReal.coe_zero, zero_add]; exact hle1
                        _ = ENNReal.ofReal 1 := by simp
                        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
                calc
                  ((S.card : ℝ≥0∞)⁻¹) * (_ + _ + _)
                      ≤ ENNReal.ofReal (1 / (S.card : ℝ)) *
                          (ENNReal.ofReal (max 2 (rpV1 m (lam : ℝ) u)) +
                            ENNReal.ofReal (max 2 (rpV1 m (lam : ℝ) u)) +
                            ∑ _a ∈ U,
                              ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV2 m (lam : ℝ) 2 u')) := by
                        rw [hinv_coe]
                        exact mul_le_mul_of_nonneg_left
                          (add_le_add (add_le_add hlat0 hlat1)
                            (Finset.sum_le_sum fun a ha ↦ hlatU a ha)) zero_le
                  _ = ENNReal.ofReal (rpV2 m (lam : ℝ) 2 u) := by
                        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                          ← ENNReal.ofReal_mul (Nat.cast_nonneg U.card),
                          ← ENNReal.ofReal_add (by positivity) (by positivity)]
                        have hadd_ofReal :
                            ENNReal.ofReal (max 2 (rpV1 m (lam : ℝ) u) +
                                max 2 (rpV1 m (lam : ℝ) u)) +
                              ENNReal.ofReal ((U.card : ℝ) *
                                ((lam : ℝ) / (m : ℝ) + rpV2 m (lam : ℝ) 2 u')) =
                            ENNReal.ofReal (max 2 (rpV1 m (lam : ℝ) u) +
                                max 2 (rpV1 m (lam : ℝ) u) +
                              (U.card : ℝ) *
                                ((lam : ℝ) / (m : ℝ) + rpV2 m (lam : ℝ) 2 u')) :=
                          (ENNReal.ofReal_add (by positivity)
                            (mul_nonneg (Nat.cast_nonneg _)
                              (add_nonneg (by positivity)
                                (rpV2_nonneg (NNReal.coe_nonneg lam) (by norm_num) u')))).symm
                        rw [hadd_ofReal, ← ENNReal.ofReal_mul (by positivity)]
                        congr 1
                        have hUcard : U.card = u'.succ := hu'
                        rw [hu', rpV2_succ, hcardS, hUcard, hu']
                        have hpos : (0 : ℝ) < ((u' + 3 : ℕ) : ℝ) := by positivity
                        push_cast
                        field_simp [ne_of_gt hpos]
                        ring
            · simp only [hboth, ↓reduceIte]
              by_cases hone : (0 : Fin (m + 2)) ∈ S ∨ (1 : Fin (m + 2)) ∈ S
              · simp only [hone, ↓reduceIte]
                set U := (S.erase 0).erase 1
                set u := U.card
                -- Identify the unique lateral agent `L ∈ {0, 1} ∩ S`.
                have hexL : ∃ L : Fin (m + 2), (L = 0 ∨ L = 1) ∧ L ∈ S ∧ S.erase L = U := by
                  rcases hone with h0in | h1in
                  · have h1not : (1 : Fin (m + 2)) ∉ S := fun h ↦ hboth ⟨h0in, h⟩
                    refine ⟨0, Or.inl rfl, h0in, ?_⟩
                    dsimp only [U]
                    rw [Finset.erase_eq_of_notMem (fun h ↦ h1not (Finset.mem_of_mem_erase h))]
                  · have h0not : (0 : Fin (m + 2)) ∉ S := fun h ↦ hboth ⟨h, h1in⟩
                    refine ⟨1, Or.inr rfl, h1in, ?_⟩
                    dsimp only [U]
                    rw [Finset.erase_eq_of_notMem h0not]
                rcases hexL with ⟨L, hL01, hLin, hSL⟩
                have hcardS : S.card = u + 1 := by
                  have := Finset.card_erase_add_one hLin
                  rw [hSL] at this; omega
                have h01_not_U : (0 : Fin (m + 2)) ∉ U ∧ (1 : Fin (m + 2)) ∉ U :=
                  ⟨fun h ↦ Finset.notMem_erase 0 S (Finset.mem_of_mem_erase h),
                   Finset.notMem_erase 1 (S.erase 0)⟩
                have hlatL :
                    (∑' w, psMatchDist m hm lam L w *
                      ∑' c, alg.choose hist L w c *
                        (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                          expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase L)
                            ((L, w, c) :: hist))) ≤
                    ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) := by
                  have hbody : ∀ (eL : path4Graph.edgeSet),
                      psMatchDist m hm lam L = PMF.pure (singleEdgeWeight eL 1) →
                      (∑' w, psMatchDist m hm lam L w *
                        ∑' c, alg.choose hist L w c *
                          (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                            expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase L)
                              ((L, w, c) :: hist))) ≤
                      ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) := by
                    intro eL hdistL
                    rw [hdistL, tsum_pure_mul]
                    refine tsum_choose_le alg hist L _ _ _ ?_ ?_
                    · have hcard : (S.erase L).card < n := by
                        rw [← hn]; exact Finset.card_erase_lt_of_mem hLin
                      have hih := ih (S.erase L).card hcard (S.erase L)
                        ((L, singleEdgeWeight eL 1, none) :: hist) rfl
                      have hnf := hnone_free L (singleEdgeWeight eL 1)
                      rw [hSL] at hih ⊢
                      simp only [hnf.1, hnf.2, and_false, h01_not_U.1, h01_not_U.2, or_self,
                        ↓reduceIte] at hih
                      exact le_trans hih (ENNReal.ofReal_le_ofReal (le_max_right _ _))
                    · intro e _
                      have ht := htake_le L hLin (singleEdgeWeight eL 1) e
                      rw [hSL] at ht
                      have hrem0 : expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase L)
                          ((L, singleEdgeWeight eL 1, some e) :: hist) = 0 := by
                        rw [hSL]
                        have hle0 : _ ≤ (0 : ℝ≥0∞) := le_trans ht (by
                          simp [h01_not_U.1, h01_not_U.2])
                        exact nonpos_iff_eq_zero.mp hle0
                      rw [hrem0, add_zero]
                      have hle1 : ((singleEdgeWeight eL 1 e : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
                        exact_mod_cast singleEdgeWeight_le eL e 1
                      exact le_trans hle1 (by simp)
                  rcases hL01 with rfl | rfl
                  · exact hbody leftEdge (by simp [psMatchDist])
                  · exact hbody rightEdge (by simp [psMatchDist, h01.symm])
                rw [← Finset.add_sum_erase _ _ hLin, hSL]
                rw [hSL] at hlatL
                by_cases hu0 : u = 0
                · have hUempty : U = ∅ := Finset.card_eq_zero.mp hu0
                  rw [hUempty, Finset.sum_empty, add_zero, hu0, rpV1_zero]
                  have hmax1 : max (1 : ℝ) (rpV0 m (lam : ℝ) 0) = 1 := by
                    rw [rpV0_zero]; norm_num
                  rw [hUempty, hu0, hmax1] at hlatL
                  rw [hcardS, hu0]
                  simp only [zero_add, Nat.cast_one, inv_one, one_mul]
                  exact hlatL
                · obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero hu0
                  have hlatU : ∀ a ∈ U,
                      (∑' w, psMatchDist m hm lam a w *
                        ∑' c, alg.choose hist a w c *
                          (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                            expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                              ((a, w, c) :: hist))) ≤
                      ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV1 m (lam : ℝ) u') := by
                    intro a haU
                    have ha1 : a ≠ 1 := (Finset.mem_erase.mp haU).1
                    have ha0' : a ∈ S.erase 0 := Finset.mem_of_mem_erase haU
                    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha0').1
                    have haS : a ∈ S := Finset.mem_of_mem_erase ha0'
                    have hcard : (S.erase a).card < n := by
                      rw [← hn]; exact Finset.card_erase_lt_of_mem haS
                    have hnotboth' : ¬ ((0 : Fin (m + 2)) ∈ S.erase a ∧
                        (1 : Fin (m + 2)) ∈ S.erase a) :=
                      fun hc ↦ hboth ⟨Finset.mem_of_mem_erase hc.1, Finset.mem_of_mem_erase hc.2⟩
                    have hone' : (0 : Fin (m + 2)) ∈ S.erase a ∨ (1 : Fin (m + 2)) ∈ S.erase a := by
                      rcases hone with h0in | h1in
                      · exact Or.inl (Finset.mem_erase.mpr ⟨ha0.symm, h0in⟩)
                      · exact Or.inr (Finset.mem_erase.mpr ⟨ha1.symm, h1in⟩)
                    have hcard_er : (((S.erase a).erase 0).erase 1).card = u' := by
                      have heq : ((S.erase a).erase 0).erase 1 = U.erase a := by
                        rw [Finset.erase_right_comm (a := a) (b := 0),
                          Finset.erase_right_comm (a := a) (b := 1)]
                      rw [heq, Finset.card_erase_of_mem haU]; omega
                    have hv1_ge1 : 1 ≤ rpV1 m (lam : ℝ) u' := one_le_rpV1 lam.2 u'
                    have hda : psMatchDist m hm lam a =
                        twoPointPMF ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) hp
                          (singleEdgeWeight midEdge (lam * (m : ℝ≥0))) 0 := by
                      simp [psMatchDist, ha0, ha1]
                    rw [hda, tsum_twoPointPMF_mul]
                    refine unlikely_step_bound hm lam.2 (by linarith) hp ?_ ?_
                    · refine tsum_choose_le alg hist a _ _ _ ?_ ?_
                      · have hih := ih (S.erase a).card hcard (S.erase a)
                          ((a, singleEdgeWeight midEdge (lam * (m : ℝ≥0)), none) :: hist) rfl
                        have hnf := hnone_free a (singleEdgeWeight midEdge (lam * (m : ℝ≥0)))
                        simp only [hnf.1, hnf.2, and_false, hnotboth', hone', hcard_er,
                          ↓reduceIte] at hih
                        exact le_trans hih (ENNReal.ofReal_le_ofReal
                          (le_add_of_nonneg_left (mul_nonneg lam.2 (Nat.cast_nonneg m))))
                      · intro e _
                        have ht := htake_le a haS (singleEdgeWeight midEdge (lam * (m : ℝ≥0))) e
                        rcases path4Graph_edge_cases e with rfl | rfl | rfl
                        · rw [singleEdgeWeight_of_ne _ (by decide)]
                          have hle1 : expectedWeightUniformSub (psMatchDist m hm lam) alg
                              (S.erase a) ((a, singleEdgeWeight midEdge (lam * (m : ℝ≥0)),
                                some leftEdge) :: hist) ≤ 1 :=
                            le_trans ht (by split_ifs <;> simp)
                          calc
                            _ ≤ (0 : ℝ≥0∞) + 1 := by
                              simp only [ENNReal.coe_zero, zero_add]; exact hle1
                            _ = ENNReal.ofReal 1 := by simp
                            _ ≤ _ := ENNReal.ofReal_le_ofReal
                                (by linarith [mul_nonneg lam.2 (Nat.cast_nonneg m)])
                        · simp only [↓reduceIte, nonpos_iff_eq_zero] at ht
                          rw [ht, add_zero, singleEdgeWeight_self, ← ENNReal.ofReal_coe_nnreal]
                          simp only [NNReal.coe_mul, NNReal.coe_natCast]
                          exact ENNReal.ofReal_le_ofReal
                            (le_add_of_nonneg_right (rpV1_nonneg (NNReal.coe_nonneg lam) u'))
                        · rw [singleEdgeWeight_of_ne _ (by decide)]
                          have hle1 : expectedWeightUniformSub (psMatchDist m hm lam) alg
                              (S.erase a) ((a, singleEdgeWeight midEdge (lam * (m : ℝ≥0)),
                                some rightEdge) :: hist) ≤ 1 :=
                            le_trans ht (by split_ifs <;> simp)
                          calc
                            _ ≤ (0 : ℝ≥0∞) + 1 := by
                              simp only [ENNReal.coe_zero, zero_add]; exact hle1
                            _ = ENNReal.ofReal 1 := by simp
                            _ ≤ _ := ENNReal.ofReal_le_ofReal
                                (by linarith [mul_nonneg lam.2 (Nat.cast_nonneg m)])
                    · refine tsum_choose_le alg hist a 0 _ _ ?_ ?_
                      · have hih := ih (S.erase a).card hcard (S.erase a)
                          ((a, 0, none) :: hist) rfl
                        have hnf := hnone_free a 0
                        simp only [hnf.1, hnf.2, and_false, hnotboth', hone', hcard_er,
                          ↓reduceIte] at hih
                        exact hih
                      · intro e _
                        have ht := htake_le a haS 0 e
                        have hle1 : expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                            ((a, 0, some e) :: hist) ≤ 1 :=
                          le_trans ht (by split_ifs <;> simp)
                        calc
                          _ ≤ (0 : ℝ≥0∞) + 1 := by
                            simp only [Pi.zero_apply, ENNReal.coe_zero, zero_add]; exact hle1
                          _ = ENNReal.ofReal 1 := by simp
                          _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
                  calc
                    ((S.card : ℝ≥0∞)⁻¹) * (_ + _)
                        ≤ ENNReal.ofReal (1 / (S.card : ℝ)) *
                            (ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) +
                              ∑ _a ∈ U,
                                ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV1 m (lam : ℝ) u')) := by
                          rw [hinv_coe]
                          exact mul_le_mul_of_nonneg_left
                            (add_le_add hlatL (Finset.sum_le_sum fun a ha ↦ hlatU a ha)) zero_le
                    _ = ENNReal.ofReal (rpV1 m (lam : ℝ) u) := by
                          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                            ← ENNReal.ofReal_mul (Nat.cast_nonneg U.card)]
                          have hadd_ofReal :
                              ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) +
                                ENNReal.ofReal ((U.card : ℝ) *
                                  ((lam : ℝ) / (m : ℝ) + rpV1 m (lam : ℝ) u')) =
                              ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u) +
                                (U.card : ℝ) *
                                  ((lam : ℝ) / (m : ℝ) + rpV1 m (lam : ℝ) u')) :=
                            (ENNReal.ofReal_add (by positivity)
                              (mul_nonneg (Nat.cast_nonneg _)
                                (add_nonneg (by positivity)
                                  (rpV1_nonneg (NNReal.coe_nonneg lam) u')))).symm
                          rw [hadd_ofReal, ← ENNReal.ofReal_mul (by positivity)]
                          congr 1
                          have hUcard : U.card = u'.succ := hu'
                          rw [hu', rpV1_succ, hcardS, hUcard, hu']
                          have hpos : (0 : ℝ) < ((u' + 2 : ℕ) : ℝ) := by positivity
                          push_cast
                          field_simp [ne_of_gt hpos]
                          ring
              · simp only [hone, ↓reduceIte]
                have h0not : (0 : Fin (m + 2)) ∉ S := fun h ↦ hone (Or.inl h)
                have h1not : (1 : Fin (m + 2)) ∉ S := fun h ↦ hone (Or.inr h)
                obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
                have hagentU : ∀ a ∈ S,
                    (∑' w, psMatchDist m hm lam a w *
                      ∑' c, alg.choose hist a w c *
                        (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                          expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                            ((a, w, c) :: hist))) ≤
                    ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV0 m (lam : ℝ) k) := by
                  intro a ha
                  have ha0 : a ≠ 0 := fun h ↦ h0not (h ▸ ha)
                  have ha1 : a ≠ 1 := fun h ↦ h1not (h ▸ ha)
                  have hcard : (S.erase a).card < n := by
                    rw [← hn]; exact Finset.card_erase_lt_of_mem ha
                  have h0n' : (0 : Fin (m + 2)) ∉ S.erase a :=
                    fun h ↦ h0not (Finset.mem_of_mem_erase h)
                  have h1n' : (1 : Fin (m + 2)) ∉ S.erase a :=
                    fun h ↦ h1not (Finset.mem_of_mem_erase h)
                  have hcard_er : (S.erase a).card = k := by
                    rw [Finset.card_erase_of_mem ha, hk]; omega
                  have hda : psMatchDist m hm lam a =
                      twoPointPMF ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) hp
                        (singleEdgeWeight midEdge (lam * (m : ℝ≥0))) 0 := by
                    simp [psMatchDist, ha0, ha1]
                  rw [hda, tsum_twoPointPMF_mul]
                  refine unlikely_step_bound hm lam.2 (rpV0_nonneg lam.2 k) hp ?_ ?_
                  · refine tsum_choose_le alg hist a _ _ _ ?_ ?_
                    · have hih := ih (S.erase a).card hcard (S.erase a)
                        ((a, singleEdgeWeight midEdge (lam * (m : ℝ≥0)), none) :: hist) rfl
                      have hnf := hnone_free a (singleEdgeWeight midEdge (lam * (m : ℝ≥0)))
                      simp only [hnf.1, hnf.2, and_false, h0n', h1n', or_self, hcard_er,
                        ↓reduceIte] at hih
                      exact le_trans hih (ENNReal.ofReal_le_ofReal
                        (le_add_of_nonneg_left (mul_nonneg lam.2 (Nat.cast_nonneg m))))
                    · intro e _
                      have ht := htake_le a ha (singleEdgeWeight midEdge (lam * (m : ℝ≥0))) e
                      have hrem0 : expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                          ((a, singleEdgeWeight midEdge (lam * (m : ℝ≥0)), some e) :: hist) = 0 :=
                        nonpos_iff_eq_zero.mp (le_trans ht (by simp [h0n', h1n']))
                      rw [hrem0, add_zero]
                      rcases path4Graph_edge_cases e with rfl | rfl | rfl
                      · rw [singleEdgeWeight_of_ne _ (by decide)]; simp
                      · rw [singleEdgeWeight_self, ← ENNReal.ofReal_coe_nnreal]
                        simp only [NNReal.coe_mul, NNReal.coe_natCast]
                        exact ENNReal.ofReal_le_ofReal
                          (le_add_of_nonneg_right (rpV0_nonneg (NNReal.coe_nonneg lam) k))
                      · rw [singleEdgeWeight_of_ne _ (by decide)]; simp
                  · refine tsum_choose_le alg hist a 0 _ _ ?_ ?_
                    · have hih := ih (S.erase a).card hcard (S.erase a)
                        ((a, 0, none) :: hist) rfl
                      have hnf := hnone_free a 0
                      simp only [hnf.1, hnf.2, and_false, h0n', h1n', or_self, hcard_er,
                        ↓reduceIte] at hih
                      exact hih
                    · intro e _
                      have ht := htake_le a ha 0 e
                      have hrem0 : expectedWeightUniformSub (psMatchDist m hm lam) alg (S.erase a)
                          ((a, 0, some e) :: hist) = 0 :=
                        nonpos_iff_eq_zero.mp (le_trans ht (by simp [h0n', h1n']))
                      rw [hrem0, add_zero]
                      simp
                calc
                  _ ≤ ENNReal.ofReal (1 / (S.card : ℝ)) *
                        ∑ _a ∈ S, ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV0 m (lam : ℝ) k) := by
                      rw [hinv_coe]; gcongr with a ha; exact hagentU a ha
                  _ = ENNReal.ofReal (rpV0 m (lam : ℝ) S.card) := by
                      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                      congr 1
                      have hneS : (S.card : ℝ) ≠ 0 := ne_of_gt hScard_pos
                      rw [hk, rpV0_succ (by omega : 0 < m)]
                      field_simp [hneS]
                  _ = ENNReal.ofReal (rpV0 m (lam : ℝ) n) := by rw [hn]

/-- Exact expected offline optimal weight for the Theorem 2(a) instance when `λ m ≥ 2`. -/
theorem expectedOpt_psMatch_eq {m : ℕ} (hm : 2 ≤ m) {lam : ℝ≥0} (hlam : 1 ≤ lam) :
    expectedOpt path4Graph (psMatchDist m (by omega) lam) =
      ENNReal.ofReal ((1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * ((lam : ℝ) * (m : ℝ)) +
        (1 - 1 / ((m : ℝ) ^ 2)) ^ m * 2) := by
  have hm1 : 1 ≤ m := by omega
  let p : ℝ≥0 := 1 / ((m : ℝ≥0) ^ 2)
  have hp : p ≤ 1 := by
    dsimp only [p]; rw [← NNReal.coe_le_coe]; push_cast
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [div_le_one (by positivity)]; nlinarith
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  let ν : Fin (m + 2) → PMF Bool := fun a ↦
    if a = 0 then PMF.pure true else if a = 1 then PMF.pure true else bernoulliPMF p hp
  let f : Fin (m + 2) → Bool → WeightFn path4Graph := fun a b ↦
    if a = 0 then singleEdgeWeight leftEdge 1
    else if a = 1 then singleEdgeWeight rightEdge 1
    else if b then singleEdgeWeight midEdge (lam * (m : ℝ≥0)) else 0
  have hdist : psMatchDist m hm1 lam = fun a ↦ (ν a).map (f a) := by
    funext a
    by_cases ha0 : a = 0
    · subst ha0; dsimp only [psMatchDist, ν, f]; simp only [↓reduceIte]; rw [pmf_map_pure]
    · by_cases ha1 : a = 1
      · subst ha1
        dsimp only [psMatchDist, ν, f]; simp only [h01.symm, ↓reduceIte]; rw [pmf_map_pure]
      · dsimp only [psMatchDist, ν, f]; simp only [ha0, ha1, ↓reduceIte]; rw [twoPointPMF_eq]
  rw [hdist, expectedOpt_map, tsum_fintype]
  have hlm_ge2 : (2 : ℝ≥0) ≤ lam * (m : ℝ≥0) := by
    have hm2 : (2 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
    calc (2 : ℝ≥0) = 1 * 2 := by ring
      _ ≤ lam * (m : ℝ≥0) := mul_le_mul' hlam hm2
  let g : (Fin m → Bool) → (Fin (m + 2) → Bool) := fun z a ↦
    if h : a.val < 2 then true else z ⟨a.val - 2, by omega⟩
  let emb : (Fin m → Bool) ↪ (Fin (m + 2) → Bool) :=
    { toFun := g
      inj' := fun z₁ z₂ h ↦ by
        funext i
        have := congrFun h ⟨i.val + 2, by omega⟩
        simpa [g] using this }
  have hemb : ∀ z a, emb z a = g z a := fun _ _ ↦ rfl
  let F : (Fin (m + 2) → Bool) → ℝ≥0∞ :=
    fun z ↦ jointDist ν z * (optValue path4Graph (fun a ↦ f a (z a)) : ℝ≥0∞)
  have hsum_img : (∑ z, F z) = ∑ z : Fin m → Bool, F (emb z) := by
    rw [← Finset.sum_map Finset.univ emb F]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hnot ↦ ?_
    by_cases h01t : z 0 = true ∧ z 1 = true
    · exfalso; apply hnot; rw [Finset.mem_map]
      refine ⟨fun i ↦ z ⟨i.val + 2, by omega⟩, Finset.mem_univ _, ?_⟩
      funext a; rw [hemb]; dsimp only [g]
      split_ifs with ha
      · have : a = 0 ∨ a = 1 := by
          rcases a with ⟨v, hv⟩; interval_cases v
          · left; rfl
          · right; rfl
        rcases this with rfl | rfl <;> simp [h01t]
      · congr 1; ext; dsimp only; omega
    · have hzero : jointDist ν z = 0 := by
        rw [jointDist_apply]
        by_cases hz0 : z 0 = true
        · have hz1 : z 1 ≠ true := fun h ↦ h01t ⟨hz0, h⟩
          exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin (m + 2)))
            (by simp [ν, h01.symm, hz1])
        · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 2))) (by simp [ν, hz0])
      dsimp only [F]
      rw [hzero, zero_mul]
  change (∑ z, F z) = _
  rw [hsum_img]
  have hopt : ∀ z : Fin m → Bool,
      optValue path4Graph (fun a ↦ f a (emb z a)) =
        if z = (fun _ ↦ false) then 2 else lam * (m : ℝ≥0) := by
    intro z
    refine optValue_eq_of_exists _ ?_ ?_
    · intro M hM
      -- At most one agent receives `midEdge`; if one does, no other edge is allocated.
      by_cases hmid : ∃ a, M a = some midEdge
      · rcases hmid with ⟨a, ha⟩
        have hother : ∀ b, b ≠ a → M b = none := by
          intro b hba
          cases hMb : M b with
          | none => rfl
          | some e =>
            have hdisj := hM a b hba.symm midEdge e ha hMb
            rcases path4Graph_edge_cases e with rfl | rfl | rfl
            · exact (hdisj 1 (by decide) (by decide)).elim
            · exact (hdisj 1 (by decide) (by decide)).elim
            · exact (hdisj 2 (by decide) (by decide)).elim
        have hsumM : allocationWeight (fun x ↦ f x (emb z x)) M = f a (emb z a) midEdge := by
          rw [allocationWeight_eq_sum]
          rw [Finset.sum_eq_single a]
          · simp [ha]
          · intro b _ hba; simp [hother b hba]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsumM]
        by_cases ha0 : a = 0
        · have hne : midEdge ≠ leftEdge := by decide
          simp [f, ha0, singleEdgeWeight_of_ne (1 : ℝ≥0) hne]
        · by_cases ha1 : a = 1
          · have hne : midEdge ≠ rightEdge := by decide
            simp [f, ha1, singleEdgeWeight_of_ne (1 : ℝ≥0) hne]
          · have hge2 : ¬ a.val < 2 := by
              intro hlt
              have : a = 0 ∨ a = 1 := by
                rcases a with ⟨v, hv⟩; interval_cases v
                · left; rfl
                · right; rfl
              rcases this with rfl | rfl <;> contradiction
            simp only [f, ha0, ha1, hemb, g, hge2, ↓reduceDIte, ↓reduceIte]
            by_cases hz_a : z ⟨a.val - 2, by omega⟩ = true
            · have hne : z ≠ (fun _ ↦ false) := fun h ↦ by simp [h] at hz_a
              simp [hz_a, hne]
            · simp [hz_a]
      · push Not at hmid
        -- No agent gets `midEdge`: only `0` can score on `leftEdge` (≤ 1) and `1` on `rightEdge` (≤
        -- 1).
        have hterm_le : ∀ a : Fin (m + 2),
            (M a).elim 0 (f a (emb z a)) ≤ if a = 0 ∨ a = 1 then 1 else 0 := by
          intro a
          cases hMa : M a with
          | none => simp
          | some e =>
            simp only [Option.elim_some]
            by_cases ha0 : a = 0
            · subst ha0; simp only [true_or, ↓reduceIte, f]
              exact singleEdgeWeight_le leftEdge e 1
            · by_cases ha1 : a = 1
              · subst ha1; simp only [or_true, ↓reduceIte, f, h01.symm]
                exact singleEdgeWeight_le rightEdge e 1
              · simp only [ha0, ha1, or_self, ↓reduceIte, f]
                have hne_mid : e ≠ midEdge := fun h ↦ hmid a (by rw [hMa, h])
                split_ifs
                · rw [singleEdgeWeight_of_ne _ hne_mid]
                · rfl
        have hsum_le2 : allocationWeight (fun x ↦ f x (emb z x)) M ≤ 2 := by
          calc
            allocationWeight (fun x ↦ f x (emb z x)) M
                ≤ ∑ a : Fin (m + 2), if a = 0 ∨ a = 1 then (1 : ℝ≥0) else 0 :=
                  Finset.sum_le_sum fun a _ ↦ hterm_le a
            _ = 2 := by
                  rw [Finset.sum_eq_add (0 : Fin (m + 2)) 1 h01]
                  · norm_num
                  · intro b _ ⟨hb0, hb1⟩; simp [hb0, hb1]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                  · intro h; exact (h (Finset.mem_univ _)).elim
        refine le_trans hsum_le2 ?_
        split_ifs
        · exact le_rfl
        · exact hlm_ge2
    · by_cases hz : z = (fun _ ↦ false)
      · refine ⟨fun a ↦ if a = 0 then some leftEdge else if a = 1 then some rightEdge else none,
          ?_, ?_⟩
        · intro a₁ a₂ hne e₁ e₂ h₁ h₂
          dsimp only at h₁ h₂
          by_cases h10 : a₁ = 0
          · rw [h10] at h₁ hne; simp only [↓reduceIte, Option.some.injEq] at h₁; subst h₁
            by_cases h21 : a₂ = 1
            · rw [h21] at h₂; simp only [h01.symm, ↓reduceIte, Option.some.injEq] at h₂; subst h₂
              decide
            · simp [hne.symm, h21] at h₂
          · by_cases h11 : a₁ = 1
            · rw [h11] at h₁ hne; simp only [h01.symm, ↓reduceIte,
              Option.some.injEq] at h₁; subst h₁
              by_cases h20 : a₂ = 0
              · rw [h20] at h₂; simp only [↓reduceIte, Option.some.injEq] at h₂; subst h₂
                decide
              · simp [h20, hne.symm] at h₂
            · simp [h10, h11] at h₁
        · simp only [hz, ↓reduceIte, allocationWeight_eq_sum]
          rw [Finset.sum_eq_add (0 : Fin (m + 2)) 1 h01]
          · simp [f, h01.symm]; norm_num
          · intro b _ ⟨hb0, hb1⟩; simp [hb0, hb1]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
      · have hex : ∃ j : Fin m, z j = true := by
          by_contra hall; push Not at hall
          apply hz; funext j; exact Bool.eq_false_iff.mpr (hall j)
        rcases hex with ⟨j, hj⟩
        let aStar : Fin (m + 2) := ⟨j.val + 2, by omega⟩
        have ha0 : aStar ≠ 0 := by intro h; have := congrArg Fin.val h; simp [aStar] at this
        have ha1 : aStar ≠ 1 := by intro h; have := congrArg Fin.val h; simp [aStar] at this
        refine ⟨fun a ↦ if a = aStar then some midEdge else none, ?_, ?_⟩
        · intro a₁ a₂ hne e₁ e₂ h₁ h₂
          dsimp only at h₁ h₂
          by_cases h1 : a₁ = aStar <;> by_cases h2 : a₂ = aStar
          · exact (hne (h1.trans h2.symm)).elim
          · simp [h2] at h₂
          · simp [h1] at h₁
          · simp [h1] at h₁
        · simp only [hz, ↓reduceIte, allocationWeight_eq_sum]
          rw [Finset.sum_eq_single aStar]
          · simp [f, ha0, ha1, hemb, g, aStar, hj]
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
  have hterm : ∀ z : Fin m → Bool,
      F (emb z) = jointDist (fun _ : Fin m ↦ bernoulliPMF p hp) z *
        (if z = (fun _ ↦ false) then (2 : ℝ≥0∞) else ((lam * (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
    intro z
    dsimp only [F]
    rw [hopt z]
    congr 1
    · rw [jointDist_apply, jointDist_apply]
      have hprod : (∏ a : Fin (m + 2), ν a (emb z a)) =
          ν 0 (emb z 0) * ν 1 (emb z 1) *
            ∏ i : Fin m, ν ⟨i.val + 2, by omega⟩ (emb z ⟨i.val + 2, by omega⟩) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
        rfl
      rw [hprod]
      have h0 : ν 0 (emb z 0) = 1 := by simp [ν, hemb, g]
      have h1 : ν 1 (emb z 1) = 1 := by simp [ν, h01.symm, hemb, g]
      rw [h0, h1, one_mul, one_mul]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi0 : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hi1 : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [ν, hi0, hi1, hemb, g]
    · split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_jointDist_bernoulli_ite m p hp]
  have h1p_coe : ((1 - p : ℝ≥0) : ℝ) = 1 - 1 / ((m : ℝ) ^ 2) := by
    rw [NNReal.coe_sub hp]; push_cast [p]; rfl
  have h1p_nonneg : (0 : ℝ) ≤ 1 - 1 / ((m : ℝ) ^ 2) := h1p_coe ▸ (1 - p).2
  have h1p_le : (1 : ℝ) - 1 / ((m : ℝ) ^ 2) ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ 2) by positivity]
  have hpow_le1 : (1 - 1 / ((m : ℝ) ^ 2)) ^ m ≤ 1 := pow_le_one₀ h1p_nonneg h1p_le
  have h2coe : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h1p_coe, h2coe, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hpow_le1),
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg _) (by norm_num))
      (mul_nonneg (sub_nonneg.mpr hpow_le1) (by positivity))]
  congr 1
  push_cast [h1p_coe]
  ring

/-- The exact parametric competitiveness ratio `G(λ) = (1 + √2 + 3 λ + 3 λ³) / (3 λ² (λ + 2))`
from Section 5 (`main.tex:495`) for prophet-secretary matching. -/
@[expose] noncomputable def psMatchRatio (lam : ℝ) : ℝ :=
  (1 + Real.sqrt 2 + 3 * lam + 3 * lam ^ 3) / (3 * lam ^ 2 * (lam + 2))

/-- **Theorem 2(a) (parametric)**: for every `λ ≥ 1 + 1 / √2` and every `γ > psMatchRatio λ`,
there exists a finite single-minded prophet-secretary matching instance on `P₄` on which no online
algorithm achieves random-order competitive ratio `γ`. -/
theorem theorem_2a_prophet_secretary_matching_parametric {lam : ℝ}
    (hlam : 1 + 1 / Real.sqrt 2 ≤ lam) {γ : ℝ} (hγ : psMatchRatio lam < γ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (lamNN : ℝ≥0),
      IsSingleMinded (psMatchDist m hm lamNN) ∧
      0 < expectedOpt path4Graph (psMatchDist m hm lamNN) ∧
      expectedOpt path4Graph (psMatchDist m hm lamNN) ≠ ⊤ ∧
      ∀ alg : OnlineAlgorithm path4Graph (Fin (m + 2)),
        expectedWeightRandomOrder (psMatchDist m hm lamNN) alg <
          ENNReal.ofReal γ * expectedOpt path4Graph (psMatchDist m hm lamNN) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlam1 : 1 ≤ lam := by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  have hlam0 : 0 < lam := by linarith
  have hF1 : rpF2Match lam 1 = (1 + Real.sqrt 2 + 3 * lam + 3 * lam ^ 3) / (3 * lam ^ 2) := by
    rw [rpF2Match_of_ge hlam0 ((div_le_one hlam0).mpr hlam)]
    field_simp [ne_of_gt hlam0]
    ring
  have hratio : psMatchRatio lam = rpF2Match lam 1 / (lam + 2) := by
    rw [hF1, psMatchRatio]
    field_simp [ne_of_gt hlam0, show lam + 2 ≠ 0 by linarith]
  have hF1_pos : 0 < rpF2Match lam 1 := by
    rw [hF1]; positivity
  have hγpos : 0 < γ := lt_trans (by rw [hratio]; positivity) hγ
  have hgap : 0 < γ * (lam + 2) - rpF2Match lam 1 := by
    rw [hratio] at hγ
    have := (div_lt_iff₀ (by linarith)).mp hγ
    linarith
  let C : ℝ := 2 * (7 * lam + 1 / lam + 3) + γ * (lam + 2)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (γ * (lam + 2) - rpF2Match lam 1))
  let m : ℕ := max 2 N
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let lamNN : ℝ≥0 := ⟨lam, by linarith⟩
  have hlamNN1 : 1 ≤ lamNN := hlam1
  have hopt_low : (lam + 2) - (lam + 2) / (m : ℝ) ≤
      (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lam * (m : ℝ)) +
        (1 - 1 / ((m : ℝ) ^ 2)) ^ m * 2 :=
    bernoulli_offline_lower_bound hm1 (by linarith) (by norm_num)
  have hopt_pos : 0 < (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lam * (m : ℝ)) +
      (1 - 1 / ((m : ℝ) ^ 2)) ^ m * 2 := by
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hdiv : (lam + 2) / (m : ℝ) ≤ (lam + 2) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hm2r
    linarith
  refine ⟨m, hm1, lamNN, isSingleMinded_psMatchDist m hm1 lamNN, ?_, ?_, ?_⟩
  · rw [expectedOpt_psMatch_eq hm2 hlamNN1]
    exact ENNReal.ofReal_pos.mpr hopt_pos
  · rw [expectedOpt_psMatch_eq hm2 hlamNN1]
    exact ENNReal.ofReal_ne_top
  · intro alg
    rw [expectedWeightRandomOrder_eq_uniformSub_univ, expectedOpt_psMatch_eq hm2 hlamNN1,
      ← ENNReal.ofReal_mul (le_of_lt hγpos)]
    have hsub := psMatchDist_online_sub_le (lam := lamNN) hm1 alg Finset.univ []
    have h1n : ¬ VertUsed ([] : History path4Graph (Fin (m + 2))) 1 := not_vertUsed_nil 1
    have h2n : ¬ VertUsed ([] : History path4Graph (Fin (m + 2))) 2 := not_vertUsed_nil 2
    have h0in : (0 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))) := Finset.mem_univ 0
    have h1in : (1 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))) := Finset.mem_univ 1
    have hcard : (((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1).card = m := by
      have h1in' : (1 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))).erase 0 :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), h1in⟩
      rw [Finset.card_erase_of_mem h1in', Finset.card_erase_of_mem h0in, Finset.card_univ,
        Fintype.card_fin]
      omega
    simp only [h1n, h2n, h0in, h1in, and_self, hcard, ↓reduceIte] at hsub
    refine lt_of_le_of_lt hsub ?_
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγpos hopt_pos)).mpr ?_
    have hlam_coe : (lamNN : ℝ) = lam := rfl
    rw [hlam_coe]
    have hv2 := rpV2_self_le_of_antideriv (by omega : 0 < m) hlam0 (by norm_num : (0 : ℝ) ≤ 2)
      (rpF2Match lam) (fun _ hz ↦ rpF2Match_nonneg (le_of_lt hlam0) hz)
      (fun a b ha hab ↦ rpF2Match_sub_ge hlam0 ha hab)
    have hδ_le1 : 2 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]; exact_mod_cast hm2
    have hz_eq : ((m + 2 : ℕ) : ℝ) / (m : ℝ) = 1 + 2 / (m : ℝ) := by
      push_cast; field_simp [ne_of_gt hm_pos]
    have hF_shift : rpF2Match lam (((m + 2 : ℕ) : ℝ) / (m : ℝ)) ≤
        rpF2Match lam 1 + (2 / (m : ℝ)) * (7 * lam + 1 / lam) := by
      rw [hz_eq]
      have h2m0 : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
      have hz_ge : (1 + 1 / Real.sqrt 2) / lam ≤ 1 + 2 / (m : ℝ) :=
        le_trans ((div_le_one hlam0).mpr hlam) (by linarith)
      rw [rpF2Match_of_ge hlam0 hz_ge, rpF2Match_of_ge hlam0 ((div_le_one hlam0).mpr hlam)]
      set δ := 2 / (m : ℝ)
      have hδ0 : 0 ≤ δ := by positivity
      have hcub : (1 + δ) ^ 3 - 1 = δ * (3 + 3 * δ + δ ^ 2) := by ring
      have h3 : 3 + 3 * δ + δ ^ 2 ≤ 7 := by nlinarith
      have hcub_le : lam * ((1 + δ) ^ 3 - 1) ≤ δ * (7 * lam) := by
        rw [hcub]
        have hmul := mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt hlam0) hδ0)
        linarith
      have hdiv : (1 + δ) / lam - 1 / lam = δ * (1 / lam) := by ring
      linarith
    have htail_le : (2 * (2 : ℝ) + 2 * (m : ℝ)) / ((m : ℝ) ^ 2) ≤ 6 / (m : ℝ) := by
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hnum : 2 * (2 : ℝ) + 2 * (m : ℝ) ≤ 6 * (m : ℝ) := by linarith
      calc
        _ ≤ (6 * (m : ℝ)) / ((m : ℝ) ^ 2) := by gcongr
        _ = 6 / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
    have hm_gt : C / (γ * (lam + 2) - rpF2Match lam 1) < (m : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_right 2 N)
    have hCm : C < (m : ℝ) * (γ * (lam + 2) - rpF2Match lam 1) :=
      (div_lt_iff₀ hgap).mp hm_gt
    have hCdiv : C / (m : ℝ) < γ * (lam + 2) - rpF2Match lam 1 :=
      (div_lt_iff₀' hm_pos).mpr hCm
    have hCeq : C / (m : ℝ) =
        (2 / (m : ℝ)) * (7 * lam + 1 / lam) + 6 / (m : ℝ) + γ * ((lam + 2) / (m : ℝ)) := by
      dsimp only [C]; ring
    nlinarith

/-- Sharp numerical evaluation of `psMatchRatio` at `λ = 2.2786`:
`psMatchRatio (22786 / 10000) < 0.6713554` (the true global minimum is `0.6713553893...`). -/
theorem psMatchRatio_witness_lt :
    psMatchRatio (22786 / 10000) < (6713554 : ℝ) / 10000000 := by
  have hs2_up : Real.sqrt 2 < (141421357 : ℝ) / 100000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold psMatchRatio
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- **Formalization Note witness (Theorem 2(a) 6-decimal rounding)**:
For every `λ > 0`, the exact formula `G(λ) = (1 + √2 + 3 λ + 3 λ³) / (3 λ² (λ + 2))` from
`main.tex:495` strictly exceeds the 6-decimal rounded value `0.671355` printed on `main.tex:496`
(the global minimum is `0.6713553893...` at `λ ≈ 2.2786085`). -/
theorem psMatchRatio_gt_printed_six_decimals {lam : ℝ} (hlam : 0 < lam) :
    (671355 : ℝ) / 1000000 < psMatchRatio lam := by
  have hs2_lo : (141421356 : ℝ) / 100000000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold psMatchRatio
  rw [lt_div_iff₀ (by positivity)]
  have h1 : 0 ≤ lam * (lam - 22786 / 10000) ^ 2 := mul_nonneg (le_of_lt hlam) (sq_nonneg _)
  have h2 : 0 ≤ (lam - 22786187 / 10000000) ^ 2 := sq_nonneg _
  nlinarith

/-- **Theorem 2(a)** (`thm:upper-bounds-matching`, part (a)):
No online algorithm for the prophet-secretary matching problem achieves a competitive ratio
`≥ 0.6713554` (and in particular, none `≥ 0.6714`, matching the abstract's `≈ 0.6714`).
See `psMatchRatio_gt_printed_six_decimals` and `README.md` (`## Formalization Notes`) regarding
the 6-decimal round-to-nearest value `0.671355` vs. the exact minimum `0.671355389...`. -/
theorem theorem_2a_prophet_secretary_matching_upper_bound {γ : ℝ}
    (hγ : (6713554 : ℝ) / 10000000 ≤ γ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (lamNN : ℝ≥0),
      IsSingleMinded (psMatchDist m hm lamNN) ∧
      0 < expectedOpt path4Graph (psMatchDist m hm lamNN) ∧
      expectedOpt path4Graph (psMatchDist m hm lamNN) ≠ ⊤ ∧
      ∀ alg : OnlineAlgorithm path4Graph (Fin (m + 2)),
        expectedWeightRandomOrder (psMatchDist m hm lamNN) alg <
          ENNReal.ofReal γ * expectedOpt path4Graph (psMatchDist m hm lamNN) := by
  have hlam : 1 + 1 / Real.sqrt 2 ≤ (22786 : ℝ) / 10000 := by
    have hs2_lo : (14 : ℝ) / 10 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv : 1 / Real.sqrt 2 < 10 / 14 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
    linarith
  exact theorem_2a_prophet_secretary_matching_parametric hlam
    (lt_of_lt_of_le psMatchRatio_witness_lt hγ)

end ProphetSecretaryMatching

end Papers.arxiv_2410_12756

end
