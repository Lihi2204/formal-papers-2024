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

public import Papers.arxiv_2410_12756.AdversarialAuction
public import Papers.arxiv_2410_12756.RollingParticle
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prophet-Secretary 2-Bounded Auction Upper Bound (Section 5, Theorem 2(b))

This module formalizes Theorem 2(b) (`thm:upper-bounds-matching`, `\ref{ro-ub-matching-b}`) of
José Soto and Victor Verdugo, *Prophet Upper Bounds for Online Matching and Auctions*
(`arXiv:2410.12756`), using the finite-`m` rolling-particle DP engine in `RollingParticle` on
`diamondGraph` (the 4-cycle plus diagonal from `AdversarialAuction`).

## Main definitions

- `twoCycleWeight`, `psAuctionL`, `psAuctionR`, `psAuctionDist`: the `(m + 2)`-agent
  prophet-secretary 2-bounded auction instance from Section 5 (`main.tex:566-574`).
- `psAuctionRatio`: the exact parametric ratio `(6 λ³ + 6 λ - 1) / (6 λ² (λ + 2))`.

## Main results

- `expectedOpt_psAuction_eq`: exact offline expected optimal matching weight.
- `theorem_2b_prophet_secretary_auction_parametric`: parametric random-order upper bound for every
  `λ ≥ 1` and `γ > psAuctionRatio λ`.
- `theorem_2b_prophet_secretary_auction_upper_bound`: exact `0.596774` upper bound (witnessed at
  `λ = 137 / 100`).
-/

public section

namespace Papers.arxiv_2410_12756

open scoped NNReal ENNReal

/-- Weight function assigning weight `1` to `cycleEdge i` and `cycleEdge j`, and `0` elsewhere. -/
@[expose] def twoCycleWeight (i j : Fin 4) : WeightFn diamondGraph :=
  fun e ↦ if e = cycleEdge i ∨ e = cycleEdge j then 1 else 0

/-- Lateral agent `L`'s distribution (`main.tex:571`): uniformly chooses between `{0, 1}` and
`{2, 3}` on the 4-cycle. -/
noncomputable def psAuctionL : PMF (WeightFn diamondGraph) :=
  twoPointPMF (1 / 2) (by norm_num) (twoCycleWeight 0 1) (twoCycleWeight 2 3)

/-- Lateral agent `R`'s distribution (`main.tex:572`): uniformly chooses between `{1, 2}` and
`{3, 0}` on the 4-cycle. -/
noncomputable def psAuctionR : PMF (WeightFn diamondGraph) :=
  twoPointPMF (1 / 2) (by norm_num) (twoCycleWeight 1 2) (twoCycleWeight 3 0)

/-- The `(m + 2)`-agent prophet-secretary 2-bounded auction instance (`main.tex:566-574`) on
`diamondGraph`: agent `0` is `L`, agent `1` is `R`, and agents `2, ..., m + 1` are `m` unlikely
agents putting weight `λ m` on `diagEdge` with probability `1 / m²` and `0` otherwise. -/
noncomputable def psAuctionDist (m : ℕ) (hm : 1 ≤ m) (lam : ℝ≥0) :
    Fin (m + 2) → PMF (WeightFn diamondGraph) :=
  let p : ℝ≥0 := 1 / ((m : ℝ≥0) ^ 2)
  have hp : p ≤ 1 := by
    dsimp only [p]; rw [← NNReal.coe_le_coe]; push_cast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_one (by positivity)]; nlinarith
  fun a ↦
    if a = 0 then psAuctionL
    else if a = 1 then psAuctionR
    else twoPointPMF p hp (singleEdgeWeight diagEdge (lam * (m : ℝ≥0))) 0

private theorem diamond_avail_after_edge {m : ℕ} (hist : History diamondGraph (Fin (m + 2)))
    (hused : ∃ v : Fin 4, VertUsed hist v) :
    ¬ EdgeAvailable hist diagEdge ∧
    (∀ e₁ e₂ : diamondGraph.edgeSet, EdgeAvailable hist e₁ → EdgeAvailable hist e₂ → e₁ = e₂) := by
  rcases hused with ⟨v, hv⟩
  have hex_edge : ∃ e₀ : diamondGraph.edgeSet, ∀ e, EdgeAvailable hist e → EdgesDisjoint e₀ e := by
    induction hist with
    | nil => exact (not_vertUsed_nil v hv).elim
    | cons h t ih =>
      rcases h with ⟨a, w, c⟩
      cases c with
      | none =>
        simp only [vertUsed_cons, reduceCtorEq, false_and, exists_false, false_or] at hv
        rcases ih hv with ⟨e₀, he₀⟩
        exact ⟨e₀, fun e he ↦ he₀ e (by simpa [edgeAvailable_cons] using he)⟩
      | some e₀ =>
        refine ⟨e₀, fun e he ↦ ?_⟩
        rw [edgeAvailable_cons] at he
        exact edgesDisjoint_symm (he.1 _ rfl)
  rcases hex_edge with ⟨e₀, he₀⟩
  constructor
  · intro hdiag
    exact not_edgesDisjoint_diagEdge e₀ (edgesDisjoint_symm (he₀ diagEdge hdiag))
  · intro e₁ e₂ h₁ h₂
    have hd1 := he₀ e₁ h₁
    have hd2 := he₀ e₂ h₂
    rcases diamondGraph_edge_cases e₀ with rfl | ⟨i₀, rfl⟩
    · exact (not_edgesDisjoint_diagEdge e₁ hd1).elim
    · rcases diamondGraph_edge_cases e₁ with rfl | ⟨i₁, rfl⟩
      · exact (not_edgesDisjoint_diagEdge _ (edgesDisjoint_symm hd1)).elim
      · rcases diamondGraph_edge_cases e₂ with rfl | ⟨i₂, rfl⟩
        · exact (not_edgesDisjoint_diagEdge _ (edgesDisjoint_symm hd2)).elim
        · have hi1 := (edgesDisjoint_cycleEdge_iff i₀ i₁).mp hd1
          have hi2 := (edgesDisjoint_cycleEdge_iff i₀ i₂).mp hd2
          rw [hi1, hi2]

private theorem diamond_no_edge_after_two {m : ℕ} (hist : History diamondGraph (Fin (m + 2)))
    (hused : ∃ v : Fin 4, VertUsed hist v) (a : Fin (m + 2)) (w : WeightFn diamondGraph)
    (e : diamondGraph.edgeSet) (he : EdgeAvailable hist e) :
    ∀ e' : diamondGraph.edgeSet, ¬ EdgeAvailable ((a, w, some e) :: hist) e' := by
  obtain ⟨_, huniq⟩ := diamond_avail_after_edge hist hused
  intro e' he'
  rw [edgeAvailable_cons] at he'
  have heq := huniq e e' he he'.2
  subst heq
  rcases diamondGraph_edge_cases e with rfl | ⟨i, rfl⟩
  · exact not_edgesDisjoint_diagEdge diagEdge (he'.1 _ rfl)
  · have h := (edgesDisjoint_cycleEdge_iff i i).mp (he'.1 _ rfl)
    fin_cases i <;> simp at h

private theorem vertUsed_after_some {m : ℕ} (hist : History diamondGraph (Fin (m + 2)))
    (a : Fin (m + 2)) (w : WeightFn diamondGraph) (e : diamondGraph.edgeSet) :
    ∃ v : Fin 4, VertUsed ((a, w, some e) :: hist) v := by
  rcases diamondGraph_edge_cases e with rfl | ⟨i, rfl⟩
  · exact ⟨0, (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨diagEdge, rfl, by decide⟩)⟩
  · fin_cases i
    · exact ⟨0, (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨cycleEdge 0, rfl, by decide⟩)⟩
    · exact ⟨1, (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨cycleEdge 1, rfl, by decide⟩)⟩
    · exact ⟨2, (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨cycleEdge 2, rfl, by decide⟩)⟩
    · exact ⟨3, (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨cycleEdge 3, rfl, by decide⟩)⟩

private theorem twoCycleWeight_le_one (i j : Fin 4) (e : diamondGraph.edgeSet) :
    ((twoCycleWeight i j e : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
  unfold twoCycleWeight; split_ifs <;> simp

private theorem psAuctionL_cycle_sum (i : Fin 4) :
    ((twoCycleWeight 0 1 (cycleEdge i) : ℝ≥0) : ℝ≥0∞) +
      ((twoCycleWeight 2 3 (cycleEdge i) : ℝ≥0) : ℝ≥0∞) = 1 := by
  have hinj : ∀ a b : Fin 4, cycleEdge a = cycleEdge b ↔ a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  fin_cases i <;> simp [twoCycleWeight, hinj]

private theorem psAuctionR_cycle_sum (i : Fin 4) :
    ((twoCycleWeight 1 2 (cycleEdge i) : ℝ≥0) : ℝ≥0∞) +
      ((twoCycleWeight 3 0 (cycleEdge i) : ℝ≥0) : ℝ≥0∞) = 1 := by
  have hinj : ∀ a b : Fin 4, cycleEdge a = cycleEdge b ↔ a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  fin_cases i <;> simp [twoCycleWeight, hinj]

/-- After at least one edge has already been allocated in `hist`, the diagonal is blocked and at
most one cycle edge remains available; consequently, remaining expected weight is `0` with no
lateral agents left, at most `1/2` with one lateral agent left, and at most `1` with both left. -/
private theorem psAuctionDist_online_used_le {m : ℕ} (hm : 1 ≤ m) {lam : ℝ≥0}
    (alg : OnlineAlgorithm diamondGraph (Fin (m + 2))) (S : Finset (Fin (m + 2)))
    (hist : History diamondGraph (Fin (m + 2)))
    (hused : ∃ v : Fin 4, VertUsed hist v) :
    expectedWeightUniformSub (psAuctionDist m hm lam) alg S hist ≤
      if (0 : Fin (m + 2)) ∈ S ∧ (1 : Fin (m + 2)) ∈ S then 1
      else if (0 : Fin (m + 2)) ∈ S ∨ (1 : Fin (m + 2)) ∈ S then ENNReal.ofReal (1 / 2)
      else 0 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  induction hn : S.card using Nat.strong_induction_on generalizing S hist with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨hndiag, huniq⟩ := diamond_avail_after_edge hist hused
      rw [expectedWeightUniformSub_eq_step _ _ hne hist]
      have havg_const : ∀ (B : ℝ≥0∞),
          (∀ a ∈ S, (∑' w, psAuctionDist m hm lam a w *
            ∑' c, alg.choose hist a w c *
              (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
                  ((a, w, c) :: hist))) ≤ B) →
          ((S.card : ℝ≥0∞)⁻¹) * ∑ a ∈ S,
            (∑' w, psAuctionDist m hm lam a w *
              ∑' c, alg.choose hist a w c *
                (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                  expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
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
      have hused_none : ∀ a w, ∃ v : Fin 4, VertUsed ((a, w, none) :: hist) v := by
        intro a w; rcases hused with ⟨v, hv⟩; exact ⟨v, by simpa [vertUsed_cons] using hv⟩
      have htake_zero : ∀ a w (e : diamondGraph.edgeSet), EdgeAvailable hist e →
          expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
            ((a, w, some e) :: hist) = 0 := fun a w e he ↦
        expectedWeightUniformSub_eq_zero_of_no_edge _ _ _ _
          (diamond_no_edge_after_two hist hused a w e he)
      -- Every unlikely agent puts weight `0` on all available edges (since `diagEdge` is blocked).
      have hunlikely_avail0 : ∀ a : Fin (m + 2), a ≠ 0 → a ≠ 1 →
          ∀ w ∈ (psAuctionDist m hm lam a).support,
            ∀ e : diamondGraph.edgeSet, EdgeAvailable hist e → w e = 0 := by
        intro a ha0 ha1 w hw e he
        have hne_d : e ≠ diagEdge := fun h ↦ hndiag (h ▸ he)
        simp only [psAuctionDist, ha0, ha1, ↓reduceIte, mem_support_twoPointPMF_iff] at hw
        rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact singleEdgeWeight_of_ne _ hne_d
        · rfl
      by_cases hboth : (0 : Fin (m + 2)) ∈ S ∧ (1 : Fin (m + 2)) ∈ S
      · rw [ite_eq_left hboth]
        refine havg_const 1 fun a ha ↦ ?_
        have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
        have hstep : ∀ w ∈ (psAuctionDist m hm lam a).support,
            (∑' c, alg.choose hist a w c *
              (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
                  ((a, w, c) :: hist))) ≤ 1 := by
          intro w hw
          refine tsum_choose_le alg hist a w _ 1 ?_ ?_
          · have hih := ih (S.erase a).card hcard (S.erase a) ((a, w, none) :: hist)
              (hused_none a w) rfl
            refine le_trans hih ?_
            split_ifs
            · exact le_rfl
            · exact ENNReal.ofReal_le_one.mpr (by norm_num)
            · exact zero_le
          · intro e he
            rw [htake_zero a w e he, add_zero]
            by_cases ha0 : a = 0
            · subst ha0
              simp only [psAuctionDist, ↓reduceIte, psAuctionL,
                mem_support_twoPointPMF_iff] at hw
              rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact twoCycleWeight_le_one _ _ e
            · by_cases ha1 : a = 1
              · subst ha1
                simp only [psAuctionDist, h01.symm, ↓reduceIte, psAuctionR,
                  mem_support_twoPointPMF_iff] at hw
                rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact twoCycleWeight_le_one _ _ e
              · simp [hunlikely_avail0 a ha0 ha1 w hw e he]
        calc
          _ ≤ ∑' w, psAuctionDist m hm lam a w * (1 : ℝ≥0∞) := by
              refine tsum_le_tsum fun w ↦ ?_
              by_cases hw : psAuctionDist m hm lam a w = 0
              · simp [hw]
              · gcongr; exact hstep w (by simpa [PMF.mem_support_iff] using hw)
          _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · rw [ite_eq_right hboth]
        by_cases hone : (0 : Fin (m + 2)) ∈ S ∨ (1 : Fin (m + 2)) ∈ S
        · rw [ite_eq_left hone]
          refine havg_const (ENNReal.ofReal (1 / 2)) fun a ha ↦ ?_
          have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
          by_cases ha0 : a = 0
          · subst ha0
            have h1not : (1 : Fin (m + 2)) ∉ S := fun h ↦ hboth ⟨ha, h⟩
            have h01_not : (0 : Fin (m + 2)) ∉ S.erase 0 ∧ (1 : Fin (m + 2)) ∉ S.erase 0 :=
              ⟨Finset.notMem_erase 0 S, fun h ↦ h1not (Finset.mem_of_mem_erase h)⟩
            have hnone0 : ∀ w, expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase 0)
                ((0, w, none) :: hist) = 0 := by
              intro w
              have hih := ih (S.erase 0).card hcard (S.erase 0) ((0, w, none) :: hist)
                (hused_none 0 w) rfl
              simp only [h01_not.1, h01_not.2, and_false, or_self, ↓reduceIte,
                nonpos_iff_eq_zero] at hih
              exact hih
            by_cases hex_e : ∃ e : diamondGraph.edgeSet, EdgeAvailable hist e
            · rcases hex_e with ⟨e₀, he₀⟩
              have he₀_cyc : ∃ i₀ : Fin 4, e₀ = cycleEdge i₀ := by
                rcases diamondGraph_edge_cases e₀ with rfl | ⟨i₀, rfl⟩
                · exact (hndiag he₀).elim
                · exact ⟨i₀, rfl⟩
              rcases he₀_cyc with ⟨i₀, rfl⟩
              have hd0 : psAuctionDist m hm lam 0 =
                  twoPointPMF (1 / 2) (by norm_num) (twoCycleWeight 0 1) (twoCycleWeight 2 3) := by
                simp [psAuctionDist, psAuctionL]
              rw [hd0, tsum_twoPointPMF_mul]
              have hb1 : (∑' c, alg.choose hist 0 (twoCycleWeight 0 1) c *
                  (((c.elim (0 : ℝ≥0) (twoCycleWeight 0 1) : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase 0)
                      ((0, twoCycleWeight 0 1, c) :: hist))) ≤
                  ((twoCycleWeight 0 1 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) := by
                refine tsum_choose_le alg hist 0 _ _ _ (by rw [hnone0]; exact zero_le) ?_
                intro e he
                rw [htake_zero 0 _ e he, add_zero, huniq e (cycleEdge i₀) he he₀]
              have hb2 : (∑' c, alg.choose hist 0 (twoCycleWeight 2 3) c *
                  (((c.elim (0 : ℝ≥0) (twoCycleWeight 2 3) : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase 0)
                      ((0, twoCycleWeight 2 3, c) :: hist))) ≤
                  ((twoCycleWeight 2 3 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) := by
                refine tsum_choose_le alg hist 0 _ _ _ (by rw [hnone0]; exact zero_le) ?_
                intro e he
                rw [htake_zero 0 _ e he, add_zero, huniq e (cycleEdge i₀) he he₀]
              have hhalf : ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
                congr 1; ext; norm_num
              calc
                _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((twoCycleWeight 0 1 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) +
                      ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) *
                        ((twoCycleWeight 2 3 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) := by gcongr
                _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
                      (((twoCycleWeight 0 1 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) +
                        ((twoCycleWeight 2 3 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞)) := by
                    rw [hhalf, ← mul_add]
                _ = ENNReal.ofReal (1 / 2) := by
                    rw [psAuctionL_cycle_sum i₀, mul_one, ← ENNReal.ofReal_coe_nnreal]
                    norm_num
            · push Not at hex_e
              calc
                _ ≤ ∑' w, psAuctionDist m hm lam 0 w * (0 : ℝ≥0∞) := by
                    refine tsum_le_tsum fun w ↦ ?_; gcongr
                    refine tsum_choose_le alg hist 0 w _ 0 (by rw [hnone0])
                      (fun e he ↦ (hex_e e he).elim)
                _ = 0 := by simp
                _ ≤ _ := zero_le
          · by_cases ha1 : a = 1
            · subst ha1
              have h0not : (0 : Fin (m + 2)) ∉ S := fun h ↦ hboth ⟨h, ha⟩
              have h01_not : (0 : Fin (m + 2)) ∉ S.erase 1 ∧ (1 : Fin (m + 2)) ∉ S.erase 1 :=
                ⟨fun h ↦ h0not (Finset.mem_of_mem_erase h), Finset.notMem_erase 1 S⟩
              have hnone0 : ∀ w, expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase 1)
                  ((1, w, none) :: hist) = 0 := by
                intro w
                have hih := ih (S.erase 1).card hcard (S.erase 1) ((1, w, none) :: hist)
                  (hused_none 1 w) rfl
                simp only [h01_not.1, h01_not.2, and_false, or_self, ↓reduceIte,
                  nonpos_iff_eq_zero] at hih
                exact hih
              by_cases hex_e : ∃ e : diamondGraph.edgeSet, EdgeAvailable hist e
              · rcases hex_e with ⟨e₀, he₀⟩
                have he₀_cyc : ∃ i₀ : Fin 4, e₀ = cycleEdge i₀ := by
                  rcases diamondGraph_edge_cases e₀ with rfl | ⟨i₀, rfl⟩
                  · exact (hndiag he₀).elim
                  · exact ⟨i₀, rfl⟩
                rcases he₀_cyc with ⟨i₀, rfl⟩
                have hd1 : psAuctionDist m hm lam 1 =
                    twoPointPMF (1 / 2) (by norm_num) (twoCycleWeight 1 2)
                      (twoCycleWeight 3 0) := by
                  simp [psAuctionDist, h01.symm, psAuctionR]
                rw [hd1, tsum_twoPointPMF_mul]
                have hb1 : (∑' c, alg.choose hist 1 (twoCycleWeight 1 2) c *
                    (((c.elim (0 : ℝ≥0) (twoCycleWeight 1 2) : ℝ≥0) : ℝ≥0∞) +
                      expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase 1)
                        ((1, twoCycleWeight 1 2, c) :: hist))) ≤
                    ((twoCycleWeight 1 2 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) := by
                  refine tsum_choose_le alg hist 1 _ _ _ (by rw [hnone0]; exact zero_le) ?_
                  intro e he
                  rw [htake_zero 1 _ e he, add_zero, huniq e (cycleEdge i₀) he he₀]
                have hb2 : (∑' c, alg.choose hist 1 (twoCycleWeight 3 0) c *
                    (((c.elim (0 : ℝ≥0) (twoCycleWeight 3 0) : ℝ≥0) : ℝ≥0∞) +
                      expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase 1)
                        ((1, twoCycleWeight 3 0, c) :: hist))) ≤
                    ((twoCycleWeight 3 0 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) := by
                  refine tsum_choose_le alg hist 1 _ _ _ (by rw [hnone0]; exact zero_le) ?_
                  intro e he
                  rw [htake_zero 1 _ e he, add_zero, huniq e (cycleEdge i₀) he he₀]
                have hhalf : ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
                  congr 1; ext; norm_num
                calc
                  _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((twoCycleWeight 1 2 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) +
                        ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) *
                          ((twoCycleWeight 3 0 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) := by gcongr
                  _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
                        (((twoCycleWeight 1 2 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞) +
                          ((twoCycleWeight 3 0 (cycleEdge i₀) : ℝ≥0) : ℝ≥0∞)) := by
                      rw [hhalf, ← mul_add]
                  _ = ENNReal.ofReal (1 / 2) := by
                      rw [psAuctionR_cycle_sum i₀, mul_one, ← ENNReal.ofReal_coe_nnreal]
                      norm_num
              · push Not at hex_e
                calc
                  _ ≤ ∑' w, psAuctionDist m hm lam 1 w * (0 : ℝ≥0∞) := by
                      refine tsum_le_tsum fun w ↦ ?_; gcongr
                      refine tsum_choose_le alg hist 1 w _ 0 (by rw [hnone0])
                        (fun e he ↦ (hex_e e he).elim)
                  _ = 0 := by simp
                  _ ≤ _ := zero_le
            · -- Unlikely agent `a ∉ {0, 1}` when 1 lateral agent remains in `S`.
              have hstep : ∀ w ∈ (psAuctionDist m hm lam a).support,
                  (∑' c, alg.choose hist a w c *
                    (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                      expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
                        ((a, w, c) :: hist))) ≤ ENNReal.ofReal (1 / 2) := by
                intro w hw
                refine tsum_choose_le alg hist a w _ (ENNReal.ofReal (1 / 2)) ?_ ?_
                · have hih := ih (S.erase a).card hcard (S.erase a) ((a, w, none) :: hist)
                    (hused_none a w) rfl
                  have hnb' : ¬ ((0 : Fin (m + 2)) ∈ S.erase a ∧ (1 : Fin (m + 2)) ∈ S.erase a) :=
                    fun hc ↦ hboth ⟨Finset.mem_of_mem_erase hc.1, Finset.mem_of_mem_erase hc.2⟩
                  simp only [hnb', ↓reduceIte] at hih
                  refine le_trans hih ?_
                  split_ifs <;> simp
                · intro e he
                  rw [htake_zero a w e he, add_zero, hunlikely_avail0 a ha0 ha1 w hw e he]
                  simp
              calc
                _ ≤ ∑' w, psAuctionDist m hm lam a w * ENNReal.ofReal (1 / 2) := by
                    refine tsum_le_tsum fun w ↦ ?_
                    by_cases hw : psAuctionDist m hm lam a w = 0
                    · simp [hw]
                    · gcongr; exact hstep w (by simpa [PMF.mem_support_iff] using hw)
                _ = ENNReal.ofReal (1 / 2) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        · simp only [hone, ↓reduceIte]
          -- Neither lateral agent is in `S`, and `diagEdge` is unavailable: `0` future weight.
          have h0not : (0 : Fin (m + 2)) ∉ S := fun h ↦ hone (Or.inl h)
          have h1not : (1 : Fin (m + 2)) ∉ S := fun h ↦ hone (Or.inr h)
          refine havg_const 0 fun a ha ↦ ?_
          have ha0 : a ≠ 0 := fun h ↦ h0not (h ▸ ha)
          have ha1 : a ≠ 1 := fun h ↦ h1not (h ▸ ha)
          have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
          have hstep : ∀ w ∈ (psAuctionDist m hm lam a).support,
              (∑' c, alg.choose hist a w c *
                (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                  expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
                    ((a, w, c) :: hist))) ≤ 0 := by
            intro w hw
            refine tsum_choose_le alg hist a w _ 0 ?_ ?_
            · have hih := ih (S.erase a).card hcard (S.erase a) ((a, w, none) :: hist)
                (hused_none a w) rfl
              have h0n' : (0 : Fin (m + 2)) ∉ S.erase a :=
                fun h ↦ h0not (Finset.mem_of_mem_erase h)
              have h1n' : (1 : Fin (m + 2)) ∉ S.erase a :=
                fun h ↦ h1not (Finset.mem_of_mem_erase h)
              simpa [h0n', h1n'] using hih
            · intro e he
              rw [htake_zero a w e he, add_zero, hunlikely_avail0 a ha0 ha1 w hw e he]
              simp
          calc
            _ ≤ ∑' w, psAuctionDist m hm lam a w * (0 : ℝ≥0∞) := by
                refine tsum_le_tsum fun w ↦ ?_
                by_cases hw : psAuctionDist m hm lam a w = 0
                · simp [hw]
                · gcongr; exact hstep w (by simpa [PMF.mem_support_iff] using hw)
            _ = 0 := by simp

/-- Online random-order upper bound for Theorem 2(b) from any unused history (`∀ v, ¬ VertUsed`). -/
private theorem psAuctionDist_online_free_le {m : ℕ} (hm : 1 ≤ m) {lam : ℝ≥0}
    (alg : OnlineAlgorithm diamondGraph (Fin (m + 2))) (S : Finset (Fin (m + 2)))
    (hist : History diamondGraph (Fin (m + 2)))
    (hfree : ∀ v : Fin 4, ¬ VertUsed hist v) :
    expectedWeightUniformSub (psAuctionDist m hm lam) alg S hist ≤
      if (0 : Fin (m + 2)) ∈ S ∧ (1 : Fin (m + 2)) ∈ S then
        ENNReal.ofReal (rpV2 m (lam : ℝ) (3 / 2) ((S.erase 0).erase 1).card)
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
      have hfree_none : ∀ a w v, ¬ VertUsed ((a, w, none) :: hist) v := by
        intro a w v; simpa [vertUsed_cons] using hfree v
      have hdiag_zero : ∀ a w,
          expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
            ((a, w, some diagEdge) :: hist) = 0 := by
        intro a w
        refine expectedWeightUniformSub_eq_zero_of_no_edge _ _ _ _ fun e he ↦ ?_
        rw [edgeAvailable_cons] at he
        exact not_edgesDisjoint_diagEdge e (edgesDisjoint_symm (he.1 _ rfl))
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
        -- Helper to bound either lateral agent `L ∈ {0, 1}` when both `{0, 1} ⊆ S`.
        have hlat_both : ∀ (L : Fin (m + 2)), (L = 0 ∨ L = 1) →
            (∑' w, psAuctionDist m hm lam L w *
              ∑' c, alg.choose hist L w c *
                (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                  expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase L)
                    ((L, w, c) :: hist))) ≤
            ENNReal.ofReal (max (3 / 2) (rpV1 m (lam : ℝ) u)) := by
          intro L hL01
          have hLin : L ∈ S := by rcases hL01 with rfl | rfl <;> [exact hboth.1; exact hboth.2]
          have hcard : (S.erase L).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem hLin
          have hnotboth' : ¬ ((0 : Fin (m + 2)) ∈ S.erase L ∧ (1 : Fin (m + 2)) ∈ S.erase L) := by
            rcases hL01 with rfl | rfl
            · exact fun h ↦ Finset.notMem_erase 0 S h.1
            · exact fun h ↦ Finset.notMem_erase 1 S h.2
          have hone' : (0 : Fin (m + 2)) ∈ S.erase L ∨ (1 : Fin (m + 2)) ∈ S.erase L := by
            rcases hL01 with rfl | rfl
            · exact Or.inr (Finset.mem_erase.mpr ⟨h01.symm, hboth.2⟩)
            · exact Or.inl (Finset.mem_erase.mpr ⟨h01, hboth.1⟩)
          have her : ((S.erase L).erase 0).erase 1 = U := by
            rcases hL01 with rfl | rfl
            · rw [Finset.erase_idem]
            · rw [Finset.erase_right_comm (a := 1) (b := 0), Finset.erase_idem]
          have hstep : ∀ w ∈ (psAuctionDist m hm lam L).support,
              (∑' c, alg.choose hist L w c *
                (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                  expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase L)
                    ((L, w, c) :: hist))) ≤
              ENNReal.ofReal (max (3 / 2) (rpV1 m (lam : ℝ) u)) := by
            intro w hw
            refine tsum_choose_le alg hist L w _ _ ?_ ?_
            · have hih := ih (S.erase L).card hcard (S.erase L) ((L, w, none) :: hist)
                (hfree_none L w) rfl
              simp only [hnotboth', hone', her, ↓reduceIte] at hih
              exact le_trans hih (ENNReal.ofReal_le_ofReal (le_max_right _ _))
            · intro e _
              have hw1 : ((w e : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
                rcases hL01 with rfl | rfl
                · simp only [psAuctionDist, ↓reduceIte, psAuctionL,
                    mem_support_twoPointPMF_iff] at hw
                  rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact twoCycleWeight_le_one _ _ e
                · simp only [psAuctionDist, h01.symm, ↓reduceIte, psAuctionR,
                    mem_support_twoPointPMF_iff] at hw
                  rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact twoCycleWeight_le_one _ _ e
              have hrem := psAuctionDist_online_used_le (lam := lam) hm alg (S.erase L)
                ((L, w, some e) :: hist) (vertUsed_after_some hist L w e)
              simp only [hnotboth', hone', ↓reduceIte] at hrem
              calc
                ((w e : ℝ≥0) : ℝ≥0∞) + _ ≤ (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 2) :=
                  add_le_add hw1 hrem
                _ = ENNReal.ofReal (3 / 2) := by
                  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
                  norm_num
                _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
          calc
            _ ≤ ∑' w, psAuctionDist m hm lam L w *
                  ENNReal.ofReal (max (3 / 2) (rpV1 m (lam : ℝ) u)) := by
                refine tsum_le_tsum fun w ↦ ?_
                by_cases hw : psAuctionDist m hm lam L w = 0
                · simp [hw]
                · gcongr; exact hstep w (by simpa [PMF.mem_support_iff] using hw)
            _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        have hS_decomp :
            ∀ f : Fin (m + 2) → ℝ≥0∞, (∑ a ∈ S, f a) = f 0 + f 1 + ∑ a ∈ U, f a := by
          intro f
          rw [← Finset.add_sum_erase _ _ hboth.1]
          have h1in : (1 : Fin (m + 2)) ∈ S.erase 0 := Finset.mem_erase.mpr ⟨h01.symm, hboth.2⟩
          rw [← Finset.add_sum_erase _ _ h1in, add_assoc]
        rw [hS_decomp]
        by_cases hu0 : u = 0
        · have hUempty : U = ∅ := Finset.card_eq_zero.mp hu0
          rw [hUempty, Finset.sum_empty, add_zero, hu0, rpV2_zero]
          have hmax : max (3 / 2 : ℝ) (rpV1 m (lam : ℝ) 0) = 3 / 2 := by
            rw [rpV1_zero]; norm_num
          have h0 := hlat_both 0 (Or.inl rfl)
          have h1 := hlat_both 1 (Or.inr rfl)
          rw [hu0, hmax] at h0 h1
          calc
            ((S.card : ℝ≥0∞)⁻¹) * (_ + _)
                ≤ ENNReal.ofReal (1 / (S.card : ℝ)) *
                    (ENNReal.ofReal (3 / 2) + ENNReal.ofReal (3 / 2)) := by
                  rw [hinv_coe]; gcongr
            _ = ENNReal.ofReal (3 / 2) := by
                  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
                    ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; rw [hcardS, hu0]; norm_num
        · obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero hu0
          have hlatU : ∀ a ∈ U,
              (∑' w, psAuctionDist m hm lam a w *
                ∑' c, alg.choose hist a w c *
                  (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
                      ((a, w, c) :: hist))) ≤
              ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV2 m (lam : ℝ) (3 / 2) u') := by
            intro a haU
            have ha1 : a ≠ 1 := (Finset.mem_erase.mp haU).1
            have ha0' : a ∈ S.erase 0 := Finset.mem_of_mem_erase haU
            have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha0').1
            have haS : a ∈ S := Finset.mem_of_mem_erase ha0'
            have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
            have hboth' : (0 : Fin (m + 2)) ∈ S.erase a ∧ (1 : Fin (m + 2)) ∈ S.erase a :=
              ⟨Finset.mem_erase.mpr ⟨ha0.symm, hboth.1⟩, Finset.mem_erase.mpr ⟨ha1.symm, hboth.2⟩⟩
            have hcard_er : (((S.erase a).erase 0).erase 1).card = u' := by
              have heq : ((S.erase a).erase 0).erase 1 = U.erase a := by
                rw [Finset.erase_right_comm (a := a) (b := 0),
                  Finset.erase_right_comm (a := a) (b := 1)]
              rw [heq, Finset.card_erase_of_mem haU]; omega
            have hv2_ge : (3 / 2 : ℝ) ≤ rpV2 m (lam : ℝ) (3 / 2) u' := le_rpV2 lam.2 u'
            have hda : psAuctionDist m hm lam a =
                twoPointPMF ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) hp
                  (singleEdgeWeight diagEdge (lam * (m : ℝ≥0))) 0 := by
              simp [psAuctionDist, ha0, ha1]
            rw [hda, tsum_twoPointPMF_mul]
            refine unlikely_step_bound hm lam.2 (by linarith) hp ?_ ?_
            · refine tsum_choose_le alg hist a _ _ _ ?_ ?_
              · have hih := ih (S.erase a).card hcard (S.erase a)
                  ((a, singleEdgeWeight diagEdge (lam * (m : ℝ≥0)), none) :: hist)
                  (hfree_none a _) rfl
                rw [ite_eq_left hboth', hcard_er] at hih
                exact le_trans hih (ENNReal.ofReal_le_ofReal
                  (le_add_of_nonneg_left (mul_nonneg lam.2 (Nat.cast_nonneg m))))
              · intro e _
                by_cases hed : e = diagEdge
                · subst hed
                  rw [hdiag_zero, add_zero, singleEdgeWeight_self, ← ENNReal.ofReal_coe_nnreal]
                  simp only [NNReal.coe_mul, NNReal.coe_natCast]
                  exact ENNReal.ofReal_le_ofReal
                    (le_add_of_nonneg_right (rpV2_nonneg (NNReal.coe_nonneg lam) (by norm_num) u'))
                · rw [singleEdgeWeight_of_ne _ hed]
                  have hrem := psAuctionDist_online_used_le (lam := lam) hm alg (S.erase a)
                    ((a, singleEdgeWeight diagEdge (lam * (m : ℝ≥0)), some e) :: hist)
                    (vertUsed_after_some hist a _ e)
                  rw [ite_eq_left hboth'] at hrem
                  calc
                    _ ≤ (0 : ℝ≥0∞) + 1 := by simp only [ENNReal.coe_zero, zero_add]; exact hrem
                    _ = ENNReal.ofReal 1 := by simp
                    _ ≤ _ := ENNReal.ofReal_le_ofReal
                        (by linarith [mul_nonneg lam.2 (Nat.cast_nonneg m)])
            · refine tsum_choose_le alg hist a 0 _ _ ?_ ?_
              · have hih := ih (S.erase a).card hcard (S.erase a)
                  ((a, 0, none) :: hist) (hfree_none a 0) rfl
                rw [ite_eq_left hboth', hcard_er] at hih
                exact hih
              · intro e _
                have hrem := psAuctionDist_online_used_le (lam := lam) hm alg (S.erase a)
                  ((a, 0, some e) :: hist) (vertUsed_after_some hist a 0 e)
                rw [ite_eq_left hboth'] at hrem
                calc
                  _ ≤ (0 : ℝ≥0∞) + 1 := by
                    simp only [Pi.zero_apply, ENNReal.coe_zero, zero_add]; exact hrem
                  _ = ENNReal.ofReal 1 := by simp
                  _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
          have h0 := hlat_both 0 (Or.inl rfl)
          have h1 := hlat_both 1 (Or.inr rfl)
          calc
            ((S.card : ℝ≥0∞)⁻¹) * (_ + _ + _)
                ≤ ENNReal.ofReal (1 / (S.card : ℝ)) *
                    (ENNReal.ofReal (max (3 / 2) (rpV1 m (lam : ℝ) u)) +
                      ENNReal.ofReal (max (3 / 2) (rpV1 m (lam : ℝ) u)) +
                      ∑ _a ∈ U,
                        ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV2 m (lam : ℝ) (3 / 2) u')) := by
                  rw [hinv_coe]
                  exact mul_le_mul_of_nonneg_left
                    (add_le_add (add_le_add h0 h1) (Finset.sum_le_sum fun a ha ↦ hlatU a ha))
                    zero_le
            _ = ENNReal.ofReal (rpV2 m (lam : ℝ) (3 / 2) u) := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg U.card),
                    ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  have hadd_ofReal :
                      ENNReal.ofReal (max (3 / 2) (rpV1 m (lam : ℝ) u) +
                          max (3 / 2) (rpV1 m (lam : ℝ) u)) +
                        ENNReal.ofReal ((U.card : ℝ) *
                          ((lam : ℝ) / (m : ℝ) + rpV2 m (lam : ℝ) (3 / 2) u')) =
                      ENNReal.ofReal (max (3 / 2) (rpV1 m (lam : ℝ) u) +
                          max (3 / 2) (rpV1 m (lam : ℝ) u) +
                        (U.card : ℝ) *
                          ((lam : ℝ) / (m : ℝ) + rpV2 m (lam : ℝ) (3 / 2) u')) :=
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
              (∑' w, psAuctionDist m hm lam L w *
                ∑' c, alg.choose hist L w c *
                  (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase L)
                      ((L, w, c) :: hist))) ≤
              ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) := by
            have hcard : (S.erase L).card < n := by
              rw [← hn]; exact Finset.card_erase_lt_of_mem hLin
            have hstep : ∀ w ∈ (psAuctionDist m hm lam L).support,
                (∑' c, alg.choose hist L w c *
                  (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase L)
                      ((L, w, c) :: hist))) ≤
                ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) := by
              intro w hw
              refine tsum_choose_le alg hist L w _ _ ?_ ?_
              · have hih := ih (S.erase L).card hcard (S.erase L) ((L, w, none) :: hist)
                  (hfree_none L w) rfl
                rw [hSL] at hih ⊢
                simp only [h01_not_U.1, h01_not_U.2, and_false, or_self, ↓reduceIte] at hih
                exact le_trans hih (ENNReal.ofReal_le_ofReal (le_max_right _ _))
              · intro e _
                have hw1 : ((w e : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
                  rcases hL01 with rfl | rfl
                  · simp only [psAuctionDist, ↓reduceIte, psAuctionL,
                      mem_support_twoPointPMF_iff] at hw
                    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact twoCycleWeight_le_one _ _ e
                  · simp only [psAuctionDist, h01.symm, ↓reduceIte, psAuctionR,
                      mem_support_twoPointPMF_iff] at hw
                    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact twoCycleWeight_le_one _ _ e
                have hrem := psAuctionDist_online_used_le (lam := lam) hm alg (S.erase L)
                  ((L, w, some e) :: hist) (vertUsed_after_some hist L w e)
                rw [hSL] at hrem ⊢
                simp only [h01_not_U.1, h01_not_U.2, and_false, or_self, ↓reduceIte,
                  nonpos_iff_eq_zero] at hrem
                rw [hrem, add_zero]
                exact le_trans hw1 (by simp)
            calc
              _ ≤ ∑' w, psAuctionDist m hm lam L w *
                    ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) := by
                  refine tsum_le_tsum fun w ↦ ?_
                  by_cases hw : psAuctionDist m hm lam L w = 0
                  · simp [hw]
                  · gcongr; exact hstep w (by simpa [PMF.mem_support_iff] using hw)
              _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [← Finset.add_sum_erase _ _ hLin, hSL]
          rw [hSL] at hlatL
          by_cases hu0 : u = 0
          · have hUempty : U = ∅ := Finset.card_eq_zero.mp hu0
            rw [hUempty, Finset.sum_empty, add_zero, hu0, rpV1_zero]
            have hmax1 : max (1 : ℝ) (rpV0 m (lam : ℝ) 0) = 1 := by rw [rpV0_zero]; norm_num
            rw [hUempty, hu0, hmax1] at hlatL
            rw [hcardS, hu0]
            simp only [zero_add, Nat.cast_one, inv_one, one_mul]
            exact hlatL
          · obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero hu0
            have hlatU : ∀ a ∈ U,
                (∑' w, psAuctionDist m hm lam a w *
                  ∑' c, alg.choose hist a w c *
                    (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                      expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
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
              have hda : psAuctionDist m hm lam a =
                  twoPointPMF ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) hp
                    (singleEdgeWeight diagEdge (lam * (m : ℝ≥0))) 0 := by
                simp [psAuctionDist, ha0, ha1]
              rw [hda, tsum_twoPointPMF_mul]
              refine unlikely_step_bound hm lam.2 (by linarith) hp ?_ ?_
              · refine tsum_choose_le alg hist a _ _ _ ?_ ?_
                · have hih := ih (S.erase a).card hcard (S.erase a)
                    ((a, singleEdgeWeight diagEdge (lam * (m : ℝ≥0)), none) :: hist)
                    (hfree_none a _) rfl
                  simp only [hnotboth', hone', hcard_er, ↓reduceIte] at hih
                  exact le_trans hih (ENNReal.ofReal_le_ofReal
                    (le_add_of_nonneg_left (mul_nonneg lam.2 (Nat.cast_nonneg m))))
                · intro e _
                  by_cases hed : e = diagEdge
                  · subst hed
                    rw [hdiag_zero, add_zero, singleEdgeWeight_self, ← ENNReal.ofReal_coe_nnreal]
                    simp only [NNReal.coe_mul, NNReal.coe_natCast]
                    exact ENNReal.ofReal_le_ofReal
                      (le_add_of_nonneg_right (rpV1_nonneg (NNReal.coe_nonneg lam) u'))
                  · rw [singleEdgeWeight_of_ne _ hed]
                    have hrem := psAuctionDist_online_used_le (lam := lam) hm alg (S.erase a)
                      ((a, singleEdgeWeight diagEdge (lam * (m : ℝ≥0)), some e) :: hist)
                      (vertUsed_after_some hist a _ e)
                    simp only [hnotboth', hone', ↓reduceIte] at hrem
                    calc
                      _ ≤ (0 : ℝ≥0∞) + ENNReal.ofReal (1 / 2) := by
                        simp only [ENNReal.coe_zero, zero_add]; exact hrem
                      _ = ENNReal.ofReal (1 / 2) := zero_add _
                      _ ≤ _ := ENNReal.ofReal_le_ofReal
                          (by linarith [mul_nonneg lam.2 (Nat.cast_nonneg m)])
              · refine tsum_choose_le alg hist a 0 _ _ ?_ ?_
                · have hih := ih (S.erase a).card hcard (S.erase a)
                    ((a, 0, none) :: hist) (hfree_none a 0) rfl
                  simp only [hnotboth', hone', hcard_er, ↓reduceIte] at hih
                  exact hih
                · intro e _
                  have hrem := psAuctionDist_online_used_le (lam := lam) hm alg (S.erase a)
                    ((a, 0, some e) :: hist) (vertUsed_after_some hist a 0 e)
                  simp only [hnotboth', hone', ↓reduceIte] at hrem
                  calc
                    _ ≤ (0 : ℝ≥0∞) + ENNReal.ofReal (1 / 2) := by
                      simp only [Pi.zero_apply, ENNReal.coe_zero, zero_add]; exact hrem
                    _ = ENNReal.ofReal (1 / 2) := zero_add _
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
              (∑' w, psAuctionDist m hm lam a w *
                ∑' c, alg.choose hist a w c *
                  (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psAuctionDist m hm lam) alg (S.erase a)
                      ((a, w, c) :: hist))) ≤
              ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV0 m (lam : ℝ) k) := by
            intro a ha
            have ha0 : a ≠ 0 := fun h ↦ h0not (h ▸ ha)
            have ha1 : a ≠ 1 := fun h ↦ h1not (h ▸ ha)
            have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
            have h0n' : (0 : Fin (m + 2)) ∉ S.erase a := fun h ↦ h0not (Finset.mem_of_mem_erase h)
            have h1n' : (1 : Fin (m + 2)) ∉ S.erase a := fun h ↦ h1not (Finset.mem_of_mem_erase h)
            have hcard_er : (S.erase a).card = k := by
              rw [Finset.card_erase_of_mem ha, hk]; omega
            have hda : psAuctionDist m hm lam a =
                twoPointPMF ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) hp
                  (singleEdgeWeight diagEdge (lam * (m : ℝ≥0))) 0 := by
              simp [psAuctionDist, ha0, ha1]
            rw [hda, tsum_twoPointPMF_mul]
            refine unlikely_step_bound hm lam.2 (rpV0_nonneg lam.2 k) hp ?_ ?_
            · refine tsum_choose_le alg hist a _ _ _ ?_ ?_
              · have hih := ih (S.erase a).card hcard (S.erase a)
                  ((a, singleEdgeWeight diagEdge (lam * (m : ℝ≥0)), none) :: hist)
                  (hfree_none a _) rfl
                simp only [h0n', h1n', and_false, or_self, hcard_er, ↓reduceIte] at hih
                exact le_trans hih (ENNReal.ofReal_le_ofReal
                  (le_add_of_nonneg_left (mul_nonneg lam.2 (Nat.cast_nonneg m))))
              · intro e _
                have hrem := psAuctionDist_online_used_le (lam := lam) hm alg (S.erase a)
                  ((a, singleEdgeWeight diagEdge (lam * (m : ℝ≥0)), some e) :: hist)
                  (vertUsed_after_some hist a _ e)
                simp only [h0n', h1n', and_false, or_self, ↓reduceIte, nonpos_iff_eq_zero] at hrem
                rw [hrem, add_zero]
                by_cases hed : e = diagEdge
                · subst hed
                  rw [singleEdgeWeight_self, ← ENNReal.ofReal_coe_nnreal]
                  simp only [NNReal.coe_mul, NNReal.coe_natCast]
                  exact ENNReal.ofReal_le_ofReal
                    (le_add_of_nonneg_right (rpV0_nonneg (NNReal.coe_nonneg lam) k))
                · rw [singleEdgeWeight_of_ne _ hed]; simp
            · refine tsum_choose_le alg hist a 0 _ _ ?_ ?_
              · have hih := ih (S.erase a).card hcard (S.erase a)
                  ((a, 0, none) :: hist) (hfree_none a 0) rfl
                simp only [h0n', h1n', and_false, or_self, hcard_er, ↓reduceIte] at hih
                exact hih
              · intro e _
                have hrem := psAuctionDist_online_used_le (lam := lam) hm alg (S.erase a)
                  ((a, 0, some e) :: hist) (vertUsed_after_some hist a 0 e)
                simp only [h0n', h1n', and_false, or_self, ↓reduceIte, nonpos_iff_eq_zero] at hrem
                simp [hrem]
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

/-- Exact expected offline optimal weight for the Theorem 2(b) instance when `λ m ≥ 2`. -/
theorem expectedOpt_psAuction_eq {m : ℕ} (hm : 2 ≤ m) {lam : ℝ≥0} (hlam : 1 ≤ lam) :
    expectedOpt diamondGraph (psAuctionDist m (by omega) lam) =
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
    if a = 0 then bernoulliPMF (1 / 2) (by norm_num)
    else if a = 1 then bernoulliPMF (1 / 2) (by norm_num)
    else bernoulliPMF p hp
  let f : Fin (m + 2) → Bool → WeightFn diamondGraph := fun a b ↦
    if a = 0 then (if b then twoCycleWeight 0 1 else twoCycleWeight 2 3)
    else if a = 1 then (if b then twoCycleWeight 1 2 else twoCycleWeight 3 0)
    else (if b then singleEdgeWeight diagEdge (lam * (m : ℝ≥0)) else 0)
  have hdist : psAuctionDist m hm1 lam = fun a ↦ (ν a).map (f a) := by
    funext a
    by_cases ha0 : a = 0
    · subst ha0
      dsimp only [psAuctionDist, psAuctionL, ν, f]; simp only [↓reduceIte]; rw [twoPointPMF_eq]
    · by_cases ha1 : a = 1
      · subst ha1
        dsimp only [psAuctionDist, psAuctionR, ν, f]
        simp only [h01.symm, ↓reduceIte]; rw [twoPointPMF_eq]
      · dsimp only [psAuctionDist, ν, f]; simp only [ha0, ha1, ↓reduceIte]; rw [twoPointPMF_eq]
  rw [hdist, expectedOpt_map, tsum_fintype]
  have hlm_ge2 : (2 : ℝ≥0) ≤ lam * (m : ℝ≥0) := by
    have hm2 : (2 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
    calc (2 : ℝ≥0) = 1 * 2 := by ring
      _ ≤ lam * (m : ℝ≥0) := mul_le_mul' hlam hm2
  -- Biject `Fin (m + 2) → Bool` with `Bool × Bool × (Fin m → Bool)`.
  let eqv : (Bool × Bool × (Fin m → Bool)) ≃ (Fin (m + 2) → Bool) :=
    { toFun := fun t a ↦
        if h0 : a = 0 then t.1 else if h1 : a = 1 then t.2.1 else t.2.2 ⟨a.val - 2, by
          have : a.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have : a.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
          omega⟩
      invFun := fun z ↦ (z 0, z 1, fun i ↦ z ⟨i.val + 2, by omega⟩)
      left_inv := fun ⟨b0, b1, z⟩ ↦ by
        refine Prod.ext (by simp) (Prod.ext (by simp [h01.symm]) ?_)
        funext i
        have hi0 : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hi1 : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ≠ 1 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hi0, hi1]
      right_inv := fun z ↦ by
        funext a
        by_cases ha0 : a = 0
        · simp [ha0]
        · by_cases ha1 : a = 1
          · subst ha1; simp [h01.symm]
          · simp only [ha0, ha1, ↓reduceDIte]
            congr 1; ext; dsimp only
            have h0 : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
            have h1 : a.val ≠ 1 := fun h ↦ ha1 (Fin.ext h)
            omega }
  rw [← Fintype.sum_equiv eqv
    (fun t ↦ jointDist ν (eqv t) * (optValue diamondGraph (fun a ↦ f a (eqv t a)) : ℝ≥0∞))
    (fun z ↦ jointDist ν z * (optValue diamondGraph (fun a ↦ f a (z a)) : ℝ≥0∞))
    (fun _ ↦ rfl)]
  have hopt : ∀ (b0 b1 : Bool) (z : Fin m → Bool),
      optValue diamondGraph (fun a ↦ f a (eqv (b0, b1, z) a)) =
        if z = (fun _ ↦ false) then 2 else lam * (m : ℝ≥0) := by
    intro b0 b1 z
    refine optValue_eq_of_exists _ ?_ ?_
    · intro M hM
      by_cases hdiag : ∃ a, M a = some diagEdge
      · rcases hdiag with ⟨a, ha⟩
        have hother : ∀ b, b ≠ a → M b = none := by
          intro b hba
          cases hMb : M b with
          | none => rfl
          | some e => exact (not_edgesDisjoint_diagEdge e (hM a b hba.symm diagEdge e ha hMb)).elim
        have hsumM : allocationWeight (fun x ↦ f x (eqv (b0, b1, z) x)) M =
            f a (eqv (b0, b1, z) a) diagEdge := by
          rw [allocationWeight_eq_sum]
          rw [Finset.sum_eq_single a]
          · simp [ha]
          · intro b _ hba; simp [hother b hba]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsumM]
        by_cases ha0 : a = 0
        · simp only [f, ha0, ↓reduceIte]
          cases eqv (b0, b1, z) 0 <;> simp [twoCycleWeight, show diagEdge ≠ cycleEdge 0 by decide,
            show diagEdge ≠ cycleEdge 1 by decide, show diagEdge ≠ cycleEdge 2 by decide,
            show diagEdge ≠ cycleEdge 3 by decide]
        · by_cases ha1 : a = 1
          · subst ha1
            simp only [f, h01.symm, ↓reduceIte]
            cases eqv (b0, b1, z) 1 <;> simp [twoCycleWeight, show diagEdge ≠ cycleEdge 0 by decide,
              show diagEdge ≠ cycleEdge 1 by decide, show diagEdge ≠ cycleEdge 2 by decide,
              show diagEdge ≠ cycleEdge 3 by decide]
          · simp only [f, ha0, ha1, ↓reduceIte]
            let idx : Fin m := ⟨a.val - 2, by
              have : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
              have : a.val ≠ 1 := fun h ↦ ha1 (Fin.ext h)
              omega⟩
            have hev : eqv (b0, b1, z) a = z idx := by
              simp [eqv, ha0, ha1, idx]
            rw [hev]
            by_cases hza : z idx = true
            · have hne : z ≠ (fun _ ↦ false) := fun h ↦ by simp [h] at hza
              simp [hza, hne]
            · simp [hza]
      · push Not at hdiag
        have hterm_le : ∀ a : Fin (m + 2),
            (M a).elim 0 (f a (eqv (b0, b1, z) a)) ≤ if a = 0 ∨ a = 1 then 1 else 0 := by
          intro a
          cases hMa : M a with
          | none => simp
          | some e =>
            simp only [Option.elim_some]
            by_cases ha0 : a = 0
            · subst ha0; simp only [true_or, ↓reduceIte, f]
              cases eqv (b0, b1, z) 0 <;> simp [twoCycleWeight] <;> split_ifs <;> simp
            · by_cases ha1 : a = 1
              · subst ha1; simp only [or_true, ↓reduceIte, f, h01.symm]
                cases eqv (b0, b1, z) 1 <;> simp [twoCycleWeight] <;> split_ifs <;> simp
              · simp only [ha0, ha1, or_self, ↓reduceIte, f]
                have hne_d : e ≠ diagEdge := fun h ↦ hdiag a (by rw [hMa, h])
                split_ifs
                · rw [singleEdgeWeight_of_ne _ hne_d]
                · rfl
        have hsum_le2 : allocationWeight (fun x ↦ f x (eqv (b0, b1, z) x)) M ≤ 2 := by
          calc
            _ ≤ ∑ a : Fin (m + 2), if a = 0 ∨ a = 1 then (1 : ℝ≥0) else 0 :=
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
      · -- For all 4 realizations of `(b0, b1)`, `L` and `R` share a weight-2 matching.
        have hpair : ∀ (i₀ i₁ : Fin 4), i₁ = i₀ + 2 →
            f 0 b0 (cycleEdge i₀) = 1 → f 1 b1 (cycleEdge i₁) = 1 →
            ∃ M, IsFeasibleAllocation diamondGraph M ∧
              allocationWeight (fun x ↦ f x (eqv (b0, b1, z) x)) M =
                if z = (fun _ ↦ false) then 2 else lam * (m : ℝ≥0) := by
          intro i₀ i₁ hdisj hw0 hw1
          refine ⟨fun a ↦ if a = 0 then some (cycleEdge i₀)
            else if a = 1 then some (cycleEdge i₁) else none, ?_, ?_⟩
          · intro a₁ a₂ hne e₁ e₂ h₁ h₂
            dsimp only at h₁ h₂
            by_cases h10 : a₁ = 0
            · rw [h10] at h₁ hne; simp only [↓reduceIte, Option.some.injEq] at h₁; subst h₁
              by_cases h21 : a₂ = 1
              · rw [h21] at h₂; simp only [h01.symm, ↓reduceIte, Option.some.injEq] at h₂; subst h₂
                exact (edgesDisjoint_cycleEdge_iff i₀ i₁).mpr hdisj
              · simp [hne.symm, h21] at h₂
            · by_cases h11 : a₁ = 1
              · rw [h11] at h₁ hne; simp only [h01.symm, ↓reduceIte,
                Option.some.injEq] at h₁; subst h₁
                by_cases h20 : a₂ = 0
                · rw [h20] at h₂; simp only [↓reduceIte, Option.some.injEq] at h₂; subst h₂
                  exact edgesDisjoint_symm ((edgesDisjoint_cycleEdge_iff i₀ i₁).mpr hdisj)
                · simp [h20, hne.symm] at h₂
              · simp [h10, h11] at h₁
          · simp only [hz, ↓reduceIte, allocationWeight_eq_sum]
            rw [Finset.sum_eq_add (0 : Fin (m + 2)) 1 h01]
            · have hev0 : eqv (b0, b1, fun _ ↦ false) 0 = b0 := by simp [eqv]
              have hev1 : eqv (b0, b1, fun _ ↦ false) 1 = b1 := by simp [eqv, h01.symm]
              simp only [↓reduceIte, h01.symm, Option.elim_some, hev0, hev1, hw0, hw1]
              norm_num
            · intro b _ ⟨hb0, hb1⟩; simp [hb0, hb1]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
        cases b0 <;> cases b1
        · exact hpair 2 0 rfl (by simp [f, twoCycleWeight]) (by simp [f, h01.symm, twoCycleWeight])
        · exact hpair 3 1 rfl (by simp [f, twoCycleWeight]) (by simp [f, h01.symm, twoCycleWeight])
        · exact hpair 1 3 rfl (by simp [f, twoCycleWeight]) (by simp [f, h01.symm, twoCycleWeight])
        · exact hpair 0 2 rfl (by simp [f, twoCycleWeight]) (by simp [f, h01.symm, twoCycleWeight])
      · have hex : ∃ j : Fin m, z j = true := by
          by_contra hall; push Not at hall
          apply hz; funext j; exact Bool.eq_false_iff.mpr (hall j)
        rcases hex with ⟨j, hj⟩
        let aStar : Fin (m + 2) := ⟨j.val + 2, by omega⟩
        have ha0 : aStar ≠ 0 := by intro h; have := congrArg Fin.val h; simp [aStar] at this
        have ha1 : aStar ≠ 1 := by intro h; have := congrArg Fin.val h; simp [aStar] at this
        refine ⟨fun a ↦ if a = aStar then some diagEdge else none, ?_, ?_⟩
        · intro a₁ a₂ hne e₁ e₂ h₁ h₂
          dsimp only at h₁ h₂
          by_cases h1 : a₁ = aStar <;> by_cases h2 : a₂ = aStar
          · exact (hne (h1.trans h2.symm)).elim
          · simp [h2] at h₂
          · simp [h1] at h₁
          · simp [h1] at h₁
        · simp only [hz, ↓reduceIte, allocationWeight_eq_sum]
          rw [Finset.sum_eq_single aStar]
          · have hev : eqv (b0, b1, z) aStar = z j := by
              simp [eqv, ha0, ha1, aStar]
            simp [f, ha0, ha1, hev, hj]
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (b0 b1 : Bool) (z : Fin m → Bool),
      jointDist ν (eqv (b0, b1, z)) *
        (optValue diamondGraph (fun a ↦ f a (eqv (b0, b1, z) a)) : ℝ≥0∞) =
      bernoulliPMF (1 / 2) (by norm_num) b0 * bernoulliPMF (1 / 2) (by norm_num) b1 *
        (jointDist (fun _ : Fin m ↦ bernoulliPMF p hp) z *
          (if z = (fun _ ↦ false) then (2 : ℝ≥0∞) else ((lam * (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞))) := by
    intro b0 b1 z
    rw [hopt b0 b1 z, ← mul_assoc]
    congr 1
    · rw [jointDist_apply, jointDist_apply]
      have hprod : (∏ a : Fin (m + 2), ν a (eqv (b0, b1, z) a)) =
          ν 0 (eqv (b0, b1, z) 0) * ν 1 (eqv (b0, b1, z) 1) *
            ∏ i : Fin m, ν ⟨i.val + 2, by omega⟩ (eqv (b0, b1, z) ⟨i.val + 2, by omega⟩) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
        rfl
      rw [hprod]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · simp [ν, eqv]
      · simp [ν, h01.symm, eqv]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi0 : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hi1 : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ≠ 1 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hev : eqv (b0, b1, z) ⟨i.val + 2, by omega⟩ = z i := by
          simp [eqv, hi0, hi1]
        simp [ν, hi0, hi1, hev]
    · split_ifs <;> simp
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_jointDist_bernoulli_ite m p hp]
  set S : ℝ≥0∞ := ((1 - p : ℝ≥0) : ℝ≥0∞) ^ m * 2 +
    ENNReal.ofReal (1 - ((1 - p : ℝ≥0) : ℝ) ^ m) * ((lam * (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞)
  have hsum_half : (∑ b : Bool, bernoulliPMF (1 / 2) (by norm_num) b) = 1 := by
    have h := PMF.tsum_coe (bernoulliPMF (1 / 2) (by norm_num))
    rwa [tsum_fintype] at h
  have hcollapse :
      (∑ b0 : Bool, ∑ b1 : Bool,
        bernoulliPMF (1 / 2) (by norm_num) b0 * bernoulliPMF (1 / 2) (by norm_num) b1 * S) = S := by
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum, hsum_half, mul_one]
    rw [hsum_half, one_mul]
  rw [hcollapse]
  dsimp only [S]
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

/-- The exact parametric competitiveness ratio `(6 λ³ + 6 λ - 1) / (6 λ² (λ + 2))` from
Section 5 (`main.tex:602`) for prophet-secretary 2-bounded auctions. -/
@[expose] noncomputable def psAuctionRatio (lam : ℝ) : ℝ :=
  (6 * lam ^ 3 + 6 * lam - 1) / (6 * lam ^ 2 * (lam + 2))

/-- **Theorem 2(b) (parametric)**: for every `λ ≥ 1` and every `γ > psAuctionRatio λ`, there
exists a finite 2-bounded auction instance on `diamondGraph` on which no online algorithm achieves
random-order competitive ratio `γ`. -/
theorem theorem_2b_prophet_secretary_auction_parametric {lam : ℝ} (hlam : 1 ≤ lam)
    {γ : ℝ} (hγ : psAuctionRatio lam < γ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (lamNN : ℝ≥0),
      0 < expectedOpt diamondGraph (psAuctionDist m hm lamNN) ∧
      expectedOpt diamondGraph (psAuctionDist m hm lamNN) ≠ ⊤ ∧
      ∀ alg : OnlineAlgorithm diamondGraph (Fin (m + 2)),
        expectedWeightRandomOrder (psAuctionDist m hm lamNN) alg <
          ENNReal.ofReal γ * expectedOpt diamondGraph (psAuctionDist m hm lamNN) := by
  have hlam0 : 0 < lam := by linarith
  have hF1 : rpF2Auction lam 1 = (6 * lam ^ 3 + 6 * lam - 1) / (6 * lam ^ 2) := by
    rw [rpF2Auction_of_ge hlam0 ((div_le_one hlam0).mpr hlam)]
    field_simp [ne_of_gt hlam0]
  have hratio : psAuctionRatio lam = rpF2Auction lam 1 / (lam + 2) := by
    rw [hF1, psAuctionRatio]
    field_simp [ne_of_gt hlam0, show lam + 2 ≠ 0 by linarith]
  have hF1_pos : 0 < rpF2Auction lam 1 := by
    rw [hF1]
    exact div_pos (by nlinarith [sq_nonneg lam]) (by positivity)
  have hγpos : 0 < γ := lt_trans (by rw [hratio]; exact div_pos hF1_pos (by linarith)) hγ
  have hgap : 0 < γ * (lam + 2) - rpF2Auction lam 1 := by
    rw [hratio] at hγ
    have := (div_lt_iff₀ (by linarith)).mp hγ
    linarith
  let C : ℝ := 2 * (7 * lam + 1 / lam + 5 / 2) + γ * (lam + 2)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (γ * (lam + 2) - rpF2Auction lam 1))
  let m : ℕ := max 2 N
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let lamNN : ℝ≥0 := ⟨lam, by linarith⟩
  have hlamNN1 : 1 ≤ lamNN := hlam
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
  refine ⟨m, hm1, lamNN, ?_, ?_, ?_⟩
  · rw [expectedOpt_psAuction_eq hm2 hlamNN1]
    exact ENNReal.ofReal_pos.mpr hopt_pos
  · rw [expectedOpt_psAuction_eq hm2 hlamNN1]
    exact ENNReal.ofReal_ne_top
  · intro alg
    rw [expectedWeightRandomOrder_eq_uniformSub_univ, expectedOpt_psAuction_eq hm2 hlamNN1,
      ← ENNReal.ofReal_mul (le_of_lt hγpos)]
    have hsub := psAuctionDist_online_free_le (lam := lamNN) hm1 alg Finset.univ []
      (fun v ↦ not_vertUsed_nil v)
    have h0in : (0 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))) := Finset.mem_univ 0
    have h1in : (1 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))) := Finset.mem_univ 1
    have hcard : (((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1).card = m := by
      have h1in' : (1 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))).erase 0 :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), h1in⟩
      rw [Finset.card_erase_of_mem h1in', Finset.card_erase_of_mem h0in, Finset.card_univ,
        Fintype.card_fin]
      omega
    simp only [h0in, h1in, and_self, hcard, ↓reduceIte] at hsub
    refine lt_of_le_of_lt hsub ?_
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγpos hopt_pos)).mpr ?_
    have hlam_coe : (lamNN : ℝ) = lam := rfl
    rw [hlam_coe]
    have hv2 := rpV2_self_le_of_antideriv (by omega : 0 < m) hlam0 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (rpF2Auction lam) (fun _ hz ↦ rpF2Auction_nonneg (le_of_lt hlam0) hz)
      (fun a b ha hab ↦ rpF2Auction_sub_ge hlam0 ha hab)
    have hδ_le1 : 2 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]; exact_mod_cast hm2
    have hz_eq : ((m + 2 : ℕ) : ℝ) / (m : ℝ) = 1 + 2 / (m : ℝ) := by
      push_cast; field_simp [ne_of_gt hm_pos]
    have hF_shift : rpF2Auction lam (((m + 2 : ℕ) : ℝ) / (m : ℝ)) ≤
        rpF2Auction lam 1 + (2 / (m : ℝ)) * (7 * lam + 1 / lam) := by
      rw [hz_eq]
      have h2m0 : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
      have hz_ge : 1 / lam ≤ 1 + 2 / (m : ℝ) :=
        le_trans ((div_le_one hlam0).mpr hlam) (by linarith)
      rw [rpF2Auction_of_ge hlam0 hz_ge, rpF2Auction_of_ge hlam0 ((div_le_one hlam0).mpr hlam)]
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
    have htail_le : (2 * (3 / 2 : ℝ) + 2 * (m : ℝ)) / ((m : ℝ) ^ 2) ≤ 5 / (m : ℝ) := by
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hnum : 2 * (3 / 2 : ℝ) + 2 * (m : ℝ) ≤ 5 * (m : ℝ) := by linarith
      calc
        _ ≤ (5 * (m : ℝ)) / ((m : ℝ) ^ 2) := by gcongr
        _ = 5 / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
    have hm_gt : C / (γ * (lam + 2) - rpF2Auction lam 1) < (m : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_right 2 N)
    have hCm : C < (m : ℝ) * (γ * (lam + 2) - rpF2Auction lam 1) :=
      (div_lt_iff₀ hgap).mp hm_gt
    have hCdiv : C / (m : ℝ) < γ * (lam + 2) - rpF2Auction lam 1 :=
      (div_lt_iff₀' hm_pos).mpr hCm
    have hCeq : C / (m : ℝ) =
        (2 / (m : ℝ)) * (7 * lam + 1 / lam) + 5 / (m : ℝ) + γ * ((lam + 2) / (m : ℝ)) := by
      dsimp only [C]; ring
    nlinarith

/-- Concrete rational evaluation showing `psAuctionRatio (137 / 100) < 0.596774` strictly. -/
theorem psAuctionRatio_witness_lt :
    psAuctionRatio (137 / 100) < (596774 : ℝ) / 1000000 := by
  unfold psAuctionRatio
  norm_num

/-- **Theorem 2(b)** (`thm:upper-bounds-matching`, part (b)):
No online algorithm for the 2-bounded auction problem in the prophet-secretary model achieves a
competitive ratio `≥ 0.596774` (and in particular, none strictly larger than `0.596774`). -/
theorem theorem_2b_prophet_secretary_auction_upper_bound {γ : ℝ}
    (hγ : (596774 : ℝ) / 1000000 ≤ γ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (lamNN : ℝ≥0),
      0 < expectedOpt diamondGraph (psAuctionDist m hm lamNN) ∧
      expectedOpt diamondGraph (psAuctionDist m hm lamNN) ≠ ⊤ ∧
      ∀ alg : OnlineAlgorithm diamondGraph (Fin (m + 2)),
        expectedWeightRandomOrder (psAuctionDist m hm lamNN) alg <
          ENNReal.ofReal γ * expectedOpt diamondGraph (psAuctionDist m hm lamNN) :=
  theorem_2b_prophet_secretary_auction_parametric (by norm_num : (1 : ℝ) ≤ 137 / 100)
    (lt_of_lt_of_le psAuctionRatio_witness_lt hγ)

end Papers.arxiv_2410_12756

end
