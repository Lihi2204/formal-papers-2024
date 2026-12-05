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

public import Papers.arxiv_2410_12756.Defs
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adversarial-Order 2-Bounded Auction Upper Bound (Section 3, Theorem 1(a))

This module formalizes the `4 / 11` upper bound in Section 3 (`sec:2bca-adversarial`) and
Theorem 1(a) (`thm:upper-bounds-matching-adversarial`, `\ref{ub-matching-a}`) of José Soto and
Victor Verdugo, *Prophet Upper Bounds for Online Matching and Auctions* (`arXiv:2410.12756`).

## Main definitions

- `diamondGraph`, `diagEdge`, `cycleEdge`: the 4-cycle with diagonal `{a, c}`.
- `advAuctionDist`: the 3-agent weight distribution parameterized by `ε ∈ (0, 1]`.

## Main results

- `expectedWeightOrder_advAuction_le`: every online algorithm collects expected weight at most `4`.
- `expectedOpt_advAuction_eq`: `E[OPT] = 4 + 7 (1 - ε) = 11 - 7 ε` for `0 < ε ≤ 4 / 7`.
- `theorem_1a_adversarial_auction_upper_bound`: no online algorithm for 2-bounded auctions in the
  prophet model achieves a competitive ratio strictly larger than `4 / 11`.
-/

public section

namespace Papers.arxiv_2410_12756

open scoped NNReal ENNReal

/-- The 4-cycle `{0,1,2,3}` (`a,b,c,d`) with diagonal `{0,2}` (`{a,c}`) from Section 3. -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ (u = 1 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelDiamondGraph : DecidableRel diamondGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ (u = 1 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 1)))

/-- The diagonal edge `{a, c} = {0, 2}` of `diamondGraph`. -/
@[expose] def diagEdge : diamondGraph.edgeSet :=
  ⟨s(0, 2), by decide⟩

/-- The four 4-cycle edges of `diamondGraph`: `0 ↦ {a,b}`, `1 ↦ {b,c}`, `2 ↦ {c,d}`,
`3 ↦ {d,a}`. -/
@[expose] def cycleEdge : Fin 4 → diamondGraph.edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(1, 2), by decide⟩
  | 2 => ⟨s(2, 3), by decide⟩
  | 3 => ⟨s(3, 0), by decide⟩

/-- Every edge of `diamondGraph` is either `diagEdge` or `cycleEdge i` for some `i : Fin 4`. -/
theorem diamondGraph_edge_cases (e : diamondGraph.edgeSet) :
    e = diagEdge ∨ ∃ i : Fin 4, e = cycleEdge i := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v
    all_goals first
      | (exfalso; revert hs; decide)
      | (left; apply Subtype.ext; change s(_, _) = s(0, 2); decide)
      | (right; exact ⟨0, Subtype.ext (by change s(_, _) = s(0, 1); decide)⟩)
      | (right; exact ⟨1, Subtype.ext (by change s(_, _) = s(1, 2); decide)⟩)
      | (right; exact ⟨2, Subtype.ext (by change s(_, _) = s(2, 3); decide)⟩)
      | (right; exact ⟨3, Subtype.ext (by change s(_, _) = s(3, 0); decide)⟩)

/-- Every edge of `diamondGraph` shares a vertex with `diagEdge`. -/
theorem not_edgesDisjoint_diagEdge (e : diamondGraph.edgeSet) :
    ¬ EdgesDisjoint diagEdge e := by
  rcases diamondGraph_edge_cases e with rfl | ⟨i, rfl⟩
  · decide
  · fin_cases i <;> decide

/-- Two 4-cycle edges are vertex-disjoint iff they are opposite (`j = i + 2`). -/
theorem edgesDisjoint_cycleEdge_iff (i j : Fin 4) :
    EdgesDisjoint (cycleEdge i) (cycleEdge j) ↔ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Agent 1's deterministic weight function: weight `3` on the 4-cycle, `0` on the diagonal. -/
@[expose] def advW1 : WeightFn diamondGraph :=
  fun e ↦ if e = diagEdge then 0 else 3

/-- Agent 2's weight function when cycle edge `i` is selected: weight `4` on `cycleEdge i`. -/
@[expose] def advW2 (i : Fin 4) : WeightFn diamondGraph :=
  fun e ↦ if e = cycleEdge i then 4 else 0

/-- Agent 3's active weight function: weight `4 / ε` on the diagonal `diagEdge`. -/
@[expose] noncomputable def advW3 (ε : ℝ≥0) : WeightFn diamondGraph :=
  fun e ↦ if e = diagEdge then 4 / ε else 0

/-- Agent weight distributions for the 3-agent Theorem 1(a) instance with parameter `ε ∈ (0, 1]`. -/
noncomputable def advAuctionDist (ε : ℝ≥0) (hε : ε ≤ 1) :
    Fin 3 → PMF (WeightFn diamondGraph)
  | 0 => PMF.pure advW1
  | 1 => (Cslib.Probability.PMF.uniformOfFintype (Fin 4)).map advW2
  | 2 => twoPointPMF ε hε (advW3 ε) 0

private theorem expectedWeightFrom_adv_step2_avail {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (alg : OnlineAlgorithm diamondGraph (Fin 3)) (hist : History diamondGraph (Fin 3)) :
    expectedWeightFrom (advAuctionDist ε hε1) alg [2] hist ≤ 4 := by
  rw [expectedWeightFrom_cons]
  simp only [advAuctionDist, expectedWeightFrom_nil, add_zero]
  rw [tsum_twoPointPMF_mul]
  have hzero :
      (∑' c : Option diamondGraph.edgeSet,
        alg.choose hist 2 0 c * ((c.elim (0 : ℝ≥0) 0 : ℝ≥0) : ℝ≥0∞)) ≤ 0 := by
    have h0 := tsum_choose_le alg hist 2 0 (fun _ ↦ 0) 0 le_rfl (fun _ _ ↦ by simp)
    simp only [add_zero] at h0
    exact h0
  have hact :
      (∑' c : Option diamondGraph.edgeSet,
        alg.choose hist 2 (advW3 ε) c *
          ((c.elim (0 : ℝ≥0) (advW3 ε) : ℝ≥0) : ℝ≥0∞)) ≤ ((4 / ε : ℝ≥0) : ℝ≥0∞) := by
    have h1 := tsum_choose_le alg hist 2 (advW3 ε) (fun _ ↦ 0) ((4 / ε : ℝ≥0) : ℝ≥0∞)
      (by simp) (fun e _ ↦ by
        simp only [advW3, add_zero]
        split_ifs <;> simp)
    simp only [add_zero] at h1
    exact h1
  calc
    (ε : ℝ≥0∞) * (∑' c, alg.choose hist 2 (advW3 ε) c *
        ((c.elim (0 : ℝ≥0) (advW3 ε) : ℝ≥0) : ℝ≥0∞)) +
      ((1 - ε : ℝ≥0) : ℝ≥0∞) * (∑' c, alg.choose hist 2 0 c *
        ((c.elim (0 : ℝ≥0) 0 : ℝ≥0) : ℝ≥0∞))
        ≤ (ε : ℝ≥0∞) * ((4 / ε : ℝ≥0) : ℝ≥0∞) + ((1 - ε : ℝ≥0) : ℝ≥0∞) * 0 := by gcongr
    _ = 4 := by
      rw [mul_zero, add_zero, ← ENNReal.coe_mul, mul_div_cancel₀ (4 : ℝ≥0) (ne_of_gt hε0)]
      norm_num

private theorem expectedWeightFrom_adv_step2_not_avail {ε : ℝ≥0} (hε1 : ε ≤ 1)
    (alg : OnlineAlgorithm diamondGraph (Fin 3)) (hist : History diamondGraph (Fin 3))
    (hnav : ¬ EdgeAvailable hist diagEdge) :
    expectedWeightFrom (advAuctionDist ε hε1) alg [2] hist ≤ 0 := by
  rw [expectedWeightFrom_cons]
  simp only [advAuctionDist, expectedWeightFrom_nil, add_zero]
  rw [tsum_twoPointPMF_mul]
  have hzero :
      (∑' c : Option diamondGraph.edgeSet,
        alg.choose hist 2 0 c * ((c.elim (0 : ℝ≥0) 0 : ℝ≥0) : ℝ≥0∞)) ≤ 0 := by
    have h0 := tsum_choose_le alg hist 2 0 (fun _ ↦ 0) 0 le_rfl (fun _ _ ↦ by simp)
    simp only [add_zero] at h0
    exact h0
  have hact :
      (∑' c : Option diamondGraph.edgeSet,
        alg.choose hist 2 (advW3 ε) c *
          ((c.elim (0 : ℝ≥0) (advW3 ε) : ℝ≥0) : ℝ≥0∞)) ≤ 0 := by
    have h1 := tsum_choose_le alg hist 2 (advW3 ε) (fun _ ↦ 0) 0 le_rfl (fun e he ↦ by
      simp only [advW3, add_zero]
      have hne : e ≠ diagEdge := fun heq ↦ hnav (heq ▸ he)
      simp [hne])
    simp only [add_zero] at h1
    exact h1
  calc
    (ε : ℝ≥0∞) * (∑' c, alg.choose hist 2 (advW3 ε) c *
        ((c.elim (0 : ℝ≥0) (advW3 ε) : ℝ≥0) : ℝ≥0∞)) +
      ((1 - ε : ℝ≥0) : ℝ≥0∞) * (∑' c, alg.choose hist 2 0 c *
        ((c.elim (0 : ℝ≥0) 0 : ℝ≥0) : ℝ≥0∞))
        ≤ (ε : ℝ≥0∞) * 0 + ((1 - ε : ℝ≥0) : ℝ≥0∞) * 0 := by gcongr
    _ = 0 := by simp

private theorem not_edgeAvailable_cons_some_diagEdge {a : Fin 3} {w : WeightFn diamondGraph}
    {e : diamondGraph.edgeSet} {hist : History diamondGraph (Fin 3)} :
    ¬ EdgeAvailable ((a, w, some e) :: hist) diagEdge := by
  intro hav
  exact not_edgesDisjoint_diagEdge e
    (((edgeAvailable_cons a w (some e) hist diagEdge).mp hav).1 e rfl)

private theorem expectedWeightFrom_adv_step1_none {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (alg : OnlineAlgorithm diamondGraph (Fin 3)) (hist : History diamondGraph (Fin 3)) :
    expectedWeightFrom (advAuctionDist ε hε1) alg [1, 2] hist ≤ 4 := by
  rw [expectedWeightFrom_cons]
  simp only [advAuctionDist]
  rw [Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  calc
    (∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i *
        ∑' c, alg.choose hist 1 (advW2 i) c *
          (((c.elim (0 : ℝ≥0) (advW2 i) : ℝ≥0) : ℝ≥0∞) +
            expectedWeightFrom (advAuctionDist ε hε1) alg [2] ((1, advW2 i, c) :: hist)))
        ≤ ∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i * (4 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          gcongr
          refine tsum_choose_le alg hist 1 (advW2 i) _ 4 ?_ ?_
          · exact expectedWeightFrom_adv_step2_avail hε0 hε1 alg ((1, advW2 i, none) :: hist)
          · intro e _
            have h2 := expectedWeightFrom_adv_step2_not_avail hε1 alg
              ((1, advW2 i, some e) :: hist) not_edgeAvailable_cons_some_diagEdge
            have hw : ((advW2 i e : ℝ≥0) : ℝ≥0∞) ≤ 4 := by
              simp only [advW2]
              split_ifs <;> simp
            exact le_trans (add_le_add hw h2) (by simp)
    _ = 4 := by
      have hsum : (∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i) = 1 := by
        have h := PMF.tsum_coe (Cslib.Probability.PMF.uniformOfFintype (Fin 4))
        rwa [tsum_fintype] at h
      rw [← Finset.sum_mul, hsum, one_mul]

private theorem expectedWeightFrom_adv_step1_cycle {ε : ℝ≥0} (hε1 : ε ≤ 1)
    (alg : OnlineAlgorithm diamondGraph (Fin 3)) (hist : History diamondGraph (Fin 3))
    (j : Fin 4) (hnav : ¬ EdgeAvailable hist diagEdge)
    (honly : ∀ e, EdgeAvailable hist e → e = cycleEdge (j + 2)) :
    expectedWeightFrom (advAuctionDist ε hε1) alg [1, 2] hist ≤ 1 := by
  rw [expectedWeightFrom_cons]
  simp only [advAuctionDist]
  rw [Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  have hstep2_zero : ∀ w c,
      expectedWeightFrom (advAuctionDist ε hε1) alg [2] ((1, w, c) :: hist) ≤ 0 := by
    intro w c
    refine expectedWeightFrom_adv_step2_not_avail hε1 alg ((1, w, c) :: hist) ?_
    exact fun h ↦ hnav ((edgeAvailable_cons 1 w c hist diagEdge).mp h).2
  calc
    (∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i *
        ∑' c, alg.choose hist 1 (advW2 i) c *
          (((c.elim (0 : ℝ≥0) (advW2 i) : ℝ≥0) : ℝ≥0∞) +
            expectedWeightFrom (advAuctionDist ε hε1) alg [2] ((1, advW2 i, c) :: hist)))
        ≤ ∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i *
            (if i = j + 2 then (4 : ℝ≥0∞) else 0) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          gcongr
          refine tsum_choose_le alg hist 1 (advW2 i) _ (if i = j + 2 then 4 else 0) ?_ ?_
          · exact le_trans (hstep2_zero (advW2 i) none) bot_le
          · intro e he
            have heq := honly e he
            subst heq
            have h2 := hstep2_zero (advW2 i) (some (cycleEdge (j + 2)))
            by_cases hi : i = j + 2
            · subst hi
              have hw : ((advW2 (j + 2) (cycleEdge (j + 2)) : ℝ≥0) : ℝ≥0∞) = 4 := by
                simp [advW2]
              simp only [↓reduceIte, hw]
              exact le_trans (add_le_add_right h2 4) (by simp)
            · have hne : cycleEdge (j + 2) ≠ cycleEdge i := by
                intro h
                exact hi (by fin_cases j <;> fin_cases i <;> simp [cycleEdge] at h ⊢)
              simp only [hi, ↓reduceIte]
              have hw : ((advW2 i (cycleEdge (j + 2)) : ℝ≥0) : ℝ≥0∞) = 0 := by
                simp [advW2, hne]
              rw [hw, zero_add]
              exact h2
    _ = 1 := by
      simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
      rw [Finset.sum_eq_single (j + 2)]
      · simp [ENNReal.inv_mul_cancel]
      · intro i _ hi
        simp [hi]
      · intro h
        exact (h (Finset.mem_univ _)).elim

private theorem expectedWeightFrom_adv_step1_diag {ε : ℝ≥0} (hε1 : ε ≤ 1)
    (alg : OnlineAlgorithm diamondGraph (Fin 3)) (hist : History diamondGraph (Fin 3))
    (hnone : ∀ e, ¬ EdgeAvailable hist e) :
    expectedWeightFrom (advAuctionDist ε hε1) alg [1, 2] hist ≤ 0 := by
  rw [expectedWeightFrom_cons]
  simp only [advAuctionDist]
  rw [Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  have hnav : ¬ EdgeAvailable hist diagEdge := hnone diagEdge
  calc
    (∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i *
        ∑' c, alg.choose hist 1 (advW2 i) c *
          (((c.elim (0 : ℝ≥0) (advW2 i) : ℝ≥0) : ℝ≥0∞) +
            expectedWeightFrom (advAuctionDist ε hε1) alg [2] ((1, advW2 i, c) :: hist)))
        ≤ ∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i * (0 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          gcongr
          refine tsum_choose_le alg hist 1 (advW2 i) _ 0 ?_ ?_
          · refine expectedWeightFrom_adv_step2_not_avail hε1 alg ((1, advW2 i, none) :: hist) ?_
            exact fun h ↦ hnav ((edgeAvailable_cons 1 (advW2 i) none hist diagEdge).mp h).2
          · intro e he
            exact (hnone e he).elim
    _ = 0 := by simp

/-- Every online algorithm achieves expected weight at most `4` on the 3-agent Theorem 1(a)
instance when agents arrive in order `[0, 1, 2]`. -/
theorem expectedWeightOrder_advAuction_le {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (alg : OnlineAlgorithm diamondGraph (Fin 3)) :
    expectedWeightOrder (advAuctionDist ε hε1) [0, 1, 2] alg ≤ 4 := by
  rw [expectedWeightOrder_eq, expectedWeightFrom_cons]
  simp only [advAuctionDist, tsum_pure_mul]
  refine tsum_choose_le alg [] 0 advW1 _ 4 ?_ ?_
  · exact expectedWeightFrom_adv_step1_none hε0 hε1 alg [(0, advW1, none)]
  · intro e _
    rcases diamondGraph_edge_cases e with rfl | ⟨j, rfl⟩
    · have hw : ((advW1 diagEdge : ℝ≥0) : ℝ≥0∞) = 0 := by simp [advW1]
      rw [hw, zero_add]
      refine le_trans (expectedWeightFrom_adv_step1_diag hε1 alg
        [(0, advW1, some diagEdge)] ?_) bot_le
      intro e' he'
      have hdisj := ((edgeAvailable_cons 0 advW1 (some diagEdge) [] e').mp he').1 diagEdge rfl
      exact not_edgesDisjoint_diagEdge e' (edgesDisjoint_symm hdisj)
    · have hne : cycleEdge j ≠ diagEdge := by
        fin_cases j <;> decide
      have hw : ((advW1 (cycleEdge j) : ℝ≥0) : ℝ≥0∞) = 3 := by
        simp [advW1, hne]
      rw [hw]
      have h1 := expectedWeightFrom_adv_step1_cycle hε1 alg
        [(0, advW1, some (cycleEdge j))] j not_edgeAvailable_cons_some_diagEdge ?_
      · exact le_trans (add_le_add_right h1 3) (by norm_num)
      · intro e' he'
        have hdisj := ((edgeAvailable_cons 0 advW1 (some (cycleEdge j)) [] e').mp he').1
          (cycleEdge j) rfl
        rcases diamondGraph_edge_cases e' with rfl | ⟨k, rfl⟩
        · exact (not_edgesDisjoint_diagEdge (cycleEdge j) hdisj).elim
        · have hk := (edgesDisjoint_cycleEdge_iff j k).mp (edgesDisjoint_symm hdisj)
          rw [hk]

private noncomputable def advProfile (ε : ℝ≥0) (i : Fin 4) (active : Bool) :
    Fin 3 → WeightFn diamondGraph
  | 0 => advW1
  | 1 => advW2 i
  | 2 => if active then advW3 ε else 0

private theorem optValue_advAuction_active {ε : ℝ≥0} (hε0 : 0 < ε) (hε7 : ε ≤ 4 / 7)
    (i : Fin 4) :
    optValue diamondGraph (advProfile ε i true) = 4 / ε := by
  have h7 : (7 : ℝ≥0) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0, ← NNReal.coe_le_coe]
    have hεr : (ε : ℝ) ≤ 4 / 7 := hε7
    push_cast
    linarith
  refine optValue_eq_of_exists (advProfile ε i true) ?_ ?_
  · intro M hM
    simp only [allocationWeight_eq_sum, Fin.sum_univ_three, advProfile, ↓reduceIte]
    have h0 : (M 0).elim 0 advW1 ≤ 3 := by
      cases M 0 with
      | none => simp
      | some e => simp only [Option.elim_some, advW1]; split_ifs <;> simp
    have h1 : (M 1).elim 0 (advW2 i) ≤ 4 := by
      cases M 1 with
      | none => simp
      | some e => simp only [Option.elim_some, advW2]; split_ifs <;> simp
    cases h2 : M 2 with
    | none =>
      simp only [Option.elim_none, add_zero]
      exact le_trans (add_le_add h0 h1) (by norm_num; exact h7)
    | some e2 =>
      by_cases he2 : e2 = diagEdge
      · subst he2
        have hM0 : M 0 = none := by
          cases h0' : M 0 with
          | none => rfl
          | some e0 =>
            exact (not_edgesDisjoint_diagEdge e0
              (hM 2 0 (by decide) diagEdge e0 h2 h0')).elim
        have hM1 : M 1 = none := by
          cases h1' : M 1 with
          | none => rfl
          | some e1 =>
            exact (not_edgesDisjoint_diagEdge e1
              (hM 2 1 (by decide) diagEdge e1 h2 h1')).elim
        simp [hM0, hM1, advW3]
      · have hw2 : advW3 ε e2 = 0 := by simp [advW3, he2]
        simp only [Option.elim_some, hw2, add_zero]
        exact le_trans (add_le_add h0 h1) (by norm_num; exact h7)
  · refine ⟨fun a ↦ if a = 2 then some diagEdge else none, ?_, ?_⟩
    · intro a₁ a₂ hne e₁ e₂ h₁ h₂
      dsimp only at h₁ h₂
      by_cases ha1 : a₁ = 2 <;> by_cases ha2 : a₂ = 2
      · exact (hne (ha1.trans ha2.symm)).elim
      · simp [ha2] at h₂
      · simp [ha1] at h₁
      · simp [ha1] at h₁
    · simp [allocationWeight_eq_sum, Fin.sum_univ_three, advProfile, advW3]

private theorem optValue_advAuction_inactive {ε : ℝ≥0} (i : Fin 4) :
    optValue diamondGraph (advProfile ε i false) = 7 := by
  refine optValue_eq_of_exists (advProfile ε i false) ?_ ?_
  · intro M _
    simp only [allocationWeight_eq_sum, Fin.sum_univ_three, advProfile, Bool.false_eq_true,
      ↓reduceIte]
    have h0 : (M 0).elim 0 advW1 ≤ 3 := by
      cases M 0 with
      | none => simp
      | some e => simp only [Option.elim_some, advW1]; split_ifs <;> simp
    have h1 : (M 1).elim 0 (advW2 i) ≤ 4 := by
      cases M 1 with
      | none => simp
      | some e => simp only [Option.elim_some, advW2]; split_ifs <;> simp
    have h2 : (M 2).elim 0 (0 : WeightFn diamondGraph) = 0 := by
      cases M 2 <;> simp
    rw [h2, add_zero]
    exact le_trans (add_le_add h0 h1) (by norm_num)
  · let M : Fin 3 → Option diamondGraph.edgeSet
      | 0 => some (cycleEdge (i + 2))
      | 1 => some (cycleEdge i)
      | 2 => none
    refine ⟨M, ?_, ?_⟩
    · intro a₁ a₂ hne e₁ e₂ h₁ h₂
      fin_cases a₁ <;> fin_cases a₂
      · exact (hne rfl).elim
      · cases h₁; cases h₂
        exact edgesDisjoint_symm ((edgesDisjoint_cycleEdge_iff i (i + 2)).mpr rfl)
      · cases h₂
      · cases h₁; cases h₂
        exact (edgesDisjoint_cycleEdge_iff i (i + 2)).mpr rfl
      · exact (hne rfl).elim
      · cases h₂
      · cases h₁
      · cases h₁
      · exact (hne rfl).elim
    · have hne : cycleEdge (i + 2) ≠ diagEdge := by fin_cases i <;> decide
      simp only [allocationWeight_eq_sum, Fin.sum_univ_three, M, advProfile, Bool.false_eq_true,
        ↓reduceIte, Option.elim_some, Option.elim_none, advW1, hne, advW2, add_zero]
      norm_num

/-- Exact expected offline optimal weight of the 3-agent Theorem 1(a) instance:
`E[OPT] = 4 + 7 * (1 - ε) = 11 - 7 ε` for all `0 < ε ≤ 4 / 7`. -/
theorem expectedOpt_advAuction_eq {ε : ℝ≥0} (hε0 : 0 < ε) (hε7 : ε ≤ 4 / 7) (hε1 : ε ≤ 1) :
    expectedOpt diamondGraph (advAuctionDist ε hε1) =
      4 + 7 * ((1 - ε : ℝ≥0) : ℝ≥0∞) := by
  let ν : Fin 3 → PMF (Fin 4 × Bool)
    | 0 => PMF.pure (0, false)
    | 1 => (Cslib.Probability.PMF.uniformOfFintype (Fin 4)).map (fun i ↦ (i, false))
    | 2 => (bernoulliPMF ε hε1).map (fun b ↦ (0, b))
  let f : Fin 3 → (Fin 4 × Bool) → WeightFn diamondGraph
    | 0, _ => advW1
    | 1, p => advW2 p.1
    | 2, p => if p.2 then advW3 ε else 0
  have hdist : advAuctionDist ε hε1 = fun a ↦ (ν a).map (f a) := by
    funext a
    fin_cases a
    · simp [advAuctionDist, ν, f]
    · simp [advAuctionDist, ν, f, PMF.map_comp, Function.comp_def]
    · simp [advAuctionDist, ν, f, twoPointPMF_eq, PMF.map_comp, Function.comp_def]
  rw [hdist, expectedOpt_map, tsum_fintype]
  let g : Fin 4 → Bool → Fin 3 → Fin 4 × Bool :=
    fun i b a ↦ match a with | 0 => (0, false) | 1 => (i, false) | 2 => (0, b)
  let emb : (Fin 4 × Bool) ↪ (Fin 3 → Fin 4 × Bool) :=
    { toFun := fun p ↦ g p.1 p.2
      inj' := by
        rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp only [g, Prod.mk.injEq] at h1 h2
        exact Prod.ext h1.1 h2.2 }
  have hzero : ∀ z : Fin 3 → Fin 4 × Bool,
      (z 0 ≠ (0, false) ∨ (z 1).2 ≠ false ∨ (z 2).1 ≠ 0) → jointDist ν z = 0 := by
    intro z hz
    rw [jointDist_apply]
    rcases hz with h0 | h1 | h2
    · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by simp [ν, h0])
    · refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3)) ?_
      simp only [ν, PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hc
      · exact (h1 (congrArg Prod.snd hc)).elim
      · rfl
    · refine Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) ?_
      simp only [ν, PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hc
      · exact (h2 (congrArg Prod.fst hc)).elim
      · rfl
  have hsum_img :
      (∑ z : Fin 3 → Fin 4 × Bool,
        jointDist ν z * (optValue diamondGraph (fun a ↦ f a (z a)) : ℝ≥0∞)) =
      ∑ p : Fin 4 × Bool,
        jointDist ν (emb p) * (optValue diamondGraph (fun a ↦ f a (emb p a)) : ℝ≥0∞) := by
    let F : (Fin 3 → Fin 4 × Bool) → ℝ≥0∞ :=
      fun z ↦ jointDist ν z * (optValue diamondGraph (fun a ↦ f a (z a)) : ℝ≥0∞)
    change ∑ z, F z = ∑ p, F (emb p)
    rw [← Finset.sum_map Finset.univ emb F]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z _ hnot
    by_cases hall : z 0 = (0, false) ∧ (z 1).2 = false ∧ (z 2).1 = 0
    · exfalso
      apply hnot
      rw [Finset.mem_map]
      refine ⟨((z 1).1, (z 2).2), Finset.mem_univ _, ?_⟩
      funext a
      fin_cases a
      · exact hall.1.symm
      · exact Prod.ext rfl hall.2.1.symm
      · exact Prod.ext hall.2.2.symm rfl
    · have hne : z 0 ≠ (0, false) ∨ (z 1).2 ≠ false ∨ (z 2).1 ≠ 0 := by tauto
      simp only [F, hzero z hne, zero_mul]
  rw [hsum_img, Fintype.sum_prod_type]
  have hterm : ∀ i : Fin 4, ∀ b : Bool,
      jointDist ν (emb (i, b)) * (optValue diamondGraph (fun a ↦ f a (emb (i, b) a)) : ℝ≥0∞) =
        Cslib.Probability.PMF.uniformOfFintype (Fin 4) i * bernoulliPMF ε hε1 b *
          (optValue diamondGraph (advProfile ε i b) : ℝ≥0∞) := by
    intro i b
    have hprof : (fun a ↦ f a (emb (i, b) a)) = advProfile ε i b := by
      funext a; fin_cases a <;> rfl
    rw [hprof]
    congr 1
    have hemb : ∀ p a, emb p a = g p.1 p.2 a := fun _ _ ↦ rfl
    simp only [jointDist_apply, Fin.prod_univ_three, hemb, g, ν,
      PMF.pure_apply_self, one_mul]
    congr 1
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm, Fintype.sum_bool, optValue_advAuction_active hε0 hε7,
    optValue_advAuction_inactive, bernoulliPMF_apply]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hinner : ∀ i : Fin 4,
      Cslib.Probability.PMF.uniformOfFintype (Fin 4) i * (ε : ℝ≥0∞) * ((4 / ε : ℝ≥0) : ℝ≥0∞) +
        Cslib.Probability.PMF.uniformOfFintype (Fin 4) i * ((1 - ε : ℝ≥0) : ℝ≥0∞) *
          ((7 : ℝ≥0) : ℝ≥0∞) =
      Cslib.Probability.PMF.uniformOfFintype (Fin 4) i * (4 + 7 * ((1 - ε : ℝ≥0) : ℝ≥0∞)) := by
    intro i
    rw [mul_assoc _ (ε : ℝ≥0∞), ← ENNReal.coe_mul, mul_div_cancel₀ (4 : ℝ≥0) (ne_of_gt hε0)]
    norm_num
    ring
  simp_rw [hinner]
  have hsum : (∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i) = 1 := by
    have h := PMF.tsum_coe (Cslib.Probability.PMF.uniformOfFintype (Fin 4))
    rwa [tsum_fintype] at h
  rw [← Finset.sum_mul, hsum, one_mul]

/-- **Theorem 1(a)** (`thm:upper-bounds-matching-adversarial`, part (a)):
No online algorithm for the 2-bounded auction problem in the prophet model achieves a
competitiveness strictly larger than `4 / 11`. -/
theorem theorem_1a_adversarial_auction_upper_bound {γ : ℝ} (hγ : (4 : ℝ) / 11 < γ) :
    ∃ (ε : ℝ≥0) (hε1 : ε ≤ 1),
      0 < expectedOpt diamondGraph (advAuctionDist ε hε1) ∧
      expectedOpt diamondGraph (advAuctionDist ε hε1) ≠ ⊤ ∧
      ∀ alg : OnlineAlgorithm diamondGraph (Fin 3),
        expectedWeightOrder (advAuctionDist ε hε1) [0, 1, 2] alg <
          ENNReal.ofReal γ * expectedOpt diamondGraph (advAuctionDist ε hε1) := by
  have hγpos : 0 < γ := by linarith
  let δ : ℝ := (11 * γ - 4) / (14 * γ)
  have hδpos : 0 < δ := by
    dsimp only [δ]
    exact div_pos (by linarith) (by linarith)
  let εr : ℝ := min (4 / 7) δ
  have hεr_pos : 0 < εr := lt_min (by norm_num) hδpos
  have hεr_le : εr ≤ 4 / 7 := min_le_left _ _
  let ε : ℝ≥0 := ⟨εr, le_of_lt hεr_pos⟩
  have hε0 : 0 < ε := hεr_pos
  have hε7 : ε ≤ 4 / 7 := hεr_le
  have hε1 : ε ≤ 1 := le_trans hε7 (by rw [← NNReal.coe_le_coe]; norm_num)
  refine ⟨ε, hε1, ?_, ?_, ?_⟩
  · rw [expectedOpt_advAuction_eq hε0 hε7 hε1]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 4) le_self_add
  · rw [expectedOpt_advAuction_eq hε0 hε7 hε1]
    exact ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top⟩
  · intro alg
    refine lt_of_le_of_lt (expectedWeightOrder_advAuction_le hε0 hε1 alg) ?_
    rw [expectedOpt_advAuction_eq hε0 hε7 hε1]
    have hopt_eq : (4 : ℝ≥0∞) + 7 * ((1 - ε : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (11 - 7 * (ε : ℝ)) := by
      have h1 : (4 : ℝ≥0∞) + 7 * ((1 - ε : ℝ≥0) : ℝ≥0∞) =
          (((4 + 7 * (1 - ε) : ℝ≥0) : ℝ≥0∞)) := by
        simp [ENNReal.coe_add, ENNReal.coe_mul]
      rw [h1, ← ENNReal.ofReal_coe_nnreal]
      congr 1
      push_cast [NNReal.coe_sub hε1]
      ring
    rw [hopt_eq, ← ENNReal.ofReal_mul (le_of_lt hγpos)]
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h4]
    refine (ENNReal.ofReal_lt_ofReal_iff (by
      have : (ε : ℝ) ≤ 4 / 7 := hεr_le
      nlinarith)).mpr ?_
    have hε_le_δ : (ε : ℝ) ≤ δ := min_le_right _ _
    have hmul : 7 * γ * (ε : ℝ) ≤ (11 * γ - 4) / 2 := by
      have h1 : 7 * γ * (ε : ℝ) ≤ 7 * γ * δ :=
        mul_le_mul_of_nonneg_left hε_le_δ (by positivity)
      have h2 : 7 * γ * δ = (11 * γ - 4) / 2 := by
        dsimp only [δ]
        field_simp
        ring
      linarith
    linarith

/-- Non-degenerate concrete `OnlineAlgorithm` witness on `diamondGraph`: allocates `diagEdge`
whenever it is available and carries positive weight, and otherwise skips. -/
noncomputable def greedyDiagAlg (A : Type*) : OnlineAlgorithm diamondGraph A where
  choose hist _ w :=
    if EdgeAvailable hist diagEdge ∧ 0 < w diagEdge then PMF.pure (some diagEdge)
    else PMF.pure none
  feasible hist _ w e he := by
    by_cases h : EdgeAvailable hist diagEdge ∧ 0 < w diagEdge
    · simp only [h, and_self, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff,
        Option.some.injEq] at he
      exact he ▸ h.1
    · simp [h] at he

/-- On the Theorem 1(a) instance, `greedyDiagAlg` achieves positive expected weight `4` (showing
that `OnlineAlgorithm` admits non-degenerate algorithms achieving the tight online bound). -/
theorem greedyDiagAlg_advAuction_weight {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    expectedWeightOrder (advAuctionDist ε hε1) [0, 1, 2] (greedyDiagAlg (Fin 3)) = 4 := by
  have hd0 : advAuctionDist ε hε1 0 = PMF.pure advW1 := rfl
  have hd1 : advAuctionDist ε hε1 1 =
      (Cslib.Probability.PMF.uniformOfFintype (Fin 4)).map advW2 := rfl
  have hd2 : advAuctionDist ε hε1 2 = twoPointPMF ε hε1 (advW3 ε) 0 := rfl
  rw [expectedWeightOrder_eq, expectedWeightFrom_cons, hd0, tsum_pure_mul]
  have h0 : ¬ (EdgeAvailable ([] : History diamondGraph (Fin 3)) diagEdge ∧
      0 < advW1 diagEdge) := by
    simp [advW1]
  have hch0 : (greedyDiagAlg (Fin 3)).choose [] 0 advW1 = PMF.pure none := by
    simp [greedyDiagAlg, h0]
  rw [hch0, tsum_pure_mul]
  simp only [Option.elim_none, ENNReal.coe_zero, zero_add]
  rw [expectedWeightFrom_cons, hd1, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  have h1 : ∀ i : Fin 4,
      (∑' c, (greedyDiagAlg (Fin 3)).choose [(0, advW1, none)] 1 (advW2 i) c *
        (((c.elim (0 : ℝ≥0) (advW2 i) : ℝ≥0) : ℝ≥0∞) +
          expectedWeightFrom (advAuctionDist ε hε1) (greedyDiagAlg (Fin 3)) [2]
            ((1, advW2 i, c) :: [(0, advW1, none)]))) = 4 := by
    intro i
    have hne : diagEdge ≠ cycleEdge i := by fin_cases i <;> decide
    have hw2 : ¬ (EdgeAvailable ([(0, advW1, none)] : History diamondGraph (Fin 3)) diagEdge ∧
        0 < advW2 i diagEdge) := by simp [advW2, hne]
    have hch1 : (greedyDiagAlg (Fin 3)).choose [(0, advW1, none)] 1 (advW2 i) = PMF.pure none := by
      simp [greedyDiagAlg, hw2]
    rw [hch1, tsum_pure_mul]
    simp only [Option.elim_none, ENNReal.coe_zero, zero_add]
    rw [expectedWeightFrom_cons, hd2, tsum_twoPointPMF_mul]
    simp only [expectedWeightFrom_nil, add_zero]
    have hav : EdgeAvailable ([(1, advW2 i, none), (0, advW1, none)] : History diamondGraph (Fin 3))
        diagEdge := by
      simp [edgeAvailable_cons, edgeAvailable_nil]
    have hpos : (0 : ℝ≥0) < advW3 ε diagEdge := by
      simp only [advW3, ↓reduceIte]
      exact div_pos (by norm_num) hε0
    have hact :
        EdgeAvailable ([(1, advW2 i, none), (0, advW1, none)] : History diamondGraph (Fin 3))
          diagEdge ∧ 0 < advW3 ε diagEdge := ⟨hav, hpos⟩
    have hch2a : (greedyDiagAlg (Fin 3)).choose [(1, advW2 i, none), (0, advW1, none)] 2 (advW3 ε) =
        PMF.pure (some diagEdge) := by
      simp [greedyDiagAlg, hact]
    have hch2b : (greedyDiagAlg (Fin 3)).choose [(1, advW2 i, none), (0, advW1, none)] 2 0 =
        PMF.pure none := by
      simp [greedyDiagAlg]
    rw [hch2a, hch2b, tsum_pure_mul, tsum_pure_mul]
    simp only [Option.elim_some, Option.elim_none, ENNReal.coe_zero, mul_zero, add_zero, advW3,
      ↓reduceIte]
    rw [← ENNReal.coe_mul, mul_div_cancel₀ (4 : ℝ≥0) (ne_of_gt hε0)]
    norm_num
  simp_rw [h1, ← Finset.sum_mul]
  have hsum : (∑ i : Fin 4, Cslib.Probability.PMF.uniformOfFintype (Fin 4) i) = 1 := by
    have h := PMF.tsum_coe (Cslib.Probability.PMF.uniformOfFintype (Fin 4))
    rwa [tsum_fintype] at h
  rw [hsum, one_mul]

end Papers.arxiv_2410_12756

end
