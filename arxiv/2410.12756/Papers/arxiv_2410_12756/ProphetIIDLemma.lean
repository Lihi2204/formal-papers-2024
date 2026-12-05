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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prophet IID 4-Cycle Instance `I_q` (Section 5, Lemma 1)

This module formalizes Lemma 1 (`lem:2bca-iid`, `main.tex:607-627`) of José Soto and Victor
Verdugo, *Prophet Upper Bounds for Online Matching and Auctions* (`arXiv:2410.12756`): the `q`-agent
prophet IID 2-bounded auction instance `I_q` on the 4-cycle `C₄`.

## Main definitions

- `cycle4Graph`, `c4Edge`: the 4-cycle `C₄` on `Fin 4`.
- `pairOfFin6`, `c4PairWeight`, `c4AgentPMF`, `iidCycleDist`: the 6 uniform pairs of 2 cycle edges
  and the resulting `q`-agent i.i.d. distribution `I_q`.
- `iidCycleOptVal`: the exact offline expected optimum `F(0) = 0`, `F(1) = 1`, `F(2) = 11 / 6`,
  and `F(q) = 2 - 4 / 6 ^ q` for `q ≥ 3`.

## Main results

- `isIID_iidCycleDist`: `I_q` is an i.i.d. instance.
- `lemma_1a_edge_prob`: every fixed cycle edge appears with weight `1` with probability `1 / 2`.
- `lemma_1b_online_bound` and `lemma_1b_online_bound_randomOrder`: for every `q ≥ 1` and every
  online algorithm (under any arrival order or uniformly random order), expected weight is at most
  `2 - 2 ^ (-(q - 1))`.
- `lemma_1c_offline_opt`: exact expected offline maximum matching `expectedOpt = iidCycleOptVal q`.
-/

public section

namespace Papers.arxiv_2410_12756

open scoped NNReal ENNReal

/-- The 4-cycle graph `C₄` on `Fin 4` with edges `{0,1}, {1,2}, {2,3}, {3,0}` (`main.tex:607`). -/
@[expose] def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
             (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
             (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
             (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance instDecidableRelCycle4Graph : DecidableRel cycle4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)))

/-- The four edges of `cycle4Graph`: `0 ↦ {0,1}`, `1 ↦ {1,2}`, `2 ↦ {2,3}`, `3 ↦ {3,0}`. -/
@[expose] def c4Edge : Fin 4 → cycle4Graph.edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(1, 2), by decide⟩
  | 2 => ⟨s(2, 3), by decide⟩
  | 3 => ⟨s(3, 0), by decide⟩

/-- Every edge of `cycle4Graph` is `c4Edge i` for some `i : Fin 4`. -/
theorem cycle4Graph_edge_cases (e : cycle4Graph.edgeSet) : ∃ i : Fin 4, e = c4Edge i := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v
    all_goals first
      | (exfalso; revert hs; decide)
      | exact ⟨0, Subtype.ext (by change s(_, _) = s(0, 1); decide)⟩
      | exact ⟨1, Subtype.ext (by change s(_, _) = s(1, 2); decide)⟩
      | exact ⟨2, Subtype.ext (by change s(_, _) = s(2, 3); decide)⟩
      | exact ⟨3, Subtype.ext (by change s(_, _) = s(3, 0); decide)⟩

/-- Two edges of `cycle4Graph` are vertex-disjoint iff they are opposite (`j = i + 2`). -/
theorem edgesDisjoint_c4Edge_iff (i j : Fin 4) :
    EdgesDisjoint (c4Edge i) (c4Edge j) ↔ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Enumeration of the `6 = C(4, 2)` unordered pairs of distinct cycle edges:
`0..3` are the 4 consecutive pairs `(i, i + 1)`, while `4 = (0, 2)` and `5 = (1, 3)` are the 2
opposite (perfect-matching) pairs. -/
@[expose] def pairOfFin6 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 3)
  | 3 => (3, 0)
  | 4 => (0, 2)
  | 5 => (1, 3)

/-- Weight function on `cycle4Graph` placing weight `1` on the two cycle edges of `pairOfFin6 k`
and `0` on the remaining two edges. -/
@[expose] def c4PairWeight (k : Fin 6) : WeightFn cycle4Graph :=
  fun e ↦ if e = c4Edge (pairOfFin6 k).1 ∨ e = c4Edge (pairOfFin6 k).2 then 1 else 0

/-- Every edge receives weight at most `1` under `c4PairWeight k`. -/
theorem c4PairWeight_le_one (k : Fin 6) (e : cycle4Graph.edgeSet) : c4PairWeight k e ≤ 1 := by
  unfold c4PairWeight; split_ifs <;> simp

/-- Single-agent weight distribution for `I_q`: uniform over the 6 pairs of cycle edges. -/
noncomputable def c4AgentPMF : PMF (WeightFn cycle4Graph) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin 6)).map c4PairWeight

/-- The `q`-agent i.i.d. instance `I_q` (`main.tex:607`). -/
noncomputable def iidCycleDist (q : ℕ) : Fin q → PMF (WeightFn cycle4Graph) :=
  fun _ ↦ c4AgentPMF

/-- `iidCycleDist q` is an i.i.d. distribution. -/
theorem isIID_iidCycleDist (q : ℕ) : IsIID (iidCycleDist q) :=
  fun _ _ ↦ rfl

/-- Pushforward characterization of `iidCycleDist q`. -/
theorem iidCycleDist_eq_map (q : ℕ) :
    iidCycleDist q = fun _ ↦ (Cslib.Probability.PMF.uniformOfFintype (Fin 6)).map c4PairWeight := by
  rfl

/-- Computable indicator testing whether cycle edge `i` belongs to pair `k : Fin 6`. -/
@[expose] def edgeInPair (k : Fin 6) (i : Fin 4) : Bool :=
  decide (i = (pairOfFin6 k).1 ∨ i = (pairOfFin6 k).2)

/-- Characterization of `edgeInPair k i = true`. -/
theorem edgeInPair_eq_true_iff (k : Fin 6) (i : Fin 4) :
    edgeInPair k i = true ↔ i = (pairOfFin6 k).1 ∨ i = (pairOfFin6 k).2 := by
  unfold edgeInPair; simp

/-- Characterization of `c4PairWeight k` on cycle edge `c4Edge i` via `edgeInPair`. -/
theorem c4PairWeight_eq_ite_edgeInPair (k : Fin 6) (i : Fin 4) :
    c4PairWeight k (c4Edge i) = if edgeInPair k i then 1 else 0 := by
  have hinj : ∀ a b : Fin 4, c4Edge a = c4Edge b ↔ a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  unfold c4PairWeight edgeInPair
  simp only [hinj, decide_eq_true_eq]

/-- Exact count: for every cycle edge `i`, exactly 3 of the 6 edge pairs contain `c4Edge i`. -/
theorem sum_c4PairWeight_eq_three (i : Fin 4) :
    (∑ k : Fin 6, (c4PairWeight k (c4Edge i) : ℝ≥0∞)) = 3 := by
  simp_rw [c4PairWeight_eq_ite_edgeInPair]
  have hnat : (∑ k : Fin 6, if edgeInPair k i then (1 : ℕ) else 0) = 3 := by
    fin_cases i <;> decide
  have hcoe : (∑ k : Fin 6, ((if edgeInPair k i then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ≥0∞)) =
      ((∑ k : Fin 6, if edgeInPair k i then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases edgeInPair k i <;> simp
  rw [hcoe, hnat]; norm_num

/-- **Lemma 1(a)** (`lem:2bca-iid`, part (a)):
Every fixed edge of the 4-cycle appears with weight `1` for any agent with probability `1 / 2`. -/
theorem lemma_1a_edge_prob (e : cycle4Graph.edgeSet) :
    (∑' w : WeightFn cycle4Graph, c4AgentPMF w * (if w e = 1 then (1 : ℝ≥0∞) else 0)) =
      ENNReal.ofReal (1 / 2) := by
  rcases cycle4Graph_edge_cases e with ⟨i, rfl⟩
  rw [c4AgentPMF, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  have hval : ∀ k : Fin 6,
      (if c4PairWeight k (c4Edge i) = 1 then (1 : ℝ≥0∞) else 0) =
        (c4PairWeight k (c4Edge i) : ℝ≥0∞) := by
    intro k; rw [c4PairWeight_eq_ite_edgeInPair]; cases edgeInPair k i <;> simp
  simp_rw [hval, ← Finset.mul_sum, sum_c4PairWeight_eq_three i]
  have h6 : ((6 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h6, h3, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6),
    ← ENNReal.ofReal_mul (by positivity)]
  norm_num

/-! ### Lemma 1(b): Online Upper Bound `2 - 2 ^ (-(q - 1))` -/

private theorem c4_avail_after_edge {A : Type*} (hist : History cycle4Graph A)
    (hused : ∃ v : Fin 4, VertUsed hist v) :
    ∀ e₁ e₂ : cycle4Graph.edgeSet, EdgeAvailable hist e₁ → EdgeAvailable hist e₂ → e₁ = e₂ := by
  rcases hused with ⟨v, hv⟩
  have hex_edge : ∃ e₀ : cycle4Graph.edgeSet, ∀ e, EdgeAvailable hist e → EdgesDisjoint e₀ e := by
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
        exact edgesDisjoint_symm (he.1 e₀ rfl)
  rcases hex_edge with ⟨e₀, he₀⟩
  intro e₁ e₂ h₁ h₂
  rcases cycle4Graph_edge_cases e₀ with ⟨i₀, rfl⟩
  rcases cycle4Graph_edge_cases e₁ with ⟨i₁, rfl⟩
  rcases cycle4Graph_edge_cases e₂ with ⟨i₂, rfl⟩
  have hi1 := (edgesDisjoint_c4Edge_iff i₀ i₁).mp (he₀ _ h₁)
  have hi2 := (edgesDisjoint_c4Edge_iff i₀ i₂).mp (he₀ _ h₂)
  rw [hi1, hi2]

private theorem expectedWeightFrom_eq_zero_of_no_edge {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) (rem : List A) (hist : History G A)
    (hno : ∀ e : G.edgeSet, ¬ EdgeAvailable hist e) :
    expectedWeightFrom D alg rem hist = 0 := by
  induction rem generalizing hist with
  | nil => rw [expectedWeightFrom_nil]
  | cons a rest ih =>
    rw [expectedWeightFrom_cons]
    refine nonpos_iff_eq_zero.mp ?_
    calc
      _ ≤ ∑' w, D a w * (0 : ℝ≥0∞) := by
          refine tsum_le_tsum fun w ↦ ?_; gcongr
          refine tsum_choose_le alg hist a w _ 0 ?_ (fun e he ↦ (hno e he).elim)
          have hno' : ∀ e : G.edgeSet, ¬ EdgeAvailable ((a, w, none) :: hist) e := by
            intro e he; rw [edgeAvailable_cons] at he; exact hno e he.2
          rw [ih _ hno']
      _ = 0 := by simp

private theorem c4_online_used_le {q : ℕ} (alg : OnlineAlgorithm cycle4Graph (Fin q))
    (rem : List (Fin q)) (hist : History cycle4Graph (Fin q))
    (hused : ∃ v : Fin 4, VertUsed hist v) :
    expectedWeightFrom (iidCycleDist q) alg rem hist ≤
      ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ rem.length) := by
  induction rem generalizing hist with
  | nil => simp [expectedWeightFrom_nil]
  | cons a rest ih =>
    rw [expectedWeightFrom_cons]
    have hused_none : ∀ w, ∃ v : Fin 4, VertUsed ((a, w, none) :: hist) v := by
      intro w; rcases hused with ⟨v, hv⟩; exact ⟨v, by simpa [vertUsed_cons] using hv⟩
    have huniq := c4_avail_after_edge hist hused
    have htake0 : ∀ w (e : cycle4Graph.edgeSet), EdgeAvailable hist e →
        expectedWeightFrom (iidCycleDist q) alg rest ((a, w, some e) :: hist) = 0 := by
      intro w e he
      refine expectedWeightFrom_eq_zero_of_no_edge _ _ _ _ fun e' he' ↦ ?_
      rw [edgeAvailable_cons] at he'
      have heq := huniq e e' he he'.2
      subst heq
      rcases cycle4Graph_edge_cases e with ⟨i, rfl⟩
      have h := (edgesDisjoint_c4Edge_iff i i).mp (he'.1 _ rfl)
      fin_cases i <;> simp at h
    by_cases hex : ∃ e : cycle4Graph.edgeSet, EdgeAvailable hist e
    · rcases hex with ⟨e₀, he₀⟩
      rcases cycle4Graph_edge_cases e₀ with ⟨i₀, rfl⟩
      rw [iidCycleDist, c4AgentPMF, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
      simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
      rw [← Finset.mul_sum]
      have hterm : ∀ k : Fin 6,
          (∑' c, alg.choose hist a (c4PairWeight k) c *
            (((c.elim (0 : ℝ≥0) (c4PairWeight k) : ℝ≥0) : ℝ≥0∞) +
              expectedWeightFrom (iidCycleDist q) alg rest
                ((a, c4PairWeight k, c) :: hist))) ≤
          if edgeInPair k i₀ then (1 : ℝ≥0∞)
          else ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ rest.length) := by
        intro k
        have hnone := ih ((a, c4PairWeight k, none) :: hist) (hused_none _)
        cases hk : edgeInPair k i₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine tsum_choose_le alg hist a _ _ _ hnone ?_
          intro e he
          rw [htake0 _ e he, add_zero, huniq e (c4Edge i₀) he he₀,
            c4PairWeight_eq_ite_edgeInPair, hk]
          simp
        · simp only [↓reduceIte]
          refine tsum_choose_le alg hist a _ _ 1
            (le_trans hnone (ENNReal.ofReal_le_one.mpr
              (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) rest.length]))) ?_
          intro e he
          rw [htake0 _ e he, add_zero, huniq e (c4Edge i₀) he he₀,
            c4PairWeight_eq_ite_edgeInPair, hk]
          simp
      have hsum_ite :
          (∑ k : Fin 6, if edgeInPair k i₀ then (1 : ℝ≥0∞)
            else ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ rest.length)) =
          3 * 1 + 3 * ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ rest.length) := by
        have hcount : (Finset.univ.filter fun k : Fin 6 ↦ edgeInPair k i₀ = true).card = 3 := by
          fin_cases i₀ <;> decide
        have hcount_c : (Finset.univ.filter fun k : Fin 6 ↦ edgeInPair k i₀ ≠ true).card = 3 := by
          fin_cases i₀ <;> decide
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcount, hcount_c, nsmul_eq_mul,
          nsmul_eq_mul]
        norm_num
      calc
        ((6 : ℝ≥0∞)⁻¹) * _ ≤
            ((6 : ℝ≥0∞)⁻¹) * (3 * 1 + 3 * ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ rest.length)) := by
            rw [← hsum_ite]; gcongr with k _; exact hterm k
        _ = ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (a :: rest).length) := by
            have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ rest.length := by
              have : (1 / 2 : ℝ) ^ rest.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              linarith
            have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
            have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
            rw [mul_one, h6, h3, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
              ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hnonneg),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [List.length_cons, pow_succ]
            ring
    · push Not at hex
      refine le_trans ?_ zero_le
      calc
        _ ≤ ∑' w, iidCycleDist q a w * (0 : ℝ≥0∞) := by
            refine tsum_le_tsum fun w ↦ ?_; gcongr
            refine tsum_choose_le alg hist a w _ 0 ?_ (fun e he ↦ (hex e he).elim)
            rw [expectedWeightFrom_eq_zero_of_no_edge _ _ rest _
              (fun e he ↦ hex e (by simpa [edgeAvailable_cons] using he))]
        _ = 0 := by simp

private theorem c4_vertUsed_after_some {A : Type*} (hist : History cycle4Graph A)
    (a : A) (w : WeightFn cycle4Graph) (e : cycle4Graph.edgeSet) :
    ∃ v : Fin 4, VertUsed ((a, w, some e) :: hist) v := by
  rcases cycle4Graph_edge_cases e with ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, by rw [vertUsed_cons]; left; exact ⟨c4Edge 0, rfl, by decide⟩⟩
  · exact ⟨1, by rw [vertUsed_cons]; left; exact ⟨c4Edge 1, rfl, by decide⟩⟩
  · exact ⟨2, by rw [vertUsed_cons]; left; exact ⟨c4Edge 2, rfl, by decide⟩⟩
  · exact ⟨3, by rw [vertUsed_cons]; left; exact ⟨c4Edge 3, rfl, by decide⟩⟩

/-- **Lemma 1(b)** (`lem:2bca-iid`, part (b)):
For every `q ≥ 1`, every arrival order `order` of length `q` (in fact any nonempty `order`), and
every online algorithm `alg`, the expected weight collected on `I_q` is at most
`2 - (1 / 2) ^ (order.length - 1)`. -/
theorem lemma_1b_online_bound {q : ℕ} (alg : OnlineAlgorithm cycle4Graph (Fin q))
    (order : List (Fin q)) (hne : order ≠ []) :
    expectedWeightOrder (iidCycleDist q) order alg ≤
      ENNReal.ofReal (2 - (1 / 2 : ℝ) ^ (order.length - 1)) := by
  rw [expectedWeightOrder_eq]
  suffices hfree : ∀ (rem : List (Fin q)) (hist : History cycle4Graph (Fin q)),
      rem ≠ [] → expectedWeightFrom (iidCycleDist q) alg rem hist ≤
        ENNReal.ofReal (2 - (1 / 2 : ℝ) ^ (rem.length - 1)) by
    exact hfree order [] hne
  intro rem
  induction rem with
  | nil => intro _ h; exact (h rfl).elim
  | cons a rest ih =>
    intro hist _
    rw [expectedWeightFrom_cons]
    have hstep : ∀ w ∈ (iidCycleDist q a).support,
        (∑' c, alg.choose hist a w c *
          (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
            expectedWeightFrom (iidCycleDist q) alg rest ((a, w, c) :: hist))) ≤
        ENNReal.ofReal (2 - (1 / 2 : ℝ) ^ ((a :: rest).length - 1)) := by
      intro w hw
      have hw_le1 : ∀ e : cycle4Graph.edgeSet, ((w e : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
        intro e
        simp only [iidCycleDist, c4AgentPMF, PMF.mem_support_map_iff] at hw
        rcases hw with ⟨k, _, rfl⟩
        unfold c4PairWeight; split_ifs <;> simp
      refine tsum_choose_le alg hist a w _ _ ?_ ?_
      · cases rest with
        | nil => simp [expectedWeightFrom_nil]
        | cons b rest' =>
          refine le_trans (ih _ (List.cons_ne_nil b rest')) (ENNReal.ofReal_le_ofReal ?_)
          simp only [List.length_cons, Nat.add_sub_cancel]
          have hle : (1 / 2 : ℝ) ^ (rest'.length + 1) ≤ (1 / 2 : ℝ) ^ rest'.length := by
            rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) rest'.length]
          linarith
      · intro e _
        have hrem := c4_online_used_le alg rest ((a, w, some e) :: hist)
          (c4_vertUsed_after_some hist a w e)
        have h1e := hw_le1 e
        calc
          ((w e : ℝ≥0) : ℝ≥0∞) + _ ≤ 1 + ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ rest.length) :=
            add_le_add h1e hrem
          _ = ENNReal.ofReal (2 - (1 / 2 : ℝ) ^ ((a :: rest).length - 1)) := by
            have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ rest.length := by
              have : (1 / 2 : ℝ) ^ rest.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              linarith
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hnonneg]
            congr 1; simp only [List.length_cons, Nat.add_sub_cancel]; ring
    calc
      _ ≤ ∑' w, iidCycleDist q a w *
            ENNReal.ofReal (2 - (1 / 2 : ℝ) ^ ((a :: rest).length - 1)) := by
          refine tsum_le_tsum fun w ↦ ?_
          by_cases hw : iidCycleDist q a w = 0
          · simp [hw]
          · gcongr; exact hstep w (by simpa [PMF.mem_support_iff] using hw)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Random-order corollary of **Lemma 1(b)**: for every `q ≥ 1` and every online algorithm `alg`,
the random-order expected weight on `I_q` is at most `2 - (1 / 2) ^ (q - 1)`. -/
theorem lemma_1b_online_bound_randomOrder {q : ℕ} (hq : 1 ≤ q)
    (alg : OnlineAlgorithm cycle4Graph (Fin q)) :
    expectedWeightRandomOrder (iidCycleDist q) alg ≤
      ENNReal.ofReal (2 - (1 / 2 : ℝ) ^ (q - 1)) := by
  let _ : Nonempty (Fin (Fintype.card (Fin q)) ≃ Fin q) := ⟨(Fintype.equivFin (Fin q)).symm⟩
  rw [expectedWeightRandomOrder_eq_tsum_uniform]
  calc
    _ ≤ ∑' σ : Fin (Fintype.card (Fin q)) ≃ Fin q,
          Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card (Fin q)) ≃ Fin q) σ *
            ENNReal.ofReal (2 - (1 / 2 : ℝ) ^ (q - 1)) := by
        refine tsum_le_tsum fun σ ↦ ?_
        gcongr
        have hlen : (List.ofFn σ).length = q := by simp
        have hne : List.ofFn σ ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
        simpa [hlen] using lemma_1b_online_bound alg (List.ofFn σ) hne
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Lemma 1(c): Exact Offline Expected Optimum `F(q)` -/

/-- Exact offline expected maximum matching weight `F(q)` of `I_q` (`main.tex:614`):
`F(0) = 0`, `F(1) = 1`, `F(2) = 11 / 6`, and `F(q) = 2 - 4 / 6 ^ q` for `q ≥ 3`. -/
@[expose] noncomputable def iidCycleOptVal : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 11 / 6
  | q => 2 - 4 / (6 : ℝ) ^ q

/-- Unified closed-form identity for `iidCycleOptVal t` valid for all `t : ℕ`, used in the
Binomial Theorem calculation of Theorem 2(c). -/
theorem iidCycleOptVal_eq_closed (t : ℕ) :
    iidCycleOptVal t =
      2 - 4 * (1 / 6 : ℝ) ^ t +
        (if t = 0 then 2 else 0) -
        (if t = 1 then 1 / 3 else 0) -
        (if t = 2 then 1 / 18 else 0) := by
  match t with
  | 0 => norm_num [iidCycleOptVal]
  | 1 => norm_num [iidCycleOptVal]
  | 2 => norm_num [iidCycleOptVal]
  | n + 3 =>
    simp only [iidCycleOptVal, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.reduceEqDiff, sub_zero, add_zero]
    rw [one_div, inv_pow, div_eq_mul_inv]

/-- Nonnegativity of the offline expected maximum matching value `iidCycleOptVal t`. -/
theorem iidCycleOptVal_nonneg (t : ℕ) : 0 ≤ iidCycleOptVal t := by
  match t with
  | 0 => norm_num [iidCycleOptVal]
  | 1 => norm_num [iidCycleOptVal]
  | 2 => norm_num [iidCycleOptVal]
  | n + 3 =>
    simp only [iidCycleOptVal]
    have h6 : (4 : ℝ) ≤ (6 : ℝ) ^ (n + 3) := by
      have : (6 : ℝ) ^ 1 ≤ (6 : ℝ) ^ (n + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hdiv : 4 / (6 : ℝ) ^ (n + 3) ≤ 1 := (div_le_one (by positivity)).mpr h6
    linarith

/-- Any feasible matching on `cycle4Graph` has at most 2 allocated agents. -/
private theorem c4_feasible_card_le_two {A : Type*} [Fintype A]
    (M : A → Option cycle4Graph.edgeSet) (hM : IsFeasibleAllocation cycle4Graph M) :
    (Finset.univ.filter fun a ↦ (M a).isSome).card ≤ 2 := by
  classical
  let active := Finset.univ.filter fun a ↦ (M a).isSome
  have h2card : 2 * active.card ≤ (Finset.univ : Finset (Fin 4)).card := by
    let edgeVerts : cycle4Graph.edgeSet → Finset (Fin 4) := fun e ↦
      Finset.univ.filter fun v : Fin 4 ↦ v ∈ (e : Sym2 (Fin 4))
    have hcard_e : ∀ e : cycle4Graph.edgeSet, (edgeVerts e).card = 2 := by
      intro e; rcases cycle4Graph_edge_cases e with ⟨i, rfl⟩
      fin_cases i <;> decide
    let f : A → Finset (Fin 4) := fun a ↦ (M a).elim ∅ edgeVerts
    have hdisj : Set.PairwiseDisjoint (active : Set A) f := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      cases hMa : M a with
      | none => simp [hMa] at ha
      | some ea =>
        cases hMb : M b with
        | none => simp [hMb] at hb
        | some eb =>
          change Disjoint (f a) (f b)
          simp only [f, hMa, hMb, Option.elim_some]
          rw [Finset.disjoint_left]
          intro v hva hvb
          simp only [edgeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
          exact hM a b hab ea eb hMa hMb v hva hvb
    have hsum : (active.biUnion f).card = ∑ a ∈ active, (f a).card :=
      Finset.card_biUnion hdisj
    have hle4 : (active.biUnion f).card ≤ (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have heach2 : ∀ a ∈ active, (f a).card = 2 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      cases hMa : M a with
      | none => simp [hMa] at ha
      | some e => simp [f, hMa, hcard_e e]
    rw [Finset.sum_congr rfl heach2, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    omega
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  change active.card ≤ 2
  omega

/-- Every allocation on `cycle4Graph` with `{0, 1}`-valued weights has total weight at most `2`. -/
private theorem c4_optValue_le_two {q : ℕ} (z : Fin q → Fin 6) :
    optValue cycle4Graph (fun i ↦ c4PairWeight (z i)) ≤ 2 := by
  refine optValue_le _ fun M hM ↦ ?_
  classical
  let active := Finset.univ.filter fun a : Fin q ↦ (M a).isSome
  have hcard := c4_feasible_card_le_two M hM
  calc
    allocationWeight (fun i ↦ c4PairWeight (z i)) M
        ≤ ∑ a : Fin q, if (M a).isSome then (1 : ℝ≥0) else 0 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          cases M a with
          | none => simp
          | some e => simp only [Option.elim_some, Option.isSome_some, ↓reduceIte, c4PairWeight]
                      split_ifs <;> simp
    _ = (active.card : ℝ≥0) := by
          rw [Finset.sum_boole]
    _ ≤ 2 := by exact_mod_cast hcard

/-- Pair of edge-pair indices `(k₁, k₂)` admits a weight-2 matching iff NOT
(`k₁ = k₂ < 4` or `{k₁, k₂} = {4, 5}`). -/
private def pairsHaveMatching2 (k₁ k₂ : Fin 6) : Bool :=
  decide (∃ i₁ i₂ : Fin 4, i₂ = i₁ + 2 ∧ edgeInPair k₁ i₁ = true ∧ edgeInPair k₂ i₂ = true)

private theorem pairsHaveMatching2_iff (k₁ k₂ : Fin 6) :
    pairsHaveMatching2 k₁ k₂ = false ↔
      (k₁ = k₂ ∧ k₁.val < 4) ∨ (k₁ = 4 ∧ k₂ = 5) ∨ (k₁ = 5 ∧ k₂ = 4) := by
  fin_cases k₁ <;> fin_cases k₂ <;> decide

private theorem optValue_c4_eq_two_of_pair {q : ℕ} (z : Fin q → Fin 6) {a b : Fin q} (hab : a ≠ b)
    (h2 : pairsHaveMatching2 (z a) (z b) = true) :
    optValue cycle4Graph (fun i ↦ c4PairWeight (z i)) = 2 := by
  refine le_antisymm (c4_optValue_le_two z) ?_
  rw [pairsHaveMatching2, decide_eq_true_eq] at h2
  rcases h2 with ⟨i₁, i₂, hdisj_i, he1, he2⟩
  have hdisj : EdgesDisjoint (c4Edge i₁) (c4Edge i₂) :=
    (edgesDisjoint_c4Edge_iff i₁ i₂).mpr hdisj_i
  have hw1 : c4PairWeight (z a) (c4Edge i₁) = 1 := by
    rw [c4PairWeight_eq_ite_edgeInPair, he1]; rfl
  have hw2 : c4PairWeight (z b) (c4Edge i₂) = 1 := by
    rw [c4PairWeight_eq_ite_edgeInPair, he2]; rfl
  let M : Fin q → Option cycle4Graph.edgeSet :=
    fun x ↦ if x = a then some (c4Edge i₁) else if x = b then some (c4Edge i₂) else none
  have hM : IsFeasibleAllocation cycle4Graph M := by
    intro x y hxy ex ey hx hy
    dsimp only [M] at hx hy
    by_cases hxa : x = a
    · rw [hxa] at hx hxy; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
      by_cases hyb : y = b
      · rw [hyb] at hy; simp only [hab.symm, ↓reduceIte, Option.some.injEq] at hy; subst hy
        exact hdisj
      · simp [hxy.symm, hyb] at hy
    · by_cases hxb : x = b
      · rw [hxb] at hx hxy; simp only [hab.symm, ↓reduceIte, Option.some.injEq] at hx; subst hx
        by_cases hya : y = a
        · rw [hya] at hy; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy
          exact edgesDisjoint_symm hdisj
        · simp [hya, hxy.symm] at hy
      · simp [hxa, hxb] at hx
  have hW : allocationWeight (fun i ↦ c4PairWeight (z i)) M = 2 := by
    rw [allocationWeight_eq_sum]
    rw [Finset.sum_eq_add a b hab]
    · simp only [M, ↓reduceIte, hab.symm, Option.elim_some, hw1, hw2]; norm_num
    · intro x _ ⟨hxa, hxb⟩; simp [M, hxa, hxb]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [← hW]
  exact le_optValue _ hM

private theorem optValue_c4_ge_one {q : ℕ} (hq : 1 ≤ q) (z : Fin q → Fin 6) :
    1 ≤ optValue cycle4Graph (fun i ↦ c4PairWeight (z i)) := by
  let a0 : Fin q := ⟨0, by omega⟩
  let e0 := c4Edge (pairOfFin6 (z a0)).1
  let M : Fin q → Option cycle4Graph.edgeSet := fun x ↦ if x = a0 then some e0 else none
  have hM : IsFeasibleAllocation cycle4Graph M := by
    intro x y hxy ex ey hx hy
    dsimp only [M] at hx hy
    by_cases hx0 : x = a0 <;> by_cases hy0 : y = a0
    · exact (hxy (hx0.trans hy0.symm)).elim
    · simp [hy0] at hy
    · simp [hx0] at hx
    · simp [hx0] at hx
  have hW : allocationWeight (fun i ↦ c4PairWeight (z i)) M = 1 := by
    rw [allocationWeight_eq_sum]
    rw [Finset.sum_eq_single a0]
    · simp [M, e0, c4PairWeight]
    · intro x _ hx; simp [M, hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [← hW]
  exact le_optValue _ hM

private theorem optValue_c4_le_one_of_no_pair {q : ℕ} (z : Fin q → Fin 6)
    (hno : ∀ a b : Fin q, a ≠ b → pairsHaveMatching2 (z a) (z b) = false) :
    optValue cycle4Graph (fun i ↦ c4PairWeight (z i)) ≤ 1 := by
  refine optValue_le _ fun M hM ↦ ?_
  -- At most one agent can receive a weight-1 edge.
  have huniq : ∀ a b : Fin q,
      (M a).elim 0 (c4PairWeight (z a)) ≠ 0 → (M b).elim 0 (c4PairWeight (z b)) ≠ 0 → a = b := by
    intro a b ha hb
    by_contra hab
    cases hMa : M a with
    | none => simp [hMa] at ha
    | some ea =>
      cases hMb : M b with
      | none => simp [hMb] at hb
      | some eb =>
        rcases cycle4Graph_edge_cases ea with ⟨ia, rfl⟩
        rcases cycle4Graph_edge_cases eb with ⟨ib, rfl⟩
        have hwa : edgeInPair (z a) ia = true := by
          simp only [hMa, Option.elim_some, c4PairWeight_eq_ite_edgeInPair] at ha
          cases h : edgeInPair (z a) ia <;> simp_all
        have hwb : edgeInPair (z b) ib = true := by
          simp only [hMb, Option.elim_some, c4PairWeight_eq_ite_edgeInPair] at hb
          cases h : edgeInPair (z b) ib <;> simp_all
        have hdisj := (edgesDisjoint_c4Edge_iff ia ib).mp (hM a b hab _ _ hMa hMb)
        have htrue : pairsHaveMatching2 (z a) (z b) = true := by
          rw [pairsHaveMatching2, decide_eq_true_eq]
          exact ⟨ia, ib, hdisj, hwa, hwb⟩
        rw [hno a b hab] at htrue
        cases htrue
  by_cases hex : ∃ a : Fin q, (M a).elim 0 (c4PairWeight (z a)) ≠ 0
  · rcases hex with ⟨a, ha⟩
    rw [allocationWeight_eq_sum]
    rw [Finset.sum_eq_single a]
    · cases M a with
      | none => simp
      | some e => simp only [Option.elim_some, c4PairWeight]; split_ifs <;> simp
    · intro b _ hba
      by_contra hne0
      exact hba (huniq b a hne0 ha)
    · intro h; exact (h (Finset.mem_univ _)).elim
  · push Not at hex
    have h0 : allocationWeight (fun i ↦ c4PairWeight (z i)) M = 0 :=
      Finset.sum_eq_zero fun a _ ↦ hex a
    rw [h0]; exact zero_le_one

/-- Exact characterization of `optValue` on `I_q` for `q ≥ 3`: it equals `1` iff all agents choose
the same consecutive pair `k ∈ {0, 1, 2, 3}`, and `2` otherwise (`main.tex:626`). -/
private theorem optValue_c4_ge3 {q : ℕ} (hq : 3 ≤ q) (z : Fin q → Fin 6) :
    optValue cycle4Graph (fun i ↦ c4PairWeight (z i)) =
      if ∃ k : Fin 4, z = fun _ ↦ ⟨k.val, by omega⟩ then 1 else 2 := by
  by_cases hconst : ∃ k : Fin 4, z = fun _ ↦ ⟨k.val, by omega⟩
  · simp only [hconst, ↓reduceIte]
    refine le_antisymm ?_ (optValue_c4_ge_one (by omega) z)
    refine optValue_c4_le_one_of_no_pair z fun a b _ ↦ ?_
    rcases hconst with ⟨k, rfl⟩
    rw [pairsHaveMatching2_iff]
    exact Or.inl ⟨rfl, k.2⟩
  · simp only [hconst, ↓reduceIte]
    -- Show there exist distinct `a ≠ b` with `pairsHaveMatching2 (z a) (z b) = true`.
    by_cases hex : ∃ a b : Fin q, a ≠ b ∧ pairsHaveMatching2 (z a) (z b) = true
    · rcases hex with ⟨a, b, hab, h2⟩
      exact optValue_c4_eq_two_of_pair z hab h2
    · exfalso
      push Not at hex
      have hfalse : ∀ a b : Fin q, a ≠ b → pairsHaveMatching2 (z a) (z b) = false :=
        fun a b hab ↦ Bool.eq_false_iff.mpr (hex a b hab)
      let i0 : Fin q := ⟨0, by omega⟩
      let i1 : Fin q := ⟨1, by omega⟩
      let i2 : Fin q := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
      have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
      have hf01 := (pairsHaveMatching2_iff (z i0) (z i1)).mp (hfalse i0 i1 h01)
      have hf02 := (pairsHaveMatching2_iff (z i0) (z i2)).mp (hfalse i0 i2 h02)
      have hf12 := (pairsHaveMatching2_iff (z i1) (z i2)).mp (hfalse i1 i2 h12)
      rcases hf01 with ⟨heq01, hlt0⟩ | ⟨h4, h5⟩ | ⟨h5, h4⟩
      · -- `z i0 < 4`: every `i : Fin q` must equal `z i0`!
        apply hconst
        refine ⟨⟨(z i0).val, hlt0⟩, ?_⟩
        funext j
        by_cases hj : j = i0
        · subst hj; ext; rfl
        · have hfj := (pairsHaveMatching2_iff (z i0) (z j)).mp (hfalse i0 j (Ne.symm hj))
          rcases hfj with ⟨heq, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
          · exact heq.symm
          · rw [h4] at hlt0; simp at hlt0
          · rw [h5] at hlt0; simp at hlt0
      · -- `z i0 = 4`, `z i1 = 5`: then `z i2` must be `5` (by `hf02`), contradicting `hf12`!
        rw [h4] at hf02; rw [h5] at hf12
        rcases hf02 with ⟨_, hlt⟩ | ⟨_, h25⟩ | ⟨h45, _⟩
        · simp at hlt
        · rw [h25] at hf12; rcases hf12 with ⟨_, hlt⟩ | ⟨h54, _⟩ | ⟨_, h54⟩ <;> simp at *
        · simp at h45
      · -- `z i0 = 5`, `z i1 = 4`: symmetric contradiction!
        rw [h5] at hf02; rw [h4] at hf12
        rcases hf02 with ⟨_, hlt⟩ | ⟨h54, _⟩ | ⟨_, h24⟩
        · simp at hlt
        · simp at h54
        · rw [h24] at hf12; rcases hf12 with ⟨_, hlt⟩ | ⟨_, h45⟩ | ⟨h45, _⟩ <;> simp at *

/-- **Lemma 1(c)** (`lem:2bca-iid`, part (c)):
Exact expected offline maximum matching weight of `I_q`:
`F(0) = 0`, `F(1) = 1`, `F(2) = 11 / 6`, and `F(q) = 2 - 4 / 6 ^ q` for `q ≥ 3`. -/
theorem lemma_1c_offline_opt (q : ℕ) :
    expectedOpt cycle4Graph (iidCycleDist q) = ENNReal.ofReal (iidCycleOptVal q) := by
  let ν : Fin q → PMF (Fin 6) := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)
  have hdist : iidCycleDist q = fun a ↦ (ν a).map c4PairWeight := rfl
  rw [hdist, expectedOpt_map, tsum_fintype]
  have hjoint : ∀ z : Fin q → Fin 6, jointDist ν z = ((6 : ℝ≥0∞)⁻¹) ^ q := by
    intro z
    rw [jointDist_apply]
    simp [ν, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp_rw [hjoint, ← Finset.mul_sum]
  match q with
  | 0 =>
    have h0 : ∀ z : Fin 0 → Fin 6, optValue cycle4Graph (fun i ↦ c4PairWeight (z i)) = 0 := by
      intro z
      refine optValue_eq_of_exists _ (fun M _ ↦ by simp [allocationWeight_eq_sum])
        ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [allocationWeight_eq_sum]⟩
    simp [h0, iidCycleOptVal]
  | 1 =>
    have h1 : ∀ z : Fin 1 → Fin 6, optValue cycle4Graph (fun i ↦ c4PairWeight (z i)) = 1 := by
      intro z
      refine le_antisymm ?_ (optValue_c4_ge_one le_rfl z)
      refine optValue_c4_le_one_of_no_pair z fun a b hab ↦ ?_
      exact (hab (Subsingleton.elim a b)).elim
    simp_rw [h1, ENNReal.coe_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, pow_one, nsmul_eq_mul, mul_one]
    norm_num [iidCycleOptVal]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  | 2 =>
    -- Biject `Fin 2 → Fin 6` with `Fin 6 × Fin 6` and evaluate the 36 cases.
    let eqv : (Fin 6 × Fin 6) ≃ (Fin 2 → Fin 6) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun z ↦ (z 0, z 1)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun z ↦ by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv
      (fun p ↦ (optValue cycle4Graph (fun i ↦ c4PairWeight (eqv p i)) : ℝ≥0∞))
      (fun z ↦ (optValue cycle4Graph (fun i ↦ c4PairWeight (z i)) : ℝ≥0∞))
      (fun _ ↦ rfl)]
    have hopt2 : ∀ p : Fin 6 × Fin 6,
        optValue cycle4Graph (fun i ↦ c4PairWeight (eqv p i)) =
          if pairsHaveMatching2 p.1 p.2 then 2 else 1 := by
      intro p
      by_cases h2 : pairsHaveMatching2 p.1 p.2 = true
      · simp only [h2, ↓reduceIte]
        exact optValue_c4_eq_two_of_pair (eqv p) (by decide : (0 : Fin 2) ≠
          1) (by simpa [eqv] using h2)
      · simp only [h2]
        refine le_antisymm ?_ (optValue_c4_ge_one (by norm_num) (eqv p))
        refine optValue_c4_le_one_of_no_pair (eqv p) fun a b hab ↦ ?_
        have hfalse : pairsHaveMatching2 p.1 p.2 = false := Bool.eq_false_iff.mpr h2
        have hsymm : pairsHaveMatching2 p.2 p.1 = false := by
          rw [pairsHaveMatching2_iff] at hfalse ⊢
          rcases hfalse with ⟨heq, hlt⟩ | ⟨h4, h5⟩ | ⟨h5, h4⟩
          · exact Or.inl ⟨heq.symm, heq ▸ hlt⟩
          · exact Or.inr (Or.inr ⟨h5, h4⟩)
          · exact Or.inr (Or.inl ⟨h4, h5⟩)
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · simpa [eqv] using hfalse
        · simpa [eqv] using hsymm
        · exact (hab rfl).elim
    simp_rw [hopt2]
    have hsum36 : (∑ p : Fin 6 × Fin 6,
        ((if pairsHaveMatching2 p.1 p.2 then (2 : ℝ≥0) else 1 : ℝ≥0) : ℝ≥0∞)) = 66 := by
      have hnn : (∑ p : Fin 6 × Fin 6,
          if pairsHaveMatching2 p.1 p.2 then (2 : ℕ) else 1) = 66 := by decide
      have hcoe : (∑ p : Fin 6 × Fin 6,
          ((if pairsHaveMatching2 p.1 p.2 then (2 : ℝ≥0) else 1 : ℝ≥0) : ℝ≥0∞)) =
          ((∑ p : Fin 6 × Fin 6,
            if pairsHaveMatching2 p.1 p.2 then (2 : ℕ) else 1 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp
      rw [hcoe, hnn]; norm_num
    rw [hsum36, iidCycleOptVal]
    have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
    have h66 : (66 : ℝ≥0∞) = ENNReal.ofReal 66 := by norm_num
    rw [h6, h66, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  | n + 3 =>
    have hq3 : 3 ≤ n + 3 := by omega
    simp_rw [optValue_c4_ge3 hq3]
    classical
    let badSet : Finset (Fin (n + 3) → Fin 6) :=
      Finset.univ.image (fun k : Fin 4 ↦ fun _ : Fin (n + 3) ↦ ⟨k.val, by omega⟩)
    have hbad_card : badSet.card = 4 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ h
        have h0 := congrFun h ⟨0, by omega⟩
        exact Fin.ext (by simpa using congrArg Fin.val h0)
    have hmem_bad : ∀ z : Fin (n + 3) → Fin 6,
        z ∈ badSet ↔ ∃ k : Fin 4, z = fun _ ↦ ⟨k.val, by omega⟩ := by
      intro z
      simp only [badSet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
    have hsum_split :
        (∑ z : Fin (n + 3) → Fin 6,
          ((if ∃ k : Fin 4, z = fun _ ↦ ⟨k.val, by omega⟩ then (1 : ℝ≥0) else 2 : ℝ≥0) : ℝ≥0∞)) =
        ((2 * 6 ^ (n + 3) - 4 : ℕ) : ℝ≥0∞) := by
      have hnat : (∑ z : Fin (n + 3) → Fin 6,
          if z ∈ badSet then (1 : ℕ) else 2) = 2 * 6 ^ (n + 3) - 4 := by
        have htot : (∑ z : Fin (n + 3) → Fin 6,
            (if z ∈ badSet then (1 : ℕ) else 2)) + badSet.card =
            ∑ _z : Fin (n + 3) → Fin 6, (2 : ℕ) := by
          have hadd : (∑ z : Fin (n + 3) → Fin 6, if z ∈ badSet then (1 : ℕ) else 0) =
              badSet.card := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp
          rw [← hadd, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          split_ifs <;> omega
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul, mul_comm, hbad_card] at htot
        omega
      rw [← hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z ∈ badSet
      · have hz' := (hmem_bad z).mp hz; simp [hz, hz']
      · have hz' : ¬ ∃ k : Fin 4, z = fun _ ↦ ⟨k.val, by omega⟩ := fun h ↦ hz ((hmem_bad z).mpr h)
        simp [hz, hz']
    rw [hsum_split]
    have hval_eq : iidCycleOptVal (n + 3) = 2 - 4 / (6 : ℝ) ^ (n + 3) := by
      simp only [iidCycleOptVal]
    rw [hval_eq]
    have hle : 4 ≤ 2 * 6 ^ (n + 3) := by
      have : 6 ^ 1 ≤ 6 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
    rw [h6, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.cast_sub hle, inv_pow, ← one_div]
    push_cast
    have h6pos : ((6 : ℝ) ^ (n + 3)) ≠ 0 := by positivity
    field_simp [h6pos]

end Papers.arxiv_2410_12756

end
