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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adversarial-Order Prophet Matching Upper Bound (Section 3, Theorem 1(b))

This module formalizes the `0.418928` upper bound in Section 3 (`sec:2bca-adversarial`) and
Theorem 1(b) (`thm:upper-bounds-matching-adversarial`, `\ref{ub-matching-b}`) of José Soto and
Victor Verdugo, *Prophet Upper Bounds for Online Matching and Auctions* (`arXiv:2410.12756`).

## Main definitions

- `k24DiagGraph`, `k24Edge`, `advMatchDist`: the 6-vertex, 9-edge simple graph `K_{2,4} + {0, 1}`
  and its single-minded edge-arrival distributions.
- `advMatchPoly`: the exact degree-5 offline optimal polynomial `F(p, q)` from `main.tex:403-404`.

## Main results

- `expectedWeightOrder_advMatch_le`: every online algorithm achieves expected weight at most `1`.
- `expectedOpt_advMatch_eq`: `E[OPT] = 1 + (1 - ε) * (advMatchPoly p q - 1)`.
- `theorem_1b_adversarial_matching_parametric`: parametric upper bound `1 / advMatchPoly p q`.
- `theorem_1b_adversarial_matching_upper_bound`: no online algorithm for prophet matching
  achieves competitiveness `≥ 0.418928`.
-/

public section

namespace Papers.arxiv_2410_12756

open scoped NNReal ENNReal

/-- The 6-vertex graph `K_{2,4} + {0, 1}` from Section 3 (Figure 2): vertices `0, 1` form the
right side and `{2, 3, 4, 5}` represent `{a, b, c, d}`. -/
@[expose] def k24DiagGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelK24DiagGraph : DecidableRel k24DiagGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2)))

/-- The 9 edges of `k24DiagGraph` in the adversarial arrival order of Section 3:
`{a,0}, {a,1}, {b,0}, {b,1}, {c,0}, {c,1}, {d,0}, {d,1}, {0,1}`. -/
@[expose] def k24Edge : Fin 9 ↪ k24DiagGraph.edgeSet where
  toFun
    | 0 => ⟨s(2, 0), by decide⟩
    | 1 => ⟨s(2, 1), by decide⟩
    | 2 => ⟨s(3, 0), by decide⟩
    | 3 => ⟨s(3, 1), by decide⟩
    | 4 => ⟨s(4, 0), by decide⟩
    | 5 => ⟨s(4, 1), by decide⟩
    | 6 => ⟨s(5, 0), by decide⟩
    | 7 => ⟨s(5, 1), by decide⟩
    | 8 => ⟨s(0, 1), by decide⟩
  inj' i j h := by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

/-- Weight function placing weight `val` on a single edge `e` and `0` elsewhere. -/
@[expose] def singleEdgeWeight {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (e : G.edgeSet) (val : ℝ≥0) : WeightFn G :=
  fun e' ↦ if e' = e then val else 0

@[simp]
theorem singleEdgeWeight_self {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (e : G.edgeSet) (val : ℝ≥0) : singleEdgeWeight e val e = val := by
  simp [singleEdgeWeight]

/-- Value of `singleEdgeWeight` off its target edge is zero. -/
theorem singleEdgeWeight_of_ne {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {e e' : G.edgeSet} (val : ℝ≥0) (hne : e' ≠ e) : singleEdgeWeight e val e' = 0 := by
  simp [singleEdgeWeight, hne]

/-- Every edge receives weight at most `val` under `singleEdgeWeight e val`. -/
theorem singleEdgeWeight_le {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (e e' : G.edgeSet) (val : ℝ≥0) : singleEdgeWeight e val e' ≤ val := by
  unfold singleEdgeWeight; split_ifs <;> simp

/-- The parameter `r = (1 - p) q + (1 - q) p` from equation (1) of Section 3. -/
@[expose] def matchR (p q : ℝ≥0) : ℝ≥0 :=
  (1 - p) * q + (1 - q) * p

/-- The 9 single-minded edge distributions for Theorem 1(b). -/
noncomputable def advMatchDist (p q ε : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1)
    (hε : ε ≤ 1) : Fin 9 → PMF (WeightFn k24DiagGraph)
  | 0 => PMF.pure (singleEdgeWeight (k24Edge 0) (matchR p q))
  | 1 => PMF.pure (singleEdgeWeight (k24Edge 1) (matchR p q))
  | 2 => PMF.pure (singleEdgeWeight (k24Edge 2) (1 - matchR p q))
  | 3 => PMF.pure (singleEdgeWeight (k24Edge 3) (1 - matchR p q))
  | 4 => twoPointPMF q hq (singleEdgeWeight (k24Edge 4) (1 - p)) 0
  | 5 => twoPointPMF q hq (singleEdgeWeight (k24Edge 5) (1 - p)) 0
  | 6 => twoPointPMF p hp (singleEdgeWeight (k24Edge 6) 1) 0
  | 7 => twoPointPMF p hp (singleEdgeWeight (k24Edge 7) 1) 0
  | 8 => twoPointPMF ε hε (singleEdgeWeight (k24Edge 8) (1 / ε)) 0

/-- The Theorem 1(b) instance is a genuine simple-graph edge-arrival (hence single-minded)
prophet matching instance. -/
theorem isSimpleEdgeArrival_advMatchDist (p q ε : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1) (hε : ε ≤ 1) :
    IsSimpleEdgeArrival (advMatchDist p q ε hp hq hε) := by
  refine ⟨k24Edge, ?_⟩
  intro a w hw e' he'
  fin_cases a
  · simp only [advMatchDist, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact singleEdgeWeight_of_ne _ he'
  · simp only [advMatchDist, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact singleEdgeWeight_of_ne _ he'
  · simp only [advMatchDist, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact singleEdgeWeight_of_ne _ he'
  · simp only [advMatchDist, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact singleEdgeWeight_of_ne _ he'
  · simp only [advMatchDist, mem_support_twoPointPMF_iff] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact singleEdgeWeight_of_ne _ he'
    · rfl
  · simp only [advMatchDist, mem_support_twoPointPMF_iff] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact singleEdgeWeight_of_ne _ he'
    · rfl
  · simp only [advMatchDist, mem_support_twoPointPMF_iff] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact singleEdgeWeight_of_ne _ he'
    · rfl
  · simp only [advMatchDist, mem_support_twoPointPMF_iff] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact singleEdgeWeight_of_ne _ he'
    · rfl
  · simp only [advMatchDist, mem_support_twoPointPMF_iff] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact singleEdgeWeight_of_ne _ he'
    · rfl

private theorem single_edge_step_le {V A : Type*} [DecidableEq V] {G : SimpleGraph V}
    (alg : OnlineAlgorithm G A) (hist : History G A) (a : A) (e : G.edgeSet) (val : ℝ≥0)
    (f : History G A → ℝ≥0∞) (B : History G A → ℝ≥0∞) (M : ℝ≥0∞)
    (hf : ∀ c, f ((a, singleEdgeWeight e val, c) :: hist) ≤
      B ((a, singleEdgeWeight e val, c) :: hist))
    (hanti : ∀ h₁ h₂, (∀ v, VertUsed h₁ v → VertUsed h₂ v) → B h₂ ≤ B h₁)
    (hnone : B hist ≤ M)
    (htake : EdgeAvailable hist e →
      (val : ℝ≥0∞) + B ((a, singleEdgeWeight e val, some e) :: hist) ≤ M) :
    (∑' c : Option G.edgeSet,
      alg.choose hist a (singleEdgeWeight e val) c *
        (((c.elim (0 : ℝ≥0) (singleEdgeWeight e val) : ℝ≥0) : ℝ≥0∞) +
          f ((a, singleEdgeWeight e val, c) :: hist))) ≤ M := by
  refine tsum_choose_le alg hist a (singleEdgeWeight e val)
    (fun c ↦ f ((a, singleEdgeWeight e val, c) :: hist)) M ?_ ?_
  · refine le_trans (hf none) (le_trans (hanti hist _ ?_) hnone)
    intro v hv; exact (vertUsed_cons _ _ _ _ _).mpr (Or.inr hv)
  · intro e' he'
    by_cases h : e' = e
    · subst h
      have hw : ((singleEdgeWeight e' val e' : ℝ≥0) : ℝ≥0∞) = (val : ℝ≥0∞) := by
        simp [singleEdgeWeight]
      rw [hw]
      exact le_trans (add_le_add_right (hf (some e')) _) (htake he')
    · have hw : ((singleEdgeWeight e val e' : ℝ≥0) : ℝ≥0∞) = 0 := by
        simp [singleEdgeWeight, h]
      rw [hw, zero_add]
      refine le_trans (hf (some e')) (le_trans (hanti hist _ ?_) hnone)
      intro v hv; exact (vertUsed_cons _ _ _ _ _).mpr (Or.inr hv)

private theorem zero_weight_step_le {V A : Type*} {G : SimpleGraph V}
    (alg : OnlineAlgorithm G A) (hist : History G A) (a : A)
    (f : History G A → ℝ≥0∞) (B : History G A → ℝ≥0∞)
    (hf : ∀ c, f ((a, 0, c) :: hist) ≤ B ((a, 0, c) :: hist))
    (hanti : ∀ h₁ h₂, (∀ v, VertUsed h₁ v → VertUsed h₂ v) → B h₂ ≤ B h₁) :
    (∑' c : Option G.edgeSet,
      alg.choose hist a 0 c *
        (((c.elim (0 : ℝ≥0) (0 : WeightFn G) : ℝ≥0) : ℝ≥0∞) +
          f ((a, 0, c) :: hist))) ≤ B hist := by
  refine tsum_choose_le alg hist a 0 (fun c ↦ f ((a, 0, c) :: hist)) (B hist) ?_ ?_
  · refine le_trans (hf none) (hanti hist _ ?_)
    intro v hv; exact (vertUsed_cons _ _ _ _ _).mpr (Or.inr hv)
  · intro e' _
    simp only [Pi.zero_apply, ENNReal.coe_zero, zero_add]
    refine le_trans (hf (some e')) (hanti hist _ ?_)
    intro v hv; exact (vertUsed_cons _ _ _ _ _).mpr (Or.inr hv)

section AdvMatchDP

private noncomputable def b8 (hist : History k24DiagGraph (Fin 9)) : ℝ≥0∞ :=
  if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1 else 0

private noncomputable def b7 (p : ℝ≥0) (hist : History k24DiagGraph (Fin 9)) : ℝ≥0∞ :=
  if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
  else if ¬ VertUsed hist 1 ∧ ¬ VertUsed hist 5 then (p : ℝ≥0∞)
  else 0

private noncomputable def b6 (p : ℝ≥0) (hist : History k24DiagGraph (Fin 9)) : ℝ≥0∞ :=
  if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
  else if ¬ VertUsed hist 0 ∨ ¬ VertUsed hist 1 then (p : ℝ≥0∞)
  else 0

private noncomputable def b5 (p q : ℝ≥0) (hist : History k24DiagGraph (Fin 9)) : ℝ≥0∞ :=
  if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
  else if ¬ VertUsed hist 1 ∧ ¬ VertUsed hist 4 then (matchR p q : ℝ≥0∞)
  else if ¬ VertUsed hist 0 ∨ ¬ VertUsed hist 1 then (p : ℝ≥0∞)
  else 0

private noncomputable def b4 (p q : ℝ≥0) (hist : History k24DiagGraph (Fin 9)) : ℝ≥0∞ :=
  if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
  else if ¬ VertUsed hist 0 ∨ ¬ VertUsed hist 1 then (matchR p q : ℝ≥0∞)
  else 0

private noncomputable def b3 (p q : ℝ≥0) (hist : History k24DiagGraph (Fin 9)) : ℝ≥0∞ :=
  if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
  else if ¬ VertUsed hist 1 ∧ ¬ VertUsed hist 3 then ((1 - matchR p q : ℝ≥0) : ℝ≥0∞)
  else if ¬ VertUsed hist 0 ∨ ¬ VertUsed hist 1 then (matchR p q : ℝ≥0∞)
  else 0

private noncomputable def b2 (p q : ℝ≥0) (hist : History k24DiagGraph (Fin 9)) : ℝ≥0∞ :=
  if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
  else if ¬ VertUsed hist 0 ∨ ¬ VertUsed hist 1 then ((1 - matchR p q : ℝ≥0) : ℝ≥0∞)
  else 0

private theorem b8_anti {h₁ h₂ : History k24DiagGraph (Fin 9)}
    (h : ∀ v, VertUsed h₁ v → VertUsed h₂ v) : b8 h₂ ≤ b8 h₁ := by
  classical
  have h0 := h 0; have h1 := h 1
  simp only [b8]
  split_ifs <;> first | exact le_rfl | exact bot_le | tauto

private theorem b7_anti {p : ℝ≥0} (hp : p ≤ 1) {h₁ h₂ : History k24DiagGraph (Fin 9)}
    (h : ∀ v, VertUsed h₁ v → VertUsed h₂ v) : b7 p h₂ ≤ b7 p h₁ := by
  classical
  have h0 := h 0; have h1 := h 1; have h5 := h 5
  simp only [b7]
  split_ifs <;> first | exact le_rfl | exact bot_le | exact_mod_cast hp | tauto

private theorem b6_anti {p : ℝ≥0} (hp : p ≤ 1) {h₁ h₂ : History k24DiagGraph (Fin 9)}
    (h : ∀ v, VertUsed h₁ v → VertUsed h₂ v) : b6 p h₂ ≤ b6 p h₁ := by
  classical
  have h0 := h 0; have h1 := h 1
  simp only [b6]
  split_ifs <;> first | exact le_rfl | exact bot_le | exact_mod_cast hp | tauto

private theorem b5_anti {p q : ℝ≥0} (hp : p ≤ matchR p q) (hr : matchR p q ≤ 1)
    {h₁ h₂ : History k24DiagGraph (Fin 9)}
    (h : ∀ v, VertUsed h₁ v → VertUsed h₂ v) : b5 p q h₂ ≤ b5 p q h₁ := by
  classical
  have h0 := h 0; have h1 := h 1; have h4 := h 4
  simp only [b5]
  split_ifs <;> first
    | exact le_rfl | exact bot_le | exact_mod_cast hr | exact_mod_cast hp
    | exact_mod_cast le_trans hp hr | tauto

private theorem b4_anti {p q : ℝ≥0} (hr : matchR p q ≤ 1)
    {h₁ h₂ : History k24DiagGraph (Fin 9)}
    (h : ∀ v, VertUsed h₁ v → VertUsed h₂ v) : b4 p q h₂ ≤ b4 p q h₁ := by
  classical
  have h0 := h 0; have h1 := h 1
  simp only [b4]
  split_ifs <;> first | exact le_rfl | exact bot_le | exact_mod_cast hr | tauto

private theorem b3_anti {p q : ℝ≥0} (hr2 : matchR p q ≤ 1 - matchR p q)
    {h₁ h₂ : History k24DiagGraph (Fin 9)}
    (h : ∀ v, VertUsed h₁ v → VertUsed h₂ v) : b3 p q h₂ ≤ b3 p q h₁ := by
  classical
  have h0 := h 0; have h1 := h 1; have h3 := h 3
  have h1r : (1 - matchR p q : ℝ≥0) ≤ 1 := tsub_le_self
  have hr1 : matchR p q ≤ 1 := le_trans hr2 h1r
  simp only [b3]
  split_ifs <;> first
    | exact le_rfl | exact bot_le | exact_mod_cast h1r | exact_mod_cast hr1
    | exact_mod_cast hr2 | tauto

private theorem b2_anti {p q : ℝ≥0} {h₁ h₂ : History k24DiagGraph (Fin 9)}
    (h : ∀ v, VertUsed h₁ v → VertUsed h₂ v) : b2 p q h₂ ≤ b2 p q h₁ := by
  classical
  have h0 := h 0; have h1 := h 1
  have h1r : (1 - matchR p q : ℝ≥0) ≤ 1 := tsub_le_self
  simp only [b2]
  split_ifs <;> first | exact le_rfl | exact bot_le | exact_mod_cast h1r | tauto

private theorem vertUsed_cons_some_left {a : Fin 9} {w : WeightFn k24DiagGraph}
    {e : k24DiagGraph.edgeSet} {hist : History k24DiagGraph (Fin 9)} {v : Fin 6}
    (hv : v ∈ (e : Sym2 (Fin 6))) :
    VertUsed ((a, w, some e) :: hist) v :=
  (vertUsed_cons a w (some e) hist v).mpr (Or.inl ⟨e, rfl, hv⟩)

private theorem vertUsed_cons_some_of_not_mem {a : Fin 9} {w : WeightFn k24DiagGraph}
    {e : k24DiagGraph.edgeSet} {hist : History k24DiagGraph (Fin 9)} {v : Fin 6}
    (hv : v ∉ (e : Sym2 (Fin 6))) :
    VertUsed ((a, w, some e) :: hist) v ↔ VertUsed hist v := by
  rw [vertUsed_cons]
  simp [hv]

/-- Every online algorithm achieves expected weight at most `1` on the Theorem 1(b) single-minded
instance when agents arrive in order `[0, 1, 2, 3, 4, 5, 6, 7, 8]`. -/
theorem expectedWeightOrder_advMatch_le {p q ε : ℝ≥0}
    (hp : p < q) (hq : q < matchR p q) (hr : matchR p q < 1 / 2)
    (hp1 : p ≤ 1) (hq1 : q ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (alg : OnlineAlgorithm k24DiagGraph (Fin 9)) :
    expectedWeightOrder (advMatchDist p q ε hp1 hq1 hε1)
      [0, 1, 2, 3, 4, 5, 6, 7, 8] alg ≤ 1 := by
  classical
  have hr1 : matchR p q ≤ 1 := le_of_lt (lt_trans hr (by rw [← NNReal.coe_lt_coe]; norm_num))
  have hpr : p ≤ matchR p q := le_of_lt (lt_trans hp hq)
  have hr_le_1r : matchR p q ≤ 1 - matchR p q := by
    rw [le_tsub_iff_right hr1]
    have : (matchR p q : ℝ) < 1 / 2 := hr
    exact_mod_cast (by linarith : (matchR p q : ℝ) + matchR p q ≤ 1)
  have h_p_le_1p : p ≤ 1 - p := by
    rw [le_tsub_iff_right hp1]
    have h1 : (p : ℝ) < 1 / 2 := lt_trans (lt_trans hp hq) hr
    exact_mod_cast (by linarith : (p : ℝ) + p ≤ 1)
  have hr_eq_enn : ((q : ℝ≥0∞) * ((1 - p : ℝ≥0) : ℝ≥0∞)) +
      ((1 - q : ℝ≥0) : ℝ≥0∞) * (p : ℝ≥0∞) = (matchR p q : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1; simp only [matchR]; ring
  have h1p_p : ((1 - p : ℝ≥0) : ℝ≥0∞) + (p : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, tsub_add_cancel_of_le hp1, ENNReal.coe_one]
  have h1r_r : ((1 - matchR p q : ℝ≥0) : ℝ≥0∞) + (matchR p q : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, tsub_add_cancel_of_le hr1, ENNReal.coe_one]
  have hq_add : (q : ℝ≥0∞) + ((1 - q : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hq1, ENNReal.coe_one]
  have hp_add : (p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp1, ENNReal.coe_one]
  let D := advMatchDist p q ε hp1 hq1 hε1
  -- Step 8: edge {0, 1}
  have hstep8 : ∀ hist, expectedWeightFrom D alg [8] hist ≤ b8 hist := by
    intro hist
    rw [expectedWeightFrom_cons]
    simp only [D, advMatchDist, expectedWeightFrom_nil, add_zero]
    rw [tsum_twoPointPMF_mul]
    have hact : (∑' c, alg.choose hist 8 (singleEdgeWeight (k24Edge 8) (1 / ε)) c *
        ((c.elim (0 : ℝ≥0) (singleEdgeWeight (k24Edge 8) (1 / ε)) : ℝ≥0) : ℝ≥0∞)) ≤
        if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then ((1 / ε : ℝ≥0) : ℝ≥0∞) else 0 := by
      have h := tsum_choose_le alg hist 8 (singleEdgeWeight (k24Edge 8) (1 / ε)) (fun _ ↦ 0)
        (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then ((1 / ε : ℝ≥0) : ℝ≥0∞) else 0)
        bot_le (fun e he ↦ by
          simp only [singleEdgeWeight, add_zero]
          split_ifs with heq h01
          · exact le_rfl
          · exfalso; subst heq
            exact h01 ⟨(edgeAvailable_iff_not_vertUsed hist (k24Edge 8)).mp he 0 (by decide),
              (edgeAvailable_iff_not_vertUsed hist (k24Edge 8)).mp he 1 (by decide)⟩
          · exact bot_le
          · exact bot_le)
      simp only [add_zero] at h
      exact h
    have hzer : (∑' c, alg.choose hist 8 0 c * ((c.elim (0 : ℝ≥0) 0 : ℝ≥0) : ℝ≥0∞)) ≤ 0 := by
      have h0 := tsum_choose_le alg hist 8 0 (fun _ ↦ 0) 0 le_rfl (fun _ _ ↦ by simp)
      simp only [add_zero] at h0; exact h0
    calc
      _ ≤ (ε : ℝ≥0∞) * (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1
            then ((1 / ε : ℝ≥0) : ℝ≥0∞) else 0) + ((1 - ε : ℝ≥0) : ℝ≥0∞) * 0 := by gcongr
      _ = b8 hist := by
        simp only [b8, mul_zero, add_zero]
        split_ifs
        · rw [← ENNReal.coe_mul, mul_div_cancel₀ (1 : ℝ≥0) (ne_of_gt hε0), ENNReal.coe_one]
        · simp
  -- Step 7: edge {d, 1} = {5, 1}
  have hstep7 : ∀ hist, expectedWeightFrom D alg [7, 8] hist ≤ b7 p hist := by
    intro hist
    rw [expectedWeightFrom_cons]
    simp only [D, advMatchDist]
    rw [tsum_twoPointPMF_mul]
    have hzer := zero_weight_step_le alg hist 7
      (fun h ↦ expectedWeightFrom D alg [8] h) b8 (fun c ↦ hstep8 _) (fun _ _ h ↦ b8_anti h)
    have hact := single_edge_step_le alg hist 7 (k24Edge 7) 1
      (fun h ↦ expectedWeightFrom D alg [8] h) b8
      (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
        else if ¬ VertUsed hist 1 ∧ ¬ VertUsed hist 5 then 1 else 0)
      (fun c ↦ hstep8 _) (fun _ _ h ↦ b8_anti h)
      (by simp only [b8]; split_ifs <;> simp)
      (fun he ↦ by
        have h1 : ¬ VertUsed hist 1 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 7)).mp he 1 (by decide)
        have h5 : ¬ VertUsed hist 5 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 7)).mp he 5 (by decide)
        have hu1 : VertUsed ((7, singleEdgeWeight (k24Edge 7) 1, some (k24Edge 7)) :: hist) 1 :=
          vertUsed_cons_some_left (by decide)
        simp only [b8, hu1, and_false, not_true_eq_false, ↓reduceIte, h1, h5, and_self,
          not_false_eq_true, ENNReal.coe_one, add_zero]
        split_ifs <;> exact le_rfl)
    calc
      _ ≤ (p : ℝ≥0∞) * (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
            else if ¬ VertUsed hist 1 ∧ ¬ VertUsed hist 5 then 1 else 0) +
            ((1 - p : ℝ≥0) : ℝ≥0∞) * b8 hist := by gcongr
      _ = b7 p hist := by
        simp only [b7, b8]
        by_cases h0 : VertUsed hist 0 <;> by_cases h1 : VertUsed hist 1 <;>
          by_cases h5 : VertUsed hist 5
        all_goals simp only [h0, h1, h5, not_true_eq_false, not_false_eq_true,
          and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero, hp_add]
  -- Step 6: edge {d, 0} = {5, 0}
  have hstep6 : ∀ hist, expectedWeightFrom D alg [6, 7, 8] hist ≤ b6 p hist := by
    intro hist
    rw [expectedWeightFrom_cons]
    simp only [D, advMatchDist]
    rw [tsum_twoPointPMF_mul]
    have hzer := zero_weight_step_le alg hist 6
      (fun h ↦ expectedWeightFrom D alg [7, 8] h) (b7 p)
      (fun c ↦ hstep7 _) (fun _ _ h ↦ b7_anti hp1 h)
    have hact := single_edge_step_le alg hist 6 (k24Edge 6) 1
      (fun h ↦ expectedWeightFrom D alg [7, 8] h) (b7 p)
      (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
        else if ¬ VertUsed hist 0 then 1
        else if ¬ VertUsed hist 1 then (p : ℝ≥0∞) else 0)
      (fun c ↦ hstep7 _) (fun _ _ h ↦ b7_anti hp1 h)
      (by simp only [b7]
          split_ifs <;> first | exact le_rfl | exact bot_le | exact_mod_cast hp1 | tauto)
      (fun he ↦ by
        have h0 : ¬ VertUsed hist 0 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 6)).mp he 0 (by decide)
        have hu0 : VertUsed ((6, singleEdgeWeight (k24Edge 6) 1, some (k24Edge 6)) :: hist) 0 :=
          vertUsed_cons_some_left (by decide)
        have hu5 : VertUsed ((6, singleEdgeWeight (k24Edge 6) 1, some (k24Edge 6)) :: hist) 5 :=
          vertUsed_cons_some_left (by decide)
        simp only [b7, hu0, hu5, not_true_eq_false, false_and, and_false, ↓reduceIte,
          ENNReal.coe_one, add_zero, h0, not_false_eq_true]
        split_ifs <;> exact le_rfl)
    calc
      _ ≤ (p : ℝ≥0∞) * (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
            else if ¬ VertUsed hist 0 then 1
            else if ¬ VertUsed hist 1 then (p : ℝ≥0∞) else 0) +
            ((1 - p : ℝ≥0) : ℝ≥0∞) * b7 p hist := by gcongr
      _ ≤ b6 p hist := by
        have hpp : (p : ℝ≥0∞) * (p : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by
          simpa using mul_le_mul_right (a := (p : ℝ≥0∞)) (by exact_mod_cast hp1 : (p : ℝ≥0∞) ≤ 1)
        simp only [b6, b7]
        by_cases h0 : VertUsed hist 0 <;> by_cases h1 : VertUsed hist 1 <;>
          by_cases h5 : VertUsed hist 5
        all_goals simp only [h0, h1, h5, not_true_eq_false, not_false_eq_true,
          and_self, and_false, false_and, or_self, or_true, or_false,
          ↓reduceIte, mul_one, mul_zero, add_zero]
        all_goals first
          | exact le_rfl | (rw [hp_add]) | (rw [← add_mul, hp_add, one_mul]) | exact hpp
  -- Step 5: edge {c, 1} = {4, 1}
  have hstep5 : ∀ hist, expectedWeightFrom D alg [5, 6, 7, 8] hist ≤ b5 p q hist := by
    intro hist
    rw [expectedWeightFrom_cons]
    simp only [D, advMatchDist]
    rw [tsum_twoPointPMF_mul]
    have hzer := zero_weight_step_le alg hist 5
      (fun h ↦ expectedWeightFrom D alg [6, 7, 8] h) (b6 p)
      (fun c ↦ hstep6 _) (fun _ _ h ↦ b6_anti hp1 h)
    have hact := single_edge_step_le alg hist 5 (k24Edge 5) (1 - p)
      (fun h ↦ expectedWeightFrom D alg [6, 7, 8] h) (b6 p)
      (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
        else if ¬ VertUsed hist 1 ∧ ¬ VertUsed hist 4 then ((1 - p : ℝ≥0) : ℝ≥0∞)
        else if ¬ VertUsed hist 0 ∨ ¬ VertUsed hist 1 then (p : ℝ≥0∞) else 0)
      (fun c ↦ hstep6 _) (fun _ _ h ↦ b6_anti hp1 h)
      (by
        simp only [b6]
        split_ifs <;> first | exact le_rfl | exact bot_le | exact_mod_cast h_p_le_1p)
      (fun he ↦ by
        have h1 : ¬ VertUsed hist 1 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 5)).mp he 1 (by decide)
        have h4 : ¬ VertUsed hist 4 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 5)).mp he 4 (by decide)
        have hu1 : VertUsed ((5, singleEdgeWeight (k24Edge 5) (1 - p),
            some (k24Edge 5)) :: hist) 1 := vertUsed_cons_some_left (by decide)
        have hu0 : VertUsed ((5, singleEdgeWeight (k24Edge 5) (1 - p),
            some (k24Edge 5)) :: hist) 0 ↔ VertUsed hist 0 :=
          vertUsed_cons_some_of_not_mem (by decide)
        simp only [b6, hu1, hu0, not_true_eq_false, and_false, or_false, ↓reduceIte, h1, h4,
          and_self, not_false_eq_true]
        by_cases h0 : VertUsed hist 0
        · simp only [h0, not_true_eq_false, false_and, ↓reduceIte, add_zero, le_rfl]
        · simp only [h0, not_false_eq_true, and_self, ↓reduceIte, h1p_p, le_rfl])
    calc
      _ ≤ (q : ℝ≥0∞) * (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
            else if ¬ VertUsed hist 1 ∧ ¬ VertUsed hist 4 then ((1 - p : ℝ≥0) : ℝ≥0∞)
            else if ¬ VertUsed hist 0 ∨ ¬ VertUsed hist 1 then (p : ℝ≥0∞) else 0) +
            ((1 - q : ℝ≥0) : ℝ≥0∞) * b6 p hist := by gcongr
      _ = b5 p q hist := by
        simp only [b5, b6]
        by_cases h0 : VertUsed hist 0 <;> by_cases h1 : VertUsed hist 1 <;>
          by_cases h4 : VertUsed hist 4
        all_goals simp only [h0, h1, h4, not_true_eq_false, not_false_eq_true,
          and_self, and_false, false_and, or_self, or_true, or_false,
          ↓reduceIte, mul_one, mul_zero, add_zero]
        all_goals first | exact hq_add | exact hr_eq_enn | (rw [← add_mul, hq_add, one_mul])
  -- Step 4: edge {c, 0} = {4, 0}
  have hstep4 : ∀ hist, expectedWeightFrom D alg [4, 5, 6, 7, 8] hist ≤ b4 p q hist := by
    intro hist
    rw [expectedWeightFrom_cons]
    simp only [D, advMatchDist]
    rw [tsum_twoPointPMF_mul]
    have hzer := zero_weight_step_le alg hist 4
      (fun h ↦ expectedWeightFrom D alg [5, 6, 7, 8] h) (b5 p q)
      (fun c ↦ hstep5 _) (fun _ _ h ↦ b5_anti hpr hr1 h)
    have hact := single_edge_step_le alg hist 4 (k24Edge 4) (1 - p)
      (fun h ↦ expectedWeightFrom D alg [5, 6, 7, 8] h) (b5 p q)
      (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
        else if ¬ VertUsed hist 0 then ((1 - p : ℝ≥0) : ℝ≥0∞)
        else if ¬ VertUsed hist 1 then (matchR p q : ℝ≥0∞) else 0)
      (fun c ↦ hstep5 _) (fun _ _ h ↦ b5_anti hpr hr1 h)
      (by
        simp only [b5]
        split_ifs
        all_goals first
          | exact le_rfl | exact bot_le | exact_mod_cast h_p_le_1p | exact_mod_cast hpr | tauto)
      (fun he ↦ by
        have h0 : ¬ VertUsed hist 0 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 4)).mp he 0 (by decide)
        have hu0 : VertUsed ((4, singleEdgeWeight (k24Edge 4) (1 - p),
            some (k24Edge 4)) :: hist) 0 := vertUsed_cons_some_left (by decide)
        have hu4 : VertUsed ((4, singleEdgeWeight (k24Edge 4) (1 - p),
            some (k24Edge 4)) :: hist) 4 := vertUsed_cons_some_left (by decide)
        have hu1 : VertUsed ((4, singleEdgeWeight (k24Edge 4) (1 - p),
            some (k24Edge 4)) :: hist) 1 ↔ VertUsed hist 1 :=
          vertUsed_cons_some_of_not_mem (by decide)
        simp only [b5, hu0, hu4, hu1, not_true_eq_false, false_and, and_false, false_or,
          ↓reduceIte, h0, not_false_eq_true]
        by_cases h1 : VertUsed hist 1
        · simp only [h1, not_true_eq_false, and_false, ↓reduceIte, add_zero, le_rfl]
        · simp only [h1, not_false_eq_true, and_self, ↓reduceIte, h1p_p, le_rfl])
    calc
      _ ≤ (q : ℝ≥0∞) * (if ¬ VertUsed hist 0 ∧ ¬ VertUsed hist 1 then 1
            else if ¬ VertUsed hist 0 then ((1 - p : ℝ≥0) : ℝ≥0∞)
            else if ¬ VertUsed hist 1 then (matchR p q : ℝ≥0∞) else 0) +
            ((1 - q : ℝ≥0) : ℝ≥0∞) * b5 p q hist := by gcongr
      _ ≤ b4 p q hist := by
        have hpr_enn : (p : ℝ≥0∞) ≤ (matchR p q : ℝ≥0∞) := by exact_mod_cast hpr
        simp only [b4, b5]
        by_cases h0 : VertUsed hist 0 <;> by_cases h1 : VertUsed hist 1 <;>
          by_cases h4 : VertUsed hist 4
        all_goals simp only [h0, h1, h4, not_true_eq_false, not_false_eq_true,
          and_self, and_false, false_and, or_self, or_true, or_false,
          ↓reduceIte, mul_one, mul_zero, add_zero]
        all_goals first
          | exact le_rfl
          | (rw [hq_add])
          | (rw [hr_eq_enn])
          | (rw [← add_mul, hq_add, one_mul])
          | calc
              (q : ℝ≥0∞) * (matchR p q : ℝ≥0∞) + ((1 - q : ℝ≥0) : ℝ≥0∞) * (p : ℝ≥0∞)
                  ≤ (q : ℝ≥0∞) * (matchR p q : ℝ≥0∞) +
                      ((1 - q : ℝ≥0) : ℝ≥0∞) * (matchR p q : ℝ≥0∞) := by gcongr
              _ = (matchR p q : ℝ≥0∞) := by rw [← add_mul, hq_add, one_mul]
  -- Step 3: edge {b, 1} = {3, 1} (deterministic weight 1 - r)
  have hstep3 : ∀ hist, expectedWeightFrom D alg [3, 4, 5, 6, 7, 8] hist ≤ b3 p q hist := by
    intro hist
    rw [expectedWeightFrom_cons]
    simp only [D, advMatchDist, tsum_pure_mul]
    refine single_edge_step_le alg hist 3 (k24Edge 3) (1 - matchR p q)
      (fun h ↦ expectedWeightFrom D alg [4, 5, 6, 7, 8] h) (b4 p q) (b3 p q hist)
      (fun c ↦ hstep4 _) (fun _ _ h ↦ b4_anti hr1 h)
      (by
        simp only [b4, b3]
        split_ifs <;> first | exact le_rfl | exact bot_le | exact_mod_cast hr_le_1r)
      (fun he ↦ by
        have h1 : ¬ VertUsed hist 1 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 3)).mp he 1 (by decide)
        have h3 : ¬ VertUsed hist 3 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 3)).mp he 3 (by decide)
        have hu1 : VertUsed ((3, singleEdgeWeight (k24Edge 3) (1 - matchR p q),
            some (k24Edge 3)) :: hist) 1 := vertUsed_cons_some_left (by decide)
        have hu0 : VertUsed ((3, singleEdgeWeight (k24Edge 3) (1 - matchR p q),
            some (k24Edge 3)) :: hist) 0 ↔ VertUsed hist 0 :=
          vertUsed_cons_some_of_not_mem (by decide)
        simp only [b4, b3, hu1, hu0, not_true_eq_false, and_false, or_false, ↓reduceIte,
          h1, h3, and_self, not_false_eq_true]
        by_cases h0 : VertUsed hist 0
        · simp only [h0, not_true_eq_false, false_and, ↓reduceIte, add_zero, le_rfl]
        · simp only [h0, not_false_eq_true, and_self, ↓reduceIte, h1r_r, le_rfl])
  -- Step 2: edge {b, 0} = {3, 0} (deterministic weight 1 - r)
  have hstep2 : ∀ hist, expectedWeightFrom D alg [2, 3, 4, 5, 6, 7, 8] hist ≤ b2 p q hist := by
    intro hist
    rw [expectedWeightFrom_cons]
    simp only [D, advMatchDist, tsum_pure_mul]
    refine single_edge_step_le alg hist 2 (k24Edge 2) (1 - matchR p q)
      (fun h ↦ expectedWeightFrom D alg [3, 4, 5, 6, 7, 8] h) (b3 p q) (b2 p q hist)
      (fun c ↦ hstep3 _) (fun _ _ h ↦ b3_anti hr_le_1r h)
      (by
        simp only [b3, b2]
        split_ifs <;> first | exact le_rfl | exact_mod_cast hr_le_1r | tauto)
      (fun he ↦ by
        have h0 : ¬ VertUsed hist 0 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 2)).mp he 0 (by decide)
        have hu0 : VertUsed ((2, singleEdgeWeight (k24Edge 2) (1 - matchR p q),
            some (k24Edge 2)) :: hist) 0 := vertUsed_cons_some_left (by decide)
        have hu3 : VertUsed ((2, singleEdgeWeight (k24Edge 2) (1 - matchR p q),
            some (k24Edge 2)) :: hist) 3 := vertUsed_cons_some_left (by decide)
        have hu1 : VertUsed ((2, singleEdgeWeight (k24Edge 2) (1 - matchR p q),
            some (k24Edge 2)) :: hist) 1 ↔ VertUsed hist 1 :=
          vertUsed_cons_some_of_not_mem (by decide)
        simp only [b3, b2, hu0, hu3, hu1, not_true_eq_false, false_and, and_false, false_or,
          ↓reduceIte, h0, not_false_eq_true]
        by_cases h1 : VertUsed hist 1
        · simp only [h1, not_true_eq_false, and_false, true_or, ↓reduceIte, add_zero, le_rfl]
        · simp only [h1, not_false_eq_true, and_self, ↓reduceIte, h1r_r, le_rfl])
  -- Step 1: edge {a, 1} = {2, 1} (deterministic weight r)
  have hstep1 : ∀ hist, expectedWeightFrom D alg [1, 2, 3, 4, 5, 6, 7, 8] hist ≤ b2 p q hist := by
    intro hist
    rw [expectedWeightFrom_cons]
    simp only [D, advMatchDist, tsum_pure_mul]
    refine single_edge_step_le alg hist 1 (k24Edge 1) (matchR p q)
      (fun h ↦ expectedWeightFrom D alg [2, 3, 4, 5, 6, 7, 8] h) (b2 p q) (b2 p q hist)
      (fun c ↦ hstep2 _) (fun _ _ h ↦ b2_anti h) le_rfl
      (fun he ↦ by
        have h1 : ¬ VertUsed hist 1 :=
          (edgeAvailable_iff_not_vertUsed hist (k24Edge 1)).mp he 1 (by decide)
        have hu1 : VertUsed ((1, singleEdgeWeight (k24Edge 1) (matchR p q),
            some (k24Edge 1)) :: hist) 1 := vertUsed_cons_some_left (by decide)
        have hu0 : VertUsed ((1, singleEdgeWeight (k24Edge 1) (matchR p q),
            some (k24Edge 1)) :: hist) 0 ↔ VertUsed hist 0 :=
          vertUsed_cons_some_of_not_mem (e := k24Edge 1) (v := 0) (by decide)
        simp only [b2, hu1, hu0, not_true_eq_false, and_false, or_false, ↓reduceIte,
          h1, not_false_eq_true, or_true]
        by_cases h0 : VertUsed hist 0
        · simp only [h0, not_true_eq_false, false_and, ↓reduceIte, add_zero]
          exact_mod_cast hr_le_1r
        · simp only [h0, not_false_eq_true, and_self, ↓reduceIte]
          rw [add_comm, h1r_r])
  -- Step 0: edge {a, 0} = {2, 0} (deterministic weight r)
  rw [expectedWeightOrder_eq, expectedWeightFrom_cons]
  simp only [advMatchDist, tsum_pure_mul]
  refine single_edge_step_le alg [] 0 (k24Edge 0) (matchR p q)
    (fun h ↦ expectedWeightFrom D alg [1, 2, 3, 4, 5, 6, 7, 8] h) (b2 p q) 1
    (fun c ↦ hstep1 _) (fun _ _ h ↦ b2_anti h) (by simp [b2])
    (fun _ ↦ by
      let h0' : History k24DiagGraph (Fin 9) :=
        [(0, singleEdgeWeight (k24Edge 0) (matchR p q), some (k24Edge 0))]
      have hu0 : VertUsed h0' 0 := vertUsed_cons_some_left (by decide)
      have hu1 : ¬ VertUsed h0' 1 := by
        rw [vertUsed_cons_some_of_not_mem (e := k24Edge 0) (v := 1) (by decide)]
        exact not_vertUsed_nil 1
      change ((matchR p q : ℝ≥0∞) + b2 p q h0') ≤ 1
      simp only [b2, hu0, hu1, not_true_eq_false, false_and, not_false_eq_true, or_true,
        ↓reduceIte]
      rw [add_comm, h1r_r])

end AdvMatchDP

/-- The exact degree-5 offline optimal polynomial `F(p, q)` from Section 3 (`main.tex:403-404`). -/
@[expose] def advMatchPoly (p q : ℝ) : ℝ :=
  2 + 2 * p - 3 * p ^ 2 + p ^ 3 + 2 * q - 10 * p * q + 15 * p ^ 2 * q - 6 * p ^ 3 * q
    - 3 * q ^ 2 + 14 * p * q ^ 2 - 19 * p ^ 2 * q ^ 2 + 6 * p ^ 3 * q ^ 2
    + q ^ 3 - 4 * p * q ^ 3 + 4 * p ^ 2 * q ^ 3

private noncomputable def advMatchProfile (p q ε : ℝ≥0)
    (c0 c1 d0 d1 e01 : Bool) : Fin 9 → WeightFn k24DiagGraph
  | 0 => singleEdgeWeight (k24Edge 0) (matchR p q)
  | 1 => singleEdgeWeight (k24Edge 1) (matchR p q)
  | 2 => singleEdgeWeight (k24Edge 2) (1 - matchR p q)
  | 3 => singleEdgeWeight (k24Edge 3) (1 - matchR p q)
  | 4 => if c0 then singleEdgeWeight (k24Edge 4) (1 - p) else 0
  | 5 => if c1 then singleEdgeWeight (k24Edge 5) (1 - p) else 0
  | 6 => if d0 then singleEdgeWeight (k24Edge 6) 1 else 0
  | 7 => if d1 then singleEdgeWeight (k24Edge 7) 1 else 0
  | 8 => if e01 then singleEdgeWeight (k24Edge 8) (1 / ε) else 0

private def side0Agents : Finset (Fin 9) := {0, 2, 4, 6}
private def side1Agents : Finset (Fin 9) := {1, 3, 5, 7}

private theorem advMatch_allocationWeight_le_no_diag {p q ε : ℝ≥0}
    (c0 c1 d0 d1 : Bool) (M : Fin 9 → Option k24DiagGraph.edgeSet)
    (hM : IsFeasibleAllocation k24DiagGraph M) (B : ℝ≥0)
    (hsingle0 : ∀ a ∈ side0Agents,
      advMatchProfile p q ε c0 c1 d0 d1 false a (k24Edge a) ≤ B)
    (hsingle1 : ∀ a ∈ side1Agents,
      advMatchProfile p q ε c0 c1 d0 d1 false a (k24Edge a) ≤ B)
    (hpair : ∀ a₀ ∈ side0Agents, ∀ a₁ ∈ side1Agents,
      EdgesDisjoint (k24Edge a₀) (k24Edge a₁) →
        advMatchProfile p q ε c0 c1 d0 d1 false a₀ (k24Edge a₀) +
        advMatchProfile p q ε c0 c1 d0 d1 false a₁ (k24Edge a₁) ≤ B) :
    allocationWeight (advMatchProfile p q ε c0 c1 d0 d1 false) M ≤ B := by
  let w := advMatchProfile p q ε c0 c1 d0 d1 false
  have hterm : ∀ a : Fin 9,
      (M a).elim 0 (w a) = if M a = some (k24Edge a) then w a (k24Edge a) else 0 := by
    intro a
    cases h : M a with
    | none => simp
    | some e =>
      by_cases he : e = k24Edge a
      · subst he; simp
      · simp only [Option.elim_some, Option.some.injEq, he, ↓reduceIte]
        fin_cases a <;>
          first
            | exact singleEdgeWeight_of_ne _ he
            | (cases c0 <;> first | exact singleEdgeWeight_of_ne _ he | rfl)
            | (cases c1 <;> first | exact singleEdgeWeight_of_ne _ he | rfl)
            | (cases d0 <;> first | exact singleEdgeWeight_of_ne _ he | rfl)
            | (cases d1 <;> first | exact singleEdgeWeight_of_ne _ he | rfl)
  have h8 : (M 8).elim 0 (w 8) = 0 := by
    rw [hterm 8]; simp [w, advMatchProfile]
  have hmem0 : ∀ a ∈ side0Agents, (0 : Fin 6) ∈ (k24Edge a : Sym2 (Fin 6)) := by
    intro a ha; fin_cases a <;> revert ha <;> decide
  have hmem1 : ∀ a ∈ side1Agents, (1 : Fin 6) ∈ (k24Edge a : Sym2 (Fin 6)) := by
    intro a ha; fin_cases a <;> revert ha <;> decide
  have huniq0 : ∀ a b, a ∈ side0Agents → b ∈ side0Agents →
      M a = some (k24Edge a) → M b = some (k24Edge b) → a = b := by
    intro a b ha hb hMa hMb
    by_contra hne
    exact hM a b hne _ _ hMa hMb 0 (hmem0 a ha) (hmem0 b hb)
  have huniq1 : ∀ a b, a ∈ side1Agents → b ∈ side1Agents →
      M a = some (k24Edge a) → M b = some (k24Edge b) → a = b := by
    intro a b ha hb hMa hMb
    by_contra hne
    exact hM a b hne _ _ hMa hMb 1 (hmem1 a ha) (hmem1 b hb)
  have hsum_split : allocationWeight w M =
      (∑ a ∈ side0Agents, (M a).elim 0 (w a)) + (∑ a ∈ side1Agents, (M a).elim 0 (w a)) := by
    have huniv : (Finset.univ : Finset (Fin 9)) = insert 8 (side0Agents ∪ side1Agents) := by decide
    have hdisj : Disjoint side0Agents side1Agents := by decide
    have h8not : (8 : Fin 9) ∉ side0Agents ∪ side1Agents := by decide
    rw [allocationWeight_eq_sum, huniv, Finset.sum_insert h8not, Finset.sum_union hdisj, h8,
      zero_add]
  rw [hsum_split]
  by_cases ex0 : ∃ a₀ ∈ side0Agents, M a₀ = some (k24Edge a₀)
  · rcases ex0 with ⟨a₀, ha₀, hMa₀⟩
    have hsum0 : (∑ a ∈ side0Agents, (M a).elim 0 (w a)) = w a₀ (k24Edge a₀) := by
      rw [Finset.sum_eq_single a₀]
      · rw [hMa₀]; rfl
      · intro b hb hne
        rw [hterm b, ite_eq_right]
        exact fun hMb ↦ (hne (huniq0 b a₀ hb ha₀ hMb hMa₀)).elim
      · intro h; exact (h ha₀).elim
    by_cases ex1 : ∃ a₁ ∈ side1Agents, M a₁ = some (k24Edge a₁)
    · rcases ex1 with ⟨a₁, ha₁, hMa₁⟩
      have hsum1 : (∑ a ∈ side1Agents, (M a).elim 0 (w a)) = w a₁ (k24Edge a₁) := by
        rw [Finset.sum_eq_single a₁]
        · rw [hMa₁]; rfl
        · intro b hb hne
          rw [hterm b, ite_eq_right]
          exact fun hMb ↦ (hne (huniq1 b a₁ hb ha₁ hMb hMa₁)).elim
        · intro h; exact (h ha₁).elim
      have hne01 : a₀ ≠ a₁ := by
        intro heq; subst heq; fin_cases a₀ <;> revert ha₀ ha₁ <;> decide
      rw [hsum0, hsum1]
      exact hpair a₀ ha₀ a₁ ha₁ (hM a₀ a₁ hne01 _ _ hMa₀ hMa₁)
    · push Not at ex1
      have hsum1 : (∑ a ∈ side1Agents, (M a).elim 0 (w a)) = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [hterm b, ite_eq_right]
        exact fun hMb ↦ (ex1 b hb hMb).elim
      rw [hsum0, hsum1, add_zero]
      exact hsingle0 a₀ ha₀
  · push Not at ex0
    have hsum0 : (∑ a ∈ side0Agents, (M a).elim 0 (w a)) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [hterm b, ite_eq_right]
      exact fun hMb ↦ (ex0 b hb hMb).elim
    rw [hsum0, zero_add]
    by_cases ex1 : ∃ a₁ ∈ side1Agents, M a₁ = some (k24Edge a₁)
    · rcases ex1 with ⟨a₁, ha₁, hMa₁⟩
      have hsum1 : (∑ a ∈ side1Agents, (M a).elim 0 (w a)) = w a₁ (k24Edge a₁) := by
        rw [Finset.sum_eq_single a₁]
        · rw [hMa₁]; rfl
        · intro b hb hne
          rw [hterm b, ite_eq_right]
          exact fun hMb ↦ (hne (huniq1 b a₁ hb ha₁ hMb hMa₁)).elim
        · intro h; exact (h ha₁).elim
      rw [hsum1]
      exact hsingle1 a₁ ha₁
    · push Not at ex1
      have hsum1 : (∑ a ∈ side1Agents, (M a).elim 0 (w a)) = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [hterm b, ite_eq_right]
        exact fun hMb ↦ (ex1 b hb hMb).elim
      rw [hsum1]
      exact bot_le

private def optNoDiagVal (p q : ℝ≥0) (c0 c1 d0 d1 : Bool) : ℝ≥0 :=
  if (d0 && c1) || (c0 && d1) then 2 - p
  else if d0 || d1 then 2 - matchR p q
  else if c0 || c1 then 2 - p - matchR p q
  else 1

private theorem optValue_advMatch_no_diag {p q ε : ℝ≥0}
    (hp : p < q) (hq : q < matchR p q) (hr : matchR p q < 1 / 2)
    (c0 c1 d0 d1 : Bool) :
    optValue k24DiagGraph (advMatchProfile p q ε c0 c1 d0 d1 false) =
      optNoDiagVal p q c0 c1 d0 d1 := by
  have hr1 : matchR p q ≤ 1 := le_of_lt (lt_trans hr (by rw [← NNReal.coe_lt_coe]; norm_num))
  have hp1 : p ≤ 1 := le_of_lt (lt_trans (lt_trans hp hq) (lt_trans hr
    (by rw [← NNReal.coe_lt_coe]; norm_num)))
  have hpr : p < matchR p q := lt_trans hp hq
  have hr_half : (matchR p q : ℝ) < 1 / 2 := hr
  have hp_r : (p : ℝ) < matchR p q := hpr
  have hp0 : (0 : ℝ) ≤ p := p.2
  have hr0 : (0 : ℝ) ≤ matchR p q := (matchR p q).2
  have hp2 : p ≤ 2 := le_trans hp1 (by rw [← NNReal.coe_le_coe]; norm_num)
  have hr2 : matchR p q ≤ 2 := le_trans hr1 (by rw [← NNReal.coe_le_coe]; norm_num)
  have hr_le_2p : matchR p q ≤ 2 - p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub hp2]; push_cast; linarith
  have hwit_pair : ∀ (a₀ a₁ : Fin 9), a₀ ≠ a₁ → EdgesDisjoint (k24Edge a₀) (k24Edge a₁) →
      ∃ M : Fin 9 → Option k24DiagGraph.edgeSet, IsFeasibleAllocation k24DiagGraph M ∧
        allocationWeight (advMatchProfile p q ε c0 c1 d0 d1 false) M =
          advMatchProfile p q ε c0 c1 d0 d1 false a₀ (k24Edge a₀) +
          advMatchProfile p q ε c0 c1 d0 d1 false a₁ (k24Edge a₁) := by
    intro a₀ a₁ hne hdisj
    refine ⟨fun a ↦ if a = a₀ then some (k24Edge a₀)
      else if a = a₁ then some (k24Edge a₁) else none, ?_, ?_⟩
    · intro x y hxy ex ey hx hy
      dsimp only at hx hy
      by_cases hx0 : x = a₀
      · rw [hx0] at hx hxy
        simp only [↓reduceIte, Option.some.injEq] at hx
        subst hx
        have hy0 : y ≠ a₀ := hxy.symm
        by_cases hy1 : y = a₁
        · rw [hy1] at hy
          simp only [hne.symm, ↓reduceIte, Option.some.injEq] at hy
          subst hy
          exact hdisj
        · simp [hy0, hy1] at hy
      · by_cases hx1 : x = a₁
        · rw [hx1] at hx hxy
          simp only [hne.symm, ↓reduceIte, Option.some.injEq] at hx
          subst hx
          by_cases hy0 : y = a₀
          · rw [hy0] at hy
            simp only [↓reduceIte, Option.some.injEq] at hy
            subst hy
            exact edgesDisjoint_symm hdisj
          · have hy1 : y ≠ a₁ := hxy.symm
            simp [hy0, hy1] at hy
        · simp [hx0, hx1] at hx
    · simp only [allocationWeight_eq_sum]
      rw [Finset.sum_eq_add a₀ a₁ hne]
      · simp [hne.symm]
      · intro b _ ⟨hb0, hb1⟩; simp [hb0, hb1]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hval_eval : ∀ a : Fin 9,
      (advMatchProfile p q ε c0 c1 d0 d1 false a (k24Edge a) : ℝ) =
        match a with
        | 0 => (matchR p q : ℝ)
        | 1 => (matchR p q : ℝ)
        | 2 => 1 - (matchR p q : ℝ)
        | 3 => 1 - (matchR p q : ℝ)
        | 4 => if c0 then 1 - (p : ℝ) else 0
        | 5 => if c1 then 1 - (p : ℝ) else 0
        | 6 => if d0 then 1 else 0
        | 7 => if d1 then 1 else 0
        | 8 => 0 := by
    intro a
    fin_cases a
    · simp [advMatchProfile]
    · simp [advMatchProfile]
    · simp [advMatchProfile, NNReal.coe_sub hr1]
    · simp [advMatchProfile, NNReal.coe_sub hr1]
    · cases c0 <;> simp [advMatchProfile, NNReal.coe_sub hp1]
    · cases c1 <;> simp [advMatchProfile, NNReal.coe_sub hp1]
    · cases d0 <;> simp [advMatchProfile]
    · cases d1 <;> simp [advMatchProfile]
    · simp [advMatchProfile]
  have hval_le_one : ∀ a : Fin 9,
      (advMatchProfile p q ε c0 c1 d0 d1 false a (k24Edge a) : ℝ) ≤ 1 := by
    intro a; rw [hval_eval a]
    fin_cases a <;> dsimp only
    all_goals first | linarith | (split_ifs <;> linarith)
  have hopt_cast : (optNoDiagVal p q c0 c1 d0 d1 : ℝ) =
      if (d0 && c1) || (c0 && d1) then 2 - (p : ℝ)
      else if d0 || d1 then 2 - (matchR p q : ℝ)
      else if c0 || c1 then 2 - (p : ℝ) - (matchR p q : ℝ)
      else 1 := by
    simp only [optNoDiagVal]
    split_ifs <;> simp [NNReal.coe_sub hp2, NNReal.coe_sub hr2, NNReal.coe_sub hr_le_2p]
  have hopt_ge_one : (1 : ℝ) ≤ (optNoDiagVal p q c0 c1 d0 d1 : ℝ) := by
    rw [hopt_cast]; split_ifs <;> linarith
  refine optValue_eq_of_exists _ ?_ ?_
  · intro M hM
    refine advMatch_allocationWeight_le_no_diag c0 c1 d0 d1 M hM _ ?_ ?_ ?_
    · intro a _; rw [← NNReal.coe_le_coe]; exact le_trans (hval_le_one a) hopt_ge_one
    · intro a _; rw [← NNReal.coe_le_coe]; exact le_trans (hval_le_one a) hopt_ge_one
    · intro a₀ ha₀ a₁ ha₁ hdisj
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [hval_eval a₀, hval_eval a₁, hopt_cast]
      have ha₀' : a₀ = 0 ∨ a₀ = 2 ∨ a₀ = 4 ∨ a₀ = 6 := by
        fin_cases a₀ <;> first | (exfalso; revert ha₀; decide) | simp
      have ha₁' : a₁ = 1 ∨ a₁ = 3 ∨ a₁ = 5 ∨ a₁ = 7 := by
        fin_cases a₁ <;> first | (exfalso; revert ha₁; decide) | simp
      -- Check the 4 cases of `optNoDiagVal` first, then the 12 disjoint edge pairs.
      by_cases hA : (d0 && c1) || (c0 && d1)
      · simp only [hA, ↓reduceIte]
        rcases ha₀' with rfl | rfl | rfl | rfl <;> rcases ha₁' with rfl | rfl | rfl | rfl
        all_goals try (exfalso; revert hdisj; decide)
        all_goals dsimp only; try split_ifs
        all_goals linarith
      · simp only [hA]
        have hnot1 : ¬(d0 = true ∧ c1 = true) := fun h ↦ by simp [h.1, h.2] at hA
        have hnot2 : ¬(c0 = true ∧ d1 = true) := fun h ↦ by simp [h.1, h.2] at hA
        by_cases hB : d0 || d1
        · simp only [hB, ↓reduceIte]
          rcases ha₀' with rfl | rfl | rfl | rfl <;> rcases ha₁' with rfl | rfl | rfl | rfl
          all_goals first
            | (exfalso; revert hdisj; decide)
            | (dsimp only; split_ifs <;> first | linarith | tauto)
        · simp only [hB]
          have hd0 : d0 = false := by cases d0 <;> simp_all
          have hd1 : d1 = false := by cases d1 <;> simp_all
          by_cases hC : c0 || c1
          · simp only [hC, ↓reduceIte]
            rcases ha₀' with rfl | rfl | rfl | rfl <;> rcases ha₁' with rfl | rfl | rfl | rfl
            all_goals first
              | (exfalso; revert hdisj; decide)
              | (dsimp only; simp only [hd0, hd1, Bool.false_eq_true, ↓reduceIte]
                 split_ifs <;> linarith)
              | (dsimp only; simp only [hd0, hd1, Bool.false_eq_true, ↓reduceIte]; linarith)
          · simp only [hC]
            have hc0 : c0 = false := by cases c0 <;> simp_all
            have hc1 : c1 = false := by cases c1 <;> simp_all
            rcases ha₀' with rfl | rfl | rfl | rfl <;> rcases ha₁' with rfl | rfl | rfl | rfl
            all_goals first
              | (exfalso; revert hdisj; decide)
              | (dsimp only; simp only [hd0, hd1, hc0, hc1, Bool.false_eq_true, ↓reduceIte]
                 linarith)
  · by_cases h1 : d0 = true ∧ c1 = true
    · obtain ⟨M, hM, hW⟩ := hwit_pair 6 5 (by decide) (by decide)
      refine ⟨M, hM, ?_⟩
      rw [hW, ← NNReal.coe_inj]; push_cast
      rw [hval_eval 6, hval_eval 5, hopt_cast]
      simp [h1.1, h1.2]; ring
    · by_cases h2 : c0 = true ∧ d1 = true
      · obtain ⟨M, hM, hW⟩ := hwit_pair 4 7 (by decide) (by decide)
        refine ⟨M, hM, ?_⟩
        rw [hW, ← NNReal.coe_inj]; push_cast
        rw [hval_eval 4, hval_eval 7, hopt_cast]
        simp [h2.1, h2.2]; ring
      · have hA : ((d0 && c1) || (c0 && d1)) = false := by
          cases d0 <;> cases c1 <;> cases c0 <;> cases d1 <;> simp_all
        by_cases hd0 : d0 = true
        · obtain ⟨M, hM, hW⟩ := hwit_pair 6 3 (by decide) (by decide)
          refine ⟨M, hM, ?_⟩
          rw [hW, ← NNReal.coe_inj]; push_cast
          rw [hval_eval 6, hval_eval 3, hopt_cast, hA]
          simp [hd0]; ring
        · by_cases hd1 : d1 = true
          · obtain ⟨M, hM, hW⟩ := hwit_pair 2 7 (by decide) (by decide)
            refine ⟨M, hM, ?_⟩
            rw [hW, ← NNReal.coe_inj]; push_cast
            rw [hval_eval 2, hval_eval 7, hopt_cast, hA]
            simp [hd1]; ring
          · have hB : (d0 || d1) = false := by cases d0 <;> cases d1 <;> simp_all
            by_cases hc0 : c0 = true
            · obtain ⟨M, hM, hW⟩ := hwit_pair 4 3 (by decide) (by decide)
              refine ⟨M, hM, ?_⟩
              rw [hW, ← NNReal.coe_inj]; push_cast
              rw [hval_eval 4, hval_eval 3, hopt_cast, hA, hB]
              simp [hc0]; ring
            · by_cases hc1 : c1 = true
              · obtain ⟨M, hM, hW⟩ := hwit_pair 2 5 (by decide) (by decide)
                refine ⟨M, hM, ?_⟩
                rw [hW, ← NNReal.coe_inj]; push_cast
                rw [hval_eval 2, hval_eval 5, hopt_cast, hA, hB]
                simp [hc1]; ring
              · have hC : (c0 || c1) = false := by cases c0 <;> cases c1 <;> simp_all
                obtain ⟨M, hM, hW⟩ := hwit_pair 0 3 (by decide) (by decide)
                refine ⟨M, hM, ?_⟩
                rw [hW, ← NNReal.coe_inj]; push_cast
                rw [hval_eval 0, hval_eval 3, hopt_cast, hA, hB, hC]
                simp

private theorem optValue_advMatch_diag {p q ε : ℝ≥0}
    (hp : p < q) (hq : q < matchR p q) (hr : matchR p q < 1 / 2)
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (c0 c1 d0 d1 : Bool) :
    optValue k24DiagGraph (advMatchProfile p q ε c0 c1 d0 d1 true) = 1 / ε := by
  have h2le : (2 : ℝ≥0) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0, ← NNReal.coe_le_coe]
    have hεr : (ε : ℝ) ≤ 1 / 2 := hε2
    push_cast; linarith
  refine optValue_eq_of_exists _ ?_ ?_
  · intro M hM
    by_cases h8 : M 8 = some (k24Edge 8)
    · have hother : ∀ a : Fin 9, a ≠ 8 → M a = none := by
        intro a ha
        cases hMa : M a with
        | none => rfl
        | some e =>
          have hdisj := hM 8 a ha.symm (k24Edge 8) e h8 hMa
          rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v =>
            have hmem : (0 : Fin 6) ∈ (k24Edge 8 : Sym2 (Fin 6)) := by decide
            have hmem1 : (1 : Fin 6) ∈ (k24Edge 8 : Sym2 (Fin 6)) := by decide
            have hu0 : u ≠ 0 := fun h ↦ hdisj 0 hmem (h ▸ Sym2.mem_mk_left u v)
            have hu1 : u ≠ 1 := fun h ↦ hdisj 1 hmem1 (h ▸ Sym2.mem_mk_left u v)
            have hv0 : v ≠ 0 := fun h ↦ hdisj 0 hmem (h ▸ Sym2.mem_mk_right u v)
            have hv1 : v ≠ 1 := fun h ↦ hdisj 1 hmem1 (h ▸ Sym2.mem_mk_right u v)
            have hadj : k24DiagGraph.Adj u v := hs
            rcases hadj.2 with hlt | hlt <;> omega
      simp only [allocationWeight_eq_sum]
      rw [Finset.sum_eq_single 8]
      · simp [h8, advMatchProfile]
      · intro b _ hb; simp [hother b hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have heq : allocationWeight (advMatchProfile p q ε c0 c1 d0 d1 true) M =
          allocationWeight (advMatchProfile p q ε c0 c1 d0 d1 false) M := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a = 8
        · subst ha
          cases hMa : M 8 with
          | none => simp
          | some e =>
            have hne : e ≠ k24Edge 8 := fun h ↦ h8 (by rw [hMa, h])
            simp [advMatchProfile, singleEdgeWeight_of_ne _ hne]
        · fin_cases a <;> first | exact (ha rfl).elim | rfl
      rw [heq]
      have hle := le_optValue (advMatchProfile p q ε c0 c1 d0 d1 false) hM
      rw [optValue_advMatch_no_diag hp hq hr] at hle
      refine le_trans hle (le_trans ?_ h2le)
      simp only [optNoDiagVal]
      split_ifs <;> first | exact tsub_le_self | (exact le_trans tsub_le_self tsub_le_self) |
        (rw [← NNReal.coe_le_coe]; norm_num)
  · refine ⟨fun a ↦ if a = 8 then some (k24Edge 8) else none, ?_, ?_⟩
    · intro a₁ a₂ hne e₁ e₂ h₁ h₂
      dsimp only at h₁ h₂
      by_cases h1 : a₁ = 8 <;> by_cases h2 : a₂ = 8
      · exact (hne (h1.trans h2.symm)).elim
      · simp [h2] at h₂
      · simp [h1] at h₁
      · simp [h1] at h₁
    · simp only [allocationWeight_eq_sum]
      rw [Finset.sum_eq_single 8]
      · simp [advMatchProfile]
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim

private theorem advMatchPoly_ge_two {p q : ℝ≥0}
    (hp : p < q) (hq : q < matchR p q) (hr : matchR p q < 1 / 2) :
    2 ≤ advMatchPoly p q := by
  have hp1 : p ≤ 1 := le_of_lt (lt_trans (lt_trans hp hq) (lt_trans hr
    (by rw [← NNReal.coe_lt_coe]; norm_num)))
  have hq1 : q ≤ 1 := le_of_lt (lt_trans hq (lt_trans hr (by rw [← NNReal.coe_lt_coe]; norm_num)))
  have hp0 : (0 : ℝ) ≤ p := p.2
  have hq0 : (0 : ℝ) ≤ q := q.2
  have h1 : (p : ℝ) ≤ 1 := hp1
  have h2 : (q : ℝ) ≤ 1 := hq1
  have hr' : (matchR p q : ℝ) = (1 - (p : ℝ)) * q + (1 - q) * p := by
    simp only [matchR]; push_cast [NNReal.coe_sub hp1, NNReal.coe_sub hq1]; ring
  have hpoly_eq : advMatchPoly p q - 1 =
      (2 - (p : ℝ)) * ((p : ℝ) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2) + 2 * p * (1 - p) * q) +
      (2 - (matchR p q : ℝ)) * ((p : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 + 2 * p * (1 - p) * (1 - q)) +
      (2 - p - (matchR p q : ℝ)) * ((1 - (p : ℝ)) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2)) +
      1 * ((1 - (p : ℝ)) ^ 2 * (1 - (q : ℝ)) ^ 2) := by
    rw [hr', advMatchPoly]; ring
  have hsum1 :
      ((p : ℝ) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2) + 2 * p * (1 - p) * q) +
      ((p : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 + 2 * p * (1 - p) * (1 - q)) +
      ((1 - (p : ℝ)) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2)) +
      ((1 - (p : ℝ)) ^ 2 * (1 - (q : ℝ)) ^ 2) = 1 := by ring
  have hhr : (matchR p q : ℝ) < 1 / 2 := hr
  have hqsq : 0 ≤ 1 - (1 - (q : ℝ)) ^ 2 := by nlinarith
  have h1p : 0 ≤ 1 - (p : ℝ) := by linarith
  have h1q : 0 ≤ 1 - (q : ℝ) := by linarith
  have hc1 : 1 ≤ 2 - (p : ℝ) := by linarith
  have hc2 : 1 ≤ 2 - (matchR p q : ℝ) := by linarith
  have hc3 : 1 ≤ 2 - (p : ℝ) - (matchR p q : ℝ) := by
    have : (p : ℝ) < 1 / 2 := lt_trans (lt_trans hp hq) hr
    linarith
  have ha1 : 0 ≤ (p : ℝ) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2) + 2 * p * (1 - p) * q :=
    add_nonneg (mul_nonneg (sq_nonneg _) hqsq) (by positivity)
  have ha2 : 0 ≤ (p : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 + 2 * p * (1 - p) * (1 - q) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  have ha3 : 0 ≤ (1 - (p : ℝ)) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2) :=
    mul_nonneg (sq_nonneg _) hqsq
  have ha4 : 0 ≤ (1 - (p : ℝ)) ^ 2 * (1 - (q : ℝ)) ^ 2 := by positivity
  nlinarith

/-- Exact expected offline optimal weight of the Theorem 1(b) instance:
`E[OPT] = 1 + (1 - ε) * (advMatchPoly p q - 1)` for all valid `(p, q)` and `0 < ε ≤ 1/2`. -/
theorem expectedOpt_advMatch_eq {p q ε : ℝ≥0}
    (hp : p < q) (hq : q < matchR p q) (hr : matchR p q < 1 / 2)
    (hp1 : p ≤ 1) (hq1 : q ≤ 1) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hε1 : ε ≤ 1) :
    expectedOpt k24DiagGraph (advMatchDist p q ε hp1 hq1 hε1) =
      ENNReal.ofReal (1 + (1 - (ε : ℝ)) * (advMatchPoly p q - 1)) := by
  have hr1 : matchR p q ≤ 1 := le_of_lt (lt_trans hr (by rw [← NNReal.coe_lt_coe]; norm_num))
  have hp2 : p ≤ 2 := le_trans hp1 (by rw [← NNReal.coe_le_coe]; norm_num)
  have hr2 : matchR p q ≤ 2 := le_trans hr1 (by rw [← NNReal.coe_le_coe]; norm_num)
  let ν : Fin 9 → PMF Bool
    | 0 => PMF.pure true
    | 1 => PMF.pure true
    | 2 => PMF.pure true
    | 3 => PMF.pure true
    | 4 => bernoulliPMF q hq1
    | 5 => bernoulliPMF q hq1
    | 6 => bernoulliPMF p hp1
    | 7 => bernoulliPMF p hp1
    | 8 => bernoulliPMF ε hε1
  let f : Fin 9 → Bool → WeightFn k24DiagGraph
    | 0, _ => singleEdgeWeight (k24Edge 0) (matchR p q)
    | 1, _ => singleEdgeWeight (k24Edge 1) (matchR p q)
    | 2, _ => singleEdgeWeight (k24Edge 2) (1 - matchR p q)
    | 3, _ => singleEdgeWeight (k24Edge 3) (1 - matchR p q)
    | 4, b => if b then singleEdgeWeight (k24Edge 4) (1 - p) else 0
    | 5, b => if b then singleEdgeWeight (k24Edge 5) (1 - p) else 0
    | 6, b => if b then singleEdgeWeight (k24Edge 6) 1 else 0
    | 7, b => if b then singleEdgeWeight (k24Edge 7) 1 else 0
    | 8, b => if b then singleEdgeWeight (k24Edge 8) (1 / ε) else 0
  have hmap_pure : ∀ (g : Bool → WeightFn k24DiagGraph) (x : Bool),
      (PMF.pure x).map g = PMF.pure (g x) := by
    intro g x
    ext y
    rw [PMF.map_apply, tsum_eq_single x]
    · simp [PMF.pure_apply]
    · intro b hb; simp [PMF.pure_apply, hb]
  have hdist : advMatchDist p q ε hp1 hq1 hε1 = fun a ↦ (ν a).map (f a) := by
    funext a
    fin_cases a
    · exact (hmap_pure (f 0) true).symm
    · exact (hmap_pure (f 1) true).symm
    · exact (hmap_pure (f 2) true).symm
    · exact (hmap_pure (f 3) true).symm
    · simp [advMatchDist, ν, f, twoPointPMF_eq]
    · simp [advMatchDist, ν, f, twoPointPMF_eq]
    · simp [advMatchDist, ν, f, twoPointPMF_eq]
    · simp [advMatchDist, ν, f, twoPointPMF_eq]
    · simp [advMatchDist, ν, f, twoPointPMF_eq]
  rw [hdist, expectedOpt_map, tsum_fintype]
  have hfactor :
      (∑ z : Fin 9 → Bool, jointDist ν z * (optValue k24DiagGraph (fun a ↦ f a (z a)) : ℝ≥0∞)) =
      ∑ c0 : Bool, ∑ c1 : Bool, ∑ d0 : Bool, ∑ d1 : Bool, ∑ e01 : Bool,
        bernoulliPMF q hq1 c0 * bernoulliPMF q hq1 c1 *
          bernoulliPMF p hp1 d0 * bernoulliPMF p hp1 d1 * bernoulliPMF ε hε1 e01 *
          (optValue k24DiagGraph (advMatchProfile p q ε c0 c1 d0 d1 e01) : ℝ≥0∞) := by
    let g : Bool → Bool → Bool → Bool → Bool → Fin 9 → Bool :=
      fun c0 c1 d0 d1 e01 a ↦ match a with
        | 0 => true | 1 => true | 2 => true | 3 => true
        | 4 => c0 | 5 => c1 | 6 => d0 | 7 => d1 | 8 => e01
    have hzero : ∀ z : Fin 9 → Bool,
        (z 0 ≠ true ∨ z 1 ≠ true ∨ z 2 ≠ true ∨ z 3 ≠ true) → jointDist ν z = 0 := by
      intro z hz
      rw [jointDist_apply]
      rcases hz with h | h | h | h
      · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 9)) (by simp [ν, h])
      · exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 9)) (by simp [ν, h])
      · exact Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 9)) (by simp [ν, h])
      · exact Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 9)) (by simp [ν, h])
    let emb : (Bool × Bool × Bool × Bool × Bool) ↪ (Fin 9 → Bool) :=
      { toFun := fun t ↦ g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
        inj' := by
          rintro ⟨a1, b1, c1, d1, e1⟩ ⟨a2, b2, c2, d2, e2⟩ h
          have h4 := congrFun h 4; have h5 := congrFun h 5
          have h6 := congrFun h 6; have h7 := congrFun h 7; have h8 := congrFun h 8
          simp only [g] at h4 h5 h6 h7 h8
          simp [h4, h5, h6, h7, h8] }
    have hemb : ∀ t a, emb t a = g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 a := fun _ _ ↦ rfl
    have hsum_img :
        (∑ z : Fin 9 → Bool, jointDist ν z * (optValue k24DiagGraph (fun a ↦ f a (z a)) : ℝ≥0∞)) =
        ∑ t : Bool × Bool × Bool × Bool × Bool,
          jointDist ν (emb t) * (optValue k24DiagGraph (fun a ↦ f a (emb t a)) : ℝ≥0∞) := by
      let F : (Fin 9 → Bool) → ℝ≥0∞ :=
        fun z ↦ jointDist ν z * (optValue k24DiagGraph (fun a ↦ f a (z a)) : ℝ≥0∞)
      change ∑ z, F z = ∑ t, F (emb t)
      rw [← Finset.sum_map Finset.univ emb F]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro z _ hnot
      by_cases hall : z 0 = true ∧ z 1 = true ∧ z 2 = true ∧ z 3 = true
      · exfalso
        apply hnot
        rw [Finset.mem_map]
        refine ⟨(z 4, z 5, z 6, z 7, z 8), Finset.mem_univ _, ?_⟩
        funext a
        rw [hemb]
        fin_cases a <;> simp [g, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
      · have hne : z 0 ≠ true ∨ z 1 ≠ true ∨ z 2 ≠ true ∨ z 3 ≠ true := by tauto
        simp only [F, hzero z hne, zero_mul]
    rw [hsum_img]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun c1 _ ↦
      Finset.sum_congr rfl fun d0 _ ↦ Finset.sum_congr rfl fun d1 _ ↦
        Finset.sum_congr rfl fun e01 _ ↦ ?_
    have hprof : (fun a ↦ f a (emb (c0, c1, d0, d1, e01) a)) =
        advMatchProfile p q ε c0 c1 d0 d1 e01 := by
      funext a
      fin_cases a <;> rfl
    rw [hprof]
    congr 1
    have huniv9 : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [jointDist_apply, huniv9]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, hemb, g, ν, PMF.pure_apply_self, one_mul]
    ring
  rw [hfactor]
  have hval : ∀ c0 c1 d0 d1,
      (∑ e01 : Bool,
        bernoulliPMF q hq1 c0 * bernoulliPMF q hq1 c1 *
          bernoulliPMF p hp1 d0 * bernoulliPMF p hp1 d1 * bernoulliPMF ε hε1 e01 *
          (optValue k24DiagGraph (advMatchProfile p q ε c0 c1 d0 d1 e01) : ℝ≥0∞)) =
      bernoulliPMF q hq1 c0 * bernoulliPMF q hq1 c1 *
        bernoulliPMF p hp1 d0 * bernoulliPMF p hp1 d1 *
        (1 + ((1 - ε : ℝ≥0) : ℝ≥0∞) * (optNoDiagVal p q c0 c1 d0 d1 : ℝ≥0∞)) := by
    intro c0 c1 d0 d1
    rw [Fintype.sum_bool, optValue_advMatch_diag hp hq hr hε0 hε2,
      optValue_advMatch_no_diag hp hq hr]
    simp only [bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true]
    rw [mul_add, mul_one]
    congr 1
    · rw [mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ (1 : ℝ≥0) (ne_of_gt hε0),
        ENNReal.coe_one, mul_one]
    · ring
  simp_rw [hval]
  have hpull :
      (∑ c0 : Bool, ∑ c1 : Bool, ∑ d0 : Bool, ∑ d1 : Bool,
        bernoulliPMF q hq1 c0 * bernoulliPMF q hq1 c1 *
          bernoulliPMF p hp1 d0 * bernoulliPMF p hp1 d1 *
          (1 + ((1 - ε : ℝ≥0) : ℝ≥0∞) * (optNoDiagVal p q c0 c1 d0 d1 : ℝ≥0∞))) =
      1 + ((1 - ε : ℝ≥0) : ℝ≥0∞) *
        (∑ c0 : Bool, ∑ c1 : Bool, ∑ d0 : Bool, ∑ d1 : Bool,
          bernoulliPMF q hq1 c0 * bernoulliPMF q hq1 c1 *
            bernoulliPMF p hp1 d0 * bernoulliPMF p hp1 d1 *
            (optNoDiagVal p q c0 c1 d0 d1 : ℝ≥0∞)) := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
    congr 1
    · simp only [Fintype.sum_bool, bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true]
      have hq' : (q : ℝ≥0∞) + ((1 - q : ℝ≥0) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le hq1, ENNReal.coe_one]
      have hp' : (p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp1, ENNReal.coe_one]
      calc
        _ = ((q : ℝ≥0∞) + ((1 - q : ℝ≥0) : ℝ≥0∞)) * ((q : ℝ≥0∞) + ((1 - q : ℝ≥0) : ℝ≥0∞)) *
              ((p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞)) * ((p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞)) := by
          ring
        _ = 1 := by rw [hq', hp']; ring
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun c1 _ ↦
        Finset.sum_congr rfl fun d0 _ ↦ Finset.sum_congr rfl fun d1 _ ↦ ?_
      ring
  rw [hpull]
  have h16 :
      (∑ c0 : Bool, ∑ c1 : Bool, ∑ d0 : Bool, ∑ d1 : Bool,
        bernoulliPMF q hq1 c0 * bernoulliPMF q hq1 c1 *
          bernoulliPMF p hp1 d0 * bernoulliPMF p hp1 d1 *
          (optNoDiagVal p q c0 c1 d0 d1 : ℝ≥0∞)) =
      ENNReal.ofReal (advMatchPoly p q - 1) := by
    have hnn :
        (∑ c0 : Bool, ∑ c1 : Bool, ∑ d0 : Bool, ∑ d1 : Bool,
          bernoulliPMF q hq1 c0 * bernoulliPMF q hq1 c1 *
            bernoulliPMF p hp1 d0 * bernoulliPMF p hp1 d1 *
            (optNoDiagVal p q c0 c1 d0 d1 : ℝ≥0∞)) =
        ((∑ c0 : Bool, ∑ c1 : Bool, ∑ d0 : Bool, ∑ d1 : Bool,
          (if c0 then q else 1 - q) * (if c1 then q else 1 - q) *
            (if d0 then p else 1 - p) * (if d1 then p else 1 - p) *
            optNoDiagVal p q c0 c1 d0 d1 : ℝ≥0) : ℝ≥0∞) := by
      simp only [Fintype.sum_bool, bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true,
        ENNReal.coe_add, ENNReal.coe_mul]
    rw [hnn, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    have hsub : matchR p q ≤ 2 - p := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hp2]
      have : (matchR p q : ℝ) < 1 / 2 := hr
      have : (p : ℝ) ≤ 1 := hp1
      push_cast; linarith
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, optNoDiagVal,
      Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false]
    push_cast [NNReal.coe_sub hp1, NNReal.coe_sub hq1, NNReal.coe_sub hr1,
      NNReal.coe_sub hp2, NNReal.coe_sub hr2, NNReal.coe_sub hsub]
    simp only [matchR, advMatchPoly]
    push_cast [NNReal.coe_sub hp1, NNReal.coe_sub hq1]
    ring
  rw [h16]
  have h1e : ((1 - ε : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (ε : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hε1, NNReal.coe_one]
  rw [h1e, ← ENNReal.ofReal_mul (by linarith [show (ε : ℝ) ≤ 1 from hε1])]
  have hpoly_ge : 2 ≤ advMatchPoly p q := advMatchPoly_ge_two hp hq hr
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)
    (mul_nonneg (by linarith [show (ε : ℝ) ≤ 1 from hε1]) (by linarith))]

/-- Parametric **Theorem 1(b)**: for every `(p, q)` satisfying equation (1) of Section 3 and every
`γ > 1 / advMatchPoly p q`, there exists a simple-graph edge-arrival prophet matching instance on
which no online algorithm achieves competitiveness `γ`. -/
theorem theorem_1b_adversarial_matching_parametric {p q : ℝ≥0}
    (hp : p < q) (hq : q < matchR p q) (hr : matchR p q < 1 / 2)
    {γ : ℝ} (hγ : 1 / advMatchPoly p q < γ) :
    ∃ (ε : ℝ≥0) (hp1 : p ≤ 1) (hq1 : q ≤ 1) (hε1 : ε ≤ 1),
      IsSimpleEdgeArrival (advMatchDist p q ε hp1 hq1 hε1) ∧
      0 < expectedOpt k24DiagGraph (advMatchDist p q ε hp1 hq1 hε1) ∧
      expectedOpt k24DiagGraph (advMatchDist p q ε hp1 hq1 hε1) ≠ ⊤ ∧
      ∀ alg : OnlineAlgorithm k24DiagGraph (Fin 9),
        expectedWeightOrder (advMatchDist p q ε hp1 hq1 hε1)
          [0, 1, 2, 3, 4, 5, 6, 7, 8] alg <
          ENNReal.ofReal γ * expectedOpt k24DiagGraph (advMatchDist p q ε hp1 hq1 hε1) := by
  have hp1 : p ≤ 1 := le_of_lt (lt_trans (lt_trans hp hq) (lt_trans hr
    (by rw [← NNReal.coe_lt_coe]; norm_num)))
  have hq1 : q ≤ 1 := le_of_lt (lt_trans hq (lt_trans hr (by rw [← NNReal.coe_lt_coe]; norm_num)))
  have hF_ge_two : 2 ≤ advMatchPoly p q := advMatchPoly_ge_two hp hq hr
  have hF_pos : 0 < advMatchPoly p q := by linarith
  have hγpos : 0 < γ := lt_trans (div_pos one_pos hF_pos) hγ
  have hγF : 1 < γ * advMatchPoly p q := (div_lt_iff₀ hF_pos).mp hγ
  let δ : ℝ := (γ * advMatchPoly p q - 1) / (2 * γ * (advMatchPoly p q - 1))
  have hδpos : 0 < δ := by
    dsimp only [δ]
    exact div_pos (by linarith) (by nlinarith)
  let εr : ℝ := min (1 / 2) δ
  have hεr_pos : 0 < εr := lt_min (by norm_num) hδpos
  have hεr_le : εr ≤ 1 / 2 := min_le_left _ _
  let ε : ℝ≥0 := ⟨εr, le_of_lt hεr_pos⟩
  have hε0 : 0 < ε := hεr_pos
  have hε2 : ε ≤ 1 / 2 := hεr_le
  have hε1 : ε ≤ 1 := le_trans hε2 (by rw [← NNReal.coe_le_coe]; norm_num)
  refine ⟨ε, hp1, hq1, hε1, isSimpleEdgeArrival_advMatchDist p q ε hp1 hq1 hε1, ?_, ?_, ?_⟩
  · rw [expectedOpt_advMatch_eq hp hq hr hp1 hq1 hε0 hε2 hε1]
    exact ENNReal.ofReal_pos.mpr (by nlinarith [show (ε : ℝ) ≤ 1 / 2 from hε2])
  · rw [expectedOpt_advMatch_eq hp hq hr hp1 hq1 hε0 hε2 hε1]
    exact ENNReal.ofReal_ne_top
  · intro alg
    refine lt_of_le_of_lt (expectedWeightOrder_advMatch_le hp hq hr hp1 hq1 hε0 hε1 alg) ?_
    rw [expectedOpt_advMatch_eq hp hq hr hp1 hq1 hε0 hε2 hε1,
      ← ENNReal.ofReal_mul (le_of_lt hγpos), ← ENNReal.ofReal_one]
    have hopt_pos : 0 < 1 + (1 - (ε : ℝ)) * (advMatchPoly p q - 1) := by
      nlinarith [show (ε : ℝ) ≤ 1 / 2 from hε2]
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγpos hopt_pos)).mpr ?_
    have hε_le_δ : (ε : ℝ) ≤ δ := min_le_right _ _
    have hmul : γ * (advMatchPoly p q - 1) * (ε : ℝ) ≤ (γ * advMatchPoly p q - 1) / 2 := by
      have h1 : γ * (advMatchPoly p q - 1) * (ε : ℝ) ≤ γ * (advMatchPoly p q - 1) * δ :=
        mul_le_mul_of_nonneg_left hε_le_δ (by nlinarith)
      have h2 : γ * (advMatchPoly p q - 1) * δ = (γ * advMatchPoly p q - 1) / 2 := by
        dsimp only [δ]
        have hne1 : γ ≠ 0 := ne_of_gt hγpos
        have hne2 : advMatchPoly p q - 1 ≠ 0 := by linarith
        field_simp
      linarith
    nlinarith

/-- Concrete rational evaluation showing `1 / F(149/500, 9/25) < 0.418928` strictly. -/
theorem inv_advMatchPoly_witness_lt :
    1 / advMatchPoly (149 / 500) (9 / 25) < (418928 : ℝ) / 1000000 := by
  unfold advMatchPoly
  norm_num

/-- Verification that the rounded parameter pair `(0.299130, 0.364352)` printed on line 408 of
`main.tex` gives `1 / F > 0.418928`, whereas maximizing `F(p, q)` (e.g. at `(0.298, 0.36)`)
gives `1 / F < 0.418928`. -/
theorem inv_advMatchPoly_printed_params_gt :
    (418928 : ℝ) / 1000000 < (advMatchPoly (299130 / 1000000) (364352 / 1000000))⁻¹ := by
  unfold advMatchPoly
  norm_num

/-- **Theorem 1(b)** (`thm:upper-bounds-matching-adversarial`, part (b)):
No online algorithm for the prophet matching problem achieves a competitiveness `≥ 0.418928`
(and in particular, none strictly larger than `0.418928`). -/
theorem theorem_1b_adversarial_matching_upper_bound {γ : ℝ}
    (hγ : (418928 : ℝ) / 1000000 ≤ γ) :
    ∃ (D : Fin 9 → PMF (WeightFn k24DiagGraph)),
      IsSimpleEdgeArrival D ∧
      IsSingleMinded D ∧
      0 < expectedOpt k24DiagGraph D ∧
      expectedOpt k24DiagGraph D ≠ ⊤ ∧
      ∀ alg : OnlineAlgorithm k24DiagGraph (Fin 9),
        expectedWeightOrder D [0, 1, 2, 3, 4, 5, 6, 7, 8] alg <
          ENNReal.ofReal γ * expectedOpt k24DiagGraph D := by
  let p : ℝ≥0 := 149 / 500
  let q : ℝ≥0 := 9 / 25
  have hp : p < q := by rw [← NNReal.coe_lt_coe]; dsimp only [p, q]; norm_num
  have hr_coe : (matchR p q : ℝ) =
      (1 - (149 / 500 : ℝ)) * (9 / 25) + (1 - 9 / 25) * (149 / 500) := by
    simp only [matchR, p, q]
    have hp1 : (149 / 500 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    have hq1 : (9 / 25 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    push_cast [NNReal.coe_sub hp1, NNReal.coe_sub hq1]
    ring
  have hq : q < matchR p q := by
    rw [← NNReal.coe_lt_coe, hr_coe]; dsimp only [q]; norm_num
  have hr : matchR p q < 1 / 2 := by
    rw [← NNReal.coe_lt_coe, hr_coe]; norm_num
  have hγ' : 1 / advMatchPoly p q < γ := by
    refine lt_of_lt_of_le ?_ hγ
    simpa [p, q] using inv_advMatchPoly_witness_lt
  obtain ⟨ε, hp1, hq1, hε1, hsimp, hpos, hne, hbound⟩ :=
    theorem_1b_adversarial_matching_parametric hp hq hr hγ'
  exact ⟨advMatchDist p q ε hp1 hq1 hε1, hsimp, isSingleMinded_of_isSimpleEdgeArrival hsimp,
    hpos, hne, hbound⟩

end Papers.arxiv_2410_12756

end
