module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atílio Gomes Luiz, Francisco Anderson Silva
   Vieira, "Independent [k]-Roman Domination on Graphs", arXiv:2406.11688 (v1),
   https://arxiv.org/abs/2406.11688v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2406_11688.Defs

/-!
# Bounds for the Independent `[k]`-Roman Domination Number

Formalization of Section 3 and the general partition/cubic bounds of
Section 4 (`\label{lemma:auxBlanusa1}` and `\label{lemma:relationGammaiRoman1}`) of Atílio G. Luiz
and Francisco Anderson Silva Vieira, *Independent `[k]`-Roman Domination on Graphs*
(`arXiv:2406.11688v1`), under standard Lean axioms.

## Main declarations

- **Independent domination comparison & independent `[k]`-Roman graphs**:
  `mul_indepDomNum_le_indepKRomanDomNum`, `indepKRomanDomNum_le_add_one_mul_indepDomNum`,
  `bounds_indepKRomanDomNum_indepDomNum`, `mul_indepDomNum_eq_indepKRomanDomNum_bot`,
  `isIndepKRomanGraph_iff_exists_levelFinset_eq_empty`.
- **Maximum-degree bounds (`k ≤ Δ(G)`, discharging for `4 ≤ k`, and `3 ≤ Δ(G)`)**:
  `div_le_kRomanDomNum_of_le_maxDegree`, `card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum`,
  `div_le_indepKRomanDomNum_of_le_maxDegree`, `dischargingInitial`, `dischargingSend`,
  `dischargingFinal`, `sum_dischargingFinal_eq_kRomanWeight`,
  `div_le_dischargingFinal_of_eq_succ`, `div_lt_dischargingFinal_of_eq_k`,
  `div_le_dischargingFinal_of_eq_zero`, `div_le_dischargingFinal`, `one_le_maxDegree_of_connected`,
  `card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_connected`,
  `div_le_indepKRomanDomNum_of_connected`, `isIndepKRomanGraph_of_mul_indepKRomanDomNum_eq`,
  `isIndepKRomanGraph_of_indepKRomanDomNum_eq_div`,
  `card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_three_le_maxDegree`,
  `div_le_indepKRomanDomNum_of_three_le_maxDegree`.
- **Prism tightness family $P_2 \square C_{4p}$**:
  `isRegularOfDegree_pathGraph_two_boxProd_cycleGraph`, `prismIndepDomFinset`, `prismKRomanFn`,
  `isIndepKRomanDomFn_prismKRomanFn`, `indepKRomanDomNum_pathGraph_two_boxProd_cycleGraph`,
  `indepDomNum_pathGraph_two_boxProd_cycleGraph`,
  `isIndepKRomanGraph_pathGraph_two_boxProd_cycleGraph`.
- **Cubic-graph & domination-difference level bounds**:
  `two_mul_card_le_eight_mul_add_five_mul_of_isRegularOfDegree_three`,
  `mul_card_levelFinset_k_add_le_of_isRegularOfDegree_three`,
  `two_mul_le_mul_card_levelFinset_succ_add_of_isRegularOfDegree_three`,
  `card_levelFinset_k_le_div_of_isRegularOfDegree_three`,
  `div_le_card_levelFinset_succ_of_isRegularOfDegree_three`,
  `card_levelFinset_succ_add_mul_indepDomNum_le`, `card_levelFinset_succ_le_sub_mul_indepDomNum`,
  `add_one_mul_indepDomNum_le_add_card_levelFinset_k`,
  `sub_indepKRomanDomNum_le_card_levelFinset_k`.

## Source correspondence

- Section 3: Proposition 10 (`\label{prop:boundsIndNumber}`, line 364) and
  line 376; Lemma 11 (`\label{lemma:indRomanGraph}`, line 378); Theorem 12
  (`\label{thm:lowerBoundkRoman}`, line 397); Corollary 13 (`\label{cor:lowerBoundkIndRoman}`,
  line 405); Theorem 14 (`\label{thm:lowerBoundKgDelta}`, lines 413–448); Theorem 15
  (`\label{thm:lowerBoundDelta3}`, line 452); prism tightness $P_2 \square C_{4p}$ (line 458,
  Figure 4 `\label{fig:CartesianProd}`).
- Section 4: Lemma 17 (`\label{lemma:auxBlanusa1}`, lines 1464–1486) and
  Lemma 18 (`\label{lemma:relationGammaiRoman1}`, lines 1488–1496).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11688

open SimpleGraph

/-! ### 1. Independent Domination Bounds and Independent `[k]`-Roman Graphs -/

section IndepDomBounds

variable {V : Type*}

/-- For every finite simple graph `G` and `1 ≤ k`, $k \, i(G) \le i_{[kR]}(G)$. -/
theorem mul_indepDomNum_le_indepKRomanDomNum [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : k * G.indepDominationNumber ≤ indepKRomanDomNum G k := by
  obtain ⟨f, hf⟩ := exists_isMinIndepKRomanDomFn G k
  have hle := G.indepDominationNumber_le_of_isIndepDominatingSet
    (hf.isIndepKRomanDomFn.isIndepDominatingSet_activeFinset hk)
  have hw := kRomanWeight_eq_mul_card_activeFinset_add hk hf.isIndepKRomanDomFn
  exact (Nat.mul_le_mul_left k hle).trans
    ((Nat.le_add_right _ _).trans_eq (hw.symm.trans hf.kRomanWeight_eq))

/-- For every finite simple graph `G` and every `k : ℕ`, $i_{[kR]}(G) \le (k + 1) \, i(G)$. -/
theorem indepKRomanDomNum_le_add_one_mul_indepDomNum [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    indepKRomanDomNum G k ≤ (k + 1) * G.indepDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  exact (indepKRomanDomNum_le_of_isIndepKRomanDomFn
    (isIndepKRomanDomFn_indepSetKRomanFn k hS)).trans_eq
    (by rw [kRomanWeight_indepSetKRomanFn, hcard])

/-- Combined lower and upper bounds $k \, i(G) \le i_{[kR]}(G) \le (k + 1) \, i(G)$ for `1 ≤ k`. -/
theorem bounds_indepKRomanDomNum_indepDomNum [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    k * G.indepDominationNumber ≤ indepKRomanDomNum G k ∧
      indepKRomanDomNum G k ≤ (k + 1) * G.indepDominationNumber :=
  ⟨mul_indepDomNum_le_indepKRomanDomNum G hk, indepKRomanDomNum_le_add_one_mul_indepDomNum G k⟩

/-- Edgeless graphs `⊥` attain the lower bound $k \, i(\bot) = i_{[kR]}(\bot)$. -/
theorem mul_indepDomNum_eq_indepKRomanDomNum_bot [Fintype V] (k : ℕ) :
    k * (⊥ : SimpleGraph V).indepDominationNumber =
      indepKRomanDomNum (⊥ : SimpleGraph V) k := by
  rw [indepDominationNumber_bot, Nat.card_eq_fintype_card, indepKRomanDomNum_bot]

/-- For `1 ≤ k`, a finite simple graph `G` is independent `[k]`-Roman if and only if `G` admits a
minimum `[k]`-IRDF `f` whose label-`k` level finset $V_k$ is empty. -/
theorem isIndepKRomanGraph_iff_exists_levelFinset_eq_empty [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    IsIndepKRomanGraph G k ↔
      ∃ f : V → ℕ, IsMinIndepKRomanDomFn G k f ∧ levelFinset f k = ∅ := by
  refine ⟨fun hG ↦ ?_, fun ⟨f, hf, hemp⟩ ↦ ?_⟩
  · obtain ⟨S, hS, hcard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
    refine ⟨indepSetKRomanFn k S, isMinIndepKRomanDomFn_iff.mpr
      ⟨isIndepKRomanDomFn_indepSetKRomanFn k hS, ?_⟩,
      levelFinset_indepSetKRomanFn_of_pos_of_le hk le_rfl S⟩
    rw [kRomanWeight_indepSetKRomanFn, hcard, ← isIndepKRomanGraph_iff.mp hG]
  · rw [isIndepKRomanGraph_iff]
    apply le_antisymm (indepKRomanDomNum_le_add_one_mul_indepDomNum G k)
    have hdom := G.indepDominationNumber_le_of_isIndepDominatingSet
      (hf.isIndepKRomanDomFn.isIndepDominatingSet_activeFinset hk)
    have hact : (activeFinset f).card = (levelFinset f (k + 1)).card := by
      rw [card_activeFinset_eq_add hk hf.isIndepKRomanDomFn, hemp, Finset.card_empty, zero_add]
    have hw : indepKRomanDomNum G k = (k + 1) * (levelFinset f (k + 1)).card := by
      rw [← hf.kRomanWeight_eq, kRomanWeight_eq_of_isIndepKRomanDomFn hk hf.isIndepKRomanDomFn,
        hemp, Finset.card_empty, mul_zero, zero_add]
    rw [hw, ← hact]; exact Nat.mul_le_mul_left (k + 1) hdom

end IndepDomBounds

/-! ### 2. Maximum-Degree Lower Bounds for `k ≤ Δ(G)` -/

section LeMaxDegree

variable {V : Type*}

/-- Maximum-degree lower bound $\frac{|V(G)|(k + 1)}{\Delta(G) + 1} \le \gamma_{[kR]}(G)$ for every
finite simple graph `G` with `1 ≤ k ≤ G.maxDegree` (`1 ≤ G.maxDegree` already guarantees
nontriviality without needing connectedness). -/
theorem div_le_kRomanDomNum_of_le_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hΔ : k ≤ G.maxDegree) :
    (Fintype.card V : ℝ) * (k + 1) / (G.maxDegree + 1) ≤ G.kRomanDomNum k :=
  G.div_le_kRomanDomNum hk hΔ

/-- Natural-number product form $|V(G)|(k + 1) \le (\Delta(G) + 1) \, i_{[kR]}(G)$ for every
finite simple graph `G` with `1 ≤ k ≤ G.maxDegree`. -/
theorem card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hΔ : k ≤ G.maxDegree) :
    Fintype.card V * (k + 1) ≤ (G.maxDegree + 1) * indepKRomanDomNum G k :=
  (G.card_mul_le_maxDegree_add_one_mul_kRomanDomNum hk hΔ).trans
    (Nat.mul_le_mul_left (G.maxDegree + 1) (kRomanDomNum_le_indepKRomanDomNum G k))

/-- Maximum-degree lower bound $\frac{|V(G)|(k + 1)}{\Delta(G) + 1} \le i_{[kR]}(G)$ for every
finite simple graph `G` with `1 ≤ k ≤ G.maxDegree` (`1 ≤ k ≤ G.maxDegree` already guarantees
nontriviality without needing connectedness). -/
theorem div_le_indepKRomanDomNum_of_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hΔ : k ≤ G.maxDegree) :
    (Fintype.card V : ℝ) * (k + 1) / (G.maxDegree + 1) ≤ indepKRomanDomNum G k :=
  (G.div_le_kRomanDomNum hk hΔ).trans (Nat.cast_le.mpr (kRomanDomNum_le_indepKRomanDomNum G k))

end LeMaxDegree

/-! ### 3. Discharging Procedure and Degree Lower Bounds for `4 ≤ k` and `3 ≤ Δ(G)` -/

section Discharging

variable {V : Type*}

/-- The initial vertex charge $s(v) = f(v)$ in `ℝ` before discharging. -/
def dischargingInitial (f : V → ℕ) (v : V) : ℝ := f v

lemma dischargingInitial_def (f : V → ℕ) (v : V) : dischargingInitial f v = f v := rfl
@[simp, grind =] lemma dischargingInitial_apply (f : V → ℕ) (v : V) :
    dischargingInitial f v = f v := rfl

/-- The sum of the initial charges across `V` equals `kRomanWeight f`. -/
theorem sum_dischargingInitial [Fintype V] (f : V → ℕ) :
    ∑ v : V, dischargingInitial f v = kRomanWeight f := by simp [kRomanWeight_def]

/-- Charge sent from `u` to `v` under the two-rule discharging procedure:
Rule 1 sends `(k + 1) / (Δ + 1)` from `f u = k + 1` to `v ∈ N_G(u) ∩ V_0`, and Rule 2 sends
`(k - 2)(k + 1) / (k(Δ + 1))` from `f u = k` to `v ∈ N_G(u) ∩ V_0`. -/
noncomputable def dischargingSend [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (f : V → ℕ) (u v : V) : ℝ :=
  if G.Adj u v ∧ f v = 0 then
    if f u = k + 1 then ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1)
    else if f u = k then ((k : ℝ) - 2) * ((k : ℝ) + 1) / ((k : ℝ) * ((G.maxDegree : ℝ) + 1))
    else 0
  else 0

lemma dischargingSend_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (f : V → ℕ) (u v : V) :
    dischargingSend G k f u v =
      if G.Adj u v ∧ f v = 0 then
        if f u = k + 1 then ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1)
        else if f u = k then ((k : ℝ) - 2) * ((k : ℝ) + 1) / ((k : ℝ) * ((G.maxDegree : ℝ) + 1))
        else 0
      else 0 := rfl

@[simp] lemma dischargingSend_of_eq_succ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {f : V → ℕ} {u v : V} (hadj : G.Adj u v) (hfv : f v = 0) (hfu : f u = k + 1) :
    dischargingSend G k f u v = ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) := by
  simp [dischargingSend, hadj, hfv, hfu]

@[simp] lemma dischargingSend_of_eq_k [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {f : V → ℕ} {u v : V} (hadj : G.Adj u v) (hfv : f v = 0) (hfu : f u = k) :
    dischargingSend G k f u v =
      ((k : ℝ) - 2) * ((k : ℝ) + 1) / ((k : ℝ) * ((G.maxDegree : ℝ) + 1)) := by
  simp [dischargingSend, hadj, hfv, hfu]

private lemma dischargingSend_of_ne_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {f : V → ℕ} (u : V) {v : V} (hfv : f v ≠ 0) :
    dischargingSend G k f u v = 0 := by simp [dischargingSend, hfv]

private lemma dischargingSend_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 2 ≤ k) (f : V → ℕ) (u v : V) : 0 ≤ dischargingSend G k f u v := by
  rw [dischargingSend_def]; split_ifs
  · positivity
  · have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  · exact le_rfl
  · exact le_rfl

/-- Final charge $s'(v)$ of vertex `v` after applying Rules 1 and 2 of the discharging procedure. -/
noncomputable def dischargingFinal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (f : V → ℕ) (v : V) : ℝ :=
  dischargingInitial f v + (∑ u : V, dischargingSend G k f u v) -
    ∑ w : V, dischargingSend G k f v w

lemma dischargingFinal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (f : V → ℕ) (v : V) :
    dischargingFinal G k f v =
      dischargingInitial f v + (∑ u : V, dischargingSend G k f u v) -
        ∑ w : V, dischargingSend G k f v w := rfl

/-- Total charge is conserved by the discharging procedure: $\sum_{v \in V} s'(v) = \omega(f)$. -/
theorem sum_dischargingFinal_eq_kRomanWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (f : V → ℕ) : ∑ v : V, dischargingFinal G k f v = kRomanWeight f := by
  simp only [dischargingFinal_def, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_dischargingInitial]
  rw [Finset.sum_comm (f := fun v u ↦ dischargingSend G k f u v)]; ring

private lemma card_filter_adj_zero_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) (v : V) :
    (Finset.univ.filter fun w ↦ G.Adj v w ∧ f w = 0).card ≤ G.maxDegree :=
  (Finset.card_le_card fun w hw ↦
    (G.mem_neighborFinset v w).mpr (Finset.mem_filter.mp hw).2.1).trans (G.degree_le_maxDegree v)

private lemma sub_maxDegree_mul_le_dischargingFinal [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {f : V → ℕ} {v : V} {c : ℝ} (hfv : f v ≠ 0) (hc : 0 ≤ c)
    (hout : ∀ w : V, G.Adj v w → f w = 0 → dischargingSend G k f v w = c) :
    (f v : ℝ) - (G.maxDegree : ℝ) * c ≤ dischargingFinal G k f v := by
  have hrecv : ∑ u : V, dischargingSend G k f u v = 0 :=
    Finset.sum_eq_zero fun u _ ↦ dischargingSend_of_ne_zero G k u hfv
  have hrew : ∑ w : V, dischargingSend G k f v w = ∑ w : V, if G.Adj v w ∧ f w = 0 then c else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by
      by_cases h : G.Adj v w ∧ f w = 0
      · simp [h, hout w h.1 h.2]
      · simp [dischargingSend_def, h]
  have hdeg : ((Finset.univ.filter fun w ↦ G.Adj v w ∧ f w = 0).card : ℝ) ≤ G.maxDegree := by
    exact_mod_cast card_filter_adj_zero_le_maxDegree G f v
  have hsend : ∑ w : V, dischargingSend G k f v w ≤ (G.maxDegree : ℝ) * c := by
    rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hdeg hc
  rw [dischargingFinal_def, dischargingInitial_apply, hrecv, add_zero]; linarith

/-- Pointwise discharging lower bound on $V_{k + 1}$ (Case I): every vertex `v` with
`f v = k + 1` retains final charge at least `(k + 1) / (Δ + 1)`. -/
theorem div_le_dischargingFinal_of_eq_succ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {f : V → ℕ} {v : V} (hfv : f v = k + 1) :
    ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) ≤ dischargingFinal G k f v := by
  have hle := sub_maxDegree_mul_le_dischargingFinal G (f := f) (v := v)
    (c := ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1)) (by omega) (by positivity)
    fun w hadj hw0 ↦ dischargingSend_of_eq_succ G hadj hw0 hfv
  have hden : ((G.maxDegree : ℝ) + 1) ≠ 0 := by positivity
  have hid : ((k : ℝ) + 1) - (G.maxDegree : ℝ) * (((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1)) =
      ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) := by field_simp [hden]; ring
  rw [hfv, Nat.cast_add, Nat.cast_one] at hle; linarith

/-- Pointwise strict discharging lower bound on $V_k$ (Case II): when `2 ≤ k` and
`1 ≤ G.maxDegree`, every vertex `v` with `f v = k` retains final charge strictly greater than
`(k + 1) / (Δ + 1)`. -/
theorem div_lt_dischargingFinal_of_eq_k [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hΔ : 1 ≤ G.maxDegree) {f : V → ℕ} {v : V} (hfv : f v = k) :
    ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) < dischargingFinal G k f v := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  let c₂ : ℝ := ((k : ℝ) - 2) * ((k : ℝ) + 1) / ((k : ℝ) * ((G.maxDegree : ℝ) + 1))
  have hle := sub_maxDegree_mul_le_dischargingFinal G (f := f) (v := v) (c := c₂) (by omega)
    (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    fun w hadj hw0 ↦ dischargingSend_of_eq_k G hadj hw0 hfv
  have hk_pos : (0 : ℝ) < k := by linarith
  have hden_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hprod_pos : (0 : ℝ) < (k : ℝ) * ((G.maxDegree : ℝ) + 1) := mul_pos hk_pos hden_pos
  have hΔ1 : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast hΔ
  have hstrict : ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) < (k : ℝ) - (G.maxDegree : ℝ) * c₂ := by
    dsimp [c₂]; rw [lt_sub_iff_add_lt]; refine lt_of_mul_lt_mul_right ?_ hprod_pos.le
    have hcalc : (((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) +
        (G.maxDegree : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) + 1) /
          ((k : ℝ) * ((G.maxDegree : ℝ) + 1)))) * ((k : ℝ) * ((G.maxDegree : ℝ) + 1)) =
        (k : ℝ) * ((k : ℝ) + 1) + (G.maxDegree : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) + 1) := by
      field_simp [hk_pos.ne', hden_pos.ne']
    rw [hcalc]; nlinarith
  rw [hfv] at hle; exact hstrict.trans_le hle

/-- Pointwise discharging lower bound on $V_0$ (Case III): under any `[k]`-IRDF `f` with `4 ≤ k`,
every vertex `v` with `f v = 0` receives total charge at least `(k + 1) / (Δ + 1)`. -/
theorem div_le_dischargingFinal_of_eq_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {f : V → ℕ} (hf : IsIndepKRomanDomFn G k f) (hk : 4 ≤ k) {v : V} (hv : f v = 0) :
    ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) ≤ dischargingFinal G k f v := by
  have hout : ∑ w : V, dischargingSend G k f v w = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by
      have hne2 : (0 : ℕ) ≠ k := by omega
      simp [dischargingSend_def, hv, hne2]
  rw [dischargingFinal_def, dischargingInitial_apply, hv, Nat.cast_zero, zero_add, hout, sub_zero]
  have hnonneg : ∀ u : V, 0 ≤ dischargingSend G k f u v :=
    fun u ↦ dischargingSend_nonneg G (by omega) f u v
  rcases exists_adj_succ_or_exists_ne_adj_eq_k hf (by omega) hv with ⟨w, hadj, hfw⟩ |
      ⟨u₁, u₂, hne, hadj₁, hadj₂, hfu₁, hfu₂⟩
  · exact (dischargingSend_of_eq_succ G hadj.symm hv hfw).symm.trans_le
      (Finset.single_le_sum (fun u _ ↦ hnonneg u) (Finset.mem_univ w))
  · classical
    have hpair : ∑ u ∈ ({u₁, u₂} : Finset V), dischargingSend G k f u v ≤
        ∑ u : V, dischargingSend G k f u v := Finset.sum_le_univ_sum_of_nonneg hnonneg
    rw [Finset.sum_pair hne, dischargingSend_of_eq_k G hadj₁.symm hv hfu₁,
      dischargingSend_of_eq_k G hadj₂.symm hv hfu₂] at hpair
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by linarith
    have hden_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
    have htwo : ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) ≤
        ((k : ℝ) - 2) * ((k : ℝ) + 1) / ((k : ℝ) * ((G.maxDegree : ℝ) + 1)) +
          ((k : ℝ) - 2) * ((k : ℝ) + 1) / ((k : ℝ) * ((G.maxDegree : ℝ) + 1)) := by
      rw [div_le_iff₀ hden_pos]
      have hmul : (((k : ℝ) - 2) * ((k : ℝ) + 1) / ((k : ℝ) * ((G.maxDegree : ℝ) + 1)) +
          ((k : ℝ) - 2) * ((k : ℝ) + 1) / ((k : ℝ) * ((G.maxDegree : ℝ) + 1))) *
          ((G.maxDegree : ℝ) + 1) = 2 * ((k : ℝ) - 2) * ((k : ℝ) + 1) / (k : ℝ) := by
        field_simp [hk_pos.ne', hden_pos.ne']; ring
      rw [hmul, le_div_iff₀ hk_pos]; nlinarith
    exact htwo.trans hpair

/-- Under any `[k]`-IRDF `f` with `4 ≤ k` and `1 ≤ G.maxDegree`, every vertex `v : V` has final
charge at least `(k + 1) / (Δ + 1)`. -/
theorem div_le_dischargingFinal [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {f : V → ℕ} (hf : IsIndepKRomanDomFn G k f) (hk : 4 ≤ k) (hΔ : 1 ≤ G.maxDegree) (v : V) :
    ((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1) ≤ dischargingFinal G k f v := by
  rcases apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn hf v with hv0 | hvk | hvk1
  · exact div_le_dischargingFinal_of_eq_zero hf hk hv0
  · exact (div_lt_dischargingFinal_of_eq_k G (by omega) hΔ hvk).le
  · exact div_le_dischargingFinal_of_eq_succ G hvk1

/-- Every connected finite simple graph on a nontrivial vertex type has `1 ≤ G.maxDegree`. -/
theorem one_le_maxDegree_of_connected [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) : 1 ≤ G.maxDegree :=
  Nat.one_le_iff_ne_zero.mpr fun h0 ↦ not_connected_bot (G.maxDegree_eq_zero_iff.mp h0 ▸ hconn)

private lemma card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_one_le_maxDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k) (hΔ : 1 ≤ G.maxDegree) :
    Fintype.card V * (k + 1) ≤ (G.maxDegree + 1) * indepKRomanDomNum G k := by
  obtain ⟨f, hf⟩ := exists_isMinIndepKRomanDomFn G k
  have hsum : (Fintype.card V : ℝ) * (((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1)) ≤
      (indepKRomanDomNum G k : ℝ) := by
    calc
      (Fintype.card V : ℝ) * (((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1))
        = ∑ _v : V, (((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1)) := by simp
      _ ≤ ∑ v : V, dischargingFinal G k f v :=
          Finset.sum_le_sum fun v _ ↦ div_le_dischargingFinal hf.isIndepKRomanDomFn hk hΔ v
      _ = kRomanWeight f := sum_dischargingFinal_eq_kRomanWeight G k f
      _ = indepKRomanDomNum G k := by exact_mod_cast hf.kRomanWeight_eq
  have hden_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hmul : (Fintype.card V : ℝ) * ((k : ℝ) + 1) ≤
      ((G.maxDegree : ℝ) + 1) * (indepKRomanDomNum G k : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hsum hden_pos.le
    have hleft : ((G.maxDegree : ℝ) + 1) *
        ((Fintype.card V : ℝ) * (((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1))) =
        (Fintype.card V : ℝ) * ((k : ℝ) + 1) := by field_simp [hden_pos.ne']
    linarith
  exact_mod_cast hmul

private lemma div_le_indepKRomanDomNum_of_one_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k) (hΔ : 1 ≤ G.maxDegree) :
    (Fintype.card V : ℝ) * (k + 1) / (G.maxDegree + 1) ≤ indepKRomanDomNum G k := by
  rw [div_le_iff₀ (by positivity)]
  have h : (Fintype.card V : ℝ) * ((k : ℝ) + 1) ≤
      ((G.maxDegree : ℝ) + 1) * (indepKRomanDomNum G k : ℝ) := by
    exact_mod_cast card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_one_le_maxDegree G hk hΔ
  linarith

/-- Natural-number product bound $|V(G)|(k + 1) \le (\Delta(G) + 1) \, i_{[kR]}(G)$ on any
nontrivial connected finite simple graph `G` with `4 ≤ k` (the discharging argument holds without
requiring `G.maxDegree ≤ k`). -/
theorem card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_connected [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k)
    (hconn : G.Connected) :
    Fintype.card V * (k + 1) ≤ (G.maxDegree + 1) * indepKRomanDomNum G k :=
  card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_one_le_maxDegree G hk
    (one_le_maxDegree_of_connected G hconn)

/-- Degree lower bound $\frac{|V(G)|(k + 1)}{\Delta(G) + 1} \le i_{[kR]}(G)$ on any nontrivial
connected finite simple graph `G` with `4 ≤ k` (the discharging proof holds without requiring
`G.maxDegree ≤ k`). -/
theorem div_le_indepKRomanDomNum_of_connected [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k) (hconn : G.Connected) :
    (Fintype.card V : ℝ) * (k + 1) / (G.maxDegree + 1) ≤ indepKRomanDomNum G k :=
  div_le_indepKRomanDomNum_of_one_le_maxDegree G hk (one_le_maxDegree_of_connected G hconn)

/-- Equality characterization in product form on a nontrivial connected graph with `4 ≤ k`: if
$(\Delta(G) + 1) \, i_{[kR]}(G) = |V(G)|(k + 1)$, then `G` is independent `[k]`-Roman. -/
theorem isIndepKRomanGraph_of_mul_indepKRomanDomNum_eq [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k) (hconn : G.Connected)
    (heq : (G.maxDegree + 1) * indepKRomanDomNum G k = Fintype.card V * (k + 1)) :
    IsIndepKRomanGraph G k := by
  have hΔ := one_le_maxDegree_of_connected G hconn
  obtain ⟨f, hf⟩ := exists_isMinIndepKRomanDomFn G k
  refine (isIndepKRomanGraph_iff_exists_levelFinset_eq_empty G (by omega)).mpr
    ⟨f, hf, levelFinset_eq_empty_iff.mpr fun v hfv ↦ ?_⟩
  have hlt : ∑ _u : V, (((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1)) <
      ∑ u : V, dischargingFinal G k f u :=
    Finset.sum_lt_sum (fun u _ ↦ div_le_dischargingFinal hf.isIndepKRomanDomFn hk hΔ u)
      ⟨v, Finset.mem_univ v, div_lt_dischargingFinal_of_eq_k G (by omega) hΔ hfv⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_dischargingFinal_eq_kRomanWeight,
    hf.kRomanWeight_eq] at hlt
  have hden_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hmul : (Fintype.card V : ℝ) * ((k : ℝ) + 1) <
      ((G.maxDegree : ℝ) + 1) * (indepKRomanDomNum G k : ℝ) := by
    have h := mul_lt_mul_of_pos_left hlt hden_pos
    have hleft : ((G.maxDegree : ℝ) + 1) *
        ((Fintype.card V : ℝ) * (((k : ℝ) + 1) / ((G.maxDegree : ℝ) + 1))) =
        (Fintype.card V : ℝ) * ((k : ℝ) + 1) := by field_simp [hden_pos.ne']
    linarith
  have heq_r : ((G.maxDegree : ℝ) + 1) * (indepKRomanDomNum G k : ℝ) =
      (Fintype.card V : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast heq
  linarith

/-- Equality characterization in real-division form on a nontrivial connected graph with `4 ≤ k`:
if $i_{[kR]}(G) = \frac{|V(G)|(k + 1)}{\Delta(G) + 1}$, then `G` is independent `[k]`-Roman. -/
theorem isIndepKRomanGraph_of_indepKRomanDomNum_eq_div [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k) (hconn : G.Connected)
    (heq : (indepKRomanDomNum G k : ℝ) =
      (Fintype.card V : ℝ) * (k + 1) / (G.maxDegree + 1)) :
    IsIndepKRomanGraph G k := by
  refine isIndepKRomanGraph_of_mul_indepKRomanDomNum_eq G hk hconn ?_
  have hden_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hmul : ((G.maxDegree : ℝ) + 1) * (indepKRomanDomNum G k : ℝ) =
      (Fintype.card V : ℝ) * ((k : ℝ) + 1) := by rw [heq]; field_simp [hden_pos.ne']
  exact_mod_cast hmul

/-- Natural-number product bound $|V(G)|(k + 1) \le (\Delta(G) + 1) \, i_{[kR]}(G)$ for every
finite simple graph `G` with `3 ≤ G.maxDegree` and every `1 ≤ k`. -/
theorem card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_three_le_maxDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hΔ : 3 ≤ G.maxDegree) :
    Fintype.card V * (k + 1) ≤ (G.maxDegree + 1) * indepKRomanDomNum G k := by
  by_cases hk3 : k ≤ 3
  · exact card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum G hk (hk3.trans hΔ)
  · exact card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_one_le_maxDegree G
      (by omega) (by omega)

/-- Degree lower bound $\frac{|V(G)|(k + 1)}{\Delta(G) + 1} \le i_{[kR]}(G)$ for every finite
simple graph `G` with `3 ≤ G.maxDegree` and every `1 ≤ k` (`3 ≤ G.maxDegree` already guarantees
`1 ≤ G.maxDegree` without needing connectedness). -/
theorem div_le_indepKRomanDomNum_of_three_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hΔ : 3 ≤ G.maxDegree) :
    (Fintype.card V : ℝ) * (k + 1) / (G.maxDegree + 1) ≤ indepKRomanDomNum G k := by
  by_cases hk3 : k ≤ 3
  · exact div_le_indepKRomanDomNum_of_le_maxDegree G hk (hk3.trans hΔ)
  · exact div_le_indepKRomanDomNum_of_one_le_maxDegree G (by omega) (by omega)

end Discharging

/-! ### 4. Tightness on Cartesian Products $P_2 \square C_{4p}$ -/

section PrismTightness

private lemma pathGraph_two_degree (i : Fin 2) : (pathGraph 2).degree i = 1 := by
  fin_cases i <;> decide

/-- For every `1 ≤ p`, the Cartesian product $P_2 \square C_{4p}$ is `3`-regular. -/
theorem isRegularOfDegree_pathGraph_two_boxProd_cycleGraph {p : ℕ} (hp : 1 ≤ p) :
    (pathGraph 2 □ cycleGraph (4 * p)).IsRegularOfDegree 3 := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  intro x; rw [degree_boxProd, pathGraph_two_degree x.1]
  exact congrArg (1 + ·) (cycleGraph_degree_three_le (n := 4 * p' + 1) (v := x.2))

/-- Explicit `2p`-vertex independent dominating finset of $P_2 \square C_{4p}$ consisting of
`(0, i)` with `i.val % 4 = 1` and `(1, j)` with `j.val % 4 = 3`. -/
def prismIndepDomFinset (p : ℕ) : Finset (Fin 2 × Fin (4 * p)) :=
  Finset.univ.filter fun x ↦ (x.1 = 0 ∧ x.2.val % 4 = 1) ∨ (x.1 = 1 ∧ x.2.val % 4 = 3)

lemma prismIndepDomFinset_def (p : ℕ) :
    prismIndepDomFinset p =
      Finset.univ.filter fun x ↦ (x.1 = 0 ∧ x.2.val % 4 = 1) ∨ (x.1 = 1 ∧ x.2.val % 4 = 3) := rfl
@[simp, grind =] lemma mem_prismIndepDomFinset {p : ℕ} {x : Fin 2 × Fin (4 * p)} :
    x ∈ prismIndepDomFinset p ↔
      (x.1 = 0 ∧ x.2.val % 4 = 1) ∨ (x.1 = 1 ∧ x.2.val % 4 = 3) := by simp [prismIndepDomFinset]

/-- `prismIndepDomFinset p` has cardinality `2 * p`. -/
@[simp] theorem card_prismIndepDomFinset (p : ℕ) : (prismIndepDomFinset p).card = 2 * p := by
  have hbij : (prismIndepDomFinset p).card = (Finset.univ : Finset (Fin 2 × Fin p)).card := by
    symm
    refine Finset.card_bij
      (fun q _ ↦ if q.1 = 0 then (0, ⟨4 * q.2.val + 1, by omega⟩)
        else (1, ⟨4 * q.2.val + 3, by omega⟩))
      (fun ⟨a, _⟩ _ ↦ by fin_cases a <;> simp [mem_prismIndepDomFinset])
      (fun ⟨a₁, _⟩ _ ⟨a₂, _⟩ _ hEq ↦ by
        fin_cases a₁ <;> fin_cases a₂ <;> simp [Prod.ext_iff, Fin.ext_iff] at hEq ⊢ <;> omega)
      fun ⟨a, b⟩ hx ↦ ?_
    rcases mem_prismIndepDomFinset.mp hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · dsimp only at ha hb; subst ha
      exact ⟨(0, ⟨b.val / 4, by omega⟩), Finset.mem_univ _, by simp [Fin.ext_iff]; omega⟩
    · dsimp only at ha hb; subst ha
      exact ⟨(1, ⟨b.val / 4, by omega⟩), Finset.mem_univ _, by simp [Fin.ext_iff]; omega⟩
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma cycleGraph_four_mul_mod_ne_of_adj {p : ℕ} {u v : Fin (4 * p)}
    (hadj : (cycleGraph (4 * p)).Adj u v) : u.val % 4 ≠ v.val % 4 := by
  have hsub : ∀ a b : Fin (4 * p), (a - b).val = 1 → a.val % 4 ≠ b.val % 4 := fun a b hab ↦ by
    simp only [Fin.sub_def] at hab
    by_cases hle : b.val ≤ a.val
    · have hEq : 4 * p - b.val + a.val = a.val - b.val + 4 * p := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
  exact (cycleGraph_adj'.mp hadj).elim (hsub u v) fun hvu ↦ (hsub v u hvu).symm

private lemma cycleGraph_four_mul_adj_succ {p : ℕ} (hp : 1 ≤ p) {i : ℕ} (hi : i + 1 < 4 * p) :
    (cycleGraph (4 * p)).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  rw [cycleGraph_adj']; right; simp only [Fin.sub_def]
  have hEq : 4 * p - i + (i + 1) = 1 + 4 * p := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_four_mul_adj_zero_last {p : ℕ} (hp : 1 ≤ p) :
    (cycleGraph (4 * p)).Adj ⟨0, by omega⟩ ⟨4 * p - 1, by omega⟩ := by
  rw [cycleGraph_adj']; left; simp only [Fin.sub_def]
  have hEq : 4 * p - (4 * p - 1) + 0 = 1 := by omega
  rw [hEq, Nat.mod_eq_of_lt (by omega)]

/-- For `1 ≤ p`, `prismIndepDomFinset p` is an independent dominating set of
$P_2 \square C_{4p}$. -/
theorem isIndepDominatingSet_prismIndepDomFinset {p : ℕ} (hp : 1 ≤ p) :
    IsIndepDominatingSet (pathGraph 2 □ cycleGraph (4 * p))
      (prismIndepDomFinset p : Set (Fin 2 × Fin (4 * p))) := by
  refine (isIndepDominatingSet_iff _ _).mpr ⟨fun x hx y hy _ hadj ↦ ?_, fun ⟨a, b⟩ hnot ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_prismIndepDomFinset] at hx hy
    rcases boxProd_adj.mp hadj with ⟨hp2, hEq2⟩ | ⟨hcyc, hEq1⟩
    · rw [pathGraph_adj] at hp2
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · simp [hx1, hy1] at hp2
      · rw [hEq2] at hx2; omega
      · rw [hEq2] at hx2; omega
      · simp [hx1, hy1] at hp2
    · have hmod := cycleGraph_four_mul_mod_ne_of_adj hcyc
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · omega
      · exact Fin.zero_ne_one (hx1.symm.trans (hEq1.trans hy1))
      · exact Fin.zero_ne_one (hy1.symm.trans (hEq1.symm.trans hx1))
      · omega
  · simp only [Finset.mem_coe, mem_prismIndepDomFinset] at hnot; fin_cases a
    · have hne1 : b.val % 4 ≠ 1 := fun h1 ↦ hnot (Or.inl ⟨rfl, h1⟩)
      by_cases hr0 : b.val % 4 = 0
      · have hsucc : b.val + 1 < 4 * p := by omega
        refine ⟨(0, ⟨b.val + 1, hsucc⟩), ?_, Or.inr ⟨cycleGraph_four_mul_adj_succ hp hsucc, rfl⟩⟩
        simp only [Finset.mem_coe, mem_prismIndepDomFinset, true_and]; left; omega
      · by_cases hr2 : b.val % 4 = 2
        · have hpos : 1 ≤ b.val := by omega
          have hadj := cycleGraph_four_mul_adj_succ hp (i := b.val - 1) (by omega)
          have hb_eq : (⟨b.val - 1 + 1, by omega⟩ : Fin (4 * p)) = b :=
            Fin.ext (Nat.sub_add_cancel hpos)
          refine ⟨(0, ⟨b.val - 1, by omega⟩), ?_, Or.inr ⟨(hb_eq ▸ hadj).symm, rfl⟩⟩
          simp only [Finset.mem_coe, mem_prismIndepDomFinset, true_and]; left; omega
        · have hr3 : b.val % 4 = 3 := by omega
          exact ⟨(1, b), by simp [hr3], Or.inl ⟨by simp [pathGraph_adj], rfl⟩⟩
    · have hne3 : b.val % 4 ≠ 3 := fun h3 ↦ hnot (Or.inr ⟨rfl, h3⟩)
      by_cases hr1 : b.val % 4 = 1
      · exact ⟨(0, b), by simp [hr1], Or.inl ⟨by simp [pathGraph_adj], rfl⟩⟩
      · by_cases hr2 : b.val % 4 = 2
        · have hsucc : b.val + 1 < 4 * p := by omega
          refine ⟨(1, ⟨b.val + 1, hsucc⟩), ?_, Or.inr ⟨cycleGraph_four_mul_adj_succ hp hsucc, rfl⟩⟩
          simp only [Finset.mem_coe, mem_prismIndepDomFinset, true_and]; right; omega
        · have hr0 : b.val % 4 = 0 := by omega
          by_cases hb0 : b.val = 0
          · refine ⟨(1, ⟨4 * p - 1, by omega⟩), ?_, Or.inr ⟨?_, rfl⟩⟩
            · simp only [Finset.mem_coe, mem_prismIndepDomFinset, true_and]; right; omega
            · exact (Fin.ext hb0 : b = ⟨0, by omega⟩) ▸ cycleGraph_four_mul_adj_zero_last hp
          · have hpos : 1 ≤ b.val := by omega
            have hadj := cycleGraph_four_mul_adj_succ hp (i := b.val - 1) (by omega)
            have hb_eq : (⟨b.val - 1 + 1, by omega⟩ : Fin (4 * p)) = b :=
              Fin.ext (Nat.sub_add_cancel hpos)
            refine ⟨(1, ⟨b.val - 1, by omega⟩), ?_, Or.inr ⟨(hb_eq ▸ hadj).symm, rfl⟩⟩
            simp only [Finset.mem_coe, mem_prismIndepDomFinset, true_and]; right; omega

/-- Explicit `[k]`-IRDF on $P_2 \square C_{4p}$ assigning `k + 1` to `(0, i)` when
`i.val % 4 = 1` and `(1, i)` when `i.val % 4 = 3`, and `0` elsewhere. -/
def prismKRomanFn (p k : ℕ) (x : Fin 2 × Fin (4 * p)) : ℕ :=
  if (x.1 = 0 ∧ x.2.val % 4 = 1) ∨ (x.1 = 1 ∧ x.2.val % 4 = 3) then k + 1 else 0

lemma prismKRomanFn_def (p k : ℕ) (x : Fin 2 × Fin (4 * p)) :
    prismKRomanFn p k x =
      if (x.1 = 0 ∧ x.2.val % 4 = 1) ∨ (x.1 = 1 ∧ x.2.val % 4 = 3) then k + 1 else 0 := rfl

lemma prismKRomanFn_eq_indepSetKRomanFn (p k : ℕ) :
    prismKRomanFn p k = indepSetKRomanFn k (prismIndepDomFinset p) := by
  ext x; by_cases hx : x ∈ prismIndepDomFinset p
  · rw [indepSetKRomanFn_of_mem hx, prismKRomanFn_def, ite_eq_left_iff.mpr fun h ↦
      (h (mem_prismIndepDomFinset.mp hx)).elim]
  · rw [indepSetKRomanFn_of_notMem hx, prismKRomanFn_def, ite_eq_right_iff.mpr fun h ↦
      (hx (mem_prismIndepDomFinset.mpr h)).elim]

/-- The explicit labeling `prismKRomanFn p k` has total weight `2 * p * (k + 1)`. -/
@[simp] theorem kRomanWeight_prismKRomanFn (p k : ℕ) :
    kRomanWeight (prismKRomanFn p k) = 2 * p * (k + 1) := by
  rw [prismKRomanFn_eq_indepSetKRomanFn, kRomanWeight_indepSetKRomanFn, card_prismIndepDomFinset,
    mul_comm]

/-- For every `1 ≤ p` and `k : ℕ`, `prismKRomanFn p k` is a `[k]`-IRDF of $P_2 \square C_{4p}$. -/
theorem isIndepKRomanDomFn_prismKRomanFn {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    IsIndepKRomanDomFn (pathGraph 2 □ cycleGraph (4 * p)) k (prismKRomanFn p k) := by
  rw [prismKRomanFn_eq_indepSetKRomanFn]
  exact isIndepKRomanDomFn_indepSetKRomanFn k (isIndepDominatingSet_prismIndepDomFinset hp)

private lemma maxDegree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) : G.maxDegree = d := by
  have hreg' : @IsRegularOfDegree V G (fun _ ↦ Subtype.fintype _) d := by convert hreg
  exact hreg'.maxDegree_eq

/-- Exact independent `[k]`-Roman domination number of the prism graph $P_2 \square C_{4p}$ for
`1 ≤ p` and `1 ≤ k`: $i_{[kR]}(P_2 \square C_{4p}) = 2p(k + 1)$. -/
theorem indepKRomanDomNum_pathGraph_two_boxProd_cycleGraph {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    indepKRomanDomNum (pathGraph 2 □ cycleGraph (4 * p)) k = 2 * p * (k + 1) := by
  apply le_antisymm
  · exact (indepKRomanDomNum_le_of_isIndepKRomanDomFn
      (isIndepKRomanDomFn_prismKRomanFn hp k)).trans_eq (kRomanWeight_prismKRomanFn p k)
  · classical
    have _ : Nonempty (Fin 2 × Fin (4 * p)) := ⟨(0, ⟨0, by omega⟩)⟩
    have hmax : (pathGraph 2 □ cycleGraph (4 * p)).maxDegree = 3 :=
      maxDegree_eq_of_isRegularOfDegree _ (isRegularOfDegree_pathGraph_two_boxProd_cycleGraph hp)
    have hbound := card_mul_le_maxDegree_add_one_mul_indepKRomanDomNum_of_three_le_maxDegree
      (pathGraph 2 □ cycleGraph (4 * p)) hk hmax.symm.le
    rw [hmax, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hbound
    generalize indepKRomanDomNum (pathGraph 2 □ cycleGraph (4 * p)) k = m at hbound ⊢; nlinarith

/-- Exact independent domination number $i(P_2 \square C_{4p}) = 2p$ for `1 ≤ p`. -/
theorem indepDomNum_pathGraph_two_boxProd_cycleGraph {p : ℕ} (hp : 1 ≤ p) :
    (pathGraph 2 □ cycleGraph (4 * p)).indepDominationNumber = 2 * p := by
  apply le_antisymm
  · exact ((pathGraph 2 □ cycleGraph (4 * p)).indepDominationNumber_le_of_isIndepDominatingSet
      (isIndepDominatingSet_prismIndepDomFinset hp)).trans_eq (card_prismIndepDomFinset p)
  · have h1 := indepKRomanDomNum_pathGraph_two_boxProd_cycleGraph hp le_rfl
    have h2 := indepKRomanDomNum_le_add_one_mul_indepDomNum (pathGraph 2 □ cycleGraph (4 * p)) 1
    rw [h1] at h2
    generalize (pathGraph 2 □ cycleGraph (4 * p)).indepDominationNumber = m at h2 ⊢; omega

/-- For every `1 ≤ p` and `1 ≤ k`, $P_2 \square C_{4p}$ is an independent `[k]`-Roman graph. -/
theorem isIndepKRomanGraph_pathGraph_two_boxProd_cycleGraph {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    IsIndepKRomanGraph (pathGraph 2 □ cycleGraph (4 * p)) k := by
  rw [isIndepKRomanGraph_iff, indepKRomanDomNum_pathGraph_two_boxProd_cycleGraph hp hk,
    indepDomNum_pathGraph_two_boxProd_cycleGraph hp, mul_comm]

end PrismTightness

/-! ### 5. Cubic-Graph Level-Set Bounds and Domination-Difference Bounds -/

section CubicAndDifferenceBounds

variable {V : Type*}

private lemma mul_card_le_three_mul_card_of_forall_le_card_inter [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (A B : Finset V) (m : ℕ) (hm : ∀ v ∈ A, m ≤ (G.neighborFinset v ∩ B).card) :
    m * A.card ≤ 3 * B.card := by
  calc
    m * A.card = ∑ _v ∈ A, m := by simp [mul_comm]
    _ ≤ ∑ v ∈ A, (G.neighborFinset v ∩ B).card := Finset.sum_le_sum hm
    _ = ∑ v ∈ A, ∑ u ∈ B, if v ∈ G.neighborFinset u then 1 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by
          have heq : G.neighborFinset v ∩ B = B.filter (v ∈ G.neighborFinset ·) := by
            ext u; simp [and_comm, adj_comm]
          rw [heq, Finset.card_filter]
    _ = ∑ u ∈ B, ∑ v ∈ A, if v ∈ G.neighborFinset u then 1 else 0 := Finset.sum_comm
    _ = ∑ u ∈ B, (A.filter (· ∈ G.neighborFinset u)).card :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    _ ≤ ∑ u ∈ B, (G.neighborFinset u).card :=
        Finset.sum_le_sum fun u _ ↦ Finset.card_le_card fun _ hv ↦ (Finset.mem_filter.mp hv).2
    _ = ∑ u ∈ B, 3 := Finset.sum_congr rfl fun u _ ↦ hreg u
    _ = 3 * B.card := by simp [mul_comm]

/-- On a `3`-regular finite graph `G` with `2 ≤ k`, any `[k]`-IRDF `f` satisfies
$2 |V| \le 8 |V_{k + 1}| + 5 |V_k|$. -/
theorem two_mul_card_le_eight_mul_add_five_mul_of_isRegularOfDegree_three [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree 3)
    {f : V → ℕ} (hf : IsIndepKRomanDomFn G k f) :
    2 * Fintype.card V ≤ 8 * (levelFinset f (k + 1)).card + 5 * (levelFinset f k).card := by
  let _ : DecidableEq V := Classical.decEq V
  let V₀ : Finset V := levelFinset f 0
  let Vₖ : Finset V := levelFinset f k
  let Vₖ₁ : Finset V := levelFinset f (k + 1)
  let S : Finset V := V₀.filter fun v ↦ (G.neighborFinset v ∩ Vₖ₁).Nonempty
  let T : Finset V := V₀.filter fun v ↦ ¬ (G.neighborFinset v ∩ Vₖ₁).Nonempty
  have hST : S.card + T.card = V₀.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hS_le : 1 * S.card ≤ 3 * Vₖ₁.card :=
    mul_card_le_three_mul_card_of_forall_le_card_inter hreg S Vₖ₁ 1 fun _ hv ↦
      Finset.card_pos.mpr (Finset.mem_filter.mp hv).2
  have hT_le : 2 * T.card ≤ 3 * Vₖ.card :=
    mul_card_le_three_mul_card_of_forall_le_card_inter hreg T Vₖ 2 fun v hv ↦ by
      obtain ⟨hv0, hnot⟩ := Finset.mem_filter.mp hv
      rcases exists_adj_succ_or_exists_ne_adj_eq_k hf hk (mem_levelFinset.mp hv0) with
          ⟨w, hadj, hfw⟩ | ⟨u₁, u₂, hne, hadj₁, hadj₂, hfu₁, hfu₂⟩
      · exact absurd ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hadj,
          mem_levelFinset.mpr hfw⟩⟩ hnot
      · exact Finset.one_lt_card.mpr
          ⟨u₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u₁).mpr hadj₁,
            mem_levelFinset.mpr hfu₁⟩,
           u₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u₂).mpr hadj₂,
            mem_levelFinset.mpr hfu₂⟩, hne⟩
  have hpart := card_levelFinset_zero_add_k_add_succ (by omega) hf
  dsimp only [V₀, Vₖ, Vₖ₁] at hST hS_le hT_le; omega

/-- Product-form upper bound $(3k - 5)|V_k| + 2(k + 1)|V| \le 8 \, i_{[kR]}(G)$ for any minimum
`[k]`-IRDF `f` of a `3`-regular finite graph `G` when `2 ≤ k`. -/
theorem mul_card_levelFinset_k_add_le_of_isRegularOfDegree_three [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree 3) {f : V → ℕ}
    (hf : IsMinIndepKRomanDomFn G k f) :
    (3 * k - 5) * (levelFinset f k).card + 2 * (k + 1) * Fintype.card V ≤
      8 * indepKRomanDomNum G k := by
  have h2 := two_mul_card_le_eight_mul_add_five_mul_of_isRegularOfDegree_three hk hreg
    hf.isIndepKRomanDomFn
  have hw := hf.kRomanWeight_eq.symm.trans
    (kRomanWeight_eq_of_isIndepKRomanDomFn (by omega) hf.isIndepKRomanDomFn)
  have hmul : 2 * (k + 1) * Fintype.card V ≤
      8 * ((k + 1) * (levelFinset f (k + 1)).card) + 5 * (k + 1) * (levelFinset f k).card := by
    nlinarith
  have hsub : (3 * k - 5) + 5 * (k + 1) = 8 * k := by omega
  nlinarith

/-- Product-form lower bound $2k |V| \le (3k - 5)|V_{k + 1}| + 5 \, i_{[kR]}(G)$ for any minimum
`[k]`-IRDF `f` of a `3`-regular finite graph `G` when `2 ≤ k`. -/
theorem two_mul_le_mul_card_levelFinset_succ_add_of_isRegularOfDegree_three [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree 3)
    {f : V → ℕ} (hf : IsMinIndepKRomanDomFn G k f) :
    2 * k * Fintype.card V ≤
      (3 * k - 5) * (levelFinset f (k + 1)).card + 5 * indepKRomanDomNum G k := by
  have h2 := two_mul_card_le_eight_mul_add_five_mul_of_isRegularOfDegree_three hk hreg
    hf.isIndepKRomanDomFn
  have hw := hf.kRomanWeight_eq.symm.trans
    (kRomanWeight_eq_of_isIndepKRomanDomFn (by omega) hf.isIndepKRomanDomFn)
  have hmul : 2 * k * Fintype.card V ≤
      8 * k * (levelFinset f (k + 1)).card + 5 * (k * (levelFinset f k).card) := by nlinarith
  have hsub : (3 * k - 5) + 5 * (k + 1) = 8 * k := by omega
  nlinarith

/-- Real-division upper bound $|V_k| \le \frac{8 \, i_{[kR]}(G) - 2(k + 1)|V|}{3k - 5}$ for any
minimum `[k]`-IRDF `f` of a `3`-regular finite graph `G` when `2 ≤ k`. -/
theorem card_levelFinset_k_le_div_of_isRegularOfDegree_three [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree 3) {f : V → ℕ}
    (hf : IsMinIndepKRomanDomFn G k f) :
    ((levelFinset f k).card : ℝ) ≤
      (8 * (indepKRomanDomNum G k : ℝ) - 2 * ((k : ℝ) + 1) * (Fintype.card V : ℝ)) /
        (3 * (k : ℝ) - 5) := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  rw [le_div_iff₀ (by linarith)]
  have hcast : (((3 * k - 5 : ℕ) : ℝ) * ((levelFinset f k).card : ℝ)) +
      2 * ((k : ℝ) + 1) * (Fintype.card V : ℝ) ≤ 8 * (indepKRomanDomNum G k : ℝ) := by
    exact_mod_cast mul_card_levelFinset_k_add_le_of_isRegularOfDegree_three hk hreg hf
  have hsub : ((3 * k - 5 : ℕ) : ℝ) = 3 * (k : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub] at hcast; linarith

/-- Real-division lower bound $\frac{2k |V| - 5 \, i_{[kR]}(G)}{3k - 5} \le |V_{k + 1}|$ for any
minimum `[k]`-IRDF `f` of a `3`-regular finite graph `G` when `2 ≤ k`. -/
theorem div_le_card_levelFinset_succ_of_isRegularOfDegree_three [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree 3) {f : V → ℕ}
    (hf : IsMinIndepKRomanDomFn G k f) :
    (2 * (k : ℝ) * (Fintype.card V : ℝ) - 5 * (indepKRomanDomNum G k : ℝ)) /
        (3 * (k : ℝ) - 5) ≤
      ((levelFinset f (k + 1)).card : ℝ) := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  rw [div_le_iff₀ (by linarith)]
  have hcast : 2 * (k : ℝ) * (Fintype.card V : ℝ) ≤
      (((3 * k - 5 : ℕ) : ℝ) * ((levelFinset f (k + 1)).card : ℝ)) +
        5 * (indepKRomanDomNum G k : ℝ) := by
    exact_mod_cast two_mul_le_mul_card_levelFinset_succ_add_of_isRegularOfDegree_three hk hreg hf
  have hsub : ((3 * k - 5 : ℕ) : ℝ) = 3 * (k : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub] at hcast; linarith

/-- Addition-form bound $|V_{k + 1}| + k \, i(G) \le i_{[kR]}(G)$ for any minimum `[k]`-IRDF `f`
with `1 ≤ k`. -/
theorem card_levelFinset_succ_add_mul_indepDomNum_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) {f : V → ℕ} (hf : IsMinIndepKRomanDomFn G k f) :
    (levelFinset f (k + 1)).card + k * G.indepDominationNumber ≤ indepKRomanDomNum G k := by
  have hdom := G.indepDominationNumber_le_of_isIndepDominatingSet
    (hf.isIndepKRomanDomFn.isIndepDominatingSet_activeFinset hk)
  have hw := kRomanWeight_eq_mul_card_activeFinset_add hk hf.isIndepKRomanDomFn
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left k hdom) _).trans_eq
    ((add_comm _ _).trans (hw.symm.trans hf.kRomanWeight_eq))

/-- Upper bound $|V_{k + 1}| \le i_{[kR]}(G) - k \, i(G)$ for any minimum `[k]`-IRDF `f` with
`1 ≤ k`. -/
theorem card_levelFinset_succ_le_sub_mul_indepDomNum [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) {f : V → ℕ} (hf : IsMinIndepKRomanDomFn G k f) :
    (levelFinset f (k + 1)).card ≤ indepKRomanDomNum G k - k * G.indepDominationNumber :=
  Nat.le_sub_of_add_le (card_levelFinset_succ_add_mul_indepDomNum_le hk hf)

/-- Addition-form bound $(k + 1) \, i(G) \le i_{[kR]}(G) + |V_k|$ for any minimum `[k]`-IRDF `f`
with `1 ≤ k`. -/
theorem add_one_mul_indepDomNum_le_add_card_levelFinset_k [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) {f : V → ℕ} (hf : IsMinIndepKRomanDomFn G k f) :
    (k + 1) * G.indepDominationNumber ≤ indepKRomanDomNum G k + (levelFinset f k).card := by
  have hdom := G.indepDominationNumber_le_of_isIndepDominatingSet
    (hf.isIndepKRomanDomFn.isIndepDominatingSet_activeFinset hk)
  have hact := card_activeFinset_eq_add hk hf.isIndepKRomanDomFn
  have hw := kRomanWeight_eq_of_isIndepKRomanDomFn hk hf.isIndepKRomanDomFn
  have hwf := hf.kRomanWeight_eq
  nlinarith

/-- Lower bound $(k + 1) \, i(G) - i_{[kR]}(G) \le |V_k|$ for any minimum `[k]`-IRDF `f` with
`1 ≤ k`. -/
theorem sub_indepKRomanDomNum_le_card_levelFinset_k [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) {f : V → ℕ} (hf : IsMinIndepKRomanDomFn G k f) :
    (k + 1) * G.indepDominationNumber - indepKRomanDomNum G k ≤ (levelFinset f k).card := by
  have h := add_one_mul_indepDomNum_le_add_card_levelFinset_k hk hf; omega

end CubicAndDifferenceBounds

end Papers.arxiv_2406_11688
