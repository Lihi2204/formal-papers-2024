module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sijin Chen, Omar Hagrass, Jason M.
   Klusowski, "Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies",
   arXiv:2410.03968 (v3), https://arxiv.org/abs/2410.03968. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2410_03968.GameFormulation
import Mathlib.Topology.Order.Compact

/-!
# Multi-Step Reduction and Local Optimality (`arXiv:2410.03968v3`)

This module proves the chain-rule decomposition of the multi-step Decoding Game criterion,
the separability of Nature's minimization across prefixes, the existence of optimal one-step
and multi-step responses for both players, the finiteness and automatic budget satisfaction
bounds, and the worst-case minimax optimality of the locally optimal decoding strategy among all
no-foresight strategies for *Decoding Game: On Minimax Optimality of Heuristic Text Generation
Strategies* by Sijin Chen, Omar Hagrass, and Jason M. Klusowski (`arXiv:2410.03968v3`).

## Main declarations

- `Papers.arxiv_2410_03968.multiStepCriterion_eq_sum_step`: chain-rule decomposition of the
  $T$-step log-likelihood criterion into prefix-weighted one-step payoffs.
- `Papers.arxiv_2410_03968.exists_isOptOneStepLogP`,
  `Papers.arxiv_2410_03968.inf_multiStepNeighborhood_eq_sum_worstCase`,
  `Papers.arxiv_2410_03968.exists_isOptimalNatureResponse`: attainment of Nature's one-step
  worst-case payoff, separability of the multi-step neighborhood infimum, and existence of
  Nature's optimal multi-step response operator.
- `Papers.arxiv_2410_03968.exists_isOptOneStepLogQ`,
  `Papers.arxiv_2410_03968.exists_locallyOptimalStrategy`: existence of an optimal one-step
  Strategist distribution and an induced locally optimal multi-step strategy with no foresight.
- `Papers.arxiv_2410_03968.satisfiesMultiStepBudget_of_lt_inv_dim`,
  `Papers.arxiv_2410_03968.oneStepGameValue_bounds`: automatic multi-step budget satisfaction
  when $\epsilon < 1 / d$ and finiteness bounds on the one-step game value.
- `Papers.arxiv_2410_03968.exists_shifted_model_le_locallyOptimal`,
  `Papers.arxiv_2410_03968.prop_greedy`, `Papers.arxiv_2410_03968.prop_greedy_univ`:
  shifted-future domination lemma and worst-case optimality of the locally optimal strategy
  among all no-foresight strategies over both budget-admissible and unrestricted language models.

## Source correspondence

- `formulation.tex:46–55`: chain-rule
  decomposition and prefix-wise separability of Nature's minimization.
- `formulation.tex:82–98`: locally optimal multi-step strategy and Proposition 2.3.
- `appendix.tex:2–43`: finiteness remarks and
  complete proof of Proposition 2.3 via future-prefix shifting.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section

namespace Papers.arxiv_2410_03968

open Convexity Finset Filter Set
open scoped Topology

section Helpers

private noncomputable def pointMass {d : ℕ} (i₀ : Fin d) : StdSimplex ℝ (Fin d) :=
  mkStdSimplex (fun i ↦ if i = i₀ then 1 else 0)
    (fun i ↦ by split_ifs <;> norm_num)
    (by simp)

private lemma pointMass_weights_apply {d : ℕ} (i₀ i : Fin d) :
    (pointMass i₀).weights i = if i = i₀ then 1 else 0 := by
  simp [pointMass]

private lemma simplex_exists_pos {ι : Type*} [Finite ι] (q : StdSimplex ℝ ι) :
    ∃ i : ι, 0 < q.weights i := by
  have := Fintype.ofFinite ι
  by_contra! hle
  have hsum : ∑ i : ι, q.weights i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
  linarith [q.total_of_fintype]

private lemma extLog_ne_top (x : ℝ) : extLog x ≠ ⊤ := by
  by_cases hx : 0 < x
  · rw [extLog_of_pos hx]
    exact EReal.coe_ne_top _
  · rw [extLog_of_nonpos (not_lt.mp hx)]
    exact bot_ne_top

private lemma extLog_mul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    extLog (a * b) = extLog a + extLog b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [EReal.bot_add]
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simp [EReal.add_bot]
    · rw [extLog_of_pos (mul_pos ha_pos hb_pos), extLog_of_pos ha_pos, extLog_of_pos hb_pos,
        Real.log_mul ha_pos.ne' hb_pos.ne', EReal.coe_add]

private lemma coe_mul_add_of_pos_of_ne_top {c : ℝ} (hc : 0 < c) {u v : EReal}
    (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
    (c : EReal) * (u + v) = (c : EReal) * u + (c : EReal) * v := by
  induction u with
  | bot => rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hc, EReal.bot_add]
  | top => exact (hu rfl).elim
  | coe r₁ =>
    induction v with
    | bot => rw [EReal.add_bot, EReal.coe_mul_bot_of_pos hc, EReal.add_bot]
    | top => exact (hv rfl).elim
    | coe r₂ =>
      rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, mul_add]

private lemma sum_ne_top_of_ne_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coe_mul_sum_of_pos_of_ne_top {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {f : ι → EReal} (hf : ∀ i ∈ s, f i ≠ ⊤) :
    (c : EReal) * ∑ i ∈ s, f i = ∑ i ∈ s, (c : EReal) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, f i ≠ ⊤ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      coe_mul_add_of_pos_of_ne_top hc (hf a (Finset.mem_insert_self a s))
        (sum_ne_top_of_ne_top s hfs),
      ih hfs]

private lemma sum_simplex_mul_const_of_ne_top {ι : Type*} [Fintype ι] (q : StdSimplex ℝ ι)
    {v : EReal} (hv : v ≠ ⊤) :
    (∑ i : ι, if q.weights i = 0 then (0 : EReal) else (q.weights i : EReal) * v) = v := by
  classical
  induction v with
  | top => exact (hv rfl).elim
  | bot =>
    obtain ⟨i₀, hi₀⟩ := simplex_exists_pos q
    have hterm : (if q.weights i₀ = 0 then (0 : EReal) else (q.weights i₀ : EReal) * ⊥) = ⊥ := by
      simp [hi₀.ne', EReal.coe_mul_bot_of_pos hi₀]
    rw [← Finset.add_sum_erase _ _ (mem_univ i₀), hterm, EReal.bot_add]
  | coe r =>
    have hcongr : ∀ i : ι,
        (if q.weights i = 0 then (0 : EReal) else (q.weights i : EReal) * (r : EReal)) =
          ((q.weights i * r : ℝ) : EReal) := by
      intro i
      split_ifs with hqi
      · simp [hqi]
      · rw [EReal.coe_mul]
    simp_rw [hcongr, ← Real.coe_toERealAddHom, ← map_sum, Real.coe_toERealAddHom,
      ← Finset.sum_mul, q.total_of_fintype, one_mul]

private lemma weighted_term_mono {w : ℝ} (hw : 0 ≤ w) {u v : EReal} (huv : u ≤ v) :
    (if w = 0 then (0 : EReal) else (w : EReal) * u) ≤
      if w = 0 then (0 : EReal) else (w : EReal) * v := by
  split_ifs with hw0
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left huv (EReal.coe_nonneg.mpr hw)

end Helpers

section ChainRuleDecomposition

private lemma jointDist_snoc_weights {n d : ℕ} (P : MultiStepModel (n + 1) d)
    (x : Fin n → Fin d) (a : Fin d) :
    (jointDist P).weights (Fin.snoc (α := fun _ ↦ Fin d) x a) =
      (jointDist (truncateModel P n (Nat.le_succ n))).weights x *
        (P (Fin.last n) x).weights a := by
  rw [jointDist_weights_apply, jointDist_weights_apply, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hpref :
        takePrefix (Fin.snoc (α := fun _ ↦ Fin d) x a) s.castSucc = takePrefix x s := by
      ext r
      simp only [takePrefix_apply]
      have hr : (⟨r.val, lt_trans r.isLt s.castSucc.isLt⟩ : Fin (n + 1)) =
          (⟨r.val, lt_trans r.isLt s.isLt⟩ : Fin n).castSucc := rfl
      rw [hr, Fin.snoc_castSucc]
    rw [hpref, Fin.snoc_castSucc, truncateModel_apply]
    rfl
  · have hpref : takePrefix (Fin.snoc (α := fun _ ↦ Fin d) x a) (Fin.last n) = x := by
      ext r
      simp only [takePrefix_apply]
      have hr : (⟨r.val, lt_trans r.isLt (Fin.last n).isLt⟩ : Fin (n + 1)) = r.castSucc := rfl
      rw [hr, Fin.snoc_castSucc]
    rw [hpref, Fin.snoc_last]

private lemma prefixDist_truncateModel_eq {n d : ℕ} (P : MultiStepModel (n + 1) d)
    (s : Fin n) :
    prefixDist (truncateModel P n (Nat.le_succ n)) s = prefixDist P s.castSucc := by
  apply stdSimplex_ext
  intro y
  simp [prefixDist_weights_apply]

private lemma step_snoc_sum_eq {d : ℕ} (qNext pNext : StdSimplex ℝ (Fin d))
    {qx px : ℝ} (hqx : 0 ≤ qx) (hpx : 0 ≤ px) :
    (∑ a : Fin d,
        if qx * qNext.weights a = 0 then (0 : EReal)
        else ((qx * qNext.weights a : ℝ) : EReal) * extLog (px * pNext.weights a)) =
      (if qx = 0 then (0 : EReal) else (qx : EReal) * extLog px) +
        (if qx = 0 then (0 : EReal) else (qx : EReal) * oneStepLogPayoff qNext pNext) := by
  rcases hqx.eq_or_lt with rfl | hqx_pos
  · simp
  · simp only [hqx_pos.ne', ↓reduceIte]
    have hterm : ∀ a : Fin d,
        (if qx * qNext.weights a = 0 then (0 : EReal)
          else ((qx * qNext.weights a : ℝ) : EReal) * extLog (px * pNext.weights a)) =
        (if qNext.weights a = 0 then (0 : EReal)
          else (qx : EReal) * ((qNext.weights a : EReal) * extLog px)) +
        (if qNext.weights a = 0 then (0 : EReal)
          else (qx : EReal) * ((qNext.weights a : EReal) * extLog (pNext.weights a))) := by
      intro a
      by_cases hqa : qNext.weights a = 0
      · simp [hqa]
      · have hqa_pos : 0 < qNext.weights a :=
          lt_of_le_of_ne (qNext.weights_nonneg a) (Ne.symm hqa)
        have hmul_pos : 0 < qx * qNext.weights a := mul_pos hqx_pos hqa_pos
        simp only [hmul_pos.ne', hqa, ↓reduceIte]
        rw [extLog_mul_of_nonneg hpx (pNext.weights_nonneg a),
          coe_mul_add_of_pos_of_ne_top hmul_pos (extLog_ne_top px)
            (extLog_ne_top (pNext.weights a)),
          EReal.coe_mul, mul_assoc, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    · have hne_top : ∀ a ∈ (Finset.univ : Finset (Fin d)),
          (if qNext.weights a = 0 then (0 : EReal)
            else (qNext.weights a : EReal) * extLog px) ≠ ⊤ := by
        intro a _
        split_ifs with hqa
        · exact EReal.zero_ne_top
        · have hqa_pos : 0 < qNext.weights a :=
            lt_of_le_of_ne (qNext.weights_nonneg a) (Ne.symm hqa)
          induction hlog : extLog px with
          | bot => simp [EReal.coe_mul_bot_of_pos hqa_pos]
          | coe r => simp [← EReal.coe_mul]
          | top => exact (extLog_ne_top px hlog).elim
      have hpull : (∑ a : Fin d,
            if qNext.weights a = 0 then (0 : EReal)
            else (qx : EReal) * ((qNext.weights a : EReal) * extLog px)) =
          (qx : EReal) * ∑ a : Fin d,
            if qNext.weights a = 0 then (0 : EReal)
            else (qNext.weights a : EReal) * extLog px := by
        rw [coe_mul_sum_of_pos_of_ne_top Finset.univ hqx_pos hne_top]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs <;> simp
      rw [hpull, sum_simplex_mul_const_of_ne_top qNext (extLog_ne_top px)]
    · rw [oneStepLogPayoff_def]
      have hne_top : ∀ a ∈ (Finset.univ : Finset (Fin d)),
          (if qNext.weights a = 0 then (0 : EReal)
            else (qNext.weights a : EReal) * extLog (pNext.weights a)) ≠ ⊤ := by
        intro a _
        split_ifs with hqa
        · exact EReal.zero_ne_top
        · have hle : (qNext.weights a : EReal) * extLog (pNext.weights a) ≤ 0 := by
            by_cases hpa : 0 < pNext.weights a
            · rw [extLog_of_pos hpa, ← EReal.coe_mul]
              exact EReal.coe_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos
                (qNext.weights_nonneg a) (Real.log_nonpos hpa.le (pNext.weights_apply_le_one a)))
            · have hqa_pos : 0 < qNext.weights a :=
                lt_of_le_of_ne (qNext.weights_nonneg a) (Ne.symm hqa)
              rw [extLog_of_nonpos (not_lt.mp hpa), EReal.coe_mul_bot_of_pos hqa_pos]
              exact bot_le
          exact (lt_of_le_of_lt hle EReal.zero_lt_top).ne
      rw [coe_mul_sum_of_pos_of_ne_top Finset.univ hqx_pos hne_top]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp

/-- Chain-rule decomposition of the multi-step log-likelihood criterion into the sum over steps
$t$ of expected conditional one-step log-likelihood payoffs under the prefix marginals of `Q`. -/
theorem multiStepCriterion_eq_sum_step {T d : ℕ} (Q P : MultiStepModel T d) :
    multiStepCriterion Q P =
      ∑ t : Fin T, ∑ x : Fin t → Fin d,
        if (prefixDist Q t).weights x = 0 then 0
        else ((prefixDist Q t).weights x : EReal) * oneStepLogPayoff (Q t x) (P t x) := by
  induction T with
  | zero =>
    rw [multiStepCriterion_def, oneStepLogPayoff_def]
    simp
  | succ n ih =>
    let QInit : MultiStepModel n d := truncateModel Q n (Nat.le_succ n)
    let PInit : MultiStepModel n d := truncateModel P n (Nat.le_succ n)
    rw [multiStepCriterion_def, oneStepLogPayoff_def,
      ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d)),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hsnoc : ∀ p : Fin d × (Fin n → Fin d),
        Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d) p =
          Fin.snoc (α := fun _ ↦ Fin d) p.2 p.1 := fun _ ↦ rfl
    have hrewrite :
        (∑ x : Fin n → Fin d, ∑ a : Fin d,
          if (jointDist Q).weights (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d) (a, x)) = 0
          then (0 : EReal)
          else ((jointDist Q).weights
              (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d) (a, x)) : EReal) *
            extLog ((jointDist P).weights
              (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d) (a, x)))) =
        ∑ x : Fin n → Fin d,
          ((if (jointDist QInit).weights x = 0 then (0 : EReal)
            else ((jointDist QInit).weights x : EReal) * extLog ((jointDist PInit).weights x)) +
          (if (jointDist QInit).weights x = 0 then (0 : EReal)
            else ((jointDist QInit).weights x : EReal) *
              oneStepLogPayoff (Q (Fin.last n) x) (P (Fin.last n) x))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcongr :
          (∑ a : Fin d,
            if (jointDist Q).weights (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d) (a, x)) = 0
            then (0 : EReal)
            else ((jointDist Q).weights
              (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d) (a, x)) : EReal) *
              extLog ((jointDist P).weights
                (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d) (a, x)))) =
          ∑ a : Fin d,
            if (jointDist QInit).weights x * (Q (Fin.last n) x).weights a = 0 then (0 : EReal)
            else (((jointDist QInit).weights x * (Q (Fin.last n) x).weights a : ℝ) : EReal) *
              extLog ((jointDist PInit).weights x * (P (Fin.last n) x).weights a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hsnoc (a, x), jointDist_snoc_weights Q x a, jointDist_snoc_weights P x a]
      rw [hcongr]
      exact step_snoc_sum_eq (Q (Fin.last n) x) (P (Fin.last n) x)
        ((jointDist QInit).weights_nonneg x) ((jointDist PInit).weights_nonneg x)
    rw [hrewrite, Finset.sum_add_distrib, ← oneStepLogPayoff_def, ← multiStepCriterion_def,
      ih QInit PInit, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [prefixDist_truncateModel_eq Q s]
      dsimp only [QInit, PInit]
      rw [truncateModel_apply, truncateModel_apply]
      rfl
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hlast : prefixDist Q (Fin.last n) = jointDist QInit := by
        rw [prefixDist_def]
        rfl
      rw [hlast]

end ChainRuleDecomposition

section NatureSeparability

private lemma exists_ne_fin {d : ℕ} (hd : 2 ≤ d) (j : Fin d) : ∃ k : Fin d, k ≠ j := by
  by_cases hj : j.val = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hval : (1 : ℕ) = j.val := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
    have hval : (0 : ℕ) = j.val := congrArg Fin.val h
    omega

private noncomputable def shiftMassSimplex {d : ℕ} (pHat : StdSimplex ℝ (Fin d))
    {j k : Fin d} (hkj : k ≠ j) : StdSimplex ℝ (Fin d) :=
  mkStdSimplex
    (fun i ↦ if i = j then 0 else if i = k then pHat.weights k + pHat.weights j else pHat.weights i)
    (fun i ↦ by
      split_ifs
      · exact le_rfl
      · exact add_nonneg (pHat.weights_nonneg k) (pHat.weights_nonneg j)
      · exact pHat.weights_nonneg i)
    (by
      have hdiff : ∑ i : Fin d,
          ((if i = j then 0
            else if i = k then pHat.weights k + pHat.weights j else pHat.weights i) -
            pHat.weights i) = 0 := by
        have hpoint : ∀ i : Fin d,
            (if i = j then 0
              else if i = k then pHat.weights k + pHat.weights j else pHat.weights i) -
              pHat.weights i =
            (if i = j then -pHat.weights j else 0) +
              (if i = k then pHat.weights j else 0) := by
          intro i
          by_cases hij : i = j
          · subst hij
            simp [hkj.symm]
          · by_cases hik : i = k
            · subst hik
              simp [hkj]
            · simp [hij, hik]
        simp_rw [hpoint]
        rw [Finset.sum_add_distrib]
        simp
      have hsub := Finset.sum_sub_distrib (s := Finset.univ)
        (f := fun i : Fin d ↦ if i = j then 0
          else if i = k then pHat.weights k + pHat.weights j else pHat.weights i)
        (g := fun i : Fin d ↦ pHat.weights i)
      linarith [hdiff, hsub, pHat.total_of_fintype])

private lemma shiftMassSimplex_mem_tvBall {d : ℕ} (pHat : StdSimplex ℝ (Fin d))
    {j k : Fin d} (hkj : k ≠ j) {ε : ℝ} (hpj : pHat.weights j ≤ ε) :
    shiftMassSimplex pHat hkj ∈ tvBall pHat ε := by
  rw [mem_tvBall_iff, tvDist_eq_sum_pos_part]
  have hpoint : ∀ i : Fin d,
      max ((shiftMassSimplex pHat hkj).weights i - pHat.weights i) 0 =
        if i = k then pHat.weights j else 0 := by
    intro i
    simp only [shiftMassSimplex, mkStdSimplex_weights_apply]
    by_cases hij : i = j
    · subst hij
      simp [hkj.symm, pHat.weights_nonneg i]
    · by_cases hik : i = k
      · subst hik
        simp [hkj, pHat.weights_nonneg j]
      · simp [hij, hik]
  simp_rw [hpoint]
  simpa using hpj

/-- When $d \ge 2$ and Strategist places nonzero weight on a token $j$ with $\hat p_j \le \epsilon$,
Nature can zero out coordinate $j$ within the total-variation ball, driving the worst-case payoff
to $-\infty$ (`⊥`). -/
theorem oneStepWorstCase_eq_bot_of_le {d : ℕ} (hd : 2 ≤ d)
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} {j : Fin d}
    (hqj : q.weights j ≠ 0) (hpj : pHat.weights j ≤ ε) :
    oneStepWorstCase q pHat ε = ⊥ := by
  obtain ⟨k, hkj⟩ := exists_ne_fin hd j
  let pOpt := shiftMassSimplex pHat hkj
  have hmem : pOpt ∈ tvBall pHat ε := shiftMassSimplex_mem_tvBall pHat hkj hpj
  have hbot : oneStepLogPayoff q pOpt = ⊥ := by
    rw [oneStepLogPayoff_eq_bot_iff]
    exact ⟨j, hqj, by simp [pOpt, shiftMassSimplex]⟩
  rw [oneStepWorstCase_def, eq_bot_iff, ← hbot]
  exact biInf_le _ hmem

/-- For any Strategist distribution `q`, reference distribution `pHat`, and budget `0 ≤ ε`,
there exists a distribution `pOpt ∈ tvBall pHat ε` attaining the worst-case log-likelihood payoff
`oneStepWorstCase q pHat ε`. -/
theorem exists_isOptOneStepLogP {d : ℕ} (q pHat : StdSimplex ℝ (Fin d)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ pOpt : StdSimplex ℝ (Fin d), IsOptOneStepLogP q pHat ε pOpt := by
  classical
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · interval_cases d
    · have htot := pHat.total_of_fintype
      simp at htot
    · refine ⟨pHat, ?_⟩
      rw [isOptOneStepLogP_iff]
      refine ⟨self_mem_tvBall pHat hε, ?_⟩
      rw [oneStepWorstCase_def]
      apply le_antisymm
      · refine le_iInf₂ fun p _ ↦ ?_
        rw [Subsingleton.elim p pHat]
      · exact biInf_le _ (self_mem_tvBall pHat hε)
  · by_cases hbad : ∃ j : Fin d, q.weights j ≠ 0 ∧ pHat.weights j ≤ ε
    · rcases hbad with ⟨j, hqj, hpj⟩
      obtain ⟨k, hkj⟩ := exists_ne_fin hd2 j
      refine ⟨shiftMassSimplex pHat hkj, ?_⟩
      rw [isOptOneStepLogP_iff]
      refine ⟨shiftMassSimplex_mem_tvBall pHat hkj hpj, ?_⟩
      rw [oneStepWorstCase_eq_bot_of_le hd2 hqj hpj, oneStepLogPayoff_eq_bot_iff]
      exact ⟨j, hqj, by simp [shiftMassSimplex]⟩
    · push Not at hbad
      let supp : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ q.weights i ≠ 0
      have hpos : ∀ p ∈ tvBall pHat ε, ∀ i : Fin d, q.weights i ≠ 0 → 0 < p.weights i := by
        intro p hp i hqi
        have hgt : ε < pHat.weights i := hbad i hqi
        have habs := abs_sub_le_tvDist p pHat i
        have htv : tvDist p pHat ≤ ε := mem_tvBall_iff.mp hp
        linarith [(abs_le.mp habs).1]
      let g : StdSimplex ℝ (Fin d) → ℝ :=
        fun p ↦ ∑ i ∈ supp, q.weights i * Real.log (p.weights i)
      have hg_eq : ∀ p ∈ tvBall pHat ε, oneStepLogPayoff q p = (g p : EReal) := by
        intro p hp
        rw [oneStepLogPayoff_eq_sum_real q p (hpos p hp)]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ supp)]
        intro i _ hi
        have hqi : q.weights i = 0 := by simpa [supp] using hi
        simp [hqi]
      have hg_cont : ContinuousOn g (tvBall pHat ε) := by
        refine continuousOn_finsetSum supp fun i hi ↦ ?_
        have hqi : q.weights i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact continuousOn_const.mul ((StdSimplex.continuous_weights_apply ℝ i).continuousOn.log
          fun p hp ↦ (hpos p hp i hqi).ne')
      obtain ⟨pOpt, hpOpt_mem, hpOpt_min⟩ :=
        (isCompact_tvBall pHat ε).exists_isMinOn (tvBall_nonempty pHat hε) hg_cont
      refine ⟨pOpt, ?_⟩
      rw [isOptOneStepLogP_iff]
      refine ⟨hpOpt_mem, le_antisymm ?_ ?_⟩
      · rw [oneStepWorstCase_def]
        refine le_iInf₂ fun p hp ↦ ?_
        rw [hg_eq pOpt hpOpt_mem, hg_eq p hp, EReal.coe_le_coe_iff]
        exact hpOpt_min hp
      · rw [oneStepWorstCase_def]
        exact biInf_le _ hpOpt_mem

/-- Existence of a globally optimal multi-step response operator `pStar` for Nature over the
prefix-wise total-variation neighborhood when `0 ≤ ε`. -/
theorem exists_isOptimalNatureResponse {T d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d,
      IsOptimalNatureResponse pStar ε := by
  let pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d :=
    fun pHat Q t x ↦ (exists_isOptOneStepLogP (Q t x) (pHat t x) hε).choose
  refine ⟨pStar, ?_⟩
  rw [isOptimalNatureResponse_iff]
  intro pHat Q
  have hspec : ∀ (t : Fin T) (x : Fin t → Fin d),
      pStar pHat Q t x ∈ tvBall (pHat t x) ε ∧
        oneStepLogPayoff (Q t x) (pStar pHat Q t x) = oneStepWorstCase (Q t x) (pHat t x) ε :=
    fun t x ↦ isOptOneStepLogP_iff _ _ _ _ |>.mp
      (exists_isOptOneStepLogP (Q t x) (pHat t x) hε).choose_spec
  refine ⟨?_, ?_⟩
  · rw [mem_multiStepNeighborhood_iff]
    exact fun t x ↦ mem_tvBall_iff.mp (hspec t x).1
  · intro P hP
    rw [multiStepCriterion_eq_sum_step Q (pStar pHat Q), multiStepCriterion_eq_sum_step Q P]
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    refine weighted_term_mono ((prefixDist Q t).weights_nonneg x) ?_
    rw [(hspec t x).2, oneStepWorstCase_def]
    exact biInf_le _ (mem_tvBall_iff.mpr (mem_multiStepNeighborhood_iff.mp hP t x))

/-- Separability of Nature's multi-step minimization: for `0 ≤ ε`, the infimum of
`multiStepCriterion Q P` over `P ∈ multiStepNeighborhood pHat ε` equals the sum of prefix-weighted
one-step worst-case payoffs. -/
theorem inf_multiStepNeighborhood_eq_sum_worstCase {T d : ℕ} (Q pHat : MultiStepModel T d)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (⨅ P ∈ multiStepNeighborhood pHat ε, multiStepCriterion Q P) =
      ∑ t : Fin T, ∑ x : Fin t → Fin d,
        if (prefixDist Q t).weights x = 0 then 0
        else ((prefixDist Q t).weights x : EReal) * oneStepWorstCase (Q t x) (pHat t x) ε := by
  let POpt : MultiStepModel T d :=
    fun t x ↦ (exists_isOptOneStepLogP (Q t x) (pHat t x) hε).choose
  have hspec : ∀ (t : Fin T) (x : Fin t → Fin d),
      POpt t x ∈ tvBall (pHat t x) ε ∧
        oneStepLogPayoff (Q t x) (POpt t x) = oneStepWorstCase (Q t x) (pHat t x) ε :=
    fun t x ↦ isOptOneStepLogP_iff _ _ _ _ |>.mp
      (exists_isOptOneStepLogP (Q t x) (pHat t x) hε).choose_spec
  have hmem : POpt ∈ multiStepNeighborhood pHat ε := by
    rw [mem_multiStepNeighborhood_iff]
    exact fun t x ↦ mem_tvBall_iff.mp (hspec t x).1
  have heq : multiStepCriterion Q POpt =
      ∑ t : Fin T, ∑ x : Fin t → Fin d,
        if (prefixDist Q t).weights x = 0 then 0
        else ((prefixDist Q t).weights x : EReal) * oneStepWorstCase (Q t x) (pHat t x) ε := by
    rw [multiStepCriterion_eq_sum_step]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(hspec t x).2]
  rw [← heq]
  apply le_antisymm
  · exact biInf_le _ hmem
  · refine le_iInf₂ fun P hP ↦ ?_
    rw [heq, multiStepCriterion_eq_sum_step]
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    refine weighted_term_mono ((prefixDist Q t).weights_nonneg x) ?_
    rw [oneStepWorstCase_def]
    exact biInf_le _ (mem_tvBall_iff.mpr (mem_multiStepNeighborhood_iff.mp hP t x))

/-- Under any optimal Nature response operator `pStar`, the multi-step payoff against `Q` equals
the prefix-weighted sum of one-step worst-case payoffs. -/
theorem multiStepCriterion_optimalNatureResponse_eq {T d : ℕ}
    {pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d} {ε : ℝ}
    (hε : 0 ≤ ε) (hpStar : IsOptimalNatureResponse pStar ε)
    (pHat Q : MultiStepModel T d) :
    multiStepCriterion Q (pStar pHat Q) =
      ∑ t : Fin T, ∑ x : Fin t → Fin d,
        if (prefixDist Q t).weights x = 0 then 0
        else ((prefixDist Q t).weights x : EReal) * oneStepWorstCase (Q t x) (pHat t x) ε := by
  obtain ⟨hmem, hmin⟩ := isOptimalNatureResponse_iff pStar ε |>.mp hpStar pHat Q
  rw [← inf_multiStepNeighborhood_eq_sum_worstCase Q pHat hε]
  exact le_antisymm (le_iInf₂ hmin) (biInf_le _ hmem)

end NatureSeparability

section LocallyOptimalExistence

/-- On a nonempty finite vocabulary `Fin d`, the $\ell_\infty$ norm of a simplex weight vector
exceeds `ε` if and only if at least one coordinate weight exceeds `ε`. -/
theorem lt_norm_weights_iff_exists_lt {d : ℕ} [NeZero d]
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    ε < ‖(pHat.weights : Fin d → ℝ)‖ ↔ ∃ i : Fin d, ε < pHat.weights i := by
  have hle : ‖(pHat.weights : Fin d → ℝ)‖ ≤ ε ↔ ∀ i : Fin d, pHat.weights i ≤ ε := by
    rw [pi_norm_le_iff_of_nonempty (f := (pHat.weights : Fin d → ℝ))]
    refine forall_congr' fun i ↦ ?_
    rw [Real.norm_of_nonneg (pHat.weights_nonneg i)]
  rw [← not_le, hle]
  push Not
  rfl

/-- Existence of an optimal Strategist distribution `qOpt` for the one-step log-likelihood
Decoding Game on a nonempty finite vocabulary whenever `0 ≤ ε`. -/
theorem exists_isOptOneStepLogQ {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ qOpt : StdSimplex ℝ (Fin d), IsOptOneStepLogQ pHat ε qOpt := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    refine ⟨pointMass 0, ?_⟩
    rw [isOptOneStepLogQ_iff]
    intro q
    rw [Subsingleton.elim q (pointMass 0)]
  · by_cases hnorm : ε < ‖(pHat.weights : Fin d → ℝ)‖
    · obtain ⟨i₀, hi₀⟩ := (lt_norm_weights_iff_exists_lt pHat ε).mp hnorm
      let active : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
      have hactive_ne : active.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
      let δ : ℝ := active.inf' hactive_ne fun i ↦ pHat.weights i - ε
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        linarith [(Finset.mem_filter.mp hi).2]
      have hp_ge_δ : ∀ p ∈ tvBall pHat ε, ∀ i ∈ active, δ ≤ p.weights i := by
        intro p hp i hi
        have hδ_le : δ ≤ pHat.weights i - ε := Finset.inf'_le _ hi
        have habs := abs_sub_le_tvDist p pHat i
        have htv : tvDist p pHat ≤ ε := mem_tvBall_iff.mp hp
        linarith [(abs_le.mp habs).1]
      let φ : StdSimplex ℝ (Fin d) → StdSimplex ℝ (Fin d) → ℝ :=
        fun q p ↦ ∑ i ∈ active, q.weights i * Real.log (p.weights i)
      have hφ_cont : ∀ q : StdSimplex ℝ (Fin d), ContinuousOn (φ q) (tvBall pHat ε) := by
        intro q
        refine continuousOn_finsetSum active fun i hi ↦ ?_
        exact continuousOn_const.mul ((StdSimplex.continuous_weights_apply ℝ i).continuousOn.log
          fun p hp ↦ (lt_of_lt_of_le hδ_pos (hp_ge_δ p hp i hi)).ne')
      have hex_min : ∀ q : StdSimplex ℝ (Fin d),
          ∃ p ∈ tvBall pHat ε, IsMinOn (φ q) (tvBall pHat ε) p :=
        fun q ↦ (isCompact_tvBall pHat ε).exists_isMinOn (tvBall_nonempty pHat hε) (hφ_cont q)
      let pMin : StdSimplex ℝ (Fin d) → StdSimplex ℝ (Fin d) := fun q ↦ (hex_min q).choose
      have hpMin_mem : ∀ q, pMin q ∈ tvBall pHat ε := fun q ↦ (hex_min q).choose_spec.1
      have hpMin_le : ∀ q, ∀ p ∈ tvBall pHat ε, φ q (pMin q) ≤ φ q p :=
        fun q _ hp ↦ (hex_min q).choose_spec.2 hp
      let V : StdSimplex ℝ (Fin d) → ℝ := fun q ↦ φ q (pMin q)
      have hlog_bound : ∀ p ∈ tvBall pHat ε, ∀ i ∈ active,
          |Real.log (p.weights i)| ≤ -Real.log δ := by
        intro p hp i hi
        have hpi_ge : δ ≤ p.weights i := hp_ge_δ p hp i hi
        have hpi_pos : 0 < p.weights i := lt_of_lt_of_le hδ_pos hpi_ge
        have hlog_nonpos : Real.log (p.weights i) ≤ 0 :=
          Real.log_nonpos hpi_pos.le (p.weights_apply_le_one i)
        rw [abs_of_nonpos hlog_nonpos, neg_le_neg_iff]
        exact Real.log_le_log hδ_pos hpi_ge
      have hV_lip : ∀ q₁ q₂ : StdSimplex ℝ (Fin d),
          |V q₁ - V q₂| ≤
            ∑ i ∈ active, |q₁.weights i - q₂.weights i| * (-Real.log δ) := by
        have hhalf : ∀ q₁ q₂ : StdSimplex ℝ (Fin d),
            V q₂ - V q₁ ≤
              ∑ i ∈ active, |q₁.weights i - q₂.weights i| * (-Real.log δ) := by
          intro q₁ q₂
          have hle1 : V q₂ ≤ φ q₂ (pMin q₁) := hpMin_le q₂ (pMin q₁) (hpMin_mem q₁)
          have hdiff : φ q₂ (pMin q₁) - φ q₁ (pMin q₁) ≤
              ∑ i ∈ active, |q₁.weights i - q₂.weights i| * (-Real.log δ) := by
            calc
              φ q₂ (pMin q₁) - φ q₁ (pMin q₁) =
                  ∑ i ∈ active,
                    (q₂.weights i - q₁.weights i) * Real.log ((pMin q₁).weights i) := by
                simp only [φ, ← Finset.sum_sub_distrib, sub_mul]
              _ ≤ |∑ i ∈ active,
                    (q₂.weights i - q₁.weights i) * Real.log ((pMin q₁).weights i)| :=
                le_abs_self _
              _ ≤ ∑ i ∈ active,
                    |(q₂.weights i - q₁.weights i) * Real.log ((pMin q₁).weights i)| :=
                Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i ∈ active,
                    |q₁.weights i - q₂.weights i| * |Real.log ((pMin q₁).weights i)| := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [abs_mul, abs_sub_comm]
              _ ≤ ∑ i ∈ active, |q₁.weights i - q₂.weights i| * (-Real.log δ) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                exact mul_le_mul_of_nonneg_left (hlog_bound (pMin q₁) (hpMin_mem q₁) i hi)
                  (abs_nonneg _)
          linarith
        intro q₁ q₂
        rw [abs_sub_le_iff]
        refine ⟨?_, hhalf q₁ q₂⟩
        calc
          V q₁ - V q₂ ≤ ∑ i ∈ active, |q₂.weights i - q₁.weights i| * (-Real.log δ) :=
            hhalf q₂ q₁
          _ = ∑ i ∈ active, |q₁.weights i - q₂.weights i| * (-Real.log δ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_sub_comm]
      have hV_cont : Continuous V := by
        rw [continuous_iff_continuousAt]
        intro q₀
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        let B : StdSimplex ℝ (Fin d) → ℝ :=
          fun q ↦ ∑ i ∈ active, |q.weights i - q₀.weights i| * (-Real.log δ)
        have hB_cont : Continuous B := by
          dsimp only [B]
          fun_prop
        have hB_zero : B q₀ = 0 := by simp [B]
        have hB_tendsto : Tendsto B (𝓝 q₀) (𝓝 0) := by
          rw [← hB_zero]
          exact hB_cont.continuousAt
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hB_tendsto
        rw [Real.norm_eq_abs]
        exact hV_lip q q₀
      let QAdm : Set (StdSimplex ℝ (Fin d)) :=
        {q | ∀ i : Fin d, pHat.weights i ≤ ε → q.weights i = 0}
      have hQAdm_closed : IsClosed QAdm := by
        have hset : QAdm = ⋂ (i : Fin d) (_ : pHat.weights i ≤ ε), {q | q.weights i = 0} := by
          ext q
          simp [QAdm]
        rw [hset]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
          isClosed_eq (StdSimplex.continuous_weights_apply ℝ i) continuous_const
      have hQAdm_ne : QAdm.Nonempty := by
        refine ⟨pointMass i₀, fun i hi ↦ ?_⟩
        rw [pointMass_weights_apply]
        have hne : i ≠ i₀ := fun h ↦ by
          subst h
          linarith
        simp [hne]
      have hQAdm_val : ∀ q ∈ QAdm, oneStepWorstCase q pHat ε = (V q : EReal) := by
        intro q hq
        have hpayoff : ∀ p ∈ tvBall pHat ε, oneStepLogPayoff q p = (φ q p : EReal) := by
          intro p hp
          have hpos : ∀ i : Fin d, q.weights i ≠ 0 → 0 < p.weights i := by
            intro i hqi
            have hgt : ε < pHat.weights i := by
              by_contra hle
              exact hqi (hq i (not_lt.mp hle))
            exact lt_of_lt_of_le hδ_pos
              (hp_ge_δ p hp i (Finset.mem_filter.mpr ⟨mem_univ i, hgt⟩))
          rw [oneStepLogPayoff_eq_sum_real q p hpos]
          congr 1
          rw [← Finset.sum_subset (Finset.subset_univ active)]
          intro i _ hi
          have hle : pHat.weights i ≤ ε := by
            have hnot : ¬ ε < pHat.weights i := by simpa [active] using hi
            exact not_lt.mp hnot
          simp [hq i hle]
        rw [oneStepWorstCase_def]
        apply le_antisymm
        · calc
            (⨅ p ∈ tvBall pHat ε, oneStepLogPayoff q p) ≤ oneStepLogPayoff q (pMin q) :=
              biInf_le _ (hpMin_mem q)
            _ = (V q : EReal) := hpayoff (pMin q) (hpMin_mem q)
        · refine le_iInf₂ fun p hp ↦ ?_
          rw [hpayoff p hp, EReal.coe_le_coe_iff]
          exact hpMin_le q p hp
      obtain ⟨qOpt, hqOpt_mem, hqOpt_max⟩ :=
        hQAdm_closed.isCompact.exists_isMaxOn hQAdm_ne hV_cont.continuousOn
      refine ⟨qOpt, ?_⟩
      rw [isOptOneStepLogQ_iff]
      intro q
      by_cases hq : q ∈ QAdm
      · rw [hQAdm_val q hq, hQAdm_val qOpt hqOpt_mem, EReal.coe_le_coe_iff]
        exact hqOpt_max hq
      · have hex : ∃ j : Fin d, pHat.weights j ≤ ε ∧ q.weights j ≠ 0 := by
          simpa [QAdm] using hq
        rcases hex with ⟨j, hpj, hqj⟩
        rw [oneStepWorstCase_eq_bot_of_le hd2 hqj hpj]
        exact bot_le
    · have hall : ∀ i : Fin d, pHat.weights i ≤ ε := by
        intro i
        by_contra hlt
        exact hnorm ((lt_norm_weights_iff_exists_lt pHat ε).mpr ⟨i, not_le.mp hlt⟩)
      refine ⟨pointMass 0, ?_⟩
      rw [isOptOneStepLogQ_iff]
      intro q
      obtain ⟨j, hqj⟩ := simplex_exists_pos q
      rw [oneStepWorstCase_eq_bot_of_le hd2 hqj.ne' (hall j)]
      exact bot_le

/-- Any optimal one-step Strategist distribution attains the minimax value `oneStepGameValue`. -/
theorem oneStepWorstCase_eq_oneStepGameValue_of_isOpt {ι : Type*} [Fintype ι]
    {pHat qOpt : StdSimplex ℝ ι} {ε : ℝ} (hq : IsOptOneStepLogQ pHat ε qOpt) :
    oneStepWorstCase qOpt pHat ε = oneStepGameValue pHat ε := by
  rw [oneStepGameValue_def]
  exact le_antisymm (le_iSup (fun q ↦ oneStepWorstCase q pHat ε) qOpt)
    (iSup_le (isOptOneStepLogQ_iff pHat ε qOpt |>.mp hq))

/-- Existence of a locally optimal multi-step decoding strategy `qTilde` that simultaneously
satisfies `HasNoForesight` whenever `0 ≤ ε`. -/
theorem exists_locallyOptimalStrategy {T d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ qTilde : MultiStepModel T d → MultiStepModel T d,
      IsLocallyOptimalStrategy qTilde ε ∧ HasNoForesight qTilde := by
  let qOneStep : StdSimplex ℝ (Fin d) → StdSimplex ℝ (Fin d) :=
    fun p ↦ (exists_isOptOneStepLogQ p hε).choose
  refine ⟨fun pHat t x ↦ qOneStep (pHat t x), ?_, ?_⟩
  · rw [isLocallyOptimalStrategy_iff]
    exact fun pHat t x ↦ (exists_isOptOneStepLogQ (pHat t x) hε).choose_spec
  · rw [hasNoForesight_iff]
    intro t x pHat₁ pHat₂ hagree
    exact congrArg qOneStep (hagree t le_rfl x)

/-- Under any optimal Nature response `pStar` and locally optimal strategy `qTilde`, the
multi-step criterion equals the prefix-weighted sum of one-step minimax values. -/
theorem multiStepCriterion_locallyOptimal_eq {T d : ℕ}
    {pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d}
    {qTilde : MultiStepModel T d → MultiStepModel T d} {ε : ℝ} (hε : 0 ≤ ε)
    (hpStar : IsOptimalNatureResponse pStar ε)
    (hqTilde : IsLocallyOptimalStrategy qTilde ε) (pHat : MultiStepModel T d) :
    multiStepCriterion (qTilde pHat) (pStar pHat (qTilde pHat)) =
      ∑ t : Fin T, ∑ x : Fin t → Fin d,
        if (prefixDist (qTilde pHat) t).weights x = 0 then 0
        else ((prefixDist (qTilde pHat) t).weights x : EReal) *
          oneStepGameValue (pHat t x) ε := by
  rw [multiStepCriterion_optimalNatureResponse_eq hε hpStar pHat (qTilde pHat)]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hopt := isLocallyOptimalStrategy_iff qTilde ε |>.mp hqTilde pHat t x
  rw [oneStepWorstCase_eq_oneStepGameValue_of_isOpt hopt]

end LocallyOptimalExistence

section BudgetAndFiniteness

/-- Whenever the total-variation radius satisfies $\epsilon < 1 / d$ on a nonempty finite
vocabulary `Fin d`, every $T$-step autoregressive model automatically satisfies
`SatisfiesMultiStepBudget`. -/
theorem satisfiesMultiStepBudget_of_lt_inv_dim {T d : ℕ} [NeZero d]
    (pHat : MultiStepModel T d) {ε : ℝ} (hε_lt : ε < (d : ℝ)⁻¹) :
    SatisfiesMultiStepBudget pHat ε := by
  rw [satisfiesMultiStepBudget_iff]
  intro t x
  rw [lt_norm_weights_iff_exists_lt]
  have hex : ∃ i : Fin d, (d : ℝ)⁻¹ ≤ (pHat t x).weights i := by
    by_contra! hlt
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hsum : ∑ i : Fin d, (pHat t x).weights i < ∑ _i : Fin d, (d : ℝ)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
    have hconst : (∑ _i : Fin d, (d : ℝ)⁻¹) = 1 := by
      simp [mul_inv_cancel₀ hd_ne]
    linarith [(pHat t x).total_of_fintype]
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, lt_of_lt_of_le hε_lt hi⟩

/-- For any reference distribution `pHat` and nonnegative radius `0 ≤ ε`, the minimax one-step
game value is nonpositive. -/
theorem oneStepGameValue_le_zero {ι : Type*} [Fintype ι] (pHat : StdSimplex ℝ ι)
    {ε : ℝ} (hε : 0 ≤ ε) :
    oneStepGameValue pHat ε ≤ 0 := by
  rw [oneStepGameValue_def]
  refine iSup_le fun q ↦ ?_
  rw [oneStepWorstCase_def]
  exact le_trans (biInf_le _ (self_mem_tvBall pHat hε)) (oneStepLogPayoff_le_zero q pHat)

/-- When `0 ≤ ε` and `ε < ‖(pHat.weights : Fin d → ℝ)‖`, the one-step Decoding Game value is
strictly bounded away from $-\infty$ (`⊥`) and at most `0`. -/
theorem oneStepGameValue_bounds {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d))
    {ε : ℝ} (hε : 0 ≤ ε) (hbudget : ε < ‖(pHat.weights : Fin d → ℝ)‖) :
    ⊥ < oneStepGameValue pHat ε ∧ oneStepGameValue pHat ε ≤ 0 := by
  refine ⟨?_, oneStepGameValue_le_zero pHat hε⟩
  obtain ⟨i₀, hi₀⟩ := (lt_norm_weights_iff_exists_lt pHat ε).mp hbudget
  have hdiff_pos : 0 < pHat.weights i₀ - ε := sub_pos.mpr hi₀
  have hle_worst : (Real.log (pHat.weights i₀ - ε) : EReal) ≤
      oneStepWorstCase (pointMass i₀) pHat ε := by
    rw [oneStepWorstCase_def]
    refine le_iInf₂ fun p hp ↦ ?_
    have habs := abs_sub_le_tvDist p pHat i₀
    have htv : tvDist p pHat ≤ ε := mem_tvBall_iff.mp hp
    have hpi₀_ge : pHat.weights i₀ - ε ≤ p.weights i₀ := by linarith [(abs_le.mp habs).1]
    have hpos : ∀ i : Fin d, (pointMass i₀).weights i ≠ 0 → 0 < p.weights i := by
      intro i hi
      rw [pointMass_weights_apply] at hi
      have heq : i = i₀ := by
        by_contra hne
        simp [hne] at hi
      subst heq
      exact lt_of_lt_of_le hdiff_pos hpi₀_ge
    rw [oneStepLogPayoff_eq_sum_real (pointMass i₀) p hpos]
    simp only [pointMass_weights_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, EReal.coe_le_coe_iff]
    exact Real.log_le_log hdiff_pos hpi₀_ge
  rw [oneStepGameValue_def]
  exact lt_of_lt_of_le (EReal.bot_lt_coe _)
    (le_trans hle_worst (le_iSup (fun q ↦ oneStepWorstCase q pHat ε) (pointMass i₀)))

end BudgetAndFiniteness

section NoForesightOptimality

private lemma prefixDist_congr_of_lt {T d : ℕ} {P₁ P₂ : MultiStepModel T d} {s : Fin T}
    (hagree : ∀ (r : Fin T), r < s → ∀ y : Fin r → Fin d, P₁ r y = P₂ r y) :
    prefixDist P₁ s = prefixDist P₂ s := by
  apply stdSimplex_ext
  intro x
  rw [prefixDist_weights_apply, prefixDist_weights_apply]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hr_lt : (⟨r.val, lt_trans r.isLt s.isLt⟩ : Fin T) < s := r.isLt
  rw [hagree ⟨r.val, lt_trans r.isLt s.isLt⟩ hr_lt (takePrefix x r)]

private lemma exists_shifted_model_le_aux {T d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 ≤ ε)
    {Q : MultiStepModel T d → MultiStepModel T d} (hQ : HasNoForesight Q)
    {pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d}
    (hpStar : IsOptimalNatureResponse pStar ε)
    {qTilde : MultiStepModel T d → MultiStepModel T d}
    (hqTilde : IsLocallyOptimalStrategy qTilde ε)
    (pHatStar : MultiStepModel T d) :
    ∃ pHatDoubleStar : MultiStepModel T d,
      (SatisfiesMultiStepBudget pHatStar ε → SatisfiesMultiStepBudget pHatDoubleStar ε) ∧
        multiStepCriterion (Q pHatDoubleStar) (pStar pHatDoubleStar (Q pHatDoubleStar)) ≤
          multiStepCriterion (qTilde pHatStar) (pStar pHatStar (qTilde pHatStar)) := by
  classical
  by_cases hsame : ∀ (t : Fin T) (x : Fin t → Fin d), Q pHatStar t x = qTilde pHatStar t x
  · refine ⟨pHatStar, id, ?_⟩
    have hfun : Q pHatStar = qTilde pHatStar := funext fun t ↦ funext fun x ↦ hsame t x
    rw [hfun]
  · push Not at hsame
    let diffSteps : Finset (Fin T) :=
      Finset.univ.filter fun t : Fin T ↦ ∃ x : Fin t → Fin d, Q pHatStar t x ≠ qTilde pHatStar t x
    have hdiff_ne : diffSteps.Nonempty := by
      rcases hsame with ⟨t, x, hne⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨mem_univ t, ⟨x, hne⟩⟩⟩
    let t₀ : Fin T := diffSteps.min' hdiff_ne
    have hbefore : ∀ (s : Fin T), s < t₀ →
        ∀ x : Fin s → Fin d, Q pHatStar s x = qTilde pHatStar s x := by
      intro s hs x
      by_contra hne
      have hmem : s ∈ diffSteps := Finset.mem_filter.mpr ⟨mem_univ s, ⟨x, hne⟩⟩
      exact not_le_of_gt hs (Finset.min'_le diffSteps s hmem)
    have hex_min : ∀ s : Fin T,
        ∃ xMin ∈ (Finset.univ : Finset (Fin s → Fin d)),
          ∀ y ∈ (Finset.univ : Finset (Fin s → Fin d)),
            oneStepGameValue (pHatStar s xMin) ε ≤ oneStepGameValue (pHatStar s y) ε :=
      fun s ↦ Finset.exists_min_image Finset.univ
        (fun y : Fin s → Fin d ↦ oneStepGameValue (pHatStar s y) ε) Finset.univ_nonempty
    let xMin : ∀ s : Fin T, Fin s → Fin d := fun s ↦ (hex_min s).choose
    have hxMin_le : ∀ (s : Fin T) (y : Fin s → Fin d),
        oneStepGameValue (pHatStar s (xMin s)) ε ≤ oneStepGameValue (pHatStar s y) ε :=
      fun s y ↦ (hex_min s).choose_spec.2 y (mem_univ y)
    let pHatDoubleStar : MultiStepModel T d :=
      fun s x ↦ if s ≤ t₀ then pHatStar s x else pHatStar s (xMin s)
    refine ⟨pHatDoubleStar, ?_, ?_⟩
    · intro hbudget
      rw [satisfiesMultiStepBudget_iff] at hbudget ⊢
      intro s x
      dsimp only [pHatDoubleStar]
      split_ifs
      · exact hbudget s x
      · exact hbudget s (xMin s)
    · have hQ_le_t₀ : ∀ (s : Fin T), s ≤ t₀ →
          ∀ x : Fin s → Fin d, Q pHatDoubleStar s x = Q pHatStar s x := by
        intro s hs x
        refine hasNoForesight_iff Q |>.mp hQ s x pHatDoubleStar pHatStar ?_
        intro r hrs y
        have hr_le : r ≤ t₀ := le_trans hrs hs
        simp [pHatDoubleStar, hr_le]
      have hpref_le_t₀ : ∀ (s : Fin T), s ≤ t₀ →
          prefixDist (Q pHatDoubleStar) s = prefixDist (qTilde pHatStar) s := by
        intro s hs
        refine prefixDist_congr_of_lt fun r hr y ↦ ?_
        have hr_le : r ≤ t₀ := le_trans hr.le hs
        rw [hQ_le_t₀ r hr_le y, hbefore r (lt_of_lt_of_le hr hs) y]
      rw [multiStepCriterion_optimalNatureResponse_eq hε hpStar pHatDoubleStar
            (Q pHatDoubleStar),
        multiStepCriterion_locallyOptimal_eq hε hpStar hqTilde pHatStar]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      by_cases hs : s ≤ t₀
      · rw [hpref_le_t₀ s hs]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        refine weighted_term_mono ((prefixDist (qTilde pHatStar) s).weights_nonneg x) ?_
        have hp_eq : pHatDoubleStar s x = pHatStar s x := by simp [pHatDoubleStar, hs]
        rw [hQ_le_t₀ s hs x, hp_eq, oneStepGameValue_def]
        exact le_iSup (fun q ↦ oneStepWorstCase q (pHatStar s x) ε) (Q pHatStar s x)
      · have hgt : t₀ < s := not_le.mp hs
        let v : EReal := oneStepGameValue (pHatStar s (xMin s)) ε
        have hv_ne_top : v ≠ ⊤ :=
          (lt_of_le_of_lt (oneStepGameValue_le_zero (pHatStar s (xMin s)) hε)
            EReal.zero_lt_top).ne
        calc
          (∑ x : Fin s → Fin d,
              if (prefixDist (Q pHatDoubleStar) s).weights x = 0 then (0 : EReal)
              else ((prefixDist (Q pHatDoubleStar) s).weights x : EReal) *
                oneStepWorstCase (Q pHatDoubleStar s x) (pHatDoubleStar s x) ε)
            ≤ ∑ x : Fin s → Fin d,
                if (prefixDist (Q pHatDoubleStar) s).weights x = 0 then (0 : EReal)
                else ((prefixDist (Q pHatDoubleStar) s).weights x : EReal) * v := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              refine weighted_term_mono
                ((prefixDist (Q pHatDoubleStar) s).weights_nonneg x) ?_
              have hp_eq : pHatDoubleStar s x = pHatStar s (xMin s) := by
                simp [pHatDoubleStar, not_le.mpr hgt]
              rw [hp_eq]
              dsimp only [v]
              rw [oneStepGameValue_def]
              exact le_iSup (fun q ↦ oneStepWorstCase q (pHatStar s (xMin s)) ε)
                (Q pHatDoubleStar s x)
          _ = v := sum_simplex_mul_const_of_ne_top (prefixDist (Q pHatDoubleStar) s) hv_ne_top
          _ = ∑ x : Fin s → Fin d,
                if (prefixDist (qTilde pHatStar) s).weights x = 0 then (0 : EReal)
                else ((prefixDist (qTilde pHatStar) s).weights x : EReal) * v :=
              (sum_simplex_mul_const_of_ne_top (prefixDist (qTilde pHatStar) s) hv_ne_top).symm
          _ ≤ ∑ x : Fin s → Fin d,
                if (prefixDist (qTilde pHatStar) s).weights x = 0 then (0 : EReal)
                else ((prefixDist (qTilde pHatStar) s).weights x : EReal) *
                  oneStepGameValue (pHatStar s x) ε := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              exact weighted_term_mono ((prefixDist (qTilde pHatStar) s).weights_nonneg x)
                (hxMin_le s x)

/-- Shifted-future domination lemma: for every budget-admissible language model `pHatStar`,
there exists a budget-admissible model `pHatDoubleStar` (obtained by shifting future transitions
after the first disagreement step to worst-case prefixes) on which the worst-case multi-step
payoff of a no-foresight strategy `Q` is at most that of the locally optimal strategy `qTilde` on
`pHatStar`. -/
theorem exists_shifted_model_le_locallyOptimal {T d : ℕ} [NeZero d] {ε : ℝ}
    (hε : 0 ≤ ε) {Q : MultiStepModel T d → MultiStepModel T d} (hQ : HasNoForesight Q)
    {pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d}
    (hpStar : IsOptimalNatureResponse pStar ε)
    {qTilde : MultiStepModel T d → MultiStepModel T d}
    (hqTilde : IsLocallyOptimalStrategy qTilde ε)
    (pHatStar : MultiStepModel T d) (hbudget : SatisfiesMultiStepBudget pHatStar ε) :
    ∃ pHatDoubleStar : MultiStepModel T d,
      SatisfiesMultiStepBudget pHatDoubleStar ε ∧
        multiStepCriterion (Q pHatDoubleStar)
            (pStar pHatDoubleStar (Q pHatDoubleStar)) ≤
          multiStepCriterion (qTilde pHatStar)
            (pStar pHatStar (qTilde pHatStar)) := by
  obtain ⟨pHatDoubleStar, hbud, hle⟩ :=
    exists_shifted_model_le_aux hε hQ hpStar hqTilde pHatStar
  exact ⟨pHatDoubleStar, hbud hbudget, hle⟩

/-- Worst-case optimality of the locally optimal strategy among all no-foresight strategies over
budget-admissible multi-step models: the infimum of the worst-case multi-step log-likelihood
attained by `qTilde` dominates that of any no-foresight strategy `Q`. -/
theorem prop_greedy {T d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 ≤ ε)
    {Q : MultiStepModel T d → MultiStepModel T d} (hQ : HasNoForesight Q)
    {pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d}
    (hpStar : IsOptimalNatureResponse pStar ε)
    {qTilde : MultiStepModel T d → MultiStepModel T d}
    (hqTilde : IsLocallyOptimalStrategy qTilde ε) :
    (⨅ (pHat : MultiStepModel T d) (_ : SatisfiesMultiStepBudget pHat ε),
        multiStepCriterion (Q pHat) (pStar pHat (Q pHat))) ≤
      ⨅ (pHat : MultiStepModel T d) (_ : SatisfiesMultiStepBudget pHat ε),
        multiStepCriterion (qTilde pHat) (pStar pHat (qTilde pHat)) := by
  refine le_iInf₂ fun pHatStar hbudget ↦ ?_
  obtain ⟨pHatDoubleStar, hbudget₂, hle⟩ :=
    exists_shifted_model_le_locallyOptimal hε hQ hpStar hqTilde pHatStar hbudget
  exact le_trans (iInf₂_le_of_le pHatDoubleStar hbudget₂ le_rfl) hle

/-- Unrestricted worst-case optimality of the locally optimal strategy among all no-foresight
strategies over all $T$-step autoregressive models `MultiStepModel T d`. -/
theorem prop_greedy_univ {T d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 ≤ ε)
    {Q : MultiStepModel T d → MultiStepModel T d} (hQ : HasNoForesight Q)
    {pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d}
    (hpStar : IsOptimalNatureResponse pStar ε)
    {qTilde : MultiStepModel T d → MultiStepModel T d}
    (hqTilde : IsLocallyOptimalStrategy qTilde ε) :
    (⨅ pHat : MultiStepModel T d,
        multiStepCriterion (Q pHat) (pStar pHat (Q pHat))) ≤
      ⨅ pHat : MultiStepModel T d,
        multiStepCriterion (qTilde pHat) (pStar pHat (qTilde pHat)) := by
  refine le_iInf fun pHatStar ↦ ?_
  obtain ⟨pHatDoubleStar, _, hle⟩ :=
    exists_shifted_model_le_aux hε hQ hpStar hqTilde pHatStar
  exact le_trans (iInf_le (fun pHat ↦ multiStepCriterion (Q pHat) (pStar pHat (Q pHat)))
    pHatDoubleStar) hle

end NoForesightOptimality

end Papers.arxiv_2410_03968
