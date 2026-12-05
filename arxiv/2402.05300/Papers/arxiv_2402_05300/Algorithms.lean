module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.Formulation
public import Mathlib.Order.SaddlePoint
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exact Inner-Oracle, Mixture-Sampling, and Hypersimplex-Projection Algorithms

Formalization of the greedy inner-minimization oracle, non-saddle-point property, high-reward
pure-strategy regime, greedy hypersimplex mixture decomposition, and dual-threshold projection of
Mevan Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward
Allocation* (`arXiv:2402.05300v4`), under standard Lean axioms.

## Main declarations

- `greedyMinDropStep`, `greedyMinDropIter`, `algo0LiteralArgmin_counterexample`,
  `greedyMaxDropStep`, `greedyMaxDropOut`, `expectedUtility_greedyMaxDropOut_eq_worstCaseUtility`,
  `algo1GreedyTrajectory`, `algo1GreedyOutputP`, `algo1GreedyOutputX`,
  `maximinUtility_sub_algo1GreedyOutput_le`, `maximinUtility_sub_algo1GreedyOutput_le_of_eps`.
- `twoResource_not_isSaddlePointOn`, `twoResource_maximin_and_no_saddlePoint`,
  `pureFirstResourceStrategy`, `unique_maximin_pureFirstResourceStrategy`.
- `hypersimplexSampleState`, `hypersimplexSampleSteps`, `hypersimplexSample_invariant`,
  `hypersimplexSample_decomposition`.
- `projSortedVec`, `projRightLoop`, `projLeftLoop`, `projAlgoPair`, `projAlgoOut`,
  `projAlgoOut_eq_hypersimplexProj`.

## Source correspondence

- Appendix A, Algorithm 2 (`\label{algo:0}`,
  `main.tex:1377-1389`) and projected subgradient wiring: `greedyMinDropStep`,
  `algo0LiteralArgmin_counterexample`, `greedyMaxDropOut`,
  `expectedUtility_greedyMaxDropOut_eq_worstCaseUtility`, `algo1GreedyOutputP`,
  `algo1GreedyOutputX`, `maximinUtility_sub_algo1GreedyOutput_le`.
- Non-saddle-point witness and Section IV high-reward regime ($E_1 > m, r = 1$):
  `twoResource_not_isSaddlePointOn`, `twoResource_maximin_and_no_saddlePoint`,
  `pureFirstResourceStrategy`, `unique_maximin_pureFirstResourceStrategy`.
- Hypersimplex mixture decomposition: `hypersimplexSampleState`, `hypersimplexSampleSteps`,
  `hypersimplexSample_decomposition`.
- Appendix F, Algorithm 4 (`\label{algo:333}`,
  `main.tex:2220-2330`): `projSortedVec`, `projRightLoop`, `projLeftLoop`, `projAlgoPair`,
  `projAlgoOut`, `projAlgoOut_eq_hypersimplexProj`.

## Source notes

In Appendix A Algorithm 2 (`\label{algo:0}`, `main.tex:1385`), the index-selection display writes
`\arg\min` over $\frac{p_k F_k}{1 + x_k} - \frac{p_k F_k}{2 + x_k}$, which maximizes rather than
minimizes $f(\vec{p}, \vec{x})$ over $\mathcal{J}$ (`algo0LiteralArgmin_counterexample`).
Replacing `\arg\min` by `\arg\max` yields an exact minimizer over $\mathcal{J}$
(`expectedUtility_greedyMaxDropOut_eq_worstCaseUtility`) and preserves subgradient convergence
(`maximinUtility_sub_algo1GreedyOutput_le`).
-/

public section
open Set
namespace Papers.arxiv_2402_05300

private theorem maximinUtility_eq_of_isMaxOn {n m r : ℕ} {E : Fin n → ℝ}
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hmax : IsMaxOn (worstCaseUtility m r E) (hypersimplex n (r : ℝ)) pStar) :
    maximinUtility m r E = worstCaseUtility m r E pStar :=
  le_antisymm (by
    rw [maximinUtility_def]
    refine csSup_le ⟨_, Set.mem_image_of_mem _ hpStar⟩ fun _ ⟨_, hq, h⟩ ↦ h ▸ hmax hq)
    (worstCaseUtility_le_maximinUtility E hpStar)

/-! ### Appendix A,
  Algorithm 2: Literal `\arg\min` Counterexample and Repaired `\arg\max` -/

/-- Greedy step incrementing a coordinate $i$ with $x_i < m - 1$ minimizing `greedyMarginalDrop`. -/
noncomputable def greedyMinDropStep {n : ℕ} (m : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) : Fin n → ℕ :=
  if h : (Finset.univ.filter fun k : Fin n ↦ x k < m - 1).Nonempty then
    Function.update x (Classical.choose (Finset.exists_mem_eq_inf' h (greedyMarginalDrop E p x)))
      (x (Classical.choose (Finset.exists_mem_eq_inf' h (greedyMarginalDrop E p x))) + 1) else x
/-- Unfolding equation for `greedyMinDropStep`. -/
theorem greedyMinDropStep_def {n : ℕ} (m : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) :
    greedyMinDropStep m E p x = if h : (Finset.univ.filter fun k : Fin n ↦ x k < m - 1).Nonempty
      then Function.update x (Classical.choose (Finset.exists_mem_eq_inf' h
        (greedyMarginalDrop E p x))) (x (Classical.choose (Finset.exists_mem_eq_inf' h
        (greedyMarginalDrop E p x))) + 1) else x := by rfl
/-- Iteration of `greedyMinDropStep` for $(m - 1) r$ steps from $0$. -/
noncomputable def greedyMinDropIter {n : ℕ} (m r : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : Fin n → ℕ := (greedyMinDropStep m E p)^[(m - 1) * r] 0
/-- Unfolding equation for `greedyMinDropIter`. -/
theorem greedyMinDropIter_def {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    greedyMinDropIter m r E p = (greedyMinDropStep m E p)^[(m - 1) * r] 0 := by rfl
private theorem mem_actionSet_two_one_one_iff {x : Fin 2 → ℕ} :
    x ∈ actionSet 2 1 1 ↔ x = ![1, 0] ∨ x = ![0, 1] := by
  rw [mem_actionSet_iff, Fin.sum_univ_two]; refine ⟨fun ⟨hle, hs⟩ ↦ ?_, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle 0) with h0 | h0 <;> [right; left] <;>
      ext j <;> have := hle 1 <;> fin_cases j <;> simp <;> omega
  · rintro (rfl | rfl) <;> exact ⟨fun j ↦ by fin_cases j <;> decide, by decide⟩
/-- Counterexample showing that selecting the minimum marginal utility drop fails to minimize
$f(p, x)$ over $\mathcal{J}_{m-1}$ on $n = 2, m = 2, r = 1, E = (4, 2), p = (1/2, 1/2)$. -/
theorem algo0LiteralArgmin_counterexample :
    let E : Fin 2 → ℝ := ![4, 2]; let p : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    p ∈ hypersimplex 2 1 ∧ greedyMarginalDrop E p 0 1 = 1 / 2 ∧ greedyMarginalDrop E p 0 0 = 1 ∧
    (∀ k : Fin 2, k ≠ 1 → greedyMarginalDrop E p 0 1 < greedyMarginalDrop E p 0 k) ∧
    greedyMinDropIter 2 1 E p = ![0, 1] ∧ greedyMinDropIter 2 1 E p ∈ actionSet 2 (2 - 1) 1 ∧
    expectedUtility E p (greedyMinDropIter 2 1 E p) = 5 / 2 ∧ worstCaseUtility 2 1 E p = 2 ∧
    expectedUtility E p (greedyMinDropIter 2 1 E p) ≠ worstCaseUtility 2 1 E p := by
  dsimp only; set E : Fin 2 → ℝ := ![4, 2]; set p : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  have hp : p ∈ hypersimplex 2 1 :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hd1 : greedyMarginalDrop E p 0 1 = 1 / 2 := by simp [greedyMarginalDrop_def, E, p]; norm_num
  have hd0 : greedyMarginalDrop E p 0 0 = 1 := by simp [greedyMarginalDrop_def, E, p]; norm_num
  have huniq : ∀ k : Fin 2, k ≠ 1 → greedyMarginalDrop E p 0 1 < greedyMarginalDrop E p 0 k := by
    intro k hk; fin_cases k
    · change greedyMarginalDrop E p 0 1 < greedyMarginalDrop E p 0 0; linarith
    · exact (hk rfl).elim
  have hiter : greedyMinDropIter 2 1 E p = ![0, 1] := by
    have hne : (Finset.univ.filter fun k : Fin 2 ↦ (0 : Fin 2 → ℕ) k < 1).Nonempty := ⟨1, by simp⟩
    rw [greedyMinDropIter_def]; change greedyMinDropStep 2 E p 0 = _
    rw [greedyMinDropStep_def, dite_eq_left hne]
    set i := Classical.choose (Finset.exists_mem_eq_inf' hne (greedyMarginalDrop E p 0))
    have : greedyMarginalDrop E p 0 i ≤ greedyMarginalDrop E p 0 1 := (Classical.choose_spec
      (Finset.exists_mem_eq_inf' hne (greedyMarginalDrop E p 0))).2 ▸ Finset.inf'_le _ (by simp)
    rw [show i = 1 by by_contra h; linarith [huniq i h]]; ext j; fin_cases j <;> simp
  have hv : expectedUtility E p ![0, 1] = 5 / 2 ∧ expectedUtility E p ![1, 0] = 2 := by
    constructor <;> (simp [expectedUtility_def, Fin.sum_univ_two, E, p]; norm_num)
  have hx10 := mem_actionSet_two_one_one_iff.mpr (Or.inl rfl)
  have hworst : worstCaseUtility 2 1 E p = 2 := le_antisymm
    (by linarith [worstCaseUtility_le_expectedUtility (m := 2) E p hx10])
    ((le_worstCaseUtility_iff (m := 2) (r := 1) (by omega) (by omega) E p 2).mpr fun x hx ↦ by
      rcases mem_actionSet_two_one_one_iff.mp hx with rfl | rfl <;> linarith [hv.1, hv.2])
  exact ⟨hp, hd1, hd0, huniq, hiter, hiter ▸ mem_actionSet_two_one_one_iff.mpr (Or.inr rfl),
    hiter ▸ hv.1, hworst, by rw [hiter, hv.1, hworst]; norm_num⟩
/-- Repaired greedy step incrementing a coordinate $i$ maximizing `greedyMarginalDrop`. -/
noncomputable def greedyMaxDropStep {n : ℕ} (m : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) : Fin n → ℕ :=
  if h : (Finset.univ.filter fun k : Fin n ↦ x k < m - 1).Nonempty then
    Function.update x (Classical.choose (Finset.exists_mem_eq_sup' h (greedyMarginalDrop E p x)))
      (x (Classical.choose (Finset.exists_mem_eq_sup' h (greedyMarginalDrop E p x))) + 1) else x
/-- Unfolding equation for `greedyMaxDropStep`. -/
theorem greedyMaxDropStep_def {n : ℕ} (m : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) :
    greedyMaxDropStep m E p x = if h : (Finset.univ.filter fun k : Fin n ↦ x k < m - 1).Nonempty
      then Function.update x (Classical.choose (Finset.exists_mem_eq_sup' h
        (greedyMarginalDrop E p x))) (x (Classical.choose (Finset.exists_mem_eq_sup' h
        (greedyMarginalDrop E p x))) + 1) else x := by rfl
/-- Output of the repaired incremental greedy oracle after $(m - 1) r$ steps from $0$. -/
noncomputable def greedyMaxDropOut {n : ℕ} (m r : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : Fin n → ℕ := (greedyMaxDropStep m E p)^[(m - 1) * r] 0
/-- Unfolding equation for `greedyMaxDropOut`. -/
theorem greedyMaxDropOut_def {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    greedyMaxDropOut m r E p = (greedyMaxDropStep m E p)^[(m - 1) * r] 0 := by rfl
private noncomputable def marginalDropAt {n : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (k : Fin n) (y : ℕ) : ℝ :=
  E k * p k / (1 + (y : ℝ)) - E k * p k / (2 + (y : ℝ))
private theorem marginalDropAt_antitone {n : ℕ} {E : Fin n → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hEp : ∀ k, 0 ≤ E k * p k) (k : Fin n) :
    Antitone (marginalDropAt E p k) := fun y₁ y₂ hy ↦ by
  have hrew : ∀ y : ℕ, marginalDropAt E p k y = E k * p k / ((1 + (y : ℝ)) * (2 + (y : ℝ))) :=
    fun y ↦ by unfold marginalDropAt; field_simp; ring
  rw [hrew y₁, hrew y₂]; have : (y₁ : ℝ) ≤ y₂ := Nat.cast_le.mpr hy
  exact div_le_div_of_nonneg_left (hEp k) (by positivity)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) y₁])
private def slotsOf {n : ℕ} (x : Fin n → ℕ) : Finset ((_ : Fin n) × ℕ) :=
  Finset.univ.sigma fun k ↦ Finset.range (x k)
private theorem slotsOf_card_and_sum {n : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) :
    (slotsOf x).card = ∑ k : Fin n, x k ∧ (∑ z ∈ slotsOf x, marginalDropAt E p z.1 z.2) =
      expectedUtility E p 0 - expectedUtility E p x := by
  refine ⟨by simp [slotsOf], ?_⟩
  have htel : ∀ (k : Fin n) (d : ℕ), ∑ y ∈ Finset.range d, marginalDropAt E p k y =
      E k * p k / (1 + (0 : ℝ)) - E k * p k / (1 + d) := fun k d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, ih, marginalDropAt, Nat.cast_add, Nat.cast_one]; ring
  rw [slotsOf, ← Finset.sum_sigma']; simp_rw [htel, Finset.sum_sub_distrib]
  simp [expectedUtility_def]
private theorem sum_le_sum_of_sdiff_le {α : Type*} {w : α → ℝ} {S T : Finset α}
    (hcard : T.card = S.card) (hdom : ∀ a ∈ S, ∀ b ∈ T, b ∉ S → w b ≤ w a) :
    ∑ x ∈ T, w x ≤ ∑ x ∈ S, w x := by
  classical
  have hsc : (T \ S).card = (S \ T).card := by
    have := Finset.card_inter_add_card_sdiff T S
    have := Finset.card_inter_add_card_sdiff S T; rw [Finset.inter_comm T S] at *; omega
  have hss : ∑ b ∈ T \ S, w b ≤ ∑ a ∈ S \ T, w a := by
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hne w
      refine (Finset.sum_le_sum fun b hb ↦ hdom a₀ (Finset.mem_sdiff.mp ha₀).1 b
        (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2).trans ?_
      rw [Finset.sum_const, hsc, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha ↦ hmin ▸ Finset.inf'_le w ha
    · have hST : S \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hST, Finset.card_eq_zero.mp (by simp [hsc, hST] : (T \ S).card = 0)]
  have hT := Finset.sum_union (f := w) (Finset.disjoint_sdiff_inter T S)
  have hS := Finset.sum_union (f := w) (Finset.disjoint_sdiff_inter S T)
  rw [Finset.sdiff_union_inter, Finset.inter_comm] at hT
  rw [Finset.sdiff_union_inter] at hS; linarith
private theorem greedyMaxDropStep_iter_props {n m : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : t ≤ (m - 1) * n) :
    let xt := (greedyMaxDropStep m E p)^[t] 0
    (∀ k, xt k ≤ m - 1) ∧ (∑ k : Fin n, xt k = t) ∧
    ((∀ k, 0 ≤ E k * p k) → ∀ a ∈ slotsOf xt, ∀ b ∉ slotsOf xt, b.2 < m - 1 →
      marginalDropAt E p b.1 b.2 ≤ marginalDropAt E p a.1 a.2) := by
  induction t with
  | zero => refine ⟨fun _ ↦ Nat.zero_le _, by simp, fun _ a ha ↦ by simp [slotsOf] at ha⟩
  | succ t ih =>
    dsimp only; rw [Function.iterate_succ_apply']; obtain ⟨hx_le, hx_sum, hdom⟩ := ih (by omega)
    set xt := (greedyMaxDropStep m E p)^[t] 0
    have hne : (Finset.univ.filter fun k : Fin n ↦ xt k < m - 1).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at he
      have : (m - 1) * n ≤ ∑ k : Fin n, xt k := by
        simpa [Nat.mul_comm] using Finset.sum_le_sum fun k hk ↦ Nat.not_lt.mp (he hk)
      omega
    rw [greedyMaxDropStep_def, dite_eq_left hne]
    set i := Classical.choose (Finset.exists_mem_eq_sup' hne (greedyMarginalDrop E p xt))
    have hi_spec := Classical.choose_spec
      (Finset.exists_mem_eq_sup' hne (greedyMarginalDrop E p xt))
    have hi_lt : xt i < m - 1 := (Finset.mem_filter.mp hi_spec.1).2
    refine ⟨fun k ↦ ?_, ?_, fun hEp ↦ ?_⟩
    · rcases eq_or_ne k i with rfl | hki <;> simp [*]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
      have := Finset.add_sum_erase Finset.univ (fun k ↦ xt k) (Finset.mem_univ i); omega
    · have hslots_eq : slotsOf (Function.update xt i (xt i + 1)) =
          insert ⟨i, xt i⟩ (slotsOf xt) := by
        ext ⟨k, y⟩; simp only [slotsOf, Finset.mem_sigma, Finset.mem_univ, true_and,
          Finset.mem_range, Finset.mem_insert, Sigma.mk.inj_iff, heq_eq_eq]
        rcases eq_or_ne k i with rfl | hki <;> simp [*, le_iff_lt_or_eq]; omega
      rw [hslots_eq]; intro a ha b hb hb_lt
      have hb_old : b ∉ slotsOf xt := fun h ↦ hb (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp ha with rfl | ha_old
      · rcases b with ⟨k, y⟩; simp only [slotsOf, Finset.mem_sigma, Finset.mem_univ, true_and,
          Finset.mem_range, not_lt] at hb_old
        exact (marginalDropAt_antitone hEp k hb_old).trans (by
          dsimp only; unfold marginalDropAt
          rw [← greedyMarginalDrop_def E p xt k, ← greedyMarginalDrop_def E p xt i, ← hi_spec.2]
          exact Finset.le_sup' (greedyMarginalDrop E p xt)
            (Finset.mem_filter.mpr
              ⟨Finset.mem_univ k, (lt_of_le_of_lt hb_old hb_lt : xt k < m - 1)⟩))
      · exact hdom hEp a ha_old b hb_old hb_lt
/-- Feasibility of the repaired greedy oracle: for $r \le n$, `greedyMaxDropOut` lies in
$\mathcal{J}_{m-1}$. -/
theorem greedyMaxDropOut_mem_actionSet {n m r : ℕ} (hr : r ≤ n) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : greedyMaxDropOut m r E p ∈ actionSet n (m - 1) r :=
  let h := greedyMaxDropStep_iter_props (m := m) E p (Nat.mul_le_mul_left (m - 1) hr); ⟨h.1, h.2.1⟩
/-- Exactness of `greedyMaxDropOut` on the $(n, r)$-hypersimplex $\mathcal{I}$ when $m \ge 2$,
$r \le n$, and $E_k \ge 0$. -/
theorem expectedUtility_greedyMaxDropOut_eq_worstCaseUtility {n m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ n)
    {E : Fin n → ℝ} (hE : ∀ k, 0 ≤ E k) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ hypersimplex n (r : ℝ)) :
    greedyMaxDropOut m r E p ∈ actionSet n (m - 1) r ∧
    expectedUtility E p (greedyMaxDropOut m r E p) = worstCaseUtility m r E p ∧
    ∀ x ∈ actionSet n (m - 1) r,
      expectedUtility E p (greedyMaxDropOut m r E p) ≤ expectedUtility E p x := by
  have hmem := greedyMaxDropOut_mem_actionSet (m := m) hr E p
  obtain ⟨_, hx_sum, hdom_imp⟩ :=
    greedyMaxDropStep_iter_props (m := m) E p (Nat.mul_le_mul_left (m - 1) hr)
  have hmin : ∀ x ∈ actionSet n (m - 1) r,
      expectedUtility E p (greedyMaxDropOut m r E p) ≤ expectedUtility E p x := fun x ⟨hl, hs⟩ ↦ by
    obtain ⟨hc1, hs1⟩ := slotsOf_card_and_sum E p x
    obtain ⟨hc2, hs2⟩ := slotsOf_card_and_sum E p (greedyMaxDropOut m r E p)
    have hle := sum_le_sum_of_sdiff_le (S := slotsOf (greedyMaxDropOut m r E p)) (T := slotsOf x)
      (by rw [hc1, hc2, hs, greedyMaxDropOut_def, hx_sum]) fun a ha b hb hbn ↦ by
      simp only [slotsOf, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range] at hb
      exact hdom_imp (fun k ↦ mul_nonneg (hE k) (hp.1 k).1) a ha b hbn (lt_of_lt_of_le hb (hl b.1))
    linarith
  exact ⟨hmem, le_antisymm ((le_worstCaseUtility_iff hm hr E p _).mpr hmin)
    (worstCaseUtility_le_expectedUtility E p hmem), hmin⟩

/-! ### Non-Saddle-Point Property of Optimal Solutions -/

private theorem twoResource_payoffs (p : EuclideanSpace ℝ (Fin 2)) :
    expectedUtility ![3, 2] p ![1, 0] = (3 / 2 : ℝ) * p 0 + 2 * p 1 ∧
    expectedUtility ![3, 2] p ![0, 1] = 3 * p 0 + p 1 :=
  ⟨by simp [expectedUtility_def, Fin.sum_univ_two]; ring,
    by simp [expectedUtility_def, Fin.sum_univ_two]; ring⟩
/-- On $n = 2, m = 2, r = 1, E = (3, 2)$, no pair $(x, p) \in \mathcal{J}_1 \times \mathcal{I}$ is
a saddle point of $(x', p') \mapsto f(p', x')$. -/
theorem twoResource_not_isSaddlePointOn :
    let E : Fin 2 → ℝ := ![3, 2]
    ∀ p ∈ hypersimplex 2 1, ∀ x ∈ actionSet 2 1 1,
      ¬ IsSaddlePointOn (actionSet 2 1 1) (hypersimplex 2 1)
          (fun x' p' ↦ expectedUtility E p' x') x p := by
  intro E p hp x hx hsaddle; have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hx10 := (mem_actionSet_two_one_one_iff (x := ![1, 0])).mpr (Or.inl rfl)
  have hx01 := (mem_actionSet_two_one_one_iff (x := ![0, 1])).mpr (Or.inr rfl)
  have hp10 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ hypersimplex 2 1 :=
    ⟨fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hp01 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ hypersimplex 2 1 :=
    ⟨fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_two]⟩
  obtain ⟨hf10, hf01⟩ := twoResource_payoffs p
  rcases mem_actionSet_two_one_one_iff.mp hx with rfl | rfl
  · have : expectedUtility E !₂[0, 1] ![1, 0] = 2 := by
      simp [expectedUtility_def, Fin.sum_univ_two, E]
    linarith [hsaddle ![1, 0] hx10 !₂[0, 1] hp01, hsaddle ![0, 1] hx01 !₂[0, 1] hp01]
  · have : expectedUtility E !₂[1, 0] ![0, 1] = 3 := by
      simp [expectedUtility_def, Fin.sum_univ_two, E]
    linarith [hsaddle ![1, 0] hx10 !₂[1, 0] hp10, hsaddle ![0, 1] hx01 !₂[1, 0] hp10]
/-- On $n = 2, m = 2, r = 1, E = (3, 2)$, $p^* = (2/5, 3/5) \in \mathcal{I}$ maximizes
$f^{\mathrm{worst}}$ with $f^{\mathrm{maximin}} = 9/5$, yet no $(x, p) \in \mathcal{J}_1 \times
\mathcal{I}$ is a saddle point of $f$. -/
theorem twoResource_maximin_and_no_saddlePoint :
    let E : Fin 2 → ℝ := ![3, 2]; let pStar : EuclideanSpace ℝ (Fin 2) := !₂[2 / 5, 3 / 5]
    pStar ∈ hypersimplex 2 1 ∧ worstCaseUtility 2 1 E pStar = 9 / 5 ∧
    IsMaxOn (worstCaseUtility 2 1 E) (hypersimplex 2 1) pStar ∧ maximinUtility 2 1 E = 9 / 5 ∧
    ∀ p ∈ hypersimplex 2 1, ∀ x ∈ actionSet 2 1 1,
      ¬ IsSaddlePointOn (actionSet 2 1 1) (hypersimplex 2 1)
          (fun x' p' ↦ expectedUtility E p' x') x p := by
  dsimp only; set E : Fin 2 → ℝ := ![3, 2]; set pStar : EuclideanSpace ℝ (Fin 2) := !₂[2 / 5, 3 / 5]
  have hpStar : pStar ∈ hypersimplex 2 1 :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [pStar], by simp [Fin.sum_univ_two, pStar]; norm_num⟩
  have hx10 := (mem_actionSet_two_one_one_iff (x := ![1, 0])).mpr (Or.inl rfl)
  have hx01 := (mem_actionSet_two_one_one_iff (x := ![0, 1])).mpr (Or.inr rfl)
  have hval_star : worstCaseUtility 2 1 E pStar = 9 / 5 := by
    obtain ⟨h1, h2⟩ := twoResource_payoffs pStar
    have hv10 : expectedUtility E pStar ![1, 0] = 9 / 5 := by rw [h1]; norm_num [pStar]
    have hv01 : expectedUtility E pStar ![0, 1] = 9 / 5 := by rw [h2]; norm_num [pStar]
    exact le_antisymm (by linarith [worstCaseUtility_le_expectedUtility (m := 2) E pStar hx10])
      ((le_worstCaseUtility_iff (m := 2) (r := 1) (by omega) (by omega) E pStar _).mpr fun x hx ↦
        by rcases mem_actionSet_two_one_one_iff.mp hx with rfl | rfl <;> linarith)
  have hmax : IsMaxOn (worstCaseUtility 2 1 E) (hypersimplex 2 1) pStar := fun p hp ↦ by
    change worstCaseUtility 2 1 E p ≤ worstCaseUtility 2 1 E pStar
    have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
    obtain ⟨hf10, hf01⟩ := twoResource_payoffs p
    linarith [worstCaseUtility_le_expectedUtility (m := 2) E p hx10,
      worstCaseUtility_le_expectedUtility (m := 2) E p hx01]
  exact ⟨hpStar, hval_star, hmax, (maximinUtility_eq_of_isMaxOn (r := 1) (by simpa using hpStar)
    (by simpa using hmax)).trans hval_star, twoResource_not_isSaddlePointOn⟩

/-! ### Section IV: High-Reward Pure-Strategy Regime ($E_1 > m$, $r = 1$) -/

/-- Pure singleton strategy placing probability $1$ on index $0$ and $0$ elsewhere. -/
noncomputable def pureFirstResourceStrategy (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦ if k.1 = 0 then (1 : ℝ) else 0
/-- Unfolding equation for `pureFirstResourceStrategy`. -/
theorem pureFirstResourceStrategy_def (n : ℕ) : pureFirstResourceStrategy n =
    WithLp.toLp 2 fun k : Fin n ↦ if k.1 = 0 then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem pureFirstResourceStrategy_apply (n : ℕ) (k : Fin n) :
    pureFirstResourceStrategy n k = if k.1 = 0 then (1 : ℝ) else 0 := by rfl
/-- When $n \ge 1$, `pureFirstResourceStrategy n` belongs to $\mathcal{I}$ for $r = 1$. -/
theorem pureFirstResourceStrategy_mem_hypersimplex {n : ℕ} (hn : 1 ≤ n) :
    pureFirstResourceStrategy n ∈ hypersimplex n 1 := by
  have heq : pureFirstResourceStrategy n = natVecToEuclidean (prefixActionVec n 1 1) := by
    ext k; by_cases hk : k.1 = 0 <;> simp [hk, show k.1 < 1 ↔ k.1 = 0 by omega]
  simpa [heq] using actionSetReal_subset_hypersimplex n 1
    ⟨prefixActionVec n 1 1, prefixActionVec_mem_actionSet hn, rfl⟩
/-- In the singleton game ($r = 1$) with $m \ge 2$, $n \ge 2$, initial-resource mean reward
exceeding $m$, and all other mean rewards at most $1$, `pureFirstResourceStrategy n` is the unique
maximizer of $f^{\mathrm{worst}}$ on $\mathcal{I}$ and achieves $f^{\mathrm{maximin}} = E_0 / m$. -/
theorem unique_maximin_pureFirstResourceStrategy {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {E : Fin n → ℝ} (hE₀ : (m : ℝ) < E ⟨0, by omega⟩) (hEk : ∀ k : Fin n, 1 ≤ k.1 → E k ≤ 1) :
    let pPure := pureFirstResourceStrategy n
    pPure ∈ hypersimplex n 1 ∧ worstCaseUtility m 1 E pPure = E ⟨0, by omega⟩ / (m : ℝ) ∧
    (∀ p ∈ hypersimplex n 1, p ≠ pPure → worstCaseUtility m 1 E p < worstCaseUtility m 1 E pPure) ∧
    IsMaxOn (worstCaseUtility m 1 E) (hypersimplex n 1) pPure ∧
    maximinUtility m 1 E = E ⟨0, by omega⟩ / (m : ℝ) := by
  dsimp only; let k₀ : Fin n := ⟨0, by omega⟩; let x₀ := prefixActionVec n (m - 1) 1
  have hpPure := pureFirstResourceStrategy_mem_hypersimplex (n := n) (by omega)
  have hm_sub : 1 + ((m - 1 : ℕ) : ℝ) = m := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  have hx₀_mem : x₀ ∈ actionSet n (m - 1) 1 := prefixActionVec_mem_actionSet (by omega)
  have hexp_pure : ∀ x : Fin n → ℕ,
      expectedUtility E (pureFirstResourceStrategy n) x = E k₀ / (1 + (x k₀ : ℝ)) := fun x ↦ by
    rw [expectedUtility_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
      Finset.sum_eq_zero fun k hk ↦ by simp [pureFirstResourceStrategy_apply,
        show k.1 ≠ 0 from fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)]]; simp [k₀]
  have hworst_pure : worstCaseUtility m 1 E (pureFirstResourceStrategy n) = E k₀ / (m : ℝ) := by
    apply le_antisymm
    · have hle := worstCaseUtility_le_expectedUtility E (pureFirstResourceStrategy n) hx₀_mem
      rw [hexp_pure] at hle; simpa [x₀, prefixActionVec_apply, k₀, hm_sub] using hle
    · rw [le_worstCaseUtility_iff hm (by omega)]; intro x hx; rw [hexp_pure]
      exact div_le_div_of_nonneg_left (lt_trans (by positivity : (0 : ℝ) < m) hE₀).le
        (by positivity) (by have : (x k₀ : ℝ) ≤ (m - 1 : ℕ) := Nat.cast_le.mpr (hx.1 k₀); linarith)
  have hstrict : ∀ p ∈ hypersimplex n 1, p ≠ pureFirstResourceStrategy n →
      worstCaseUtility m 1 E p < worstCaseUtility m 1 E (pureFirstResourceStrategy n) := by
    intro p hp hp_ne
    have hp_lt_one : p k₀ < 1 := (lt_or_eq_of_le (hp.1 k₀).2).resolve_right fun heq ↦ hp_ne <| by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hp.1 k).1).mp (show
        ∑ k ∈ Finset.univ.erase k₀, p k = 0 by
          linarith [Finset.add_sum_erase Finset.univ (fun k ↦ p k) (Finset.mem_univ k₀), hp.2])
      ext k; rcases eq_or_ne k k₀ with rfl | hk
      · simp [k₀, heq]
      · simp [pureFirstResourceStrategy_apply, show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h),
          hz k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)]
    have hexp_bound : expectedUtility E p x₀ ≤ (E k₀ / (m : ℝ)) * p k₀ + (1 - p k₀) := by
      rw [expectedUtility_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hhead : E k₀ * p k₀ / (1 + (x₀ k₀ : ℝ)) = (E k₀ / (m : ℝ)) * p k₀ := by
        simp only [x₀, prefixActionVec_apply, k₀, Nat.zero_lt_one, ↓reduceIte, hm_sub]; ring
      have htail : ∑ k ∈ Finset.univ.erase k₀, E k * p k / (1 + (x₀ k : ℝ)) ≤
          ∑ k ∈ Finset.univ.erase k₀, p k := Finset.sum_le_sum fun k hk ↦ by
        have hne : k.1 ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hk (Fin.ext h0)
        have hpx0 : x₀ k = 0 := by simp [x₀, prefixActionVec_apply]; omega
        rw [hpx0, Nat.cast_zero, add_zero, div_one]; nlinarith [hEk k (by omega), (hp.1 k).1]
      linarith [Finset.add_sum_erase Finset.univ (fun k ↦ p k) (Finset.mem_univ k₀), hp.2]
    have := mul_pos (sub_pos.mpr ((one_lt_div (by positivity : (0 : ℝ) < m)).mpr hE₀))
      (sub_pos.mpr hp_lt_one)
    rw [hworst_pure]; linarith [worstCaseUtility_le_expectedUtility E p hx₀_mem]
  have hmax : IsMaxOn (worstCaseUtility m 1 E) (hypersimplex n 1) (pureFirstResourceStrategy n) :=
    fun p hp ↦ if hpeq : p = pureFirstResourceStrategy n then hpeq ▸ le_rfl
      else (hstrict p hp hpeq).le
  exact ⟨hpPure, hworst_pure, hstrict, hmax, (maximinUtility_eq_of_isMaxOn (r := 1)
    (by simpa using hpPure) (by simpa using hmax)).trans hworst_pure⟩

/-! ### Greedy Hypersimplex Mixture Decomposition (Section I / Appendix B) -/

private noncomputable def sampleWeightAux {n : ℕ} (r : ℕ)
    (q : EuclideanSpace ℝ (Fin n)) (S : ℝ) : ℝ := by
  classical
  exact if h : q ≠ 0 ∧ 0 < r ∧ r < n then
    let σ := Tuple.sortDesc (fun k : Fin n ↦ q k)
    min (S - q (σ ⟨r, h.2.2⟩)) (q (σ ⟨r - 1, by omega⟩)) else 0
private noncomputable def sampleActionAux {n : ℕ} (r : ℕ)
    (q : EuclideanSpace ℝ (Fin n)) : Fin n → ℕ := by
  classical
  exact if q ≠ 0 then
    fun k ↦ if ((Tuple.sortDesc (fun k : Fin n ↦ q k)).symm k).1 < r then 1 else 0
  else prefixActionVec n 1 r
/-- Iterative state `(p^t, S_t)` of the greedy hypersimplex decomposition from `(p, 1)`. -/
noncomputable def hypersimplexSampleState {n : ℕ} (r : ℕ)
    (p : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (p, 1)
  | t + 1 => let st := hypersimplexSampleState r p t; let d := sampleWeightAux r st.1 st.2
             (st.1 - d • natVecToEuclidean (sampleActionAux r st.1), st.2 - d)
/-- Residual vector `p^t` at step `t` of the greedy hypersimplex decomposition. -/
noncomputable def hypersimplexSampleSeq {n : ℕ} (r : ℕ) (p : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) := (hypersimplexSampleState r p t).1
/-- Remaining probability mass `S_t` at step `t` of the greedy hypersimplex decomposition. -/
noncomputable def hypersimplexSampleRem {n : ℕ} (r : ℕ) (p : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : ℝ := (hypersimplexSampleState r p t).2
/-- Mixture weight `d_t` extracted at step `t` of the greedy hypersimplex decomposition. -/
noncomputable def hypersimplexSampleStepWeight {n : ℕ} (r : ℕ) (p : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : ℝ := sampleWeightAux r (hypersimplexSampleSeq r p t) (hypersimplexSampleRem r p t)
/-- Binary action `α[t] ∈ {0, 1}^n` extracted at step `t` of the greedy decomposition. -/
noncomputable def hypersimplexSampleStepAction {n : ℕ} (r : ℕ) (p : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : Fin n → ℕ := sampleActionAux r (hypersimplexSampleSeq r p t)
/-- Stopping step count `K` (first `t` with `p^t = 0`, or `0` if none exists). -/
noncomputable def hypersimplexSampleSteps {n : ℕ} (r : ℕ) (p : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical exact if h : ∃ t, hypersimplexSampleSeq r p t = 0 then Nat.find h else 0
/-- Initial residual vector `p^0 = p`. -/
@[simp] theorem hypersimplexSampleSeq_zero {n : ℕ} (r : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    hypersimplexSampleSeq r p 0 = p := by rfl
/-- Initial remaining probability mass `S_0 = 1`. -/
@[simp] theorem hypersimplexSampleRem_zero {n : ℕ} (r : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    hypersimplexSampleRem r p 0 = 1 := by rfl
/-- Step recurrences and explicit active-step formulas for the greedy hypersimplex decomposition. -/
theorem hypersimplexSample_step_eq {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    (p : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let qt := hypersimplexSampleSeq r p t; let St := hypersimplexSampleRem r p t
    let dt := hypersimplexSampleStepWeight r p t; let αt := hypersimplexSampleStepAction r p t
    let σ := Tuple.sortDesc (fun k : Fin n ↦ qt k)
    hypersimplexSampleSeq r p (t + 1) = qt - dt • natVecToEuclidean αt ∧
    hypersimplexSampleRem r p (t + 1) = St - dt ∧
    (qt ≠ 0 → dt = min (St - qt (σ ⟨r, hrn⟩)) (qt (σ ⟨r - 1, by omega⟩)) ∧
      ∀ k, αt k = if (σ.symm k).1 < r then 1 else 0) := by
  classical refine ⟨rfl, rfl, fun hpt ↦ ⟨?_, fun k ↦ ?_⟩⟩
  · change sampleWeightAux r _ _ = _; unfold sampleWeightAux; rw [dite_eq_left ⟨hpt, hr0, hrn⟩]
  · change sampleActionAux r _ k = _; unfold sampleActionAux; simp [hpt]
private theorem hypersimplexSample_sum_identities {n : ℕ} (r : ℕ)
    (p : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    hypersimplexSampleRem r p t = 1 - ∑ k ∈ Finset.range t, hypersimplexSampleStepWeight r p k ∧
    p = hypersimplexSampleSeq r p t + ∑ k ∈ Finset.range t,
      hypersimplexSampleStepWeight r p k •
        natVecToEuclidean (hypersimplexSampleStepAction r p k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨by
      change hypersimplexSampleRem r p t - hypersimplexSampleStepWeight r p t = _
      linarith [ih.1], ?_⟩
    change p = (hypersimplexSampleSeq r p t - hypersimplexSampleStepWeight r p t •
      natVecToEuclidean (hypersimplexSampleStepAction r p t)) + _
    conv_lhs => rw [ih.2]
    abel
private noncomputable def tightCoords {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (S : ℝ) :
    Finset (Fin n) := by classical exact Finset.univ.filter fun k ↦ q k = 0 ∨ q k = S
private theorem mem_tightCoords {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (S : ℝ) (k : Fin n) :
    k ∈ tightCoords q S ↔ q k = 0 ∨ q k = S := by
  simp only [tightCoords, Finset.mem_filter, Finset.mem_univ, true_and]
private theorem sample_step_props {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    {q : EuclideanSpace ℝ (Fin n)} {S : ℝ}
    (hS : 0 ≤ S) (hq_bounds : ∀ k, 0 ≤ q k ∧ q k ≤ S) (hq_sum : ∑ k : Fin n, q k = (r : ℝ) * S) :
    let d := sampleWeightAux r q S; let α := sampleActionAux r q
    let q' := q - d • natVecToEuclidean α; let S' := S - d
    (q = 0 ↔ S = 0) ∧ α ∈ actionSet n 1 r ∧ 0 ≤ d ∧ (q ≠ 0 → 0 < d) ∧ 0 ≤ S' ∧
    (∀ k, 0 ≤ q' k ∧ q' k ≤ S') ∧ (∑ k : Fin n, q' k = (r : ℝ) * S') ∧
    (0 < S' → (tightCoords q S).card < (tightCoords q' S').card) := by
  classical have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  have hq_iff_S : q = 0 ↔ S = 0 := ⟨fun h ↦ by
    have : (0 : ℝ) = r * S := by simpa [h] using hq_sum
    nlinarith, fun h ↦ by ext k; change q k = 0; linarith [(hq_bounds k).1, (hq_bounds k).2]⟩
  by_cases hq0 : q = 0
  · have hS0 := hq_iff_S.mp hq0; subst hq0 hS0
    have hd0 : sampleWeightAux r (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
      unfold sampleWeightAux; simp
    refine ⟨hq_iff_S, ?_, hd0.symm.le, fun h ↦ (h rfl).elim, by simp [hd0],
      fun _ ↦ by simp [hd0], by simp [hd0], fun _ ↦ by linarith⟩
    unfold sampleActionAux; simpa using prefixActionVec_mem_actionSet (q := 1) hrn.le
  · have hS_pos : 0 < S := lt_of_le_of_ne hS (Ne.symm (hq_iff_S.not.mp hq0))
    let σ := Tuple.sortDesc (fun k : Fin n ↦ q k)
    have hanti : Antitone ((fun k : Fin n ↦ q k) ∘ σ) := Tuple.antitone_sortDesc _
    let iLo : Fin n := ⟨r - 1, by omega⟩; let iHi : Fin n := ⟨r, hrn⟩
    have hd_eq : sampleWeightAux r q S = min (S - q (σ iHi)) (q (σ iLo)) := by
      unfold sampleWeightAux; rw [dite_eq_left ⟨hq0, hr0, hrn⟩]
    have hα_eq : ∀ k, sampleActionAux r q k = if (σ.symm k).1 < r then 1 else 0 := fun k ↦ by
      unfold sampleActionAux; simp [hq0, σ]
    have hα_mem : sampleActionAux r q ∈ actionSet n 1 r := ⟨fun k ↦ by
      rw [hα_eq]; split_ifs <;> omega, by
      rw [← Equiv.sum_comp σ, Finset.sum_congr rfl (g := prefixActionVec n 1 r)
        fun j _ ↦ by simp [hα_eq, prefixActionVec_apply],
        (prefixActionVec_mem_actionSet hrn.le).2]⟩
    have hq_sum_σ : ∑ j : Fin n, q (σ j) = (r : ℝ) * S := (Equiv.sum_comp σ _).trans hq_sum
    have hlo_pos : 0 < q (σ iLo) := by
      by_contra hle; push Not at hle
      have hs : ∑ j : Fin n, q (σ j) ≤ ∑ j : Fin n, (prefixActionVec n 1 (r - 1) j : ℝ) * S :=
        Finset.sum_le_sum fun j _ ↦ by
          simp only [prefixActionVec_apply]; split_ifs
          · simpa using (hq_bounds (σ j)).2
          · simpa using (hanti (show iLo ≤ j by change r - 1 ≤ j.1; omega)).trans hle
      rw [← Finset.sum_mul, ← Nat.cast_sum,
        (prefixActionVec_mem_actionSet (q := 1) (by omega : r - 1 ≤ n)).2, one_mul] at hs
      nlinarith [(Nat.cast_lt.mpr (by omega) : ((r - 1 : ℕ) : ℝ) < r)]
    have hhi_lt : q (σ iHi) < S := by
      by_contra hge; push Not at hge
      have hs : ∑ j : Fin n, (prefixActionVec n 1 (r + 1) j : ℝ) * S ≤ ∑ j : Fin n, q (σ j) :=
        Finset.sum_le_sum fun j _ ↦ by
          simp only [prefixActionVec_apply]; split_ifs
          · simpa using hge.trans (hanti (show j ≤ iHi by change j.1 ≤ r; omega))
          · simpa using (hq_bounds (σ j)).1
      rw [← Finset.sum_mul, ← Nat.cast_sum,
        (prefixActionVec_mem_actionSet (q := 1) (by omega : r + 1 ≤ n)).2, one_mul] at hs
      nlinarith [(by push_cast; linarith : (r : ℝ) < ((r + 1 : ℕ) : ℝ))]
    set d := sampleWeightAux r q S
    have hd_pos : 0 < d := hd_eq ▸ lt_min (sub_pos.mpr hhi_lt) hlo_pos
    have hd_le_lo : d ≤ q (σ iLo) := hd_eq ▸ min_le_right _ _
    have hd_le_hi : d ≤ S - q (σ iHi) := hd_eq ▸ min_le_left _ _
    set q' := q - d • natVecToEuclidean (sampleActionAux r q)
    have hq'_apply : ∀ k, q' k = if (σ.symm k).1 < r then q k - d else q k := fun k ↦ by
      simp [q', hα_eq]; split_ifs <;> ring
    have hlo_bound : ∀ k : Fin n, (σ.symm k).1 < r → d ≤ q k := fun k hk ↦ by
      simpa using hd_le_lo.trans (hanti (show σ.symm k ≤ iLo by change (σ.symm k).1 ≤ r - 1; omega))
    have hhi_bound : ∀ k : Fin n, ¬ (σ.symm k).1 < r → q k ≤ S - d := fun k hk ↦ by
      have : q k ≤ q (σ iHi) := by
        simpa [Function.comp_apply] using hanti (show iHi ≤ σ.symm k by change r ≤ _; omega)
      linarith
    have hq'_bounds : ∀ k, 0 ≤ q' k ∧ q' k ≤ S - d := fun k ↦ by
      rw [hq'_apply]; split_ifs with hk
      · exact ⟨sub_nonneg.mpr (hlo_bound k hk), sub_le_sub_right (hq_bounds k).2 d⟩
      · exact ⟨(hq_bounds k).1, hhi_bound k hk⟩
    have hq'_sum : ∑ k : Fin n, q' k = (r : ℝ) * (S - d) := by
      simp only [q', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, natVecToEuclidean_apply,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hα_mem.2, hq_sum]; push_cast; ring
    refine ⟨hq_iff_S, hα_mem, hd_pos.le, fun _ ↦ hd_pos, by linarith [(hq_bounds (σ iLo)).2],
      hq'_bounds, hq'_sum, fun hS'_pos ↦ Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset fun k hk ↦ ?_).mpr ?_)⟩
    · rw [mem_tightCoords] at hk ⊢; rcases hk with hqk0 | hqkS
      · exact Or.inl (by rw [hq'_apply]; simp [show ¬ (σ.symm k).1 < r from
          fun h ↦ by linarith [hlo_bound k h], hqk0])
      · exact Or.inr (by rw [hq'_apply]; simp [show (σ.symm k).1 < r from
          by_contra fun h ↦ by linarith [hhi_bound k h], hqkS])
    · rcases le_total (S - q (σ iHi)) (q (σ iLo)) with hle | hle
      · have hd_val := hd_eq.trans (min_eq_left hle)
        refine ⟨σ iHi, (mem_tightCoords _ _ _).mpr (Or.inr ?_),
          (mem_tightCoords _ _ _).not.mpr (not_or.mpr ⟨by linarith, by linarith⟩)⟩
        rw [hq'_apply, Equiv.symm_apply_apply]; simp [iHi]; linarith
      · have hd_val := hd_eq.trans (min_eq_right hle)
        refine ⟨σ iLo, (mem_tightCoords _ _ _).mpr (Or.inl ?_),
          (mem_tightCoords _ _ _).not.mpr (not_or.mpr ⟨by linarith, by linarith⟩)⟩
        rw [hq'_apply, Equiv.symm_apply_apply]; simp [show iLo.1 < r by simp [iLo]; omega]; linarith
private theorem card_tightCoords_ne_pred {n r : ℕ} (hn : 1 ≤ n)
    {q : EuclideanSpace ℝ (Fin n)} {S : ℝ}
    (hS : 0 < S) (hq_bounds : ∀ k, 0 ≤ q k ∧ q k ≤ S) (hq_sum : ∑ k : Fin n, q k = (r : ℝ) * S) :
    (tightCoords q S).card ≠ n - 1 := by
  classical intro hcard
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (show (tightCoords q S)ᶜ.card = 1 by
    rw [Finset.card_compl, hcard, Fintype.card_fin]; omega)
  have hk₀_not := (mem_tightCoords q S k₀).not.mp (Finset.mem_compl.mp (by simp [hk₀]))
  rw [not_or] at hk₀_not
  have h1 : 0 < q k₀ := lt_of_le_of_ne (hq_bounds k₀).1 (Ne.symm hk₀_not.1)
  have h2 : q k₀ < S := lt_of_le_of_ne (hq_bounds k₀).2 hk₀_not.2
  let m : ℕ := ∑ i ∈ Finset.univ.erase k₀, if q i = S then 1 else 0
  have hsum_other : ∑ i ∈ Finset.univ.erase k₀, q i = (m : ℝ) * S := by
    simp only [m, Nat.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_t := (mem_tightCoords q S i).mp (by_contra fun hnot ↦
      Finset.ne_of_mem_erase hi (Finset.mem_singleton.mp (hk₀ ▸ Finset.mem_compl.mpr hnot)))
    rcases hi_t with h0 | hS_eq <;> simp [*, hS.ne]
  have hqk₀_eq : q k₀ = ((r : ℝ) - m) * S := by
    have := Finset.add_sum_erase Finset.univ (fun i ↦ q i) (Finset.mem_univ k₀); linarith
  have : m < r := Nat.cast_lt.mp (by nlinarith : (m : ℝ) < r)
  have : r < m + 1 := Nat.cast_lt.mp (by push_cast; nlinarith : (r : ℝ) < (m + 1 : ℕ)); omega
/-- Loop invariant of the greedy hypersimplex sampling decomposition at every iteration `t`. -/
theorem hypersimplexSample_invariant {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n (r : ℝ)) (t : ℕ) :
    let qt := hypersimplexSampleSeq r p t; let St := hypersimplexSampleRem r p t
    let dt := hypersimplexSampleStepWeight r p t; let αt := hypersimplexSampleStepAction r p t
    0 ≤ St ∧ (∀ k, 0 ≤ qt k ∧ qt k ≤ St) ∧ (∑ k : Fin n, qt k = (r : ℝ) * St) ∧
    (qt = 0 ↔ St = 0) ∧ αt ∈ actionSet n 1 r ∧ 0 ≤ dt ∧ (qt ≠ 0 → 0 < dt) := by
  let q := hypersimplexSampleSeq r p; let S := hypersimplexSampleRem r p
  have hcore : ∀ s : ℕ, 0 ≤ S s ∧ (∀ k, 0 ≤ q s k ∧ q s k ≤ S s) ∧
      ∑ k : Fin n, q s k = (r : ℝ) * S s := fun s ↦ by
    induction s with
    | zero => simp [q, S, hp.1, hp.2]
    | succ s ih =>
      exact let h := sample_step_props hr0 hrn ih.1 ih.2.1 ih.2.2
        ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  obtain ⟨hS, hq_b, hq_s⟩ := hcore t; have h := sample_step_props hr0 hrn hS hq_b hq_s
  exact ⟨hS, hq_b, hq_s, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
/-- Termination of the greedy hypersimplex sampling decomposition in at most $n$ iterations,
yielding a convex combination of at most $n$ (hence $\le n + 1$) binary action vectors in
$\mathcal{J}_1$ with positive weights summing to $1$. -/
theorem hypersimplexSample_decomposition {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n (r : ℝ)) :
    let K := hypersimplexSampleSteps r p
    hypersimplexSampleSeq r p n = 0 ∧ hypersimplexSampleRem r p n = 0 ∧
    K ≤ n ∧ K ≤ n + 1 ∧ hypersimplexSampleSeq r p K = 0 ∧ hypersimplexSampleRem r p K = 0 ∧
    (∀ t < K, hypersimplexSampleSeq r p t ≠ 0 ∧ 0 < hypersimplexSampleStepWeight r p t ∧
      hypersimplexSampleStepAction r p t ∈ actionSet n 1 r) ∧
    (∑ t ∈ Finset.range K, hypersimplexSampleStepWeight r p t = 1) ∧
    p = ∑ t ∈ Finset.range K, hypersimplexSampleStepWeight r p t •
      natVecToEuclidean (hypersimplexSampleStepAction r p t) := by
  classical
  let q := hypersimplexSampleSeq r p; let S := hypersimplexSampleRem r p
  let d := hypersimplexSampleStepWeight r p; let α := hypersimplexSampleStepAction r p
  have hinv := hypersimplexSample_invariant hr0 hrn hp
  have hrem_mono : ∀ ⦃s t⦄, s ≤ t → S t ≤ S s := antitone_nat_of_succ_le fun t ↦ by
    have hd_nn := (hinv t).2.2.2.2.2.1; change S t - d t ≤ S t; linarith
  have hSn_zero : S n = 0 := (eq_or_lt_of_le (hinv n).1).elim Eq.symm fun hSn_pos ↦
    False.elim <| by
      let c : ℕ → ℕ := fun t ↦ (tightCoords (q t) (S t)).card
      have hc_step : ∀ t < n, c t < c (t + 1) := fun t ht ↦
        (sample_step_props hr0 hrn (hinv t).1 (hinv t).2.1 (hinv t).2.2.1).2.2.2.2.2.2.2
          (lt_of_lt_of_le hSn_pos (hrem_mono (by omega : t + 1 ≤ n)))
      have hc_low : ∀ t ≤ n, t ≤ c t := fun t ht ↦ by induction t with
        | zero => exact Nat.zero_le _
        | succ t ih => have := ih (by omega); have := hc_step t (by omega); omega
      have hc_cn : c n ≤ n := by simpa [c] using Finset.card_le_univ (tightCoords _ _)
      have hc_pred_lt : c (n - 1) < c n := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hc_step (n - 1) (by omega)
      have hc_pred_eq : c (n - 1) = n - 1 := by have := hc_low (n - 1) (by omega); omega
      exact card_tightCoords_ne_pred (by omega) (lt_of_lt_of_le hSn_pos (hrem_mono (by omega)))
        (hinv (n - 1)).2.1 (hinv (n - 1)).2.2.1 hc_pred_eq
  have hqn_zero := (hinv n).2.2.2.1.mpr hSn_zero
  have hex : ∃ t, q t = 0 := ⟨n, hqn_zero⟩; set K := hypersimplexSampleSteps r p
  have hK_eq : K = Nat.find hex := by
    change (if h : ∃ t, q t = 0 then Nat.find h else 0) = _; rw [dite_eq_left hex]
  have hK_le : K ≤ n := hK_eq ▸ Nat.find_min' hex hqn_zero
  have hqK_zero : q K = 0 := hK_eq ▸ Nat.find_spec hex
  have hSK_zero := (hinv K).2.2.2.1.mp hqK_zero
  have hsums := hypersimplexSample_sum_identities r p K
  refine ⟨hqn_zero, hSn_zero, hK_le, by omega, hqK_zero, hSK_zero, fun t ht ↦ ?_,
    by linarith [hsums.1, hSK_zero], by simpa [q, hqK_zero] using hsums.2⟩
  have hqt_ne : q t ≠ 0 := Nat.find_min hex (hK_eq ▸ ht)
  exact ⟨hqt_ne, (hinv t).2.2.2.2.2.2 hqt_ne, (hinv t).2.2.2.2.1⟩

/-! ### Appendix F,
  Algorithm 4: Dual-Threshold Projection onto $\Delta_{n,r}$ -/

/-- $1$-indexed nonincreasing rearrangement $y_1 \ge \dots \ge y_n$ of $x \in \mathbb{R}^n$. -/
noncomputable def projSortedVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ n then x (Tuple.sortDesc (fun k : Fin n ↦ x k) ⟨j - 1, by omega⟩) else 0
/-- Unfolding equation for `projSortedVec`. -/
theorem projSortedVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    projSortedVec x j = if hj : 1 ≤ j ∧ j ≤ n then
      x (Tuple.sortDesc (fun k : Fin n ↦ x k) ⟨j - 1, by omega⟩) else 0 := by rfl
/-- `projSortedVec x` is nonincreasing on $1 \le i \le j \le n$. -/
theorem projSortedVec_antitone {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : projSortedVec x j ≤ projSortedVec x i := by
  rw [projSortedVec_def, dite_eq_left ⟨hi.trans hij, hj⟩,
    projSortedVec_def, dite_eq_left ⟨hi, hij.trans hj⟩]
  exact Tuple.antitone_sortDesc (fun k : Fin n ↦ x k)
    (show (⟨i - 1, _⟩ : Fin n) ≤ ⟨j - 1, _⟩ by change i - 1 ≤ j - 1; omega)
/-- Inner right-expansion loop incrementing $b$ while $\overline{\mathcal{B}_{a,b}}$ and $b < n$. -/
noncomputable def projRightLoop (y : ℕ → ℝ) (n r a b : ℕ) : ℕ := by
  classical exact if b < n ∧ ¬ projCondB y n r a b then projRightLoop y n r a (b + 1) else b
termination_by n - b
/-- Inner left-expansion loop decrementing $a$ while $\overline{\mathcal{C}_{a,b}}$ and $1 < a$. -/
noncomputable def projLeftLoop (y : ℕ → ℝ) (r a b : ℕ) : ℕ := by
  classical exact if 1 < a ∧ ¬ projCondC y r a b then projLeftLoop y r (a - 1) b else a
termination_by a
/-- Single body step of the outer repeat-until loop of the projection algorithm. -/
noncomputable def projOuterStep (y : ℕ → ℝ) (n r : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ :=
  let b' := projRightLoop y n r ab.1 ab.2; (projLeftLoop y r ab.1 b', b')
/-- Unfolding equation for `projOuterStep`. -/
theorem projOuterStep_def (y : ℕ → ℝ) (n r : ℕ) (ab : ℕ × ℕ) :
    projOuterStep y n r ab = (projLeftLoop y r ab.1 (projRightLoop y n r ab.1 ab.2),
      projRightLoop y n r ab.1 ab.2) := by rfl
private noncomputable def projRepeatAux (y : ℕ → ℝ) (n r : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ := by
  classical exact if ¬ (projCondA y r ab.1 ab.2 ∧ projCondB y n r ab.1 ab.2 ∧
      projCondC y r ab.1 ab.2) ∧ ab.2 < (projOuterStep y n r ab).2 ∧
      (projOuterStep y n r ab).2 ≤ n then projRepeatAux y n r (projOuterStep y n r ab) else ab
termination_by n - ab.2
/-- Terminal index pair $(a, b)$ produced by the outer repeat-until loop from $(r, r)$. -/
noncomputable def projAlgoPair (y : ℕ → ℝ) (n r : ℕ) : ℕ × ℕ :=
  projRepeatAux y n r (projOuterStep y n r (r, r))
/-- Output vector $\tilde{x}_i = \Pi_{[0, 1]}(x_i - \mu_{a,b})$ of the dual-threshold projection. -/
noncomputable def projAlgoOut {n : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let y := projSortedVec x; let ab := projAlgoPair y n r
  WithLp.toLp 2 fun i : Fin n ↦ max (0 : ℝ) (min 1 (x i - projMu y r ab.1 ab.2))
/-- Unfolding equation for `projAlgoOut`. -/
theorem projAlgoOut_def {n : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projAlgoOut r x = let y := projSortedVec x; let ab := projAlgoPair y n r
      WithLp.toLp 2 fun i : Fin n ↦ max (0 : ℝ) (min 1 (x i - projMu y r ab.1 ab.2)) := by rfl
private theorem projRightLoop_spec (y : ℕ → ℝ) (n r a : ℕ) :
    ∀ k b : ℕ, n - b = k → a ≤ b → b ≤ n → projCondA y r a b →
      let b' := projRightLoop y n r a b
      b ≤ b' ∧ b' ≤ n ∧ projCondA y r a b' ∧ projCondB y n r a b' ∧
      (¬ projCondB y n r a b → b < b') := by
  classical intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro b hkb hab hb hA; by_cases hB : projCondB y n r a b
    · rw [show projRightLoop y n r a b = b by rw [projRightLoop]; simp [hB]]
      exact ⟨le_rfl, hb, hA, hB, fun h ↦ (h hB).elim⟩
    · have hlt : b < n := (lt_or_eq_of_le hb).resolve_right fun hbn ↦ hB (Or.inl hbn)
      obtain ⟨hb1, hb2, hA', hB', _⟩ := ih (n - (b + 1)) (by omega) (b + 1) rfl (by omega)
        (by omega) (projCondA_step_right hab hA (le_of_not_gt fun hgt ↦ hB (Or.inr ⟨hlt, hgt⟩)))
      rw [show projRightLoop y n r a b = projRightLoop y n r a (b + 1) by
        rw [projRightLoop]; simp [hlt, hB]]; exact ⟨by omega, hb2, hA', hB', fun _ ↦ by omega⟩
private theorem projLeftLoop_spec (y : ℕ → ℝ) (r b : ℕ) :
    ∀ a : ℕ, 1 ≤ a → a ≤ b → projCondA y r a b →
      let a' := projLeftLoop y r a b
      1 ≤ a' ∧ a' ≤ a ∧ projCondA y r a' b ∧ projCondC y r a' b := by
  classical intro a; induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha hab hA; by_cases hC : projCondC y r a b
    · rw [show projLeftLoop y r a b = a by rw [projLeftLoop]; simp [hC]]; exact ⟨ha, le_rfl, hA, hC⟩
    · have ha_gt : 1 < a := (eq_or_lt_of_le ha).resolve_left fun h1 ↦ hC (Or.inl h1.symm)
      obtain ⟨ha1, ha2, hA', hC'⟩ := ih (a - 1) (by omega) (by omega) (by omega)
        (projCondA_step_left ha_gt hab hA (le_of_not_gt fun hgt ↦ hC (Or.inr ⟨ha_gt, hgt⟩)))
      rw [show projLeftLoop y r a b = projLeftLoop y r (a - 1) b by
        rw [projLeftLoop]; simp [ha_gt, hC]]; exact ⟨ha1, by omega, hA', hC'⟩
private theorem projRepeatAux_spec (y : ℕ → ℝ) (n r : ℕ) :
    ∀ k : ℕ, ∀ ab : ℕ × ℕ, n - ab.2 = k → 1 ≤ ab.1 → ab.1 ≤ ab.2 → ab.2 ≤ n →
      projCondA y r ab.1 ab.2 → projCondC y r ab.1 ab.2 →
      let out := projRepeatAux y n r ab
      1 ≤ out.1 ∧ out.1 ≤ out.2 ∧ out.2 ≤ n ∧
      projCondA y r out.1 out.2 ∧ projCondB y n r out.1 out.2 ∧ projCondC y r out.1 out.2 := by
  classical intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ab hkab ha hab hb hA hC; by_cases hB : projCondB y n r ab.1 ab.2
    · rw [show projRepeatAux y n r ab = ab by rw [projRepeatAux]; simp [hA, hB, hC]]
      exact ⟨ha, hab, hb, hA, hB, hC⟩
    · obtain ⟨hb1, hb2, hAb, _, hlt_imp⟩ :=
        projRightLoop_spec y n r ab.1 (n - ab.2) ab.2 rfl hab hb hA
      obtain ⟨ha1, ha2, hAa, hCa⟩ :=
        projLeftLoop_spec y r (projRightLoop y n r ab.1 ab.2) ab.1 ha (hab.trans hb1) hAb
      have hlt_b : ab.2 < (projOuterStep y n r ab).2 := hlt_imp hB
      have hb2_step : (projOuterStep y n r ab).2 ≤ n := hb2
      rw [show projRepeatAux y n r ab = projRepeatAux y n r (projOuterStep y n r ab) by
        rw [projRepeatAux]; simp [hB, hlt_b, hb2_step]]
      exact ih (n - (projOuterStep y n r ab).2) (by omega) (projOuterStep y n r ab) rfl ha1
        (ha2.trans (hab.trans hb1)) hb2_step hAa hCa
/-- Termination and validity of the dual-threshold loop: for $1 \le r \le n$, `projAlgoPair`
returns indices $1 \le a \le b \le n$ satisfying $\mathcal{A}_{a,b}$, $\mathcal{B}_{a,b}$, and
$\mathcal{C}_{a,b}$. -/
theorem projAlgoPair_spec (y : ℕ → ℝ) {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    let ab := projAlgoPair y n r
    1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ n ∧
    projCondA y r ab.1 ab.2 ∧ projCondB y n r ab.1 ab.2 ∧ projCondC y r ab.1 ab.2 := by
  obtain ⟨hb1, hb2, hAb, _, _⟩ :=
    projRightLoop_spec y n r r (n - r) r rfl le_rfl hrn (projCondA_self y r)
  obtain ⟨ha1, ha2, hAa, hCa⟩ := projLeftLoop_spec y r (projRightLoop y n r r r) r hr1 hb1 hAb
  exact projRepeatAux_spec y n r (n - (projOuterStep y n r (r, r)).2)
    (projOuterStep y n r (r, r)) rfl ha1 (ha2.trans hb1) hb2 hAa hCa
private theorem sum_clipped_projMu_eq {n r a b : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (hA : projCondA (projSortedVec x) r a b) (hB : projCondB (projSortedVec x) n r a b)
    (hC : projCondC (projSortedVec x) r a b) :
    ∑ i : Fin n, max (0 : ℝ) (min 1 (x i - projMu (projSortedVec x) r a b)) = (r : ℝ) := by
  set y := projSortedVec x; set μ := projMu y r a b
  let σ := Tuple.sortDesc (fun k : Fin n ↦ x k); let clip : ℝ → ℝ := fun v ↦ max 0 (min 1 (v - μ))
  have hsum_Ico : (∑ i : Fin n, clip (x i)) = ∑ j ∈ Finset.Ico 1 (n + 1), clip (y j) := by
    rw [← Equiv.sum_comp σ]; refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.1 + 1)
      (fun k _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Ico.mp hj; omega⟩, Finset.mem_univ _,
        by dsimp only; have := Finset.mem_Ico.mp hj; omega⟩) fun k _ ↦ ?_
    simp only [y, projSortedVec_def]; rw [dite_eq_left ⟨by omega, by omega⟩]; rfl
  have hL : ∑ j ∈ Finset.Ico 1 a, clip (y j) = (a : ℝ) - 1 := by
    rw [Finset.sum_congr rfl fun j hj ↦ ?_, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub ha, Nat.cast_one]
    obtain ⟨hj1, hja⟩ := Finset.mem_Ico.mp hj
    have h1 := (hC.resolve_left (by omega)).2
    have h2 : y (a - 1) ≤ y j := projSortedVec_antitone x hj1 (by omega) (by omega)
    simp only [clip, min_eq_left (by linarith : (1 : ℝ) ≤ y j - μ), max_eq_right zero_le_one]
  have hM : ∑ j ∈ Finset.Ico a (b + 1), clip (y j) = (r : ℝ) - (a : ℝ) + 1 := by
    rw [Finset.Ico_add_one_right_eq_Icc]
    have hval : ∀ j ∈ Finset.Icc a b, clip (y j) = y j - μ := fun j hj ↦ by
      obtain ⟨hja, hjb⟩ := Finset.mem_Icc.mp hj
      have h1 := projSortedVec_antitone x (ha.trans hja) hjb hb
      have h2 := projSortedVec_antitone x ha hja (hjb.trans hb)
      simp only [clip, min_eq_right (by linarith [hA.1] : y j - μ ≤ 1),
        max_eq_right (by linarith [hA.2] : 0 ≤ y j - μ)]
    have hden_ne : (b : ℝ) - a + 1 ≠ 0 := by have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab; linarith
    rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.card_Icc, show b + 1 - a = b - a + 1 by omega, Nat.cast_add, Nat.cast_sub hab]
    simp only [Nat.cast_one, μ, projMu_def]; rw [mul_div_cancel₀ _ hden_ne]; ring
  have hR : ∑ j ∈ Finset.Ico (b + 1) (n + 1), clip (y j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
    obtain ⟨hjb, hjn⟩ := Finset.mem_Ico.mp hj
    have h1 := (hB.resolve_left (by omega)).2
    have h2 : y j ≤ y (b + 1) := projSortedVec_antitone x (by omega) hjb (by omega)
    simp only [clip, min_eq_right (by linarith : y j - μ ≤ 1),
      max_eq_left (by linarith : y j - μ ≤ 0)]
  change ∑ i : Fin n, clip (x i) = (r : ℝ)
  rw [hsum_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ n + 1),
    ← Finset.sum_Ico_consecutive _ ha (by omega : a ≤ b + 1), hL, hM, hR]; ring
/-- Exactness of the dual-threshold projection algorithm onto $\mathcal{I}$: for $1 \le r \le n$
and any $x \in \mathbb{R}^n$, `projAlgoPair` terminates at a threshold $\mu_{a,b}$ whose clipped
vector `projAlgoOut r x` sums to $r$, lies in $\mathcal{I}$, and equals $\Pi_{\mathcal{I}}(x)$. -/
theorem projAlgoOut_eq_hypersimplexProj {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    let y := projSortedVec x; let ab := projAlgoPair y n r
    1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ n ∧
    projCondA y r ab.1 ab.2 ∧ projCondB y n r ab.1 ab.2 ∧ projCondC y r ab.1 ab.2 ∧
    (∑ i : Fin n, max (0 : ℝ) (min 1 (x i - projMu y r ab.1 ab.2)) = (r : ℝ)) ∧
    projAlgoOut r x = hypersimplexProj n (r : ℝ) x ∧
    projAlgoOut r x ∈ hypersimplex n (r : ℝ) := by
  dsimp only; obtain ⟨ha, hab, hb, hA, hB, hC⟩ := projAlgoPair_spec (projSortedVec x) hr1 hrn
  have hsum := sum_clipped_projMu_eq x ha hab hb hA hB hC
  have heq : projAlgoOut r x = hypersimplexProj n (r : ℝ) x := by
    rw [projAlgoOut_def]; exact waterFillVec_eq_hypersimplexProj hsum
  exact ⟨ha, hab, hb, hA, hB, hC, hsum, heq, heq ▸ hypersimplexProj_mem (by omega) hrn x⟩

/-! ### Supplementary Faithfulness Corollaries (Sections II & III) -/

/-- **Carathéodory Mixture Support Bound**: For all $r \le n$ and every
$\vec{p} \in \mathcal{I}$, there exists a subset $S \subseteq \mathcal{J}_1$ of cardinality
$|S| \le n + 1$ and convex weights $w : S \to [0, 1]$ with $\sum_{\alpha \in S} w_\alpha = 1$
and $\sum_{\alpha \in S} w_\alpha \alpha = \vec{p}$. -/
theorem exists_convexCombination_actionFinset_card_le {n r : ℕ} (hr : r ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n (r : ℝ)) :
    ∃ s : Finset (Fin n → ℕ), s ⊆ actionFinset n 1 r ∧ s.card ≤ n + 1 ∧
      ∃ w : (Fin n → ℕ) → ℝ, (∀ α ∈ s, 0 ≤ w α) ∧ ∑ α ∈ s, w α = 1 ∧
        ∀ k : Fin n, ∑ α ∈ s, w α * (α k : ℝ) = p k := by
  classical
  by_cases hr0 : r = 0
  · subst hr0
    let α₀ := prefixActionVec n 1 0
    have hα₀_mem : α₀ ∈ actionFinset n 1 0 :=
      mem_actionFinset_iff.mpr (prefixActionVec_mem_actionSet (Nat.zero_le n))
    have hp0 : ∀ k : Fin n, p k = 0 := fun k ↦ by
      have hsum0 : ∑ j : Fin n, p j = 0 := by simpa using hp.2
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hp.1 j).1).mp hsum0 k (Finset.mem_univ k)
    refine ⟨{α₀}, Finset.singleton_subset_iff.mpr hα₀_mem, by simp, fun _ ↦ 1,
      fun _ _ ↦ zero_le_one, by simp, fun k ↦ by simp [α₀, prefixActionVec_apply, hp0 k]⟩
  · by_cases hrn : r = n
    · subst hrn
      let α₁ := prefixActionVec r 1 r
      have hα₁_mem : α₁ ∈ actionFinset r 1 r :=
        mem_actionFinset_iff.mpr (prefixActionVec_mem_actionSet le_rfl)
      have hp1 : ∀ k : Fin r, p k = 1 := fun k ↦ by
        by_contra hne
        have hlt : p k < 1 := lt_of_le_of_ne (hp.1 k).2 hne
        have hsum_lt : ∑ j : Fin r, p j < ∑ _j : Fin r, (1 : ℝ) :=
          Finset.sum_lt_sum (fun j _ ↦ (hp.1 j).2) ⟨k, Finset.mem_univ k, hlt⟩
        have hsum_eq : ∑ _j : Fin r, (1 : ℝ) = (r : ℝ) := by simp
        linarith [hp.2]
      refine ⟨{α₁}, Finset.singleton_subset_iff.mpr hα₁_mem, by simp, fun _ ↦ 1,
        fun _ _ ↦ zero_le_one, by simp, fun k ↦ by simp [α₁, prefixActionVec_apply, k.isLt, hp1 k]⟩
    · obtain ⟨_, _, hKn, _, _, _, hstep, hw_sum, hp_eq⟩ :=
        hypersimplexSample_decomposition (Nat.pos_of_ne_zero hr0) (lt_of_le_of_ne hr hrn) hp
      let K := hypersimplexSampleSteps r p
      let d := hypersimplexSampleStepWeight r p
      let α := hypersimplexSampleStepAction r p
      let s := (Finset.range K).image α
      have hs_sub : s ⊆ actionFinset n 1 r := by
        intro a ha; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
        exact mem_actionFinset_iff.mpr (hstep t (Finset.mem_range.mp ht)).2.2
      have hs_card : s.card ≤ n + 1 := (Finset.card_image_le.trans (by simp [K, hKn])).trans
        (Nat.le_succ n)
      let w : (Fin n → ℕ) → ℝ := fun a ↦ ∑ t ∈ Finset.range K with α t = a, d t
      have hw_nn : ∀ a ∈ s, 0 ≤ w a := fun a _ ↦
        Finset.sum_nonneg fun t ht ↦ (hstep t (Finset.mem_range.mp
          (Finset.mem_filter.mp ht).1)).2.1.le
      have hw_sum' : ∑ a ∈ s, w a = 1 := by
        have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.range K) (t := s)
          (fun t ht ↦ Finset.mem_image_of_mem α ht) d
        exact hpart.trans hw_sum
      refine ⟨s, hs_sub, hs_card, w, hw_nn, hw_sum', fun k ↦ ?_⟩
      have hcoord : p k = ∑ t ∈ Finset.range K, d t * (α t k : ℝ) := by
        have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hp_eq
        simpa [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
          natVecToEuclidean_apply] using hk
      rw [hcoord]
      have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.range K) (t := s)
        (fun t ht ↦ Finset.mem_image_of_mem α ht)
        (fun t ↦ d t * (α t k : ℝ))
      rw [← hpart]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]

/-- **Expected Utility Factorization under Mutual Independence (`\eqref{eqn:regret}`,
`main.tex:66-72`)**:
When $(\alpha, \vec{X}, \vec{W})$ are mutually independent on a probability space with
$\mathbb{E}[W_k] = E_k$ and $\mathbb{E}[\mathbbm{1}_{\alpha_k = 1}] = p_k$, player $A_1$'s realized
utility has expectation
$\sum_{k=1}^n E_k p_k \mathbb{E}[1 / (1 + X_k)] = \mathbb{E}[f(\vec{p}, \vec{X})]$. -/
theorem integral_realizedUtility_eq_expectedUtility_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ}
    {W : Ω → Fin n → ℝ} {α X : Ω → Fin n → ℕ} {E : Fin n → ℝ}
    {p : EuclideanSpace ℝ (Fin n)}
    (hW_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ W ω k) μ)
    (hα_meas : ∀ k, Measurable (fun ω ↦ α ω k))
    (hX_meas : ∀ k, Measurable (fun ω ↦ X ω k))
    (hIndepW : ProbabilityTheory.IndepFun W (fun ω ↦ (α ω, X ω)) μ)
    (hIndepαX : ProbabilityTheory.IndepFun α X μ)
    (hE : ∀ k, (∫ ω, W ω k ∂μ) = E k)
    (hp : ∀ k, (∫ ω, (if α ω k = 1 then (1 : ℝ) else 0) ∂μ) = p k) :
    (∫ ω, realizedUtility (W ω) (α ω) (X ω) ∂μ) =
      (∑ k : Fin n, E k * p k * ∫ ω, (1 + (X ω k : ℝ))⁻¹ ∂μ) ∧
    (∑ k : Fin n, E k * p k * ∫ ω, (1 + (X ω k : ℝ))⁻¹ ∂μ) =
      ∫ ω, expectedUtility E p (X ω) ∂μ := by
  have hα_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ if α ω k = 1 then (1 : ℝ) else 0) μ :=
    fun k ↦ (MeasureTheory.memLp_top_of_bound
      ((Measurable.ite ((hα_meas k) (measurableSet_singleton 1))
        measurable_const measurable_const).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)).integrable le_top
  have hX_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ (1 + (X ω k : ℝ))⁻¹) μ := fun k ↦
    (MeasureTheory.memLp_top_of_bound
      (((measurable_const.add ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
        (hX_meas k))).inv).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.inv_apply, Pi.add_apply, Function.comp_apply]
        have h1 : (1 : ℝ) ≤ 1 + (X ω k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (X ω k)]
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
        exact inv_le_one_of_one_le₀ h1)).integrable le_top
  have hIndep₁ : ∀ k, ProbabilityTheory.IndepFun (fun ω ↦ W ω k)
      (fun ω ↦ (if α ω k = 1 then (1 : ℝ) else 0) * (1 + (X ω k : ℝ))⁻¹) μ := fun k ↦ by
    have hm1 : Measurable (fun w : Fin n → ℝ ↦ w k) := measurable_pi_apply k
    have hm2 : Measurable (fun ax : (Fin n → ℕ) × (Fin n → ℕ) ↦
        (if ax.1 k = 1 then (1 : ℝ) else 0) * (1 + (ax.2 k : ℝ))⁻¹) :=
      (Measurable.ite ((measurable_pi_apply k).comp measurable_fst (measurableSet_singleton 1))
        measurable_const measurable_const).mul
        ((measurable_const.add ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
          ((measurable_pi_apply k).comp measurable_snd))).inv)
    exact hIndepW.comp hm1 hm2
  have hIndep₂ : ∀ k, ProbabilityTheory.IndepFun
      (fun ω ↦ if α ω k = 1 then (1 : ℝ) else 0) (fun ω ↦ (1 + (X ω k : ℝ))⁻¹) μ := fun k ↦ by
    have hm1 : Measurable (fun a : Fin n → ℕ ↦ if a k = 1 then (1 : ℝ) else 0) :=
      Measurable.ite ((measurable_pi_apply k) (measurableSet_singleton 1))
        measurable_const measurable_const
    have hm2 : Measurable (fun x : Fin n → ℕ ↦ (1 + (x k : ℝ))⁻¹) :=
      (measurable_const.add ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
        (measurable_pi_apply k))).inv
    exact hIndepαX.comp hm1 hm2
  exact integral_realizedUtility_eq_expectedUtility hW_int hα_int hX_int hIndep₁ hIndep₂ hE hp

/-- **Existence of an Optimal Maximin-Minimax Pair (`\eqref{eqn:f_worst_star}`,
`main.tex:93-99`)**: When
$n \ge 1$, $m \ge 2$, and $r \le n$, there exists $(\vec{p}^*, \vec{x}^*) \in \mathcal{I} \times
\mathcal{J}_{m-1}$ attaining $f^{\mathrm{maximin}}$ such that $\vec{x}^*$ minimizes
$f(\vec{p}^*, \cdot)$ over $\mathcal{J}_{m-1}$ and $\vec{p}^*$ maximizes $f^{\mathrm{worst}}$
over $\mathcal{I}$. -/
theorem exists_maximin_pair {n m r : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hr : r ≤ n) (E : Fin n → ℝ) :
    ∃ pStar ∈ hypersimplex n (r : ℝ), ∃ xStar ∈ actionSet n (m - 1) r,
      expectedUtility E pStar xStar = maximinUtility m r E ∧
      (∀ x ∈ actionSet n (m - 1) r,
        expectedUtility E pStar xStar ≤ expectedUtility E pStar x) ∧
      (∀ p ∈ hypersimplex n (r : ℝ),
        worstCaseUtility m r E p ≤ expectedUtility E pStar xStar) := by
  obtain ⟨pStar, hpStar_mem, hpStar_max, hpStar_val⟩ := exists_isMaxOn_worstCaseUtility hn hr E
  obtain ⟨xStar, hxStar_mem, hxStar_val, hxStar_min⟩ :=
    exists_mem_actionSet_expectedUtility_eq_worstCaseUtility hm hr E pStar
  exact ⟨pStar, hpStar_mem, xStar, hxStar_mem, hxStar_val.trans hpStar_val, hxStar_min,
    fun p hp ↦ (hpStar_max hp).trans_eq hxStar_val.symm⟩

/-- **Standalone $\mathcal{O}(\varepsilon)$ Suboptimality Bound (Section III, `main.tex:414-420`)**:
For any $\varepsilon > 0$ and horizon $T \ge 1 / \varepsilon^2$, projected subgradient ascent with
step size
$\beta = \varepsilon$ guarantees $f^{\mathrm{maximin}} - f(\tilde{\vec{p}}, \tilde{\vec{x}}) \le
\frac{\varepsilon}{2}\left(n + \sum_{k=1}^n E_k^2\right)$ without requiring an explicit
maximizer $\vec{p}^*$. -/
theorem maximinUtility_sub_oneSlotOutput_le_of_eps' {n m r : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hr : r ≤ n) (E : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : 1 / ε ^ 2 ≤ (T : ℝ)) :
    maximinUtility m r E -
        expectedUtility E (oneSlotOutputP m r E ε T) (oneSlotOutputX m r E ε T) ≤
      (ε / 2) * ((n : ℝ) + ∑ k : Fin n, (E k) ^ 2) := by
  obtain ⟨pStar, hpStar_mem, _, hpStar_val⟩ := exists_isMaxOn_worstCaseUtility hn hr E
  have h1 := maximinUtility_sub_oneSlotOutput_le_of_eps hn hm hr E hε hT hpStar_mem hpStar_val
  have hdiam : ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq
      (by simp)
    have h_u := (uniformStrategy_mem_hypersimplex hn hr).1 k
    have h_p := hpStar_mem.1 k
    have habs : |uniformStrategy n (r : ℝ) k - pStar k| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [PiLp.sub_apply, ← sq_abs]
    nlinarith [abs_nonneg (uniformStrategy n (r : ℝ) k - pStar k)]
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add_left hdiam _) (by positivity))

/-- Canonical strategy sequence $\vec{p}^t$ generated by projected subgradient ascent when the inner
minimization step is instantiated with the repaired Algorithm 2 oracle
`greedyMaxDropOut`. -/
@[expose] noncomputable def algo1GreedyTrajectory {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => uniformStrategy n (r : ℝ)
  | t + 1 =>
    let pt := algo1GreedyTrajectory m r E β t
    oneSlotStep (r : ℝ) E β pt (greedyMaxDropOut m r E pt)

/-- Base equation for `algo1GreedyTrajectory` at `0`. -/
@[simp] theorem algo1GreedyTrajectory_zero {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) :
    algo1GreedyTrajectory m r E β 0 = uniformStrategy n (r : ℝ) := rfl

/-- Step equation for `algo1GreedyTrajectory` at `t + 1`. -/
@[simp] theorem algo1GreedyTrajectory_succ {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (t : ℕ) :
    algo1GreedyTrajectory m r E β (t + 1) =
      oneSlotStep (r : ℝ) E β (algo1GreedyTrajectory m r E β t)
        (greedyMaxDropOut m r E (algo1GreedyTrajectory m r E β t)) := rfl

/-- Every iterate of `algo1GreedyTrajectory` stays in the hypersimplex $\mathcal{I}$. -/
theorem algo1GreedyTrajectory_mem_hypersimplex {n m r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (E : Fin n → ℝ) (β : ℝ) (t : ℕ) :
    algo1GreedyTrajectory m r E β t ∈ hypersimplex n (r : ℝ) := by
  induction t with
  | zero => exact uniformStrategy_mem_hypersimplex hn hr
  | succ t _ => exact oneSlotStep_mem_hypersimplex hn hr E β _ _

/-- Best iteration index $t^* \in \{0, \dots, T - 1\}$ maximizing $f(\vec{p}^t, \vec{x}^t)$ along
`algo1GreedyTrajectory`. -/
noncomputable def algo1GreedyBestIndex {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) : ℕ :=
  if h : (Finset.range T).Nonempty then
    Classical.choose (Finset.exists_mem_eq_sup' h fun t ↦
      expectedUtility E (algo1GreedyTrajectory m r E β t)
        (greedyMaxDropOut m r E (algo1GreedyTrajectory m r E β t)))
  else 0

/-- Unfolding equation for `algo1GreedyBestIndex`. -/
theorem algo1GreedyBestIndex_def {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) :
    algo1GreedyBestIndex m r E β T =
      if h : (Finset.range T).Nonempty then
        Classical.choose (Finset.exists_mem_eq_sup' h fun t ↦
          expectedUtility E (algo1GreedyTrajectory m r E β t)
            (greedyMaxDropOut m r E (algo1GreedyTrajectory m r E β t)))
      else 0 := by rfl

/-- When $T > 0$, `algo1GreedyBestIndex` lies in $\{0, \dots, T - 1\}$. -/
theorem algo1GreedyBestIndex_lt {n m r : ℕ} (E : Fin n → ℝ) (β : ℝ) {T : ℕ} (hT : 0 < T) :
    algo1GreedyBestIndex m r E β T < T := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  rw [← Finset.mem_range, algo1GreedyBestIndex, dite_eq_left hne]
  exact (Classical.choose_spec (Finset.exists_mem_eq_sup' hne _)).1

/-- Maximality of `algo1GreedyBestIndex` over $\{0, \dots, T - 1\}$. -/
theorem le_expectedUtility_algo1GreedyBestIndex {n m r : ℕ} (E : Fin n → ℝ) (β : ℝ) {T t : ℕ}
    (ht : t < T) :
    expectedUtility E (algo1GreedyTrajectory m r E β t)
        (greedyMaxDropOut m r E (algo1GreedyTrajectory m r E β t)) ≤
      expectedUtility E (algo1GreedyTrajectory m r E β (algo1GreedyBestIndex m r E β T))
        (greedyMaxDropOut m r E (algo1GreedyTrajectory m r E β (algo1GreedyBestIndex m r E β T))) :=
  by
  have hT : 0 < T := Nat.zero_lt_of_lt ht
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup' hne fun s ↦
    expectedUtility E (algo1GreedyTrajectory m r E β s)
      (greedyMaxDropOut m r E (algo1GreedyTrajectory m r E β s)))
  rw [algo1GreedyBestIndex, dite_eq_left hne, ← hspec.2]
  exact Finset.le_sup' (f := fun s ↦ expectedUtility E (algo1GreedyTrajectory m r E β s)
    (greedyMaxDropOut m r E (algo1GreedyTrajectory m r E β s))) (Finset.mem_range.mpr ht)

/-- Output strategy $\tilde{\vec{p}}$ of projected subgradient ascent instantiated with repaired
Algorithm 2
`greedyMaxDropOut`. -/
noncomputable def algo1GreedyOutputP {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  algo1GreedyTrajectory m r E β (algo1GreedyBestIndex m r E β T)

/-- Unfolding equation for `algo1GreedyOutputP`. -/
theorem algo1GreedyOutputP_def {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) :
    algo1GreedyOutputP m r E β T =
      algo1GreedyTrajectory m r E β (algo1GreedyBestIndex m r E β T) := by rfl

/-- Output opponent action count $\tilde{\vec{x}}$ of projected subgradient ascent instantiated
with repaired Algorithm 2 `greedyMaxDropOut`. -/
noncomputable def algo1GreedyOutputX {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) :
    Fin n → ℕ :=
  greedyMaxDropOut m r E (algo1GreedyOutputP m r E β T)

/-- Unfolding equation for `algo1GreedyOutputX`. -/
theorem algo1GreedyOutputX_def {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) :
    algo1GreedyOutputX m r E β T =
      greedyMaxDropOut m r E (algo1GreedyOutputP m r E β T) := by rfl

/-- **Projected subgradient convergence wired to the repaired Algorithm 2
oracle `greedyMaxDropOut`**: When $n \ge 1$, $m \ge 2$, $r \le n$, and $E_k \ge 0$, running
projected subgradient ascent
with step size $\beta > 0$ for $T \ge 1$ steps using `greedyMaxDropOut` as the inner oracle
produces $(\tilde{\vec{p}}, \tilde{\vec{x}}) \in \mathcal{I} \times \mathcal{J}_{m-1}$ with
$f(\tilde{\vec{p}}, \tilde{\vec{x}}) = f^{\mathrm{worst}}(\tilde{\vec{p}})$ and suboptimality gap
at most $\frac{\|\vec{p}^1 - \vec{p}^*\|^2}{2\beta T} + \frac{\beta}{2}\sum_{k=1}^n E_k^2$. -/
theorem maximinUtility_sub_algo1GreedyOutput_le {n m r : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hr : r ≤ n)
    {E : Fin n → ℝ} (hE : ∀ k, 0 ≤ E k) {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 0 < T)
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hopt : worstCaseUtility m r E pStar = maximinUtility m r E) :
    algo1GreedyOutputP m r E β T ∈ hypersimplex n (r : ℝ) ∧
    algo1GreedyOutputX m r E β T ∈ actionSet n (m - 1) r ∧
    expectedUtility E (algo1GreedyOutputP m r E β T) (algo1GreedyOutputX m r E β T) =
      worstCaseUtility m r E (algo1GreedyOutputP m r E β T) ∧
    maximinUtility m r E -
        expectedUtility E (algo1GreedyOutputP m r E β T) (algo1GreedyOutputX m r E β T) ≤
      ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 / (2 * β * (T : ℝ)) +
        (β / 2) * ∑ k : Fin n, (E k) ^ 2 := by
  have hp_mem : algo1GreedyOutputP m r E β T ∈ hypersimplex n (r : ℝ) :=
    algo1GreedyTrajectory_mem_hypersimplex hn hr E β _
  have hgreedy := expectedUtility_greedyMaxDropOut_eq_worstCaseUtility hm hr hE hp_mem
  refine ⟨hp_mem, hgreedy.1, hgreedy.2.1, ?_⟩
  exact maximinUtility_sub_expectedUtility_le E hβ (algo1GreedyTrajectory m r E β)
    (fun t ↦ greedyMaxDropOut m r E (algo1GreedyTrajectory m r E β t)) hT
    (fun _ _ ↦ rfl) (fun _ _ ↦ greedyMaxDropOut_mem_actionSet hr E _)
    (fun _ ht ↦ le_expectedUtility_algo1GreedyBestIndex E β ht) hpStar hopt

/-- **Standalone $\mathcal{O}(\varepsilon)$ Corollary for projected subgradient ascent wired to
`greedyMaxDropOut`**: For any $\varepsilon > 0$ and horizon $T \ge 1 / \varepsilon^2$ under
$E_k \ge 0$, running projected subgradient ascent with repaired Algorithm 2
`greedyMaxDropOut` and step size $\beta = \varepsilon$ guarantees
$f^{\mathrm{maximin}} - f(\tilde{\vec{p}}, \tilde{\vec{x}}) \le
\frac{\varepsilon}{2}\left(n + \sum_{k=1}^n E_k^2\right)$. -/
theorem maximinUtility_sub_algo1GreedyOutput_le_of_eps {n m r : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hr : r ≤ n) {E : Fin n → ℝ} (hE : ∀ k, 0 ≤ E k) {ε : ℝ} (hε : 0 < ε)
    {T : ℕ} (hT : 1 / ε ^ 2 ≤ (T : ℝ)) :
    maximinUtility m r E -
        expectedUtility E (algo1GreedyOutputP m r E ε T) (algo1GreedyOutputX m r E ε T) ≤
      (ε / 2) * ((n : ℝ) + ∑ k : Fin n, (E k) ^ 2) := by
  obtain ⟨pStar, hpStar_mem, _, hpStar_val⟩ := exists_isMaxOn_worstCaseUtility hn hr E
  have hT_real_pos : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hT_pos : 0 < T := Nat.cast_pos.mp hT_real_pos
  have hmain := (maximinUtility_sub_algo1GreedyOutput_le hn hm hr hE hε hT_pos
    hpStar_mem hpStar_val).2.2.2
  have h2εT : 2 / ε ≤ 2 * ε * (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * ε by positivity)
    have h2ε : 2 * ε * (1 / ε ^ 2) = 2 / ε := by have := hε.ne'; field_simp
    linarith
  have hdiv : ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 / (2 * ε * (T : ℝ)) ≤
      (ε / 2) * ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 := by
    have hle := div_le_div_of_nonneg_left (sq_nonneg ‖uniformStrategy n (r : ℝ) - pStar‖)
      (by positivity) h2εT
    have hrew : ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 / (2 / ε) =
        (ε / 2) * ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 := by have := hε.ne'; field_simp
    linarith
  have hdiam : ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq
      (by simp)
    have h_u := (uniformStrategy_mem_hypersimplex hn hr).1 k
    have h_p := hpStar_mem.1 k
    have habs : |uniformStrategy n (r : ℝ) k - pStar k| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [PiLp.sub_apply, ← sq_abs]
    nlinarith [abs_nonneg (uniformStrategy n (r : ℝ) k - pStar k)]
  have hmul_diam : (ε / 2) * ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 ≤ (ε / 2) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hdiam (by positivity)
  linarith

end Papers.arxiv_2402_05300
end
