module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.BellmanOptimality
public import Papers.arxiv_2405_01718.MultiStageDecomp
public import Papers.arxiv_2405_01718.TrajectoryDiscrepancy

/-!
# Policy-Class Comparison: Unit-Budget Lower Bound and Constant-Budget Separation

Comparison between the Section 4 $\mathrm{NCVaR}$ Bellman optimality equation (`ncvarBellmanOp`,
`normNCVaRBellmanOp`, `\eqref{eq:EBO}`, Theorem 2 `\label{thm:optcd}`) and trajectory-level
optimization over history-dependent policies (`cvarOptVal`, `ncvarTrajectoryOptVal`) from Xinyi Ni
and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk*
(`arXiv:2405.01718v1`):

1. **Unit-budget lower bound (`\kappa \equiv 1`)**:
   `dynamicNCVaRFinite_const_one_le_cvarHistDynamicFinite` and `fixedPoint_const_one_le_cvarOptVal`
   prove $V^*(x_0, y) \le \mathrm{cvarOptVal}\,P\,C\,\gamma\,y\,x_0$ for every bounded fixed point
   $V^*$ at unit budget $\kappa \equiv 1$.
2. **Strict separation under normalized constant budget ($K = 2 > 1$)**: on a single-action
   $2$-state MDP (`sep2Kernel`, `sep2Cost`) with uniform transitions, $K = 2$, $\alpha = 1$, and
   $\gamma = 1/2$, the trajectory-level value $\mathrm{ncvarTrajectoryOptVal} =
   \mathrm{cvarOptVal}(\cdot, 1/2) \le 7/8$ is strictly less than the normalized Bellman
   fixed-point value $1 \le \mathrm{augDynamicNormNCVaROptVal} = V^*(\mathrm{false}, 1)$, because
   one-step perturbation budgets compound across horizons in the nested Bellman recursion.

## Source correspondence

* Section 4: Theorem 2 (`\label{thm:optcd}`, `\eqref{eq:vopti}`) versus
  trajectory-level robust optimization (`\eqref{eq:ori_prob}` / `\eqref{eq:ncvar_prob}`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

universe u

/-! ### 1. Unit-Budget Lower Bound Against Trajectory-Level CVaR -/

section UnitBudgetLowerBound

private lemma isProbDist_oneStep_opt {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : MDP.HistoryPolicy S A) (t : ℕ) (h : MDP.History S A t) :
    IsProbDist (fun ax : A × S ↦ (π t h ax.1).toReal * (P h.lastState ax.1 ax.2).toReal) := by
  refine ⟨fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  rw [Fintype.sum_prod_type]
  calc ∑ a : A, ∑ x' : S, (π t h a).toReal * (P h.lastState a x').toReal
      = ∑ a : A, (π t h a).toReal * ∑ x' : S, (P h.lastState a x').toReal :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a : A, (π t h a).toReal * 1 := Finset.sum_congr rfl fun a _ ↦ by congr 1; simp
    _ = 1 := by simp

private lemma cvarHistDynamicFinite_le_bound {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (π : MDP.HistoryPolicy S A) :
    ∀ (k t : ℕ) (h : MDP.History S A t) {y : ℝ}, y ∈ Set.Ioc (0 : ℝ) 1 →
      cvarHistDynamicFinite P C γ π k t h y ≤
        Nat.rec (0 : ℝ) (fun _ ih ↦ (∑ x' : S, ∑ a' : A, |C x' a'|) + γ * ih) k
  | 0, _, _, _, _ => by simp
  | k + 1, t, h, y, hy => by
      let B : ℝ := ∑ x' : S, ∑ a' : A, |C x' a'|
      let M_k : ℝ := Nat.rec (0 : ℝ) (fun _ ih ↦ B + γ * ih) k
      let p : A × S → ℝ := fun ax ↦ (π t h ax.1).toReal * (P h.lastState ax.1 ax.2).toReal
      have hp : IsProbDist p := isProbDist_oneStep_opt P π t h
      have hne : (ncvarXiSet y 1 p).Nonempty := (nonempty_ncvarXiSet_iff hy.1 hp).mpr hy.2
      rw [cvarHistDynamicFinite_succ]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      have hξ' := mem_ncvarXiSet_iff.mp hξ
      have hC_le : ∀ ax : A × S, C h.lastState ax.1 ≤ B := fun ax ↦
        (le_abs_self _).trans ((Finset.single_le_sum (f := fun a' : A ↦ |C h.lastState a'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ax.1)).trans
          (Finset.single_le_sum (f := fun x' : S ↦ ∑ a' : A, |C x' a'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ h.lastState)))
      calc ∑ ax : A × S, ξ ax *
            (C h.lastState ax.1 + γ * cvarHistDynamicFinite P C γ π k (t + 1) (h, ax.1, ax.2)
              (y * ξ ax)) * p ax
          ≤ ∑ ax : A × S, ξ ax * (B + γ * M_k) * p ax := by
            refine Finset.sum_le_sum fun ax _ ↦ ?_
            rcases (hξ'.1 ax).1.eq_or_lt with hξ0 | hξ_pos
            · simp [← hξ0]
            · have hyξ : y * ξ ax ∈ Set.Ioc (0 : ℝ) 1 :=
                ⟨mul_pos hy.1 hξ_pos, (mul_le_mul_of_nonneg_left (hξ'.1 ax).2 hy.1.le).trans_eq
                  (mul_one_div_cancel hy.1.ne')⟩
              have ih := cvarHistDynamicFinite_le_bound P C hγ π k (t + 1) (h, ax.1, ax.2) hyξ
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (add_le_add (hC_le ax) (mul_le_mul_of_nonneg_left ih hγ)) hξ_pos.le)
                (hp.nonneg ax)
        _ = (∑ ax : A × S, ξ ax * p ax) * (B + γ * M_k) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ax _ ↦ by ring
        _ = B + γ * M_k := by rw [hξ'.2, one_mul]

/-- Finite-horizon inequality comparing unit-budget dynamic programming `dynamicNCVaRFinite`
with history-dependent nested $\mathrm{CVaR}$ recursion `cvarHistDynamicFinite`: for every
history-dependent policy $\pi$, horizon $k$, prefix $(t, h)$, and confidence $y \in (0, 1]$,
`dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ k h.lastState y ≤ cvarHistDynamicFinite P C γ π k t h y`.
-/
theorem dynamicNCVaRFinite_const_one_le_cvarHistDynamicFinite {S A : Type u} [Fintype S]
    [Fintype A] [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : MDP.HistoryPolicy S A) :
    ∀ (k t : ℕ) (h : MDP.History S A t) {y : ℝ}, y ∈ Set.Ioc (0 : ℝ) 1 →
      dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ k h.lastState y ≤
        cvarHistDynamicFinite P C γ π k t h y
  | 0, _, _, _, _ => by simp
  | k + 1, t, h, y, hy => by
      let x := h.lastState
      let p : A × S → ℝ := fun ax ↦ (π t h ax.1).toReal * (P x ax.1 ax.2).toReal
      have hp : IsProbDist p := isProbDist_oneStep_opt P π t h
      let V_k := dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ k
      let B : ℝ := ∑ x' : S, ∑ a' : A, |C x' a'|
      let M_k : ℝ := Nat.rec (0 : ℝ) (fun _ ih ↦ B + γ * ih) k
      have hbdd_hist : BddAbove ((fun ξ : A × S → ℝ ↦
          ∑ ax : A × S, ξ ax *
            (C x ax.1 + γ * cvarHistDynamicFinite P C γ π k (t + 1) (h, ax.1, ax.2) (y * ξ ax)) *
            p ax) '' ncvarXiSet y 1 p) := by
        refine ⟨B + γ * M_k, ?_⟩
        rintro _ ⟨ξ, hξ, rfl⟩
        have hξ' := mem_ncvarXiSet_iff.mp hξ
        have hC_le : ∀ ax : A × S, C x ax.1 ≤ B := fun ax ↦
          (le_abs_self _).trans ((Finset.single_le_sum (f := fun a' : A ↦ |C x a'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ax.1)).trans
            (Finset.single_le_sum (f := fun x' : S ↦ ∑ a' : A, |C x' a'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)))
        calc ∑ ax : A × S, ξ ax *
              (C x ax.1 + γ * cvarHistDynamicFinite P C γ π k (t + 1) (h, ax.1, ax.2) (y * ξ ax)) *
              p ax
            ≤ ∑ ax : A × S, ξ ax * (B + γ * M_k) * p ax := by
              refine Finset.sum_le_sum fun ax _ ↦ ?_
              rcases (hξ'.1 ax).1.eq_or_lt with hξ0 | hξ_pos
              · simp [← hξ0]
              · have hyξ : y * ξ ax ∈ Set.Ioc (0 : ℝ) 1 :=
                  ⟨mul_pos hy.1 hξ_pos, (mul_le_mul_of_nonneg_left (hξ'.1 ax).2 hy.1.le).trans_eq
                    (mul_one_div_cancel hy.1.ne')⟩
                have ih := cvarHistDynamicFinite_le_bound P C hγ π k (t + 1) (h, ax.1, ax.2) hyξ
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (add_le_add (hC_le ax) (mul_le_mul_of_nonneg_left ih hγ)) hξ_pos.le)
                  (hp.nonneg ax)
          _ = (∑ ax : A × S, ξ ax * p ax) * (B + γ * M_k) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ax _ ↦ by ring
          _ = B + γ * M_k := by rw [hξ'.2, one_mul]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := ε / (1 + γ)
      have hδ_pos : 0 < δ := div_pos hε (by linarith)
      let pa : A → S → ℝ := fun a x' ↦ (P x a x').toReal
      have hp_a : ∀ a : A, IsProbDist (pa a) := fun a ↦ (P x a).isProbDist_toProbDist
      have hex_a : ∀ a : A, ∃ ξa ∈ ncvarXiSet y 1 (pa a),
          sSup ((fun ξa' : S → ℝ ↦ ∑ x' : S, ξa' x' * V_k x' (y * ξa' x') * pa a x') ''
            ncvarXiSet y 1 (pa a)) - δ <
            ∑ x' : S, ξa x' * V_k x' (y * ξa x') * pa a x' := fun a ↦ by
        have hne_a : ((fun ξa' : S → ℝ ↦ ∑ x' : S, ξa' x' * V_k x' (y * ξa' x') * pa a x') ''
            ncvarXiSet y 1 (pa a)).Nonempty :=
          ((nonempty_ncvarXiSet_iff hy.1 (hp_a a)).mpr hy.2).image _
        obtain ⟨v, ⟨ξa, hξa_mem, rfl⟩, hgt⟩ :=
          exists_lt_of_lt_csSup hne_a (sub_lt_self _ hδ_pos)
        exact ⟨ξa, hξa_mem, hgt⟩
      choose ξa hξa_mem hξa_gt using hex_a
      let ξ : A × S → ℝ := fun ax ↦ ξa ax.1 ax.2
      have hξ_mem : ξ ∈ ncvarXiSet y 1 p := by
        rw [mem_ncvarXiSet_iff]
        refine ⟨fun ax ↦ (mem_ncvarXiSet_iff.mp (hξa_mem ax.1)).1 ax.2, ?_⟩
        rw [Fintype.sum_prod_type]
        calc ∑ a : A, ∑ x' : S, ξa a x' * ((π t h a).toReal * pa a x')
            = ∑ a : A, (π t h a).toReal * ∑ x' : S, ξa a x' * pa a x' :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
          _ = ∑ a : A, (π t h a).toReal * 1 := Finset.sum_congr rfl fun a _ ↦ by
              rw [(mem_ncvarXiSet_iff.mp (hξa_mem a)).2]
          _ = 1 := by simp
      have ha_le : ∀ a : A,
          dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ (k + 1) x y - γ * δ ≤
            ∑ x' : S, ξa a x' * (C x a + γ * cvarHistDynamicFinite P C γ π k (t + 1)
              (h, a, x') (y * ξa a x')) * pa a x' := fun a ↦ by
        have hinf_le : dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ (k + 1) x y ≤
            C x a + γ * sSup ((fun ξa' : S → ℝ ↦
              ∑ x' : S, ξa' x' * V_k x' (y * ξa' x') * pa a x') '' ncvarXiSet y 1 (pa a)) := by
          rw [dynamicNCVaRFinite_succ, ncvarBellmanOp_apply]
          exact (Finset.inf'_le (fun a' ↦
            ncvarBellmanActionVal P C (fun _ _ ↦ 1) γ V_k x y a') (Finset.mem_univ a)).trans_eq
            (ncvarBellmanActionVal_apply P C (fun _ _ ↦ 1) γ V_k x y a)
        have hstep_a : dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ (k + 1) x y - γ * δ ≤
            C x a + γ * ∑ x' : S, ξa a x' * V_k x' (y * ξa a x') * pa a x' := by
          linarith [mul_le_mul_of_nonneg_left (hξa_gt a).le hγ]
        have hsum_a : C x a + γ * ∑ x' : S, ξa a x' * V_k x' (y * ξa a x') * pa a x' =
            ∑ x' : S, ξa a x' * (C x a + γ * V_k x' (y * ξa a x')) * pa a x' := by
          calc C x a + γ * ∑ x' : S, ξa a x' * V_k x' (y * ξa a x') * pa a x'
              = (∑ x' : S, ξa a x' * pa a x') * C x a +
                  ∑ x' : S, γ * (ξa a x' * V_k x' (y * ξa a x') * pa a x') := by
                rw [(mem_ncvarXiSet_iff.mp (hξa_mem a)).2, one_mul, Finset.mul_sum]
            _ = ∑ x' : S, ξa a x' * (C x a + γ * V_k x' (y * ξa a x')) * pa a x' := by
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun x' _ ↦ by ring
        refine hstep_a.trans (hsum_a.le.trans (Finset.sum_le_sum fun x' _ ↦ ?_))
        have hξ' := mem_ncvarXiSet_iff.mp (hξa_mem a)
        rcases (hξ'.1 x').1.eq_or_lt with hξ0 | hξ_pos
        · simp [← hξ0]
        · have hyξ : y * ξa a x' ∈ Set.Ioc (0 : ℝ) 1 :=
            ⟨mul_pos hy.1 hξ_pos, (mul_le_mul_of_nonneg_left (hξ'.1 x').2 hy.1.le).trans_eq
              (mul_one_div_cancel hy.1.ne')⟩
          have ih := dynamicNCVaRFinite_const_one_le_cvarHistDynamicFinite P C hγ π k (t + 1)
            (h, a, x') hyξ
          rw [MDP.History.lastState_succ] at ih
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hγ)) hξ_pos.le)
            ((hp_a a).nonneg x')
      have htot : dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ (k + 1) x y - γ * δ ≤
          cvarHistDynamicFinite P C γ π (k + 1) t h y := by
        calc dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ (k + 1) x y - γ * δ
            = ∑ a : A, (π t h a).toReal *
                (dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ (k + 1) x y - γ * δ) := by
              rw [← Finset.sum_mul]; simp
          _ ≤ ∑ a : A, (π t h a).toReal *
                ∑ x' : S, ξa a x' * (C x a + γ * cvarHistDynamicFinite P C γ π k (t + 1)
                  (h, a, x') (y * ξa a x')) * pa a x' := Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (ha_le a) ENNReal.toReal_nonneg
          _ = ∑ ax : A × S, ξ ax *
                (C x ax.1 + γ * cvarHistDynamicFinite P C γ π k (t + 1) (h, ax.1, ax.2)
                  (y * ξ ax)) * p ax := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x' _ ↦ by dsimp only [ξ, p, pa]; ring
          _ ≤ cvarHistDynamicFinite P C γ π (k + 1) t h y := by
              rw [cvarHistDynamicFinite_succ]; exact le_csSup hbdd_hist ⟨ξ, hξ_mem, rfl⟩
      have hγε : γ * δ ≤ ε := by
        dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 + γ)]
        nlinarith
      linarith

/-- **Lower-bound comparison against history-dependent trajectory $\mathrm{CVaR}$ at unit
budget $\kappa \equiv 1$**: for $0 \le \gamma < 1$, uniformly bounded costs $|C(x, a)| \le M$,
and any bounded fixed point $V^*$ of `ncvarBellmanOp P C (fun _ _ ↦ 1) γ`, we have
$V^*(x_0, y) \le \mathrm{cvarOptVal}\,P\,C\,\gamma\,y\,x_0$ for all $x_0 \in S$ and
$y \in (0, 1]$. -/
theorem fixedPoint_const_one_le_cvarOptVal {S A : Type u} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      ncvarBellmanOp P C (fun _ _ ↦ 1) γ Vstar x y = Vstar x y)
    (hbdd : ∃ B : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ B)
    (x₀ : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Vstar x₀ y ≤ cvarOptVal P C γ y x₀ := by
  rcases hbdd with ⟨B, hB⟩
  rw [cvarOptVal_apply]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩
  exact le_of_tendsto_of_tendsto'
    (tendsto_dynamicNCVaRFinite_const_one_fixedPoint P C hγ₀ hγ₁ (le_max_right B 0) hfp
      (fun x' y' hy' ↦ (hB x' y' hy').trans (le_max_left B 0)) x₀ hy)
    (tendsto_cvarHistDynamicFinite_cvarPolicyVal P hγ₀ hγ₁ hC π x₀ hy)
    fun k ↦ by
      simpa [MDP.History.lastState_zero] using
        dynamicNCVaRFinite_const_one_le_cvarHistDynamicFinite P C hγ₀ π k 0 x₀ hy

end UnitBudgetLowerBound

/-! ### 2. Normalized Constant-Budget ($K = 2 > 1$) Strict Separation -/

section NormalizedConstantBudgetSeparation

/-- Uniform two-state Markov transition kernel with trivial action space `Unit`. -/
noncomputable def sep2Kernel : Bool → Unit → PMF Bool :=
  fun _ _ ↦ uniformBoolKernel false false

@[simp, grind =]
lemma sep2Kernel_apply (x : Bool) (a : Unit) (x' : Bool) :
    sep2Kernel x a x' = (2 : ℝ≥0∞)⁻¹ :=
  uniformBoolKernel_apply false false x'

/-- Indicator stage cost equal to $1$ at `true` and $0$ at `false` on `Bool × Unit`. -/
def sep2Cost : Bool → Unit → ℝ := fun x _ ↦ if x then 1 else 0

private lemma abs_sep2Cost_le (x : Bool) (a : Unit) : |sep2Cost x a| ≤ 1 := by
  cases x <;> norm_num [sep2Cost]

private lemma sep2Cost_nonneg (x : Bool) (a : Unit) : 0 ≤ sep2Cost x a := by
  cases x <;> norm_num [sep2Cost]

private def sep2Prev {t : ℕ} (h : MDP.History Bool Unit (t + 1)) :
    MDP.History Bool Unit t := h.1
private def sep2Act {t : ℕ} (h : MDP.History Bool Unit (t + 1)) : Unit := h.2.1
private def sep2Last {t : ℕ} (h : MDP.History Bool Unit (t + 1)) : Bool := h.2.2

private lemma sep2_prefixPMF_zero_apply (π : MDP.HistoryPolicy Bool Unit)
    (h : MDP.History Bool Unit 0) :
    MDP.prefixPMF sep2Kernel π false 0 h = if h.lastState = false then 1 else 0 := by
  classical
  change (PMF.pure false : PMF Bool) h.lastState = _
  rw [PMF.pure_apply]; congr

private lemma sep2_prefixPMF_succ_apply (π : MDP.HistoryPolicy Bool Unit) (t : ℕ)
    (h : MDP.History Bool Unit (t + 1)) :
    MDP.prefixPMF sep2Kernel π false (t + 1) h =
      MDP.prefixPMF sep2Kernel π false t (sep2Prev h) *
        (π t (sep2Prev h) (sep2Act h) *
          sep2Kernel (sep2Prev h).lastState (sep2Act h) (sep2Last h)) := by
  classical
  let h₁ := sep2Prev h; let a₀ := sep2Act h; let x₁ := sep2Last h
  rw [MDP.prefixPMF_succ]
  change ((MDP.prefixPMF sep2Kernel π false t).bind fun h₁' ↦
    (π t h₁').bind fun a ↦ (sep2Kernel h₁'.lastState a).map fun x' ↦ (h₁', a, x'))
      (h₁, a₀, x₁) =
    MDP.prefixPMF sep2Kernel π false t h₁ * (π t h₁ a₀ * sep2Kernel h₁.lastState a₀ x₁)
  rw [PMF.bind_apply]
  have h_inner : ∀ h₁' : MDP.History Bool Unit t,
      ((π t h₁').bind fun a ↦ (sep2Kernel h₁'.lastState a).map fun x' ↦ (h₁', a, x'))
        (h₁, a₀, x₁) =
        if h₁' = h₁ then π t h₁' a₀ * sep2Kernel h₁'.lastState a₀ x₁ else 0 := fun h₁' ↦ by
    rw [PMF.bind_apply,
      tsum_eq_single a₀ (fun a ha ↦ absurd (Subsingleton.elim a a₀) ha),
      PMF.map_apply,
      tsum_eq_single x₁ (fun x' hx' ↦ by simp [Prod.mk.injEq, hx'.symm])]
    by_cases h1 : h₁' = h₁
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  simp_rw [h_inner, mul_ite, mul_zero, tsum_ite_eq]

private lemma sep2_traj_init_ne_false_eq_zero (π : MDP.HistoryPolicy Bool Unit) :
    MDP.trajMeasure sep2Kernel π false {ω | (ω 0).1 ≠ false} = 0 := by
  classical
  let S0 : Set (MDP.History Bool Unit 0) := {h | h.lastState ≠ false}
  have h0 : (MDP.prefixPMF sep2Kernel π false 0).toMeasure S0 = 0 := by
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs with h1
    · rw [sep2_prefixPMF_zero_apply]
      have hne : h.lastState ≠ false := h1
      simp [hne]
    · rfl
  have hpre : (Measure.map (MDP.trajToHistory 0) (MDP.trajMeasure sep2Kernel π false)) S0 =
      (MDP.prefixPMF sep2Kernel π false 0).toMeasure S0 := by
    rw [MDP.map_trajMeasure_eq_prefixPMF]
  rw [Measure.map_apply (MDP.measurable_trajToHistory 0) MeasurableSet.of_discrete, h0] at hpre
  exact hpre

private lemma sep2_unit_pmf_apply (p : PMF Unit) (a : Unit) : p a = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_unique] at h
  cases a; exact h

private lemma sep2_cvarPolicyVal_le (π : MDP.HistoryPolicy Bool Unit) :
    cvarPolicyVal sep2Kernel sep2Cost (1 / 2) (1 / 2) π false ≤ 7 / 8 := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [cvarPolicyVal_apply, rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ abs_sep2Cost_le)
    ⟨max 1 0 / (1 - 1 / 2), MDP.abs_discountedReturn_le hγ₀ hγ₁ abs_sep2Cost_le⟩]
  let μ := MDP.trajMeasure sep2Kernel π false
  refine csSup_le ⟨_, ⟨μ, self_mem_rnRiskBudget μ (by norm_num), rfl⟩⟩ ?_
  rintro _ ⟨Q, ⟨_, hQμ, hrn⟩, rfl⟩
  let E : Set (ℕ → Bool × Unit) := {ω | (ω 0).1 = false ∧ (ω 1).1 = true ∧ (ω 2).1 = true}
  have hE_meas : MeasurableSet E :=
    ((measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton false)).inter
      (((measurable_fst.comp (measurable_pi_apply 1)) (measurableSet_singleton true)).inter
        ((measurable_fst.comp (measurable_pi_apply 2)) (measurableSet_singleton true)))
  have hQ0 : ∀ᵐ ω ∂Q, (ω 0).1 = false := by
    rw [ae_iff]; exact hQμ (sep2_traj_init_ne_false_eq_zero π)
  have hpt_ae : ∀ᵐ ω ∂Q,
      MDP.discountedReturn sep2Cost (1 / 2) ω ≤ 3 / 4 + E.indicator (fun _ ↦ (1 / 4 : ℝ)) ω := by
    filter_upwards [hQ0] with ω hω0
    have hsum := MDP.summable_discountedReturn hγ₀ hγ₁ abs_sep2Cost_le ω
    have hgeo : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) := summable_geometric_of_lt_one hγ₀ hγ₁
    have h3 : MDP.discountedReturn sep2Cost (1 / 2) ω ≤
        sep2Cost (ω 0).1 (ω 0).2 + (1 / 2) * sep2Cost (ω 1).1 (ω 1).2 +
          (1 / 4) * sep2Cost (ω 2).1 (ω 2).2 + 1 / 4 := by
      rw [MDP.discountedReturn_apply, ← hsum.sum_add_tsum_nat_add 3,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have htail : (∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 3) * sep2Cost (ω (t + 3)).1 (ω (t + 3)).2) ≤
          1 / 4 := by
        calc (∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 3) * sep2Cost (ω (t + 3)).1 (ω (t + 3)).2)
            ≤ ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 3) := by
              refine (hsum.comp_injective (add_left_injective 3)).tsum_le_tsum (fun t ↦ ?_)
                (hgeo.comp_injective (add_left_injective 3))
              have hle1 : sep2Cost (ω (t + 3)).1 (ω (t + 3)).2 ≤ 1 := by
                cases (ω (t + 3)).1 <;> norm_num [sep2Cost]
              exact mul_le_of_le_one_right (by positivity) hle1
          _ = (1 / 8 : ℝ) * ∑' t : ℕ, (1 / 2 : ℝ) ^ t := by
              rw [← tsum_mul_left]; refine tsum_congr fun t ↦ by ring
          _ = 1 / 4 := by rw [tsum_geometric_of_lt_one hγ₀ hγ₁]; norm_num
      norm_num at htail ⊢; linarith
    have h0 : sep2Cost (ω 0).1 (ω 0).2 = 0 := by simp [sep2Cost, hω0]
    have h1 : sep2Cost (ω 1).1 (ω 1).2 ≤ 1 := by cases (ω 1).1 <;> simp [sep2Cost]
    have h2 : sep2Cost (ω 2).1 (ω 2).2 ≤ 1 := by cases (ω 2).1 <;> simp [sep2Cost]
    rw [Set.indicator_apply]
    by_cases hE : ω ∈ E
    · simp only [hE, ↓reduceIte]; linarith
    · simp only [hE, ↓reduceIte, add_zero]
      simp only [E, Set.mem_ofPred_eq, hω0, true_and, not_and_or] at hE
      rcases hE with h1not | h2not
      · have h1_0 : sep2Cost (ω 1).1 (ω 1).2 = 0 := by simp [sep2Cost, Bool.eq_false_iff.mpr h1not]
        linarith
      · have h2_0 : sep2Cost (ω 2).1 (ω 2).2 = 0 := by simp [sep2Cost, Bool.eq_false_iff.mpr h2not]
        linarith
  have hZ_int : Integrable (MDP.discountedReturn sep2Cost (1 / 2)) Q :=
    (integrable_exp_mul_of_measurable_of_bdd Q 1
      (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ abs_sep2Cost_le)
      ⟨max 1 0 / (1 - 1 / 2), MDP.abs_discountedReturn_le hγ₀ hγ₁ abs_sep2Cost_le⟩).1
  have hbound_int : Integrable (fun ω ↦ (3 / 4 : ℝ) + E.indicator (fun _ ↦ (1 / 4 : ℝ)) ω) Q :=
    (integrable_const (3 / 4 : ℝ)).add ((integrable_const (1 / 4 : ℝ)).indicator hE_meas)
  have hint_le : ∫ ω, MDP.discountedReturn sep2Cost (1 / 2) ω ∂Q ≤
      3 / 4 + (1 / 4 : ℝ) * (Q E).toReal := by
    refine (integral_mono_ae hZ_int hbound_int hpt_ae).trans_eq ?_
    rw [integral_add (integrable_const (3 / 4 : ℝ))
        ((integrable_const (1 / 4 : ℝ)).indicator hE_meas),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm (Q.real E), Measure.real]
  have hμE : (μ E).toReal = 1 / 4 := by
    let S₂ : Set (MDP.History Bool Unit 2) :=
      {h₂ | h₂.1.1 = false ∧ h₂.1.2.2 = true ∧ h₂.2.2 = true}
    have hE_eq : E = (MDP.trajToHistory 2) ⁻¹' S₂ := by
      ext ω; simp [E, S₂, MDP.trajToHistory_succ, MDP.trajToHistory_zero]
    have hpmf1 : ∀ h₁ : MDP.History Bool Unit 1,
        MDP.prefixPMF sep2Kernel π false 1 h₁ =
          if h₁.1 = false then (2 : ℝ≥0∞)⁻¹ else 0 := fun h₁ ↦ by
      rw [sep2_prefixPMF_succ_apply, sep2_prefixPMF_zero_apply, sep2_unit_pmf_apply,
        sep2Kernel_apply]
      have hl : (sep2Prev h₁).lastState = h₁.1 := MDP.History.lastState_zero _
      rw [hl]
      by_cases h0 : h₁.1 = false <;> simp [h0]
    have hpmf2 : ∀ h₂ : MDP.History Bool Unit 2,
        MDP.prefixPMF sep2Kernel π false 2 h₂ =
          if h₂.1.1 = false then (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ else 0 := fun h₂ ↦ by
      rw [sep2_prefixPMF_succ_apply, hpmf1 (sep2Prev h₂), sep2_unit_pmf_apply, sep2Kernel_apply]
      have hl : (sep2Prev h₂).1 = h₂.1.1 := rfl
      rw [hl]
      by_cases h0 : h₂.1.1 = false <;> simp [h0]
    rw [hE_eq, ← Measure.map_apply (MDP.measurable_trajToHistory 2) MeasurableSet.of_discrete,
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_fintype]
    have hsum : (∑ h₂ : MDP.History Bool Unit 2,
        S₂.indicator (MDP.prefixPMF sep2Kernel π false 2) h₂) =
        (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      simp_rw [Set.indicator_apply, S₂, Set.mem_ofPred_eq, hpmf2]
      rw [show (∑ h₂ : MDP.History Bool Unit 2, _) =
        ∑ h₂ : (Bool × Unit × Bool) × Unit × Bool, _ from rfl, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
      simp
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have hQE_le : (Q E).toReal ≤ 2 * (μ E).toReal := by
    have hQ_eq := Measure.withDensity_rnDeriv_eq Q μ hQμ
    have hle_enn : Q E ≤ ∫⁻ ω in E, (2 : ℝ≥0∞) ∂μ := by
      conv_lhs => rw [← hQ_eq, withDensity_apply _ hE_meas]
      refine setLIntegral_mono_ae aemeasurable_const ?_
      filter_upwards [hrn, Q.rnDeriv_lt_top μ] with ω hω htop _
      rw [← ENNReal.ofReal_toReal htop.ne]
      exact (ENNReal.ofReal_le_ofReal hω).trans_eq (by norm_num)
    rw [setLIntegral_const] at hle_enn
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top μ E))
      hle_enn).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat])
  linarith

/-- On `sep2Kernel` and `sep2Cost` with constant budget $K = 2$, $\alpha = 1$, and $\gamma = 1/2$,
the trajectory-level optimal value `ncvarTrajectoryOptVal` is at most $7 / 8$. -/
theorem ncvarTrajectoryOptVal_sep2_le :
    ncvarTrajectoryOptVal sep2Kernel sep2Cost (fun _ ↦ 2) (1 / 2) 1 false ≤ 7 / 8 := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  rw [ncvarTrajectoryOptVal_const_eq_cvarOptVal sep2Kernel hγ₀ hγ₁ abs_sep2Cost_le 2
      (by norm_num) (by norm_num) false,
    show (1 : ℝ) / 2 = 1 / 2 from rfl, cvarOptVal_apply]
  have hbdd : BddBelow (Set.range fun π : MDP.HistoryPolicy Bool Unit ↦
      cvarPolicyVal sep2Kernel sep2Cost (1 / 2) (1 / 2) π false) := by
    refine ⟨-(max 1 0 / (1 - 1 / 2)), ?_⟩
    rintro _ ⟨π, rfl⟩
    dsimp only
    rw [cvarPolicyVal_apply]
    let μ := MDP.trajMeasure sep2Kernel π false
    rw [rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget ⟨by norm_num, by norm_num⟩
      (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ abs_sep2Cost_le)
      ⟨max 1 0 / (1 - 1 / 2), MDP.abs_discountedReturn_le hγ₀ hγ₁ abs_sep2Cost_le⟩]
    have hμ : -(max 1 0 / (1 - 1 / 2)) ≤ ∫ ω, MDP.discountedReturn sep2Cost (1 / 2) ω ∂μ :=
      (abs_le.mp (abs_integral_discountedReturn_le hγ₀ hγ₁ abs_sep2Cost_le μ)).1
    have hbd_sup : BddAbove ((fun Q : Measure (ℕ → Bool × Unit) ↦
        ∫ ω, MDP.discountedReturn sep2Cost (1 / 2) ω ∂Q) '' rnRiskBudget μ (1 / 2 : ℝ)⁻¹) :=
      ⟨max 1 0 / (1 - 1 / 2), by
        rintro _ ⟨Q, hQ, rfl⟩
        let _ := hQ.1
        exact (le_abs_self _).trans (abs_integral_discountedReturn_le hγ₀ hγ₁ abs_sep2Cost_le Q)⟩
    exact hμ.trans (le_csSup hbd_sup ⟨μ, self_mem_rnRiskBudget μ (by norm_num), rfl⟩)
  let π₀ : MDP.HistoryPolicy Bool Unit :=
    MDP.StationaryPolicy.toHistoryPolicy (fun (_ : Bool) ↦ (PMF.pure () : PMF Unit))
  exact (csInf_le hbdd ⟨π₀, rfl⟩).trans (sep2_cvarPolicyVal_le π₀)

/-- On `sep2Kernel` and `sep2Cost` with constant budget $\kappa \equiv 2$ and $\gamma = 1/2$,
Theorem 2's normalized dynamic optimal value satisfies
`1 ≤ augDynamicNormNCVaROptVal sep2Kernel sep2Cost (fun _ _ ↦ 2) (1 / 2) false 1`. -/
theorem one_le_augDynamicNormNCVaROptVal_sep2 :
    1 ≤ augDynamicNormNCVaROptVal sep2Kernel sep2Cost (fun _ _ ↦ 2) (1 / 2) false 1 := by
  have hκ2 : IsDecisionDependentBudget (fun (_ : Bool) (_ : Unit) ↦ (2 : ℝ)) 2 :=
    isDecisionDependentBudget_iff.mpr ⟨by norm_num, fun _ _ ↦ ⟨by norm_num, le_rfl⟩⟩
  obtain ⟨Vstar, ⟨M, hM⟩, hfp, _⟩ := exists_fixedPoint_normNCVaRBellmanOp
    sep2Kernel sep2Cost (γ := 1 / 2) (by norm_num) (by norm_num) hκ2
  let ξ₀ : Bool → ℝ := fun x' ↦ if x' then 2 else 0
  have hstep : ∀ x : Bool,
      sep2Cost x () + (1 / 2 : ℝ) * Vstar true 1 ≤ Vstar x 1 := fun x ↦ by
    have hξ₀ : ξ₀ ∈ ncvarXiSet 1 2 (fun x' : Bool ↦ (sep2Kernel x () x').toReal) := by
      rw [mem_ncvarXiSet_iff]
      refine ⟨fun x' ↦ by cases x' <;> norm_num [ξ₀], ?_⟩
      rw [Fintype.sum_bool]
      simp [ξ₀, sep2Kernel_apply]
    have hbdd : BddAbove ((fun ξ : Bool → ℝ ↦
        ∑ x' : Bool, ξ x' * Vstar x' (1 * ξ x' / 2) * (sep2Kernel x () x').toReal) ''
        ncvarXiSet 1 2 (fun x' : Bool ↦ (sep2Kernel x () x').toReal)) := by
      refine ⟨2 * max M 0, ?_⟩
      rintro _ ⟨ξ, hξ, rfl⟩
      have hξ' := mem_ncvarXiSet_iff.mp hξ
      calc ∑ x' : Bool, ξ x' * Vstar x' (1 * ξ x' / 2) * (sep2Kernel x () x').toReal
          ≤ ∑ x' : Bool, ξ x' * max M 0 * (sep2Kernel x () x').toReal := by
            refine Finset.sum_le_sum fun x' _ ↦ ?_
            rcases (hξ'.1 x').1.eq_or_lt with hξ0 | hξ_pos
            · simp [← hξ0]
            · have hyx : 1 * ξ x' / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
                ⟨by linarith, by rw [one_mul, div_le_one (by norm_num)]; linarith [(hξ'.1 x').2]⟩
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  ((le_abs_self _).trans ((hM x' _ hyx).trans (le_max_left M 0))) hξ_pos.le)
                ENNReal.toReal_nonneg
        _ = (∑ x' : Bool, ξ x' * (sep2Kernel x () x').toReal) * max M 0 := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
        _ = max M 0 := by rw [hξ'.2, one_mul]
        _ ≤ 2 * max M 0 := by linarith [le_max_right M 0]
    have heq_fp : Vstar x 1 =
        normNCVaRBellmanActionVal sep2Kernel sep2Cost (fun _ _ ↦ 2) (1 / 2) Vstar x 1 () := by
      rw [← hfp x 1 ⟨by norm_num, by norm_num⟩, normNCVaRBellmanOp_apply]
      simp [Finset.univ_unique]
    rw [heq_fp, normNCVaRBellmanActionVal_apply]
    have hle := le_csSup hbdd ⟨ξ₀, hξ₀, rfl⟩
    dsimp only at hle
    have hval : ∑ x' : Bool, ξ₀ x' * Vstar x' (1 * ξ₀ x' / 2) * (sep2Kernel x () x').toReal =
        Vstar true 1 := by
      rw [Fintype.sum_bool]
      simp [ξ₀, sep2Kernel_apply]; ring
    rw [hval] at hle
    linarith
  have htrue : 2 ≤ Vstar true 1 := by
    have h := hstep true
    simp [sep2Cost] at h
    linarith
  have hfalse : 1 ≤ Vstar false 1 := by
    have h := hstep false
    simp [sep2Cost] at h
    linarith
  rw [← fixedPoint_eq_augDynamicNormNCVaROptVal sep2Kernel sep2Cost (by norm_num) (by norm_num) hκ2
    hfp ⟨M, hM⟩ false ⟨by norm_num, by norm_num⟩]
  exact hfalse

/-- **Strict separation under normalized constant budget $K = 2 > 1$**: on `sep2Kernel` and
`sep2Cost`, the trajectory-level optimal value `ncvarTrajectoryOptVal` at $\alpha = 1$ is strictly
less than Theorem 2's normalized nested Bellman optimal value `augDynamicNormNCVaROptVal` at
confidence level $y = 1$. -/
theorem sep2_ncvarTrajectoryOptVal_lt_augDynamicNormNCVaROptVal :
    ncvarTrajectoryOptVal sep2Kernel sep2Cost (fun _ ↦ 2) (1 / 2) 1 false <
      augDynamicNormNCVaROptVal sep2Kernel sep2Cost (fun _ _ ↦ 2) (1 / 2) false 1 :=
  ncvarTrajectoryOptVal_sep2_le.trans_lt
    ((by norm_num : (7 / 8 : ℝ) < 1).trans_le one_le_augDynamicNormNCVaROptVal_sep2)

end NormalizedConstantBudgetSeparation

end Papers.arxiv_2405_01718
