module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijie Yuan, Ganzhao Yuan, Lei Sun, "Block
   Coordinate Descent Methods for Structured Nonconvex Optimization with Nonseparable
   Constraints: Optimality Conditions and Global Convergence", arXiv:2412.05918,
   https://arxiv.org/abs/2412.05918. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05918.Defs

import Mathlib.Analysis.Convex.Continuous

/-!
# Global Convergence and Block Expectation Bounds (`arXiv:2412.05918v1`)

This module formalizes the sound results of Section 6 and Appendix B of Yuan–Yuan–Sun
(`arXiv:2412.05918v1`, L589–652, L1661–1787): sufficient decrease and global `O(ε̂⁻¹)`
expected stationarity for the BCD-g and BCD-l-`k` methods, global `(ρ, ε)`-bounded nonconvexity
for Lipschitz functions, and the seven block-sampling expectation identities and bounds.

## Main declarations

* Sufficient decrease (`theo:global` (i)): `sufficient_decrease_bcdg`,
  `sufficient_decrease_bcdlk`.
* Trajectory and expected stationarity (`theo:global` (ii)–(iii)): `trajectory`, `uniformExp`,
  `blockStep`, `uniformExp_trajectory_step_eq`, `theo_global_two`, `theo_global_three`,
  `theo_global_two_bcdg`, `theo_global_three_bcdg`, `theo_global_two_bcdlk`,
  `theo_global_three_bcdlk`.
* Lipschitz nonconvexity bound (`lemma:globallybounded`):
  `isGloballyRhoEpsBounded_of_lipschitzWith`.
* Block expectation identities and bounds (`lemma:bound:4` (i)–(vii)):
  `card_filter_mem_workingSets`, `choose_pred_div_choose`, `lemma_bound4_i`, `lemma_bound4_ii`,
  `lemma_bound4_iii`, `lemma_bound4_iv_sharp`, `lemma_bound4_iv_literal`, `lemma_bound4_v_ereal`,
  `lemma_bound4_v_real`, `lemma_bound4_vi`, `concaveSuperdiff_eq_clarkeSubdiff_of_concaveOn`,
  `nonempty_concaveSuperdiff_of_concaveOn`, `lemma_bound4_vii`.

## Source correspondence

* Section 6, `theo:global` (i) (`app:theo:global`, L597, L1665–1686):
  `sufficient_decrease_bcdg`, `sufficient_decrease_bcdlk`.
* Section 6, `theo:global` (ii)–(iii) (`app:theo:global`, L599–602, L1704–1714):
  `uniformExp_trajectory_step_eq`, `theo_global_two`, `theo_global_three`, and their BCD-g /
  BCD-l-`k` specializations.
* Section 6, `lemma:globallybounded` (`app:lemma:globallybounded`, L610–613, L1718–1726):
  `isGloballyRhoEpsBounded_of_lipschitzWith`.
* Section 6, `lemma:bound:4` (i)–(vii) (`app:lemma:bound:4`, L629–648, L1728–1787):
  `lemma_bound4_i`–`lemma_bound4_vii`.

## Formalization Notes

* In `lemma:bound:4` (iv) (`arxiv.tex` L641), the main-text display contains an extra `1/2` factor
  inside the subtracted `θ` term compared to Appendix B L1758; both `lemma_bound4_iv_sharp`
  (exact Appendix B bound for all `θ : ℝ`) and `lemma_bound4_iv_literal` (literal L641 bound for
  `0 ≤ θ`) are proved under `HasGlobalLipGrad f Q`, because block updates `x + U_B d_B` need not
  remain inside `feasibleSet u`.
* In `lemma:bound:4` (v) (`arxiv.tex` L643), the main-text display omits the symbol `h` before
  `(x)`, which is present in Appendix B L1769.
-/

public section

namespace Papers.arxiv_2412_05918

open Finset Function
open scoped BigOperators InnerProductSpace Matrix NNReal

section SufficientDecrease

variable {n k : ℕ}

private lemma objectiveFun_eq_coe {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbot : ∀ i t, hCoord i t ≠ ⊥) {x : EuclideanSpace ℝ (Fin n)}
    (hx_top : sepFun hCoord x ≠ ⊤) :
    objectiveFun f hCoord g x = ((f x + (sepFun hCoord x).toReal + g x : ℝ) : EReal) := by
  rw [objectiveFun_def, ← EReal.coe_toReal hx_top (sepFun_ne_bot hbot x)]
  push_cast
  rfl

private lemma objectiveFun_toReal {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbot : ∀ i t, hCoord i t ≠ ⊥) {x : EuclideanSpace ℝ (Fin n)}
    (hx_top : sepFun hCoord x ≠ ⊤) :
    (objectiveFun f hCoord g x).toReal = f x + (sepFun hCoord x).toReal + g x := by
  rw [objectiveFun_eq_coe hbot hx_top, EReal.toReal_coe]

private lemma sepFun_ne_top_of_add_le {hCoord : Fin n → ℝ → EReal}
    {a b : ℝ} {y : EuclideanSpace ℝ (Fin n)} {ub : EReal}
    (hub : ub ≠ ⊤) (hle : (a : EReal) + sepFun hCoord y + (b : EReal) ≤ ub) :
    sepFun hCoord y ≠ ⊤ := by
  intro htop
  rw [htop, EReal.coe_add_top, EReal.top_add_coe] at hle
  exact hub (top_le_iff.1 hle)

private lemma sufficient_decrease_core {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet u) (hx_top : sepFun hCoord x ≠ ⊤)
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k))
    (hy : x + blockLiftVec B hB d ∈ feasibleSet u) {gTerm : ℝ}
    (hg : g (x + blockLiftVec B hB d) ≤ gTerm)
    (hle : (surrogateS f Q x B hB d : EReal) + sepFun hCoord (x + blockLiftVec B hB d) +
      (gTerm : EReal) + (((θ / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal) ≤ objectiveFun f hCoord g x) :
    sepFun hCoord (x + blockLiftVec B hB d) ≠ ⊤ ∧
      objectiveFun f hCoord g (x + blockLiftVec B hB d) +
        (((θ / 2 : ℝ) * ‖(x + blockLiftVec B hB d) - x‖ ^ 2 : ℝ) : EReal) ≤
          objectiveFun f hCoord g x ∧
      (objectiveFun f hCoord g (x + blockLiftVec B hB d)).toReal -
        (objectiveFun f hCoord g x).toReal ≤
          -(θ / 2) * ‖(x + blockLiftVec B hB d) - x‖ ^ 2 := by
  have hub : objectiveFun f hCoord g x ≠ ⊤ := by
    rw [objectiveFun_eq_coe hbot hx_top]; exact EReal.coe_ne_top _
  have hre : (surrogateS f Q x B hB d : EReal) + sepFun hCoord (x + blockLiftVec B hB d) +
      ((gTerm + (θ / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal) ≤ objectiveFun f hCoord g x := by
    simpa [add_assoc, EReal.coe_add] using hle
  have hy_top : sepFun hCoord (x + blockLiftVec B hB d) ≠ ⊤ :=
    sepFun_ne_top_of_add_le hub hre
  have hreal : surrogateS f Q x B hB d +
      (sepFun hCoord (x + blockLiftVec B hB d)).toReal + gTerm + (θ / 2 : ℝ) * ‖d‖ ^ 2 ≤
        f x + (sepFun hCoord x).toReal + g x := by
    rw [← EReal.coe_toReal hy_top (sepFun_ne_bot hbot _),
      objectiveFun_eq_coe hbot hx_top] at hle
    norm_cast at hle
  have hS_ge : f (x + blockLiftVec B hB d) ≤ surrogateS f Q x B hB d := by
    have hlip := (hasBlockLipGrad_def f Q (feasibleSet u)).1 hf x hx _ hy
    rw [surrogateS_def, quadForm_blockSubmatrix]
    simpa [add_sub_cancel_left, real_inner_comm] using hlip
  have hnorm : ‖(x + blockLiftVec B hB d) - x‖ ^ 2 = ‖d‖ ^ 2 := by
    simp [add_sub_cancel_left, norm_sq_blockLiftVec]
  have hdec : (objectiveFun f hCoord g (x + blockLiftVec B hB d)).toReal +
      (θ / 2 : ℝ) * ‖(x + blockLiftVec B hB d) - x‖ ^ 2 ≤ (objectiveFun f hCoord g x).toReal := by
    rw [objectiveFun_toReal hbot hy_top, objectiveFun_toReal hbot hx_top, hnorm]
    linarith
  refine ⟨hy_top, ?_, by linarith⟩
  rw [objectiveFun_eq_coe hbot hy_top, objectiveFun_eq_coe hbot hx_top,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  simpa [objectiveFun_toReal hbot hx_top, objectiveFun_toReal hbot hy_top] using hdec

/-- Sufficient decrease for a BCD-g step (`theo:global` (i), L597, L1666–1675): if `d`
achieves surrogate value at most `surrogateM ... 0` while keeping `y = x + U_B d ∈ Ω`, then
`h(y) ≠ ⊤` and `F(y) + (θ / 2) * ‖y - x‖ ^ 2 ≤ F(x)`. -/
theorem sufficient_decrease_bcdg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet u) (hx_top : sepFun hCoord x ≠ ⊤)
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k))
    (hy : x + blockLiftVec B hB d ∈ feasibleSet u)
    (hM : surrogateM f hCoord g Q θ x B hB d ≤ surrogateM f hCoord g Q θ x B hB 0) :
    sepFun hCoord (x + blockLiftVec B hB d) ≠ ⊤ ∧
      objectiveFun f hCoord g (x + blockLiftVec B hB d) +
        (((θ / 2 : ℝ) * ‖(x + blockLiftVec B hB d) - x‖ ^ 2 : ℝ) : EReal) ≤
          objectiveFun f hCoord g x ∧
      (objectiveFun f hCoord g (x + blockLiftVec B hB d)).toReal -
        (objectiveFun f hCoord g x).toReal ≤
          -(θ / 2) * ‖(x + blockLiftVec B hB d) - x‖ ^ 2 := by
  rw [surrogateM_def, surrogateM_zero] at hM
  exact sufficient_decrease_core hf hbot hx hx_top B hB d hy le_rfl hM

/-- Sufficient decrease for a BCD-l-`k` step (`theo:global` (i), L597, L1677–1686): if
`sg ∈ ∂g(x)` and `d` achieves surrogate value at most `surrogateN ... 0` while keeping
`y = x + U_B d ∈ Ω`, then `h(y) ≠ ⊤` and `F(y) + (θ / 2) * ‖y - x‖ ^ 2 ≤ F(x)`. -/
theorem sufficient_decrease_bcdlk {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    {x sg : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet u) (hx_top : sepFun hCoord x ≠ ⊤)
    (hsg : sg ∈ concaveSuperdiff g x) (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) (hy : x + blockLiftVec B hB d ∈ feasibleSet u)
    (hN : surrogateN f hCoord g Q θ x sg B hB d ≤ surrogateN f hCoord g Q θ x sg B hB 0) :
    sepFun hCoord (x + blockLiftVec B hB d) ≠ ⊤ ∧
      objectiveFun f hCoord g (x + blockLiftVec B hB d) +
        (((θ / 2 : ℝ) * ‖(x + blockLiftVec B hB d) - x‖ ^ 2 : ℝ) : EReal) ≤
          objectiveFun f hCoord g x ∧
      (objectiveFun f hCoord g (x + blockLiftVec B hB d)).toReal -
        (objectiveFun f hCoord g x).toReal ≤
          -(θ / 2) * ‖(x + blockLiftVec B hB d) - x‖ ^ 2 := by
  rw [surrogateN_def, surrogateN_zero] at hN
  refine sufficient_decrease_core hf hbot hx hx_top B hB d hy ?_ hN
  rw [surrogateG_def]
  simpa [add_sub_cancel_left, real_inner_comm] using
    mem_concaveSuperdiff_iff.1 hsg (x + blockLiftVec B hB d)

end SufficientDecrease

section GlobalConvergence

/-- Trajectory `x^t` generated by a deterministic block update rule `step` along working-set
realizations `ξ : Fin T → {B // B ∈ workingSets n k}`, clamped after step `T`. -/
def trajectory {n k : ℕ}
    (step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℕ}
    (ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k}) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 =>
    if ht : t < T then step (trajectory step x₀ ξ t) (ξ ⟨t, ht⟩)
    else trajectory step x₀ ξ t

@[simp]
theorem trajectory_zero {n k T : ℕ}
    (step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k}) :
    trajectory step x₀ ξ 0 = x₀ := by
  rw [trajectory]

theorem trajectory_succ_of_lt {n k T : ℕ}
    (step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k})
    {t : ℕ} (ht : t < T) :
    trajectory step x₀ ξ (t + 1) = step (trajectory step x₀ ξ t) (ξ ⟨t, ht⟩) := by
  rw [trajectory]
  exact dite_eq_left ht

theorem trajectory_succ_of_le {n k T : ℕ}
    (step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k})
    {t : ℕ} (ht : T ≤ t) :
    trajectory step x₀ ξ (t + 1) = trajectory step x₀ ξ t := by
  rw [trajectory]
  exact dite_eq_right (not_lt.2 ht)

/-- Uniform finite expectation `(Fintype.card α)⁻¹ * ∑ a, φ a` on a finite type `α`. -/
noncomputable def uniformExp {α : Type*} [Fintype α] (φ : α → ℝ) : ℝ :=
  (∑ a : α, φ a) / (Fintype.card α : ℝ)

theorem uniformExp_def {α : Type*} [Fintype α] (φ : α → ℝ) :
    uniformExp φ = (∑ a : α, φ a) / (Fintype.card α : ℝ) := by
  rw [uniformExp]

/-- Block coordinate step `x + U_B d_B` determined by a block-step selector `dSel`. -/
def blockStep {n k : ℕ}
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n))
    (B : {B : Finset (Fin n) // B ∈ workingSets n k}) : EuclideanSpace ℝ (Fin n) :=
  x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B)

theorem blockStep_def {n k : ℕ}
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n))
    (B : {B : Finset (Fin n) // B ∈ workingSets n k}) :
    blockStep dSel x B = x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) := by
  rw [blockStep]

@[simp]
theorem blockStep_sub_self {n k : ℕ}
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n))
    (B : {B : Finset (Fin n) // B ∈ workingSets n k}) :
    blockStep dSel x B - x = blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) := by
  rw [blockStep_def, add_sub_cancel_left]

private lemma norm_sq_blockStep_sub_self {n k : ℕ}
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n))
    (B : {B : Finset (Fin n) // B ∈ workingSets n k}) :
    ‖blockStep dSel x B - x‖ ^ 2 = ‖dSel x B‖ ^ 2 := by
  rw [blockStep_sub_self, norm_sq_blockLiftVec]

private lemma trajectory_prefix_eq {n k T : ℕ}
    (step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k})
    (tbar : Fin T) :
    ∀ m ≤ tbar.val,
      trajectory step x₀ ξ m =
        trajectory step x₀ (fun s : Fin tbar.val ↦ ξ ⟨s.val, lt_trans s.isLt tbar.isLt⟩) m := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < tbar.val := hm
    rw [trajectory_succ_of_lt _ _ _ (lt_trans hm' tbar.isLt),
      trajectory_succ_of_lt _ _ _ hm', ih hm'.le]

private def splitFinPiEquiv {α : Type*} {T : ℕ} (tbar : Fin T) :
    (Fin T → α) ≃ (Fin tbar.val → α) × α × (Fin (T - tbar.val - 1) → α) where
  toFun ξ :=
    (fun s ↦ ξ ⟨s.val, lt_trans s.isLt tbar.isLt⟩,
      ξ tbar,
      fun r ↦ ξ ⟨tbar.val + 1 + r.val, by omega⟩)
  invFun p i :=
    if h₁ : i.val < tbar.val then p.1 ⟨i.val, h₁⟩
    else if h₂ : i.val = tbar.val then p.2.1
    else p.2.2 ⟨i.val - tbar.val - 1, by omega⟩
  left_inv ξ := by
    ext i
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · exact congrArg ξ (Fin.ext h₂.symm)
    · exact congrArg ξ (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨ξp, b, ξs⟩
    ext x
    · dsimp only; exact dite_eq_left x.isLt
    · dsimp only
      rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
    · dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg ξs (Fin.ext (by dsimp only; omega))

/-- Conditional block decomposition (`theo:global` (iii), `eq:expM`, L1708–1711): the expectation
over full horizon realizations `ξ : Fin T → Π_n^k` of the step squared norm at `tbar` equals the
expectation over prefixes `ξ^{tbar}` of the uniform average over `B ∈ Π_n^k`. -/
theorem uniformExp_trajectory_step_eq {n k T : ℕ} (hkn : k ≤ n)
    (step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (tbar : Fin T) :
    uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
      ‖trajectory step x₀ ξ (tbar.val + 1) - trajectory step x₀ ξ tbar.val‖ ^ 2) =
    uniformExp (fun ξp : Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
      (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
        ‖step (trajectory step x₀ ξp tbar.val) B - trajectory step x₀ ξp tbar.val‖ ^ 2) := by
  classical
  have hcard_α : Fintype.card {B : Finset (Fin n) // B ∈ workingSets n k} = Nat.choose n k := by
    rw [Fintype.card_coe, card_workingSets]
  have hpos_α : 0 < (Fintype.card {B : Finset (Fin n) // B ∈ workingSets n k} : ℝ) := by
    rw [hcard_α]; exact Nat.cast_pos.2 (Nat.choose_pos hkn)
  let e := splitFinPiEquiv (α := {B : Finset (Fin n) // B ∈ workingSets n k}) tbar
  have hsum :
      (∑ ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k},
        ‖trajectory step x₀ ξ (tbar.val + 1) - trajectory step x₀ ξ tbar.val‖ ^ 2) =
      (Fintype.card {B : Finset (Fin n) // B ∈ workingSets n k} : ℝ) ^ (T - tbar.val - 1) *
        ∑ ξp : Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k},
          ∑ B : {B : Finset (Fin n) // B ∈ workingSets n k},
            ‖step (trajectory step x₀ ξp tbar.val) B - trajectory step x₀ ξp tbar.val‖ ^ 2 := by
    rw [Fintype.sum_equiv e _ (fun p ↦
      ‖step (trajectory step x₀ p.1 tbar.val) p.2.1 - trajectory step x₀ p.1 tbar.val‖ ^ 2)]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Fintype.card_fun, Fintype.card_fin]
      push_cast
      ring
    · intro ξ
      have hpre := trajectory_prefix_eq step x₀ ξ tbar tbar.val le_rfl
      rw [trajectory_succ_of_lt _ _ _ tbar.isLt, hpre]
      rfl
  have hcardT : (Fintype.card (Fin T → {B : Finset (Fin n) // B ∈ workingSets n k}) : ℝ) =
      (Fintype.card (Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k}) : ℝ) *
        (Fintype.card {B : Finset (Fin n) // B ∈ workingSets n k} : ℝ) *
          (Fintype.card {B : Finset (Fin n) // B ∈ workingSets n k} : ℝ) ^
            (T - tbar.val - 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← pow_succ, ← pow_add, show tbar.val + 1 + (T - tbar.val - 1) = T by omega]
  have hpow_ne :
      (Fintype.card {B : Finset (Fin n) // B ∈ workingSets n k} : ℝ) ^ (T - tbar.val - 1) ≠ 0 :=
    pow_ne_zero _ hpos_α.ne'
  have hcardp_ne :
      (Fintype.card (Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k}) : ℝ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    exact pow_ne_zero _ hpos_α.ne'
  rw [uniformExp_def, uniformExp_def, hsum, hcardT, ← Finset.univ_eq_attach, ← hcard_α]
  field_simp [hpos_α.ne', hpow_ne, hcardp_ne]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξp _ ↦ (mul_div_cancel₀ _ hpos_α.ne').symm

private lemma trajectory_invariant {n k T : ℕ}
    {hCoord : Fin n → ℝ → EReal} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ feasibleSet u)
    (hx₀_top : sepFun hCoord x₀ ≠ ⊤)
    (hstep_feas : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k}, step x B ∈ feasibleSet u)
    (hstep_top : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k}, sepFun hCoord (step x B) ≠ ⊤)
    (ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k}) :
    ∀ t : ℕ, trajectory step x₀ ξ t ∈ feasibleSet u ∧ sepFun hCoord (trajectory step x₀ ξ t) ≠ ⊤
  | 0 => by rw [trajectory_zero]; exact ⟨hx₀, hx₀_top⟩
  | t + 1 => by
    have ih := trajectory_invariant hx₀ hx₀_top hstep_feas hstep_top ξ t
    by_cases ht : t < T
    · rw [trajectory_succ_of_lt _ _ _ ht]
      exact ⟨hstep_feas _ ih.1 ih.2 (ξ ⟨t, ht⟩), hstep_top _ ih.1 ih.2 (ξ ⟨t, ht⟩)⟩
    · rw [trajectory_succ_of_le _ _ _ (not_lt.1 ht)]
      exact ih

/-- Global expected stationarity (`theo:global` (ii), L599, L1704–1711): for any `0 < θ`, `k ≤ n`,
and `0 < T`, a feasible trajectory obeying sufficient decrease admits an index `tbar : Fin T`
whose expected squared step size is at most `2 * (F(x₀).toReal - F(xbar).toReal) / (θ * T)`,
and satisfies the conditional block average decomposition. -/
theorem theo_global_two {n k T : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℝ} (hθ : 0 < θ) (hkn : k ≤ n) (hT : 0 < T)
    (hbot : ∀ i t, hCoord i t ≠ ⊥)
    {x₀ xbar : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ feasibleSet u)
    (hx₀_top : sepFun hCoord x₀ ≠ ⊤) (hxbar_top : sepFun hCoord xbar ≠ ⊤)
    (step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n))
    (hstep_feas : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k}, step x B ∈ feasibleSet u)
    (hstep_dec : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        objectiveFun f hCoord g (step x B) +
          (((θ / 2 : ℝ) * ‖step x B - x‖ ^ 2 : ℝ) : EReal) ≤ objectiveFun f hCoord g x)
    (hlb : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      objectiveFun f hCoord g xbar ≤ objectiveFun f hCoord g x) :
    ∃ tbar : Fin T,
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory step x₀ ξ (tbar.val + 1) - trajectory step x₀ ξ tbar.val‖ ^ 2) ≤
          2 * ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) /
            (θ * T) ∧
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory step x₀ ξ (tbar.val + 1) - trajectory step x₀ ξ tbar.val‖ ^ 2) =
        uniformExp (fun ξp : Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
          (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
            ‖step (trajectory step x₀ ξp tbar.val) B - trajectory step x₀ ξp tbar.val‖ ^ 2) := by
  classical
  let α := {B : Finset (Fin n) // B ∈ workingSets n k}
  have hstep_top : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : α, sepFun hCoord (step x B) ≠ ⊤ := by
    intro x hx hx_top B
    have hub : objectiveFun f hCoord g x ≠ ⊤ := by
      rw [objectiveFun_eq_coe hbot hx_top]; exact EReal.coe_ne_top _
    have hre : (f (step x B) : EReal) + sepFun hCoord (step x B) +
        ((g (step x B) + (θ / 2 : ℝ) * ‖step x B - x‖ ^ 2 : ℝ) : EReal) ≤
          objectiveFun f hCoord g x := by
      simpa [objectiveFun_def, add_assoc, EReal.coe_add] using hstep_dec x hx hx_top B
    exact sepFun_ne_top_of_add_le hub hre
  have htraj_sum : ∀ ξ : Fin T → α,
      ∑ t : Fin T,
        (θ / 2 : ℝ) * ‖trajectory step x₀ ξ (t.val + 1) - trajectory step x₀ ξ t.val‖ ^ 2 ≤
      (objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal := by
    intro ξ
    have hterm : ∀ t : ℕ, t < T →
        (θ / 2 : ℝ) * ‖trajectory step x₀ ξ (t + 1) - trajectory step x₀ ξ t‖ ^ 2 ≤
          (objectiveFun f hCoord g (trajectory step x₀ ξ t)).toReal -
            (objectiveFun f hCoord g (trajectory step x₀ ξ (t + 1))).toReal := by
      intro t ht
      have hinv := trajectory_invariant hx₀ hx₀_top hstep_feas hstep_top ξ t
      have hinv1 := trajectory_invariant hx₀ hx₀_top hstep_feas hstep_top ξ (t + 1)
      have hdec := hstep_dec _ hinv.1 hinv.2 (ξ ⟨t, ht⟩)
      rw [← trajectory_succ_of_lt step x₀ ξ ht,
        objectiveFun_eq_coe hbot hinv1.2, objectiveFun_eq_coe hbot hinv.2,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hdec
      rw [objectiveFun_toReal hbot hinv.2, objectiveFun_toReal hbot hinv1.2]
      linarith
    have hsum_le : ∑ t : Fin T,
        (θ / 2 : ℝ) * ‖trajectory step x₀ ξ (t.val + 1) - trajectory step x₀ ξ t.val‖ ^ 2 ≤
        ∑ t ∈ Finset.range T,
          ((objectiveFun f hCoord g (trajectory step x₀ ξ t)).toReal -
            (objectiveFun f hCoord g (trajectory step x₀ ξ (t + 1))).toReal) := by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦
        (θ / 2 : ℝ) * ‖trajectory step x₀ ξ (t + 1) - trajectory step x₀ ξ t‖ ^ 2)]
      exact Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.1 ht)
    have htele := Finset.sum_range_sub'
      (fun t ↦ (objectiveFun f hCoord g (trajectory step x₀ ξ t)).toReal) T
    rw [trajectory_zero] at htele
    have hT_inv := trajectory_invariant hx₀ hx₀_top hstep_feas hstep_top ξ T
    have hlb_T := hlb _ hT_inv.1 hT_inv.2
    rw [objectiveFun_eq_coe hbot hxbar_top, objectiveFun_eq_coe hbot hT_inv.2,
      EReal.coe_le_coe_iff, ← objectiveFun_toReal hbot hxbar_top,
      ← objectiveFun_toReal hbot hT_inv.2] at hlb_T
    linarith
  have hcard_pos : 0 < (Fintype.card (Fin T → α) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_workingSets]
    exact Nat.cast_pos.2 (pow_pos (Nat.choose_pos hkn) T)
  have hexp_sum : ∑ t : Fin T,
      (θ / 2 : ℝ) * uniformExp (fun ξ : Fin T → α ↦
        ‖trajectory step x₀ ξ (t.val + 1) - trajectory step x₀ ξ t.val‖ ^ 2) ≤
      (objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal := by
    have hrew : (∑ t : Fin T, (θ / 2 : ℝ) * uniformExp (fun ξ : Fin T → α ↦
        ‖trajectory step x₀ ξ (t.val + 1) - trajectory step x₀ ξ t.val‖ ^ 2)) =
        (∑ ξ : Fin T → α, ∑ t : Fin T, (θ / 2 : ℝ) *
          ‖trajectory step x₀ ξ (t.val + 1) - trajectory step x₀ ξ t.val‖ ^ 2) /
          (Fintype.card (Fin T → α) : ℝ) := by
      simp_rw [uniformExp_def, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hrew, div_le_iff₀ hcard_pos]
    calc ∑ ξ : Fin T → α, ∑ t : Fin T, (θ / 2 : ℝ) *
          ‖trajectory step x₀ ξ (t.val + 1) - trajectory step x₀ ξ t.val‖ ^ 2
        ≤ ∑ _ξ : Fin T → α,
            ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) :=
          Finset.sum_le_sum fun ξ _ ↦ htraj_sum ξ
      _ = ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) *
            (Fintype.card (Fin T → α) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  let φ : Fin T → ℝ := fun t ↦ uniformExp (fun ξ : Fin T → α ↦
    ‖trajectory step x₀ ξ (t.val + 1) - trajectory step x₀ ξ t.val‖ ^ 2)
  obtain ⟨tbar, _, htbar_min⟩ :=
    Finset.exists_min_image Finset.univ φ ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  have hT_mul : (T : ℝ) * ((θ / 2 : ℝ) * φ tbar) ≤
      (objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal := by
    have hle : (T : ℝ) * ((θ / 2 : ℝ) * φ tbar) ≤ ∑ t : Fin T, (θ / 2 : ℝ) * φ t := by
      calc (T : ℝ) * ((θ / 2 : ℝ) * φ tbar)
          = ∑ _t : Fin T, (θ / 2 : ℝ) * φ tbar := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ t : Fin T, (θ / 2 : ℝ) * φ t :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (htbar_min t (Finset.mem_univ t)) (by positivity)
    exact hle.trans hexp_sum
  have hden : 0 < θ * (T : ℝ) := mul_pos hθ (Nat.cast_pos.2 hT)
  refine ⟨tbar, ?_, uniformExp_trajectory_step_eq hkn step x₀ tbar⟩
  rw [le_div_iff₀ hden]
  nlinarith

/-- Iteration complexity `O(ε̂⁻¹)` (`theo:global` (iii), L601, L1712–1714): if
`max 1 ⌈2 (F(x₀) - F(xbar)) / (θ ε̂)⌉ ≤ T`, then there exists `tbar : Fin T` whose expected
squared step size (and conditional block average) is at most `ε̂`. -/
theorem theo_global_three {n k T : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ εhat : ℝ} (hθ : 0 < θ) (hε : 0 < εhat) (hkn : k ≤ n)
    (hbot : ∀ i t, hCoord i t ≠ ⊥)
    {x₀ xbar : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ feasibleSet u)
    (hx₀_top : sepFun hCoord x₀ ≠ ⊤) (hxbar_top : sepFun hCoord xbar ≠ ⊤)
    (hT : max 1 (Nat.ceil
      (2 * ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) /
        (θ * εhat))) ≤ T)
    (step : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin n))
    (hstep_feas : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k}, step x B ∈ feasibleSet u)
    (hstep_dec : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        objectiveFun f hCoord g (step x B) +
          (((θ / 2 : ℝ) * ‖step x B - x‖ ^ 2 : ℝ) : EReal) ≤ objectiveFun f hCoord g x)
    (hlb : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      objectiveFun f hCoord g xbar ≤ objectiveFun f hCoord g x) :
    ∃ tbar : Fin T,
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory step x₀ ξ (tbar.val + 1) - trajectory step x₀ ξ tbar.val‖ ^ 2) ≤ εhat ∧
      uniformExp (fun ξp : Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
          ‖step (trajectory step x₀ ξp tbar.val) B - trajectory step x₀ ξp tbar.val‖ ^ 2) ≤
        εhat := by
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) hT)
  obtain ⟨tbar, hbd, heq⟩ := theo_global_two hθ hkn hT_pos hbot hx₀ hx₀_top hxbar_top
    step hstep_feas hstep_dec hlb
  have hceil : 2 * ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) /
      (θ * εhat) ≤ T := Nat.le_of_ceil_le (le_trans (le_max_right 1 _) hT)
  have hbound_le : 2 * ((objectiveFun f hCoord g x₀).toReal -
      (objectiveFun f hCoord g xbar).toReal) / (θ * T) ≤ εhat := by
    rw [div_le_iff₀ (mul_pos hθ hε)] at hceil
    rw [div_le_iff₀ (mul_pos hθ (Nat.cast_pos.2 hT_pos))]
    nlinarith
  exact ⟨tbar, hbd.trans hbound_le, heq ▸ hbd.trans hbound_le⟩

private lemma bcdg_step_spec {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (hMin : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
          ∀ d : EuclideanSpace ℝ (Fin k),
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) d) :
    (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k}, blockStep dSel x B ∈ feasibleSet u) ∧
    (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        objectiveFun f hCoord g (blockStep dSel x B) +
          (((θ / 2 : ℝ) * ‖blockStep dSel x B - x‖ ^ 2 : ℝ) : EReal) ≤
            objectiveFun f hCoord g x) := by
  refine ⟨fun x hx hx_top B ↦ ?_, fun x hx hx_top B ↦ ?_⟩
  · rw [blockStep_def]; exact (hMin x hx hx_top B).1
  · have hm := hMin x hx hx_top B
    have h0 : x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) 0 ∈ feasibleSet u := by
      simpa using hx
    have hdec := sufficient_decrease_bcdg hf hbot hx hx_top B.1 (mem_workingSets_iff.1 B.2)
      (dSel x B) hm.1 (hm.2 0 h0)
    simpa [blockStep_def] using hdec.2.1

private lemma bcdlk_step_spec {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    (sgSel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsg : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ → sgSel x ∈ concaveSuperdiff g x)
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (hMin : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
          ∀ d : EuclideanSpace ℝ (Fin k),
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) d) :
    (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k}, blockStep dSel x B ∈ feasibleSet u) ∧
    (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        objectiveFun f hCoord g (blockStep dSel x B) +
          (((θ / 2 : ℝ) * ‖blockStep dSel x B - x‖ ^ 2 : ℝ) : EReal) ≤
            objectiveFun f hCoord g x) := by
  refine ⟨fun x hx hx_top B ↦ ?_, fun x hx hx_top B ↦ ?_⟩
  · rw [blockStep_def]; exact (hMin x hx hx_top B).1
  · have hm := hMin x hx hx_top B
    have h0 : x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) 0 ∈ feasibleSet u := by
      simpa using hx
    have hdec := sufficient_decrease_bcdlk hf hbot hx hx_top (hsg x hx hx_top)
      B.1 (mem_workingSets_iff.1 B.2) (dSel x B) hm.1 (hm.2 0 h0)
    simpa [blockStep_def] using hdec.2.1

/-- Specialization of `theo_global_two` to a BCD-g minimizer selection `dSel` solving
subproblem `surrogateM` globally at every reachable state. -/
theorem theo_global_two_bcdg {n k T : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    (hθ : 0 < θ) (hkn : k ≤ n) (hT : 0 < T)
    {x₀ xbar : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ feasibleSet u)
    (hx₀_top : sepFun hCoord x₀ ≠ ⊤) (hxbar_top : sepFun hCoord xbar ≠ ⊤)
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (hMin : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
          ∀ d : EuclideanSpace ℝ (Fin k),
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) d)
    (hlb : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      objectiveFun f hCoord g xbar ≤ objectiveFun f hCoord g x) :
    ∃ tbar : Fin T,
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory (blockStep dSel) x₀ ξ (tbar.val + 1) -
          trajectory (blockStep dSel) x₀ ξ tbar.val‖ ^ 2) ≤
          2 * ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) /
            (θ * T) ∧
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory (blockStep dSel) x₀ ξ (tbar.val + 1) -
          trajectory (blockStep dSel) x₀ ξ tbar.val‖ ^ 2) =
        uniformExp (fun ξp : Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
          (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
            ‖dSel (trajectory (blockStep dSel) x₀ ξp tbar.val) B‖ ^ 2) := by
  have hs := bcdg_step_spec hf hbot dSel hMin
  obtain ⟨tbar, hbd, heq⟩ := theo_global_two hθ hkn hT hbot hx₀ hx₀_top hxbar_top
    (blockStep dSel) hs.1 hs.2 hlb
  exact ⟨tbar, hbd, by simpa [norm_sq_blockStep_sub_self] using heq⟩

/-- Specialization of `theo_global_three` (`O(ε̂⁻¹)` complexity) to a BCD-g minimizer selection
`dSel` solving subproblem `surrogateM` globally at every reachable state. -/
theorem theo_global_three_bcdg {n k T : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ εhat : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    (hθ : 0 < θ) (hε : 0 < εhat) (hkn : k ≤ n)
    {x₀ xbar : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ feasibleSet u)
    (hx₀_top : sepFun hCoord x₀ ≠ ⊤) (hxbar_top : sepFun hCoord xbar ≠ ⊤)
    (hT : max 1 (Nat.ceil
      (2 * ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) /
        (θ * εhat))) ≤ T)
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (hMin : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
          ∀ d : EuclideanSpace ℝ (Fin k),
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) d)
    (hlb : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      objectiveFun f hCoord g xbar ≤ objectiveFun f hCoord g x) :
    ∃ tbar : Fin T,
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory (blockStep dSel) x₀ ξ (tbar.val + 1) -
          trajectory (blockStep dSel) x₀ ξ tbar.val‖ ^ 2) ≤ εhat ∧
      uniformExp (fun ξp : Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
          ‖dSel (trajectory (blockStep dSel) x₀ ξp tbar.val) B‖ ^ 2) ≤ εhat := by
  have hs := bcdg_step_spec hf hbot dSel hMin
  obtain ⟨tbar, hbd₁, hbd₂⟩ := theo_global_three hθ hε hkn hbot hx₀ hx₀_top hxbar_top hT
    (blockStep dSel) hs.1 hs.2 hlb
  exact ⟨tbar, hbd₁, by simpa [norm_sq_blockStep_sub_self] using hbd₂⟩

/-- Specialization of `theo_global_two` to a BCD-l-`k` minimizer selection `(sgSel, dSel)`
solving subproblem `surrogateN` at every reachable state. -/
theorem theo_global_two_bcdlk {n k T : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    (hθ : 0 < θ) (hkn : k ≤ n) (hT : 0 < T)
    {x₀ xbar : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ feasibleSet u)
    (hx₀_top : sepFun hCoord x₀ ≠ ⊤) (hxbar_top : sepFun hCoord xbar ≠ ⊤)
    (sgSel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsg : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ → sgSel x ∈ concaveSuperdiff g x)
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (hMin : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
          ∀ d : EuclideanSpace ℝ (Fin k),
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) d)
    (hlb : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      objectiveFun f hCoord g xbar ≤ objectiveFun f hCoord g x) :
    ∃ tbar : Fin T,
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory (blockStep dSel) x₀ ξ (tbar.val + 1) -
          trajectory (blockStep dSel) x₀ ξ tbar.val‖ ^ 2) ≤
          2 * ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) /
            (θ * T) ∧
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory (blockStep dSel) x₀ ξ (tbar.val + 1) -
          trajectory (blockStep dSel) x₀ ξ tbar.val‖ ^ 2) =
        uniformExp (fun ξp : Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
          (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
            ‖dSel (trajectory (blockStep dSel) x₀ ξp tbar.val) B‖ ^ 2) := by
  have hs := bcdlk_step_spec hf hbot sgSel hsg dSel hMin
  obtain ⟨tbar, hbd, heq⟩ := theo_global_two hθ hkn hT hbot hx₀ hx₀_top hxbar_top
    (blockStep dSel) hs.1 hs.2 hlb
  exact ⟨tbar, hbd, by simpa [norm_sq_blockStep_sub_self] using heq⟩

/-- Specialization of `theo_global_three` (`O(ε̂⁻¹)` complexity) to a BCD-l-`k` minimizer
selection `(sgSel, dSel)` solving subproblem `surrogateN` at every reachable state. -/
theorem theo_global_three_bcdlk {n k T : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ εhat : ℝ}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hbot : ∀ i t, hCoord i t ≠ ⊥)
    (hθ : 0 < θ) (hε : 0 < εhat) (hkn : k ≤ n)
    {x₀ xbar : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ feasibleSet u)
    (hx₀_top : sepFun hCoord x₀ ≠ ⊤) (hxbar_top : sepFun hCoord xbar ≠ ⊤)
    (hT : max 1 (Nat.ceil
      (2 * ((objectiveFun f hCoord g x₀).toReal - (objectiveFun f hCoord g xbar).toReal) /
        (θ * εhat))) ≤ T)
    (sgSel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsg : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ → sgSel x ∈ concaveSuperdiff g x)
    (dSel : EuclideanSpace ℝ (Fin n) →
      {B : Finset (Fin n) // B ∈ workingSets n k} → EuclideanSpace ℝ (Fin k))
    (hMin : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
          ∀ d : EuclideanSpace ℝ (Fin k),
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) d)
    (hlb : ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
      objectiveFun f hCoord g xbar ≤ objectiveFun f hCoord g x) :
    ∃ tbar : Fin T,
      uniformExp (fun ξ : Fin T → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        ‖trajectory (blockStep dSel) x₀ ξ (tbar.val + 1) -
          trajectory (blockStep dSel) x₀ ξ tbar.val‖ ^ 2) ≤ εhat ∧
      uniformExp (fun ξp : Fin tbar.val → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
        (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
          ‖dSel (trajectory (blockStep dSel) x₀ ξp tbar.val) B‖ ^ 2) ≤ εhat := by
  have hs := bcdlk_step_spec hf hbot sgSel hsg dSel hMin
  obtain ⟨tbar, hbd₁, hbd₂⟩ := theo_global_three hθ hε hkn hbot hx₀ hx₀_top hxbar_top hT
    (blockStep dSel) hs.1 hs.2 hlb
  exact ⟨tbar, hbd₁, by simpa [norm_sq_blockStep_sub_self] using hbd₂⟩

end GlobalConvergence

section GloballyRhoEpsBounded

/-- Any `C`-Lipschitz function `z : ℝ^n → ℝ` is globally `(2 * C^2 / ε, ε)`-bounded nonconvex for
any `ε > 0` (`lemma:globallybounded`, L610–613, L1718–1726). -/
theorem isGloballyRhoEpsBounded_of_lipschitzWith {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ≥0} (hz : LipschitzWith C z)
    {ε : ℝ} (hε : 0 < ε) :
    IsGloballyRhoEpsBounded z (2 * (C : ℝ) ^ 2 / ε) ε := by
  rw [isGloballyRhoEpsBounded_def]
  refine ⟨hε.le, fun x sg hsg y ↦ ?_⟩
  have hloc : VariationalAnalysis.IsLocallyLipschitzWithAt (C : ℝ) z x :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Set.univ, Filter.univ_mem, hz.lipschitzOnWith⟩
  have hsg_le : ‖sg‖ ≤ C := by
    rw [← innerSL_apply_norm ℝ sg]
    exact hloc.norm_le_of_mem_clarkeSubdiff hsg
  have hz_le : z x - z y ≤ (C : ℝ) * ‖x - y‖ := by
    have hdist : dist (z x) (z y) ≤ (C : ℝ) * dist x y := hz.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hdist
    exact (le_abs_self _).trans hdist
  have hinner : -⟪sg, x - y⟫_ℝ ≤ (C : ℝ) * ‖x - y‖ := by
    have hcs := abs_real_inner_le_norm sg (x - y)
    exact (neg_le_abs _).trans (hcs.trans (mul_le_mul_of_nonneg_right hsg_le (norm_nonneg _)))
  have hsq : 0 ≤ ((C : ℝ) * ‖x - y‖ - ε) ^ 2 := sq_nonneg _
  have hquad : 2 * (C : ℝ) * ‖x - y‖ ≤ ((2 * (C : ℝ) ^ 2 / ε) / 2) * ‖x - y‖ ^ 2 + ε := by
    have h2 : 2 * (C : ℝ) * ‖x - y‖ ≤ (((C : ℝ) * ‖x - y‖) ^ 2 + ε ^ 2) / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have heq : (((C : ℝ) * ‖x - y‖) ^ 2 + ε ^ 2) / ε =
        ((2 * (C : ℝ) ^ 2 / ε) / 2) * ‖x - y‖ ^ 2 + ε := by
      field_simp [hε.ne']
    rwa [heq] at h2
  linarith

end GloballyRhoEpsBounded

section BlockExpectationBounds

variable {n k : ℕ}

/-- Combinatorial count: for `0 < k`, each coordinate `i : Fin n` belongs to exactly
`Nat.choose (n - 1) (k - 1)` working sets in `workingSets n k`. -/
theorem card_filter_mem_workingSets (hk : 0 < k) (i : Fin n) :
    ((workingSets n k).filter (fun B ↦ i ∈ B)).card = Nat.choose (n - 1) (k - 1) := by
  classical
  have herase : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
    simp [Finset.card_erase_of_mem]
  rw [workingSets_def, ← herase, ← Finset.card_powersetCard (k - 1) (Finset.univ.erase i)]
  refine Finset.card_bij (fun B _ ↦ B.erase i) (fun B hB ↦ ?_) (fun B₁ h₁ B₂ h₂ heq ↦ ?_)
    (fun S hS ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hB ⊢
    exact ⟨Finset.subset_erase.2 ⟨Finset.subset_univ _, Finset.notMem_erase i B⟩,
      by rw [Finset.card_erase_of_mem hB.2, hB.1]⟩
  · simp only [Finset.mem_filter] at h₁ h₂
    rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, heq]
  · simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and] at hS ⊢
    have hiS : i ∉ S := fun hi ↦ (Finset.mem_erase.1 (hS.1 hi)).1 rfl
    refine ⟨insert i S, ⟨?_, Finset.mem_insert_self i S⟩, Finset.erase_insert hiS⟩
    rw [Finset.card_insert_of_notMem hiS, hS.2]
    omega

/-- Binomial ratio identity: for `0 < k ≤ n`,
`(Nat.choose (n - 1) (k - 1) : ℝ) / (Nat.choose n k : ℝ) = (k : ℝ) / (n : ℝ)`. -/
theorem choose_pred_div_choose (hk : 0 < k) (hkn : k ≤ n) :
    (Nat.choose (n - 1) (k - 1) : ℝ) / (Nat.choose n k : ℝ) = (k : ℝ) / (n : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hmul : n * Nat.choose (n - 1) (k - 1) = Nat.choose n k * k := by
    simpa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] using
      Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  have hmul_r : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) =
      (Nat.choose n k : ℝ) * (k : ℝ) := by
    exact_mod_cast hmul
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.choose_pos hkn).ne') (Nat.cast_ne_zero.2 hn.ne')]
  linarith

/-- Block expectation identity (`lemma:bound:4` (i), L635, L1734):
`C_n^k⁻¹ ∑ B, ⟪x_B, d_B⟫ = (k / n) * ⟪x, d⟫`. -/
theorem lemma_bound4_i (hkn : k ≤ n) (x d : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      ⟪blockRestrVec B.1 (mem_workingSets_iff.1 B.2) x,
        blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d⟫_ℝ =
      ((k : ℝ) / n) * ⟪x, d⟫_ℝ := by
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.choose_zero_right, Nat.cast_zero, zero_div, zero_mul, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    have hr : ∀ y : EuclideanSpace ℝ (Fin n),
        blockRestrVec B.1 (mem_workingSets_iff.1 B.2) y = 0 := fun _ ↦ by
      ext i; exact Fin.elim0 i
    simp [hr]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hstep : ∑ B ∈ (workingSets n k).attach,
        ⟪blockRestrVec B.1 (mem_workingSets_iff.1 B.2) x,
          blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d⟫_ℝ =
        ∑ B ∈ workingSets n k,
          ∑ i : Fin n, if i ∈ B then d.ofLp i * x.ofLp i else 0 := by
      have hterm : ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
          ⟪blockRestrVec B.1 (mem_workingSets_iff.1 B.2) x,
            blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d⟫_ℝ =
          ∑ i : Fin n, if i ∈ B.1 then d.ofLp i * x.ofLp i else 0 := by
        intro B
        rw [← inner_blockLiftVec_right B.1 (mem_workingSets_iff.1 B.2) x _]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          blockLiftVec_blockRestrVec_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      simp_rw [hterm]
      exact Finset.sum_attach (workingSets n k) fun B ↦
        ∑ i : Fin n, if i ∈ B then d.ofLp i * x.ofLp i else 0
    rw [hstep, Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        (∑ B ∈ workingSets n k, if i ∈ B then d.ofLp i * x.ofLp i else 0) =
        (Nat.choose (n - 1) (k - 1) : ℝ) * (d.ofLp i * x.ofLp i) := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_filter_mem_workingSets hk_pos i]
    simp_rw [hcoord, ← Finset.mul_sum]
    have hratio := choose_pred_div_choose hk_pos hkn
    rw [div_eq_inv_mul] at hratio
    rw [← mul_assoc, hratio]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- Block expectation identity (`lemma:bound:4` (ii), L637, L1738–1739):
`C_n^k⁻¹ ∑ B, ⟪U_B x_B, d⟫ = (k / n) * ⟪x, d⟫`. -/
theorem lemma_bound4_ii (hkn : k ≤ n) (x d : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      ⟪blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) x), d⟫_ℝ =
      ((k : ℝ) / n) * ⟪x, d⟫_ℝ := by
  simp_rw [inner_blockLiftVec_left]
  exact lemma_bound4_i hkn x d

/-- Block expectation norm identity (`lemma:bound:4` (iii), L639, L1743–1751):
`C_n^k⁻¹ ∑ B, ‖x + U_B d_B‖^2 = (1 - k / n) * ‖x‖^2 + (k / n) * ‖x + d‖^2`. -/
theorem lemma_bound4_iii (hkn : k ≤ n) (x d : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      ‖x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)‖ ^ 2 =
      (1 - (k : ℝ) / n) * ‖x‖ ^ 2 + ((k : ℝ) / n) * ‖x + d‖ ^ 2 := by
  have hcnk_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hsplit : ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
      ‖x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * ⟪blockRestrVec B.1 (mem_workingSets_iff.1 B.2) x,
        blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d⟫_ℝ +
        ⟪blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d,
          blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d⟫_ℝ := by
    intro B
    rw [norm_add_sq_real, inner_blockLiftVec_right, norm_sq_blockLiftVec,
      real_inner_self_eq_norm_sq]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_attach, card_workingSets, nsmul_eq_mul, mul_add]
  have hconst : (Nat.choose n k : ℝ)⁻¹ * ((Nat.choose n k : ℝ) * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by
    field_simp [hcnk_pos.ne']
  have hi₁ := lemma_bound4_i hkn x d
  have hi₂ := lemma_bound4_i hkn d d
  rw [real_inner_self_eq_norm_sq] at hi₂
  have hcross : (Nat.choose n k : ℝ)⁻¹ *
      (2 * ∑ B ∈ (workingSets n k).attach,
        ⟪blockRestrVec B.1 (mem_workingSets_iff.1 B.2) x,
          blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d⟫_ℝ) =
      2 * (((k : ℝ) / n) * ⟪x, d⟫_ℝ) := by
    rw [← mul_assoc, mul_comm (Nat.choose n k : ℝ)⁻¹ 2, mul_assoc, hi₁]
  rw [hconst, hcross, hi₂, norm_add_sq_real]
  ring

/-- Sharp smooth block expectation bound (`lemma:bound:4` (iv), Appendix B L1758), valid for all
`θ : ℝ` under `HasGlobalLipGrad f Q`. -/
theorem lemma_bound4_iv_sharp {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hf : HasGlobalLipGrad f Q) (hkn : k ≤ n)
    (θ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      f (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) ≤
      f x + ⟪((k : ℝ) / n) • d, gradient f x⟫_ℝ +
        (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
          ((1 / 2 : ℝ) * quadForm (blockProjMatrix Q θ B.1 (mem_workingSets_iff.1 B.2))
            (blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
              (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d))) -
        (θ / 2 : ℝ) * ((Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
          ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2) := by
  have hcnk_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hpw : ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
      f (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) ≤
      f x + ⟪blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d), gradient f x⟫_ℝ +
        ((1 / 2 : ℝ) * quadForm (blockProjMatrix Q θ B.1 (mem_workingSets_iff.1 B.2))
          (blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
            (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) -
          (θ / 2 : ℝ) * ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2) := by
    intro B
    have hB := mem_workingSets_iff.1 B.2
    set dB := blockRestrVec B.1 hB d
    set rB := blockLiftVec B.1 hB dB
    have hlip := (hasGlobalLipGrad_def f Q).1 hf x (x + rB)
    have hq := quadForm_blockProjMatrix Q θ B.1 hB rB
    rw [blockRestrVec_blockLiftVec, norm_sq_blockLiftVec, quadForm_blockSubmatrix] at hq
    rw [add_sub_cancel_left, real_inner_comm] at hlip
    linarith
  have hsum := Finset.sum_le_sum fun B (_ : B ∈ (workingSets n k).attach) ↦ hpw B
  have havg := mul_le_mul_of_nonneg_left hsum (inv_pos.2 hcnk_pos).le
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_attach, card_workingSets, nsmul_eq_mul, mul_add, mul_sub] at havg
  have hconst : (Nat.choose n k : ℝ)⁻¹ * ((Nat.choose n k : ℝ) * f x) = f x := by
    field_simp [hcnk_pos.ne']
  have hii := lemma_bound4_ii hkn d (gradient f x)
  rw [← real_inner_smul_left] at hii
  have htheta : (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      (θ / 2 : ℝ) * ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2 =
      (θ / 2 : ℝ) * ((Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
        ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2) := by
    rw [← Finset.mul_sum]; ring
  rw [hconst, hii, htheta] at havg
  linarith

/-- Literal smooth block expectation bound (`lemma:bound:4` (iv), main text L641) with the extra
`1 / 2` factor in the subtracted `θ` term, valid for `0 ≤ θ` under `HasGlobalLipGrad f Q`. -/
theorem lemma_bound4_iv_literal {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hf : HasGlobalLipGrad f Q) (hkn : k ≤ n)
    {θ : ℝ} (hθ : 0 ≤ θ) (x d : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      f (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) ≤
      f x + ⟪((k : ℝ) / n) • d, gradient f x⟫_ℝ +
        (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
          ((1 / 2 : ℝ) * quadForm (blockProjMatrix Q θ B.1 (mem_workingSets_iff.1 B.2))
            (blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
              (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d))) -
        (θ / 2 : ℝ) * ((Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
          (1 / 2 : ℝ) * ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2) := by
  have hsharp := lemma_bound4_iv_sharp hf hkn θ x d
  have hle : ∑ B ∈ (workingSets n k).attach,
      (1 / 2 : ℝ) * ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2 ≤
      ∑ B ∈ (workingSets n k).attach,
        ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2 :=
    Finset.sum_le_sum fun B _ ↦ by
      nlinarith [sq_nonneg ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖]
  have hinv_le : (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
        (1 / 2 : ℝ) * ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2 ≤
      (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
        ‖blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (Nat.cast_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hinv_le (by linarith : 0 ≤ θ / 2)
  linarith

private lemma ereal_coe_mul_add {c : ℝ} (hc : 0 ≤ c) {a b : EReal}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (c : EReal) * (a + b) = (c : EReal) * a + (c : EReal) * b := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · induction a with
    | bot => exact absurd rfl ha
    | top =>
      induction b with
      | bot => exact absurd rfl hb
      | top => simp [EReal.coe_mul_top_of_pos hc_pos]
      | coe r =>
        rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc_pos, ← EReal.coe_mul,
          EReal.top_add_coe]
    | coe r =>
      induction b with
      | bot => exact absurd rfl hb
      | top =>
        rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hc_pos, ← EReal.coe_mul,
          EReal.coe_add_top]
      | coe s => simp [← EReal.coe_add, ← EReal.coe_mul, mul_add]

private lemma ereal_coe_mul_sum {ι : Type*} {s : Finset ι} {c : ℝ} (hc : 0 ≤ c)
    {φ : ι → EReal} (hbot : ∀ i ∈ s, φ i ≠ ⊥) :
    (c : EReal) * ∑ i ∈ s, φ i = ∑ i ∈ s, (c : EReal) * φ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hbot_t : ∀ i ∈ t, φ i ≠ ⊥ := fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hsum_bot : ∑ i ∈ t, φ i ≠ ⊥ := Finset.sum_induction φ (· ≠ ⊥)
      (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) hbot_t
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ereal_coe_mul_add hc (hbot a (Finset.mem_insert_self a t)) hsum_bot, ih hbot_t]

private lemma ereal_nsmul_eq_coe_mul (m : ℕ) (z : EReal) :
    m • z = ((m : ℝ) : EReal) * z := by
  induction z with
  | bot =>
    cases m with
    | zero => simp
    | succ m =>
      have hm : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos m)
      rw [succ_nsmul]
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos m)
        rw [succ_nsmul, ih hm', EReal.coe_mul_bot_of_pos hm', EReal.bot_add,
          EReal.coe_mul_bot_of_pos (by positivity : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ))]
  | top =>
    cases m with
    | zero => simp
    | succ m =>
      have hm : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos m)
      rw [succ_nsmul]
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos m)
        rw [succ_nsmul, ih hm', EReal.coe_mul_top_of_pos hm', EReal.top_add_of_ne_bot (by simp),
          EReal.coe_mul_top_of_pos (by positivity : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ))]
  | coe r =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, ih, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul]
      congr 1; push_cast; ring

private lemma ereal_coe_mul_ne_bot (m : ℕ) {z : EReal} (hz : z ≠ ⊥) :
    ((m : ℝ) : EReal) * z ≠ ⊥ := by
  induction z with
  | bot => exact absurd rfl hz
  | top =>
    cases m with
    | zero => simp
    | succ m =>
      rw [EReal.coe_mul_top_of_pos (Nat.cast_pos.2 (Nat.succ_pos m))]
      exact top_ne_bot
  | coe r =>
    rw [← EReal.coe_mul]
    exact EReal.coe_ne_bot _

/-- Exact `EReal` separable expectation identity (`lemma:bound:4` (v), L643, L1766–1770), valid
for `0 < k ≤ n` whenever all coordinate regularizers `hCoord i t` avoid `⊥`. -/
theorem lemma_bound4_v_ereal {hCoord : Fin n → ℝ → EReal}
    (hbot : ∀ i t, hCoord i t ≠ ⊥) (hk : 0 < k) (hkn : k ≤ n)
    (x d : EuclideanSpace ℝ (Fin n)) :
    (((Nat.choose n k : ℝ)⁻¹ : ℝ) : EReal) * ∑ B ∈ (workingSets n k).attach,
      sepFun hCoord (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) =
      (((k : ℝ) / n : ℝ) : EReal) * sepFun hCoord (x + d) +
        ((1 - (k : ℝ) / n : ℝ) : EReal) * sepFun hCoord x := by
  classical
  have hcnk_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hinv_nn : (0 : ℝ) ≤ (Nat.choose n k : ℝ)⁻¹ := (inv_pos.2 hcnk_pos).le
  have hsep_B : ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
      sepFun hCoord (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) =
      ∑ i : Fin n,
        if i ∈ B.1 then hCoord i ((x + d).ofLp i) else hCoord i (x.ofLp i) := by
    intro B
    rw [sepFun_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.add_apply, blockLiftVec_blockRestrVec_apply]
    split_ifs <;> simp
  simp_rw [hsep_B]
  rw [Finset.sum_attach (workingSets n k) (fun B ↦
    ∑ i : Fin n, if i ∈ B then hCoord i ((x + d).ofLp i) else hCoord i (x.ofLp i)),
    Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ B ∈ workingSets n k,
        if i ∈ B then hCoord i ((x + d).ofLp i) else hCoord i (x.ofLp i)) =
      ((Nat.choose (n - 1) (k - 1) : ℝ) : EReal) * hCoord i ((x + d).ofLp i) +
        (((Nat.choose n k - Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) : EReal) *
          hCoord i (x.ofLp i) := by
    intro i
    have hsum_ite : (∑ B ∈ workingSets n k,
        if i ∈ B then hCoord i ((x + d).ofLp i) else hCoord i (x.ofLp i)) =
        ∑ B ∈ (workingSets n k).filter (fun B ↦ i ∈ B), hCoord i ((x + d).ofLp i) +
        ∑ B ∈ (workingSets n k).filter (fun B ↦ i ∉ B), hCoord i (x.ofLp i) := by
      rw [← Finset.sum_filter_add_sum_filter_not (workingSets n k) (fun B ↦ i ∈ B)]
      congr 1
      · refine Finset.sum_congr rfl fun B hB ↦ ite_eq_left (Finset.mem_filter.1 hB).2
      · refine Finset.sum_congr rfl fun B hB ↦ ite_eq_right (Finset.mem_filter.1 hB).2
    have hc₁ : ((workingSets n k).filter (fun B ↦ i ∈ B)).card = Nat.choose (n - 1) (k - 1) :=
      card_filter_mem_workingSets hk i
    have hc₂ : ((workingSets n k).filter (fun B ↦ i ∉ B)).card =
        Nat.choose n k - Nat.choose (n - 1) (k - 1) := by
      have htot :=
        Finset.card_filter_add_card_filter_not (fun B ↦ i ∈ B) (s := workingSets n k)
      rw [hc₁, card_workingSets] at htot
      omega
    rw [hsum_ite, Finset.sum_const, Finset.sum_const, hc₁, hc₂,
      ereal_nsmul_eq_coe_mul, ereal_nsmul_eq_coe_mul]
  simp_rw [hcoord]
  have hsum_bot : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ((Nat.choose (n - 1) (k - 1) : ℝ) : EReal) * hCoord i ((x + d).ofLp i) +
        (((Nat.choose n k - Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) : EReal) *
          hCoord i (x.ofLp i) ≠ ⊥ := fun i _ ↦
    EReal.add_ne_bot_iff.2
      ⟨ereal_coe_mul_ne_bot _ (hbot i _), ereal_coe_mul_ne_bot _ (hbot i _)⟩
  rw [ereal_coe_mul_sum hinv_nn hsum_bot]
  have hle_cnk : Nat.choose (n - 1) (k - 1) ≤ Nat.choose n k := by
    have h1 := Finset.card_le_card
      (Finset.filter_subset (fun B ↦ (⟨0, lt_of_lt_of_le hk hkn⟩ : Fin n) ∈ B) (workingSets n k))
    rwa [card_filter_mem_workingSets hk _, card_workingSets] at h1
  have hratio₁ : (Nat.choose n k : ℝ)⁻¹ * (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) / n := by
    rw [← div_eq_inv_mul, choose_pred_div_choose hk hkn]
  have hratio₂ : (Nat.choose n k : ℝ)⁻¹ *
      ((Nat.choose n k - Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) = 1 - (k : ℝ) / n := by
    rw [Nat.cast_sub hle_cnk, mul_sub, inv_mul_cancel₀ hcnk_pos.ne', ← div_eq_inv_mul,
      choose_pred_div_choose hk hkn]
  have hterm_eq : ∀ i : Fin n,
      (((Nat.choose n k : ℝ)⁻¹ : ℝ) : EReal) *
        (((Nat.choose (n - 1) (k - 1) : ℝ) : EReal) * hCoord i ((x + d).ofLp i) +
          (((Nat.choose n k - Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) : EReal) *
            hCoord i (x.ofLp i)) =
        (((k : ℝ) / n : ℝ) : EReal) * hCoord i ((x + d).ofLp i) +
          ((1 - (k : ℝ) / n : ℝ) : EReal) * hCoord i (x.ofLp i) := by
    intro i
    rw [ereal_coe_mul_add hinv_nn (ereal_coe_mul_ne_bot _ (hbot i _))
        (ereal_coe_mul_ne_bot _ (hbot i _)),
      ← mul_assoc, ← EReal.coe_mul, hratio₁,
      ← mul_assoc, ← EReal.coe_mul, hratio₂]
  simp_rw [hterm_eq, Finset.sum_add_distrib]
  have h1kn_nn : (0 : ℝ) ≤ 1 - (k : ℝ) / n := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.2 (lt_of_lt_of_le hk hkn))]
    exact Nat.cast_le.2 hkn
  rw [← ereal_coe_mul_sum (by positivity) (fun i _ ↦ hbot i ((x + d).ofLp i)),
    ← ereal_coe_mul_sum h1kn_nn (fun i _ ↦ hbot i (x.ofLp i)), sepFun_def, sepFun_def]

/-- Real-valued separable expectation identity (`lemma:bound:4` (v), Appendix B L1769), when
both `x` and `x + d` lie in the effective domain of `sepFun hCoord`. -/
theorem lemma_bound4_v_real {hCoord : Fin n → ℝ → EReal}
    (hbot : ∀ i t, hCoord i t ≠ ⊥) (hkn : k ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx_top : sepFun hCoord x ≠ ⊤)
    {d : EuclideanSpace ℝ (Fin n)} (hxd_top : sepFun hCoord (x + d) ≠ ⊤) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      (sepFun hCoord (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d))).toReal =
      (1 - (k : ℝ) / n) * (sepFun hCoord x).toReal +
        ((k : ℝ) / n) * (sepFun hCoord (x + d)).toReal := by
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.choose_zero_right, Nat.cast_zero, zero_div, sub_zero, zero_mul, add_zero]
    have h0 : ∀ B : {B : Finset (Fin n) // B ∈ workingSets n 0},
        blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d = 0 := fun _ ↦ by
      ext i; exact Fin.elim0 i
    simp [h0]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hcoord_x : ∀ i : Fin n, hCoord i (x.ofLp i) ≠ ⊤ := (sepFun_ne_top_iff hbot).1 hx_top
    have hcoord_xd : ∀ i : Fin n, hCoord i ((x + d).ofLp i) ≠ ⊤ :=
      (sepFun_ne_top_iff hbot).1 hxd_top
    have hB_top : ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
        sepFun hCoord (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
          (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) ≠ ⊤ := by
      intro B
      rw [sepFun_ne_top_iff hbot]
      intro i
      simp only [PiLp.add_apply, blockLiftVec_blockRestrVec_apply]
      split_ifs
      · exact hcoord_xd i
      · simpa only [add_zero] using hcoord_x i
    have heq := congrArg EReal.toReal (lemma_bound4_v_ereal hbot hk_pos hkn x d)
    have hsum_coe : (∑ B ∈ (workingSets n k).attach,
        sepFun hCoord (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
          (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d))) =
        ((∑ B ∈ (workingSets n k).attach,
          (sepFun hCoord (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
            (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d))).toReal : ℝ) : EReal) := by
      classical
      have hcoe_sum : ∀ (s : Finset {B : Finset (Fin n) // B ∈ workingSets n k})
          (φ : {B : Finset (Fin n) // B ∈ workingSets n k} → ℝ),
          ∑ B ∈ s, (φ B : EReal) = ((∑ B ∈ s, φ B : ℝ) : EReal) := by
        intro s φ
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp [Finset.sum_insert ha, ih, EReal.coe_add]
      rw [← hcoe_sum]
      refine Finset.sum_congr rfl fun B _ ↦
        (EReal.coe_toReal (hB_top B) (sepFun_ne_bot hbot _)).symm
    have hlhs : ((((Nat.choose n k : ℝ)⁻¹ : ℝ) : EReal) * ∑ B ∈ (workingSets n k).attach,
        sepFun hCoord (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
          (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d))).toReal =
        (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
          (sepFun hCoord (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
            (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d))).toReal := by
      rw [hsum_coe, ← EReal.coe_mul, EReal.toReal_coe]
    have hrhs : ((((k : ℝ) / n : ℝ) : EReal) * sepFun hCoord (x + d) +
        ((1 - (k : ℝ) / n : ℝ) : EReal) * sepFun hCoord x).toReal =
        (1 - (k : ℝ) / n) * (sepFun hCoord x).toReal +
          ((k : ℝ) / n) * (sepFun hCoord (x + d)).toReal := by
      rw [← EReal.coe_toReal hxd_top (sepFun_ne_bot hbot _),
        ← EReal.coe_toReal hx_top (sepFun_ne_bot hbot _),
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe,
        EReal.toReal_coe, EReal.toReal_coe, add_comm]
    linarith

/-- Concave supergradient expectation bound (`lemma:bound:4` (vi), L645, L1774–1779): for any
`sg ∈ concaveSuperdiff g x`,
`C_n^k⁻¹ ∑ B, g (x + U_B d_B) ≤ g x + (k / n) * ⟪d, sg⟫`. -/
theorem lemma_bound4_vi {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x sg : EuclideanSpace ℝ (Fin n)} (hkn : k ≤ n) (hsg : sg ∈ concaveSuperdiff g x)
    (d : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      g (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) ≤
      g x + ((k : ℝ) / n) * ⟪d, sg⟫_ℝ := by
  have hcnk_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hpw : ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
      g (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) ≤
      g x + ⟪blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d), sg⟫_ℝ := fun B ↦ by
    have hconc := mem_concaveSuperdiff_iff.1 hsg
      (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d))
    simpa [add_sub_cancel_left, real_inner_comm] using hconc
  have hsum := Finset.sum_le_sum fun B (_ : B ∈ (workingSets n k).attach) ↦ hpw B
  have havg := mul_le_mul_of_nonneg_left hsum (inv_pos.2 hcnk_pos).le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, card_workingSets,
    nsmul_eq_mul, mul_add] at havg
  have hconst : (Nat.choose n k : ℝ)⁻¹ * ((Nat.choose n k : ℝ) * g x) = g x := by
    field_simp [hcnk_pos.ne']
  rw [hconst, lemma_bound4_ii hkn d sg] at havg
  exact havg

/-- For a concave function `g : ℝ^n → ℝ`, `concaveSuperdiff g x` coincides with the set of vectors
whose Riesz dual belongs to the Clarke subdifferential `VariationalAnalysis.clarkeSubdiff g x`. -/
theorem concaveSuperdiff_eq_clarkeSubdiff_of_concaveOn
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    (x : EuclideanSpace ℝ (Fin n)) :
    concaveSuperdiff g x = {sg | innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff g x} := by
  have hneg_cont : ContinuousAt (-g) x :=
    (hg.neg.continuousOn isOpen_univ).continuousAt (IsOpen.mem_nhds isOpen_univ trivial)
  have h1 : ∀ sg : EuclideanSpace ℝ (Fin n),
      innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff g x ↔
        -(innerSL ℝ sg) ∈ VariationalAnalysis.clarkeSubdiff (-g) x := fun sg ↦ by
    rw [VariationalAnalysis.clarkeSubdiff_neg, Set.mem_neg, neg_neg]
  ext sg
  simp only [Set.mem_ofPred_eq]
  rw [mem_concaveSuperdiff_iff, h1,
    VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hg.neg hneg_cont,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (VariationalAnalysis.evalPairing (EuclideanSpace ℝ (Fin n)))
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  simp only [EReal.toReal_coe, VariationalAnalysis.evalPairing_apply, neg_apply,
    innerSL_apply_apply, Pi.neg_apply]
  exact ⟨fun h y _ ↦ by linarith [h y], fun h y ↦ by linarith [h y (EReal.coe_ne_top _)]⟩

/-- Every finite-dimensional concave function `g : ℝ^n → ℝ` has a nonempty superdifferential
`concaveSuperdiff g x` at every point `x`. -/
theorem nonempty_concaveSuperdiff_of_concaveOn
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    (x : EuclideanSpace ℝ (Fin n)) :
    (concaveSuperdiff g x).Nonempty := by
  rw [concaveSuperdiff_eq_clarkeSubdiff_of_concaveOn hg x]
  have hloc : VariationalAnalysis.IsLocallyLipschitzAt g x :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg.locallyLipschitz x
  obtain ⟨ξ, hξ⟩ := hloc.nonempty_clarkeSubdiff
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ, ?_⟩
  have hdual : innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ) = ξ := by
    ext y
    rw [innerSL_apply_apply]
    exact InnerProductSpace.toDual_symm_apply
  rwa [Set.mem_ofPred_eq, hdual]

/-- Global `(ρ, ε)`-bounded concave expectation bound (`lemma:bound:4` (vii), L647, L1781–1786):
`C_n^k⁻¹ ∑ B, g (x + U_B d_B) ≤ g x + (k / n) * (g (x + d) - g x + (ρ / 2) * ‖d‖^2 + ε)`. -/
theorem lemma_bound4_vii {g : EuclideanSpace ℝ (Fin n) → ℝ} {ρ ε : ℝ}
    (hg_conc : ConcaveOn ℝ Set.univ g) (hg_bd : IsGloballyRhoEpsBounded g ρ ε)
    (hkn : k ≤ n) (x d : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
      g (x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2)
        (blockRestrVec B.1 (mem_workingSets_iff.1 B.2) d)) ≤
      g x + ((k : ℝ) / n) * (g (x + d) - g x + (ρ / 2) * ‖d‖ ^ 2 + ε) := by
  obtain ⟨sg, hsg⟩ := nonempty_concaveSuperdiff_of_concaveOn hg_conc x
  have hsg_clarke : innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff g x := by
    rwa [concaveSuperdiff_eq_clarkeSubdiff_of_concaveOn hg_conc x] at hsg
  have hvi := lemma_bound4_vi hkn hsg d
  have hbd := (isGloballyRhoEpsBounded_def g ρ ε).1 hg_bd |>.2 x sg hsg_clarke (x + d)
  rw [show x - (x + d) = -d by abel, inner_neg_right, real_inner_comm, norm_neg] at hbd
  have hinner : ⟪d, sg⟫_ℝ ≤ g (x + d) - g x + (ρ / 2) * ‖d‖ ^ 2 + ε := by linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (k : ℝ) / n)
  linarith

end BlockExpectationBounds

end Papers.arxiv_2412_05918
