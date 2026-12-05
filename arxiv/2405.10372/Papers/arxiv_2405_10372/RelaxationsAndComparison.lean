module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianglin Lan, "Efficient model predictive
   control for nonlinear systems modelled by deep neural networks", arXiv:2405.10372 (v1),
   https://arxiv.org/abs/2405.10372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10372.TrackingMPC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MIP Reformulation, Triangle Linear Relaxations, and Solution Quality Comparison

Formalizes Section 4 (`sections/method.tex`) of `arXiv:2405.10372v1`:
- Exact mixed integer programming (MIP) encoding of ReLU neurons (`\eqref{eq:binary var}`,
  `\eqref{MIP relaxation}`) and exact equivalence of `\eqref{OP:MIP mpc}` with the original
  nonlinear MPC problem `\eqref{OP:origin mpc}`.
- Triangle linear relaxation (LR) of ReLU neurons (`\eqref{LR relaxation}`, `\eqref{OP:LR mpc}`),
  outer-approximation soundness (`relu(ẑ) ∈ LR`), and lower-bound property `V_LR^* ≤ V_MIP^*`.
- Enhanced linear relaxation (eLR) cost function `J_t` (`\eqref{eq:new cost function}`,
  `\eqref{OP:enhanced LR mpc}`), proving `J_t ≥ V_t` and exact steady-state tracking when
  `J_t^* = 0`.
- Solution quality comparison (`Proposition \ref{proposition:comparison}`,
  `S_LR ≤ S_eLR ≤ S_MIP = S_origin`) and stable-neuron pruning (`sections/method.tex`,
  lines 96–98).

## Main declarations

- `Papers.«arxiv-2405.10372».IsMIPNeuronFeasible`,
  `Papers.«arxiv-2405.10372».exists_mipNeuron_iff_relu`: exactness of MIP ReLU constraints.
- `Papers.«arxiv-2405.10372».NNDynamicSystem.mipMPC_feasible_iff_originMPC_feasible`: exact
  equivalence of `\eqref{OP:MIP mpc}` and `\eqref{OP:origin mpc}`.
- `Papers.«arxiv-2405.10372».IsLRNeuronFeasible`, `Papers.«arxiv-2405.10372».relu_mem_lrNeuron`:
  outer-approximation soundness of the triangle ReLU relaxation.
- `Papers.«arxiv-2405.10372».NNDynamicSystem.originMPC_feasible_imp_lrMPC_feasible`,
  `Papers.«arxiv-2405.10372».NNDynamicSystem.lrMPC_cost_le_mipMPC_cost`: relaxation hierarchy.
- `Papers.«arxiv-2405.10372».NNDynamicSystem.enhancedMPCCost`,
  `Papers.«arxiv-2405.10372».NNDynamicSystem.zero_enhancedMPCCost_imp_steadyState`: eLR objective
  properties.
- `Papers.«arxiv-2405.10372».NNDynamicSystem.mip_dominates_true_feasible_policy`,
  `Papers.«arxiv-2405.10372».NNDynamicSystem.elr_dominates_lr_under_gap_bound`: solution quality
  comparison (`Proposition \ref{proposition:comparison}`).
- `Papers.«arxiv-2405.10372».inactive_neuron_fixed_zero`,
  `Papers.«arxiv-2405.10372».active_neuron_fixed_id`: stable-neuron pruning equivalence.

## Source correspondence

- `sections/method.tex`, `\eqref{eq:binary var}`–`Proposition \ref{proposition:comparison}`
  (`arXiv:2405.10372v1`).
-/

public section

namespace Papers.arxiv_2405_10372

open NeuralNetwork

/-! ### MIP ReLU Encoding (`\eqref{eq:binary var}`, `\eqref{MIP relaxation}`) -/

/-- Mixed-integer linear constraints `\eqref{MIP relaxation}` for a single ReLU neuron
`z = relu(ẑ)` with pre-activation bounds `l̂ ≤ ẑ ≤ û` and binary indicator `δ ∈ {false, true}`:
`z ≥ 0`, `z ≥ ẑ`, `z ≤ ẑ - l̂ (1 - δ)`, `z ≤ û δ`. -/
def IsMIPNeuronFeasible (lHat uHat zHat z : ℝ) (δ : Bool) : Prop :=
  0 ≤ z ∧
  zHat ≤ z ∧
  z ≤ zHat - lHat * (1 - if δ then (1 : ℝ) else 0) ∧
  z ≤ uHat * (if δ then (1 : ℝ) else 0)

lemma isMIPNeuronFeasible_def (lHat uHat zHat z : ℝ) (δ : Bool) :
    IsMIPNeuronFeasible lHat uHat zHat z δ =
      (0 ≤ z ∧ zHat ≤ z ∧ z ≤ zHat - lHat * (1 - if δ then (1 : ℝ) else 0) ∧
        z ≤ uHat * (if δ then (1 : ℝ) else 0)) := by
  dsimp [IsMIPNeuronFeasible]

/-- Equivalence between the MIP linear inequalities `\eqref{MIP relaxation}` and the binary
active/inactive case split `\eqref{eq:binary var}` whenever `l̂ ≤ ẑ ≤ û`. -/
theorem mipNeuron_iff_caseSplit {lHat uHat zHat z : ℝ} (hl : lHat ≤ zHat) (hu : zHat ≤ uHat)
    (δ : Bool) :
    IsMIPNeuronFeasible lHat uHat zHat z δ ↔
      (δ = true → z = zHat ∧ 0 ≤ zHat) ∧ (δ = false → z = 0 ∧ zHat ≤ 0) := by
  dsimp [IsMIPNeuronFeasible]
  cases δ
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one, mul_zero,
      false_implies, true_implies, true_and]
    constructor
    · rintro ⟨hz0, hzz, hzl, hzu⟩
      have hz_eq : z = 0 := le_antisymm hzu hz0
      subst hz_eq
      exact ⟨rfl, hzz⟩
    · rintro ⟨rfl, hle⟩
      exact ⟨le_rfl, hle, by linarith, le_rfl⟩
  · simp only [↓reduceIte, sub_self, mul_zero, sub_zero, mul_one,
      true_implies, Bool.true_eq_false, false_implies, and_true]
    constructor
    · rintro ⟨hz0, hzz, hzl, hzu⟩
      have hz_eq : z = zHat := le_antisymm hzl hzz
      subst hz_eq
      exact ⟨rfl, hz0⟩
    · rintro ⟨rfl, hge⟩
      exact ⟨hge, le_rfl, le_rfl, hu⟩

/-- Existential MIP feasibility `(∃ δ : Bool, IsMIPNeuronFeasible l̂ û ẑ z δ)` is equivalent
to exact ReLU evaluation `z = relu(ẑ)` whenever `l̂ ≤ ẑ ≤ û`. -/
theorem exists_mipNeuron_iff_relu {lHat uHat zHat z : ℝ} (hl : lHat ≤ zHat) (hu : zHat ≤ uHat) :
    (∃ δ : Bool, IsMIPNeuronFeasible lHat uHat zHat z δ) ↔ z = relu zHat := by
  constructor
  · rintro ⟨δ, hδ⟩
    rw [mipNeuron_iff_caseSplit hl hu δ] at hδ
    cases δ
    · rcases hδ.2 rfl with ⟨rfl, hle⟩
      exact (relu_eq_zero_of_nonpos hle).symm
    · rcases hδ.1 rfl with ⟨rfl, hge⟩
      exact (relu_eq_self_of_nonneg hge).symm
  · rintro rfl
    rcases le_total 0 zHat with hge | hle
    · refine ⟨true, (mipNeuron_iff_caseSplit hl hu true).mpr ?_⟩
      simp [relu_eq_self_of_nonneg hge, hge]
    · refine ⟨false, (mipNeuron_iff_caseSplit hl hu false).mpr ?_⟩
      simp [relu_eq_zero_of_nonpos hle, hle]

/-- Layer-by-layer MIP network trace `\eqref{MIP relaxation}` along an `ANNChain` with propagated
interval bounds `[l₀, u₀]`. -/
def chainMIPTrace : {dIn dOut : ℕ} → ANNChain dIn dOut →
    (Fin dIn → ℝ) → (Fin dIn → ℝ) → (Fin dIn → ℝ) → (Fin dOut → ℝ) → Prop
  | _, _, ANNChain.single L, _, _, z₀, y => y = L.eval z₀
  | _, _, ANNChain.cons head tail, l₀, u₀, z₀, y =>
    let pre := affineLayerIABounds head l₀ u₀
    ∃ z₁, (∀ j, ∃ δ : Bool, IsMIPNeuronFeasible (pre.1 j) (pre.2 j) (head.eval z₀ j) (z₁ j) δ) ∧
      chainMIPTrace tail (multidimAct relu pre.1) (multidimAct relu pre.2) z₁ y

@[simp, grind =]
lemma chainMIPTrace_single {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (l₀ u₀ z₀ : Fin dIn → ℝ) (y : Fin dOut → ℝ) :
    chainMIPTrace (ANNChain.single L) l₀ u₀ z₀ y ↔ y = L.eval z₀ := by
  dsimp [chainMIPTrace]; exact Iff.rfl

@[simp, grind =]
lemma chainMIPTrace_cons {dIn dMid dOut : ℕ} (head : AffineLayer dIn dMid)
    (tail : ANNChain dMid dOut) (l₀ u₀ z₀ : Fin dIn → ℝ) (y : Fin dOut → ℝ) :
    chainMIPTrace (ANNChain.cons head tail) l₀ u₀ z₀ y ↔
      let pre := affineLayerIABounds head l₀ u₀
      ∃ z₁,
        (∀ j, ∃ δ : Bool, IsMIPNeuronFeasible (pre.1 j) (pre.2 j) (head.eval z₀ j) (z₁ j) δ) ∧
        chainMIPTrace tail (multidimAct relu pre.1) (multidimAct relu pre.2) z₁ y := by
  dsimp [chainMIPTrace]; exact Iff.rfl

/-- Exact equivalence of `chainMIPTrace` and exact network evaluation `y = c.realize relu z₀`
whenever `z₀ ∈ [l₀, u₀]`. -/
theorem chainMIPTrace_iff_exact :
    ∀ {dIn dOut : ℕ} (c : ANNChain dIn dOut) {l₀ u₀ z₀ : Fin dIn → ℝ},
      inBox l₀ u₀ z₀ → ∀ (y : Fin dOut → ℝ),
      chainMIPTrace c l₀ u₀ z₀ y ↔ y = c.realize relu z₀
  | _, _, ANNChain.single _, _, _, _, _, _ => Iff.rfl
  | _, _, ANNChain.cons head tail, l₀, u₀, z₀, hz₀, y => by
    rw [chainMIPTrace_cons, ANNChain.realize_cons]
    have hhead := inBox_iff.mp (affineLayerIABounds_sound head hz₀)
    have hboxAct : inBox
        (multidimAct relu (affineLayerIABounds head l₀ u₀).1)
        (multidimAct relu (affineLayerIABounds head l₀ u₀).2)
        (multidimAct relu (head.eval z₀)) :=
      inBox_multidimAct_relu (affineLayerIABounds_sound head hz₀)
    constructor
    · rintro ⟨z₁, hz₁, htail⟩
      have hz₁_eq : z₁ = multidimAct relu (head.eval z₀) := by
        ext j
        have hj := (exists_mipNeuron_iff_relu (hhead j).1 (hhead j).2).mp (hz₁ j)
        simpa only [multidimAct_apply] using hj
      subst hz₁_eq
      exact (chainMIPTrace_iff_exact tail hboxAct y).mp htail
    · rintro hy
      refine ⟨multidimAct relu (head.eval z₀), fun j ↦ ?_,
        (chainMIPTrace_iff_exact tail hboxAct y).mpr hy⟩
      simp only [multidimAct_apply]
      exact (exists_mipNeuron_iff_relu (hhead j).1 (hhead j).2).mpr rfl

/-! ### Triangle Linear Relaxation (`\eqref{LR relaxation}`) -/

/-- Triangle upper-envelope slope `a_{i,j} = (relu(û) - relu(l̂)) / (û - l̂)` when `l̂ ≠ û`
and `0` otherwise (`sections/method.tex`, lines 44–45). -/
noncomputable def triangleSlope (lHat uHat : ℝ) : ℝ :=
  if lHat ≠ uHat then (relu uHat - relu lHat) / (uHat - lHat) else 0

lemma triangleSlope_def (lHat uHat : ℝ) :
    triangleSlope lHat uHat =
      if lHat ≠ uHat then (relu uHat - relu lHat) / (uHat - lHat) else 0 := by
  dsimp [triangleSlope]

lemma triangleSlope_self (x : ℝ) : triangleSlope x x = 0 := by
  simp only [triangleSlope, ne_eq, not_true_eq_false, ↓reduceIte]

lemma triangleSlope_of_ne {lHat uHat : ℝ} (hne : lHat ≠ uHat) :
    triangleSlope lHat uHat = (relu uHat - relu lHat) / (uHat - lHat) := by
  simp only [triangleSlope, ne_eq, hne, not_false_eq_true, ↓reduceIte]

/-- Triangle linear relaxation constraints `\eqref{LR relaxation}` for a single ReLU neuron:
`z ≥ 0`, `z ≥ ẑ`, and `z ≤ a_{i,j} (ẑ - l̂) + relu(l̂)`. -/
def IsLRNeuronFeasible (lHat uHat zHat z : ℝ) : Prop :=
  0 ≤ z ∧
  zHat ≤ z ∧
  z ≤ triangleSlope lHat uHat * (zHat - lHat) + relu lHat

lemma isLRNeuronFeasible_def (lHat uHat zHat z : ℝ) :
    IsLRNeuronFeasible lHat uHat zHat z =
      (0 ≤ z ∧ zHat ≤ z ∧ z ≤ triangleSlope lHat uHat * (zHat - lHat) + relu lHat) := by
  dsimp [IsLRNeuronFeasible]

/-- Outer-approximation soundness of the triangle ReLU relaxation: whenever `l̂ ≤ ẑ ≤ û`,
the exact ReLU point `(ẑ, relu(ẑ))` satisfies `IsLRNeuronFeasible l̂ û ẑ (relu(ẑ))`. -/
theorem relu_mem_lrNeuron {lHat uHat zHat : ℝ} (hl : lHat ≤ zHat) (hu : zHat ≤ uHat) :
    IsLRNeuronFeasible lHat uHat zHat (relu zHat) := by
  refine ⟨relu_nonneg zHat, le_max_left zHat 0, ?_⟩
  rcases eq_or_lt_of_le (hl.trans hu) with rfl | hlu
  · have hzl : zHat = lHat := le_antisymm hu hl
    subst hzl
    simp only [triangleSlope_self, zero_mul, sub_self, zero_add, le_rfl]
  · rw [triangleSlope_of_ne hlu.ne]
    rcases le_or_gt zHat 0 with hz0 | hz0
    · rw [relu_eq_zero_of_nonpos hz0, relu_eq_zero_of_nonpos (hl.trans hz0), sub_zero, add_zero]
      exact mul_nonneg (div_nonneg (relu_nonneg uHat) (sub_nonneg.mpr hlu.le))
        (sub_nonneg.mpr hl)
    · rw [relu_eq_self_of_nonneg hz0.le, relu_eq_self_of_nonneg (lt_of_lt_of_le hz0 hu).le]
      rcases le_or_gt 0 lHat with hl0 | hl0
      · rw [relu_eq_self_of_nonneg hl0, div_self (sub_ne_zero.mpr hlu.ne')]
        linarith
      · rw [relu_eq_zero_of_nonpos hl0.le, sub_zero, add_zero, div_mul_eq_mul_div,
          le_div_iff₀ (sub_pos.mpr hlu)]
        nlinarith

/-- Any MIP-feasible neuron point `(ẑ, z)` on `[l̂, û]` is also LR-feasible. -/
theorem mipNeuron_imp_lrNeuron {lHat uHat zHat z : ℝ} (hl : lHat ≤ zHat) (hu : zHat ≤ uHat)
    (hmip : ∃ δ : Bool, IsMIPNeuronFeasible lHat uHat zHat z δ) :
    IsLRNeuronFeasible lHat uHat zHat z := by
  rw [(exists_mipNeuron_iff_relu hl hu).mp hmip]
  exact relu_mem_lrNeuron hl hu

/-- Layer-by-layer triangle LR network trace `\eqref{LR relaxation}` along an `ANNChain` with
propagated interval bounds `[l₀, u₀]`. -/
def chainLRTrace : {dIn dOut : ℕ} → ANNChain dIn dOut →
    (Fin dIn → ℝ) → (Fin dIn → ℝ) → (Fin dIn → ℝ) → (Fin dOut → ℝ) → Prop
  | _, _, ANNChain.single L, _, _, z₀, y => y = L.eval z₀
  | _, _, ANNChain.cons head tail, l₀, u₀, z₀, y =>
    let pre := affineLayerIABounds head l₀ u₀
    ∃ z₁, (∀ j, IsLRNeuronFeasible (pre.1 j) (pre.2 j) (head.eval z₀ j) (z₁ j)) ∧
      chainLRTrace tail (multidimAct relu pre.1) (multidimAct relu pre.2) z₁ y

@[simp, grind =]
lemma chainLRTrace_single {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (l₀ u₀ z₀ : Fin dIn → ℝ) (y : Fin dOut → ℝ) :
    chainLRTrace (ANNChain.single L) l₀ u₀ z₀ y ↔ y = L.eval z₀ := by
  dsimp [chainLRTrace]; exact Iff.rfl

@[simp, grind =]
lemma chainLRTrace_cons {dIn dMid dOut : ℕ} (head : AffineLayer dIn dMid)
    (tail : ANNChain dMid dOut) (l₀ u₀ z₀ : Fin dIn → ℝ) (y : Fin dOut → ℝ) :
    chainLRTrace (ANNChain.cons head tail) l₀ u₀ z₀ y ↔
      let pre := affineLayerIABounds head l₀ u₀
      ∃ z₁, (∀ j, IsLRNeuronFeasible (pre.1 j) (pre.2 j) (head.eval z₀ j) (z₁ j)) ∧
        chainLRTrace tail (multidimAct relu pre.1) (multidimAct relu pre.2) z₁ y := by
  dsimp [chainLRTrace]; exact Iff.rfl

/-- Every exact ReLU realization `y = c.realize relu z₀` with `z₀ ∈ [l₀, u₀]` satisfies
`chainLRTrace`. -/
theorem exact_imp_chainLRTrace :
    ∀ {dIn dOut : ℕ} (c : ANNChain dIn dOut) {l₀ u₀ z₀ : Fin dIn → ℝ},
      inBox l₀ u₀ z₀ → ∀ (y : Fin dOut → ℝ),
      y = c.realize relu z₀ → chainLRTrace c l₀ u₀ z₀ y
  | _, _, ANNChain.single _, _, _, _, _, _, hy => hy
  | _, _, ANNChain.cons head tail, l₀, u₀, z₀, hz₀, y, hy => by
    rw [chainLRTrace_cons]
    rw [ANNChain.realize_cons] at hy
    have hhead := inBox_iff.mp (affineLayerIABounds_sound head hz₀)
    have hboxAct : inBox
        (multidimAct relu (affineLayerIABounds head l₀ u₀).1)
        (multidimAct relu (affineLayerIABounds head l₀ u₀).2)
        (multidimAct relu (head.eval z₀)) :=
      inBox_multidimAct_relu (affineLayerIABounds_sound head hz₀)
    refine ⟨multidimAct relu (head.eval z₀), fun j ↦ ?_,
      exact_imp_chainLRTrace tail hboxAct y hy⟩
    simp only [multidimAct_apply]
    exact relu_mem_lrNeuron (hhead j).1 (hhead j).2

/-! ### MPC Formulations (`\eqref{OP:MIP mpc}`, `\eqref{OP:LR mpc}`,
`\eqref{OP:enhanced LR mpc}`) -/

namespace NNDynamicSystem

variable {n m p s : ℕ} (sys : NNDynamicSystem n m p s)

/-- Feasibility predicate for the MIP MPC problem `\eqref{OP:MIP mpc}` over horizon `N`. -/
def IsMIPMPCFeasible {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) : Prop :=
  x 0 = xInit ∧
  x N ∈ terminalSet H h xStar ∧
  ∀ k < N,
    let u_k := dualModeControl K xStar uStar (x k) (c k)
    x (k + 1) = sys.A.mulVec (x k) + sys.B.mulVec u_k + sys.D.mulVec (fPred k) ∧
    u_k ∈ sys.inputConstraintSet ∧
    x k ∈ sys.stateConstraintSet ∧
    chainMIPTrace sys.net.chain
      (castVec sys.hin (concatStateInput sys.xLower sys.uLower))
      (castVec sys.hin (concatStateInput sys.xUpper sys.uUpper))
      (castVec sys.hin (concatStateInput (x k) u_k))
      (castVec sys.hout (fPred k)) ∧
    inBox sys.iaOutputBounds.1 sys.iaOutputBounds.2 (fPred k)

lemma isMIPMPCFeasible_iff {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    sys.IsMIPMPCFeasible N xInit xStar uStar K H h x c fPred ↔
      x 0 = xInit ∧
      x N ∈ terminalSet H h xStar ∧
      ∀ k < N,
        let u_k := dualModeControl K xStar uStar (x k) (c k)
        x (k + 1) = sys.A.mulVec (x k) + sys.B.mulVec u_k + sys.D.mulVec (fPred k) ∧
        u_k ∈ sys.inputConstraintSet ∧
        x k ∈ sys.stateConstraintSet ∧
        chainMIPTrace sys.net.chain
          (castVec sys.hin (concatStateInput sys.xLower sys.uLower))
          (castVec sys.hin (concatStateInput sys.xUpper sys.uUpper))
          (castVec sys.hin (concatStateInput (x k) u_k))
          (castVec sys.hout (fPred k)) ∧
        inBox sys.iaOutputBounds.1 sys.iaOutputBounds.2 (fPred k) := by
  dsimp [IsMIPMPCFeasible]; exact Iff.rfl

/-- Optimality predicate for the MIP MPC problem `\eqref{OP:MIP mpc}`. -/
def IsMIPMPCOptimal {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) : Prop :=
  sys.IsMIPMPCFeasible N xInit xStar uStar K H h x c fPred ∧
    ∀ x' c' fPred', sys.IsMIPMPCFeasible N xInit xStar uStar K H h x' c' fPred' →
      mpcCost N xStar uStar K Q R P x c ≤ mpcCost N xStar uStar K Q R P x' c'

lemma isMIPMPCOptimal_iff {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    sys.IsMIPMPCOptimal N xInit xStar uStar K H h Q R P x c fPred ↔
      sys.IsMIPMPCFeasible N xInit xStar uStar K H h x c fPred ∧
        ∀ x' c' fPred', sys.IsMIPMPCFeasible N xInit xStar uStar K H h x' c' fPred' →
          mpcCost N xStar uStar K Q R P x c ≤ mpcCost N xStar uStar K Q R P x' c' := by
  dsimp [IsMIPMPCOptimal]; exact Iff.rfl

/-- Exact equivalence between MIP MPC feasibility (`\eqref{OP:MIP mpc}`) and original nonlinear
MPC feasibility (`\eqref{OP:origin mpc}`). -/
theorem mipMPC_feasible_iff_originMPC_feasible {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    sys.IsMIPMPCFeasible N xInit xStar uStar K H h x c fPred ↔
      sys.IsOriginMPCFeasible N xInit xStar uStar K H h x c fPred := by
  rw [sys.isMIPMPCFeasible_iff, sys.isOriginMPCFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun hu ↦ and_congr_right fun hx ↦ ?_
  refine and_congr_left fun _ ↦ ?_
  have h0 : inBox
      (castVec sys.hin (concatStateInput sys.xLower sys.uLower))
      (castVec sys.hin (concatStateInput sys.xUpper sys.uUpper))
      (castVec sys.hin (concatStateInput (x k) (dualModeControl K xStar uStar (x k) (c k)))) := by
    rw [inBox_iff]
    intro r
    simp only [castVec_apply]
    exact (inBox_iff.mp (inBox_concatStateInput_iff.mpr
      ⟨sys.mem_stateConstraintSet_iff.mp hx, sys.mem_inputConstraintSet_iff.mp hu⟩))
      (r.cast sys.hin)
  rw [chainRelTrace_exact_iff]
  exact chainMIPTrace_iff_exact sys.net.chain h0 _

/-- Exact equivalence between MIP MPC optimality (`\eqref{OP:MIP mpc}`) and original nonlinear
MPC optimality (`\eqref{OP:origin mpc}`). -/
theorem mipMPC_optimal_iff_originMPC_optimal {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    sys.IsMIPMPCOptimal N xInit xStar uStar K H h Q R P x c fPred ↔
      sys.IsOriginMPCOptimal N xInit xStar uStar K H h Q R P x c fPred := by
  rw [sys.isMIPMPCOptimal_iff, sys.isOriginMPCOptimal_iff]
  simp only [sys.mipMPC_feasible_iff_originMPC_feasible]

/-- Feasibility predicate for the triangle linear relaxation MPC problems `\eqref{OP:LR mpc}`
and `\eqref{OP:enhanced LR mpc}`. -/
def IsLRMPCFeasible {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) : Prop :=
  x 0 = xInit ∧
  x N ∈ terminalSet H h xStar ∧
  ∀ k < N,
    let u_k := dualModeControl K xStar uStar (x k) (c k)
    x (k + 1) = sys.A.mulVec (x k) + sys.B.mulVec u_k + sys.D.mulVec (fPred k) ∧
    u_k ∈ sys.inputConstraintSet ∧
    x k ∈ sys.stateConstraintSet ∧
    chainLRTrace sys.net.chain
      (castVec sys.hin (concatStateInput sys.xLower sys.uLower))
      (castVec sys.hin (concatStateInput sys.xUpper sys.uUpper))
      (castVec sys.hin (concatStateInput (x k) u_k))
      (castVec sys.hout (fPred k)) ∧
    inBox sys.iaOutputBounds.1 sys.iaOutputBounds.2 (fPred k)

lemma isLRMPCFeasible_iff {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    sys.IsLRMPCFeasible N xInit xStar uStar K H h x c fPred ↔
      x 0 = xInit ∧
      x N ∈ terminalSet H h xStar ∧
      ∀ k < N,
        let u_k := dualModeControl K xStar uStar (x k) (c k)
        x (k + 1) = sys.A.mulVec (x k) + sys.B.mulVec u_k + sys.D.mulVec (fPred k) ∧
        u_k ∈ sys.inputConstraintSet ∧
        x k ∈ sys.stateConstraintSet ∧
        chainLRTrace sys.net.chain
          (castVec sys.hin (concatStateInput sys.xLower sys.uLower))
          (castVec sys.hin (concatStateInput sys.xUpper sys.uUpper))
          (castVec sys.hin (concatStateInput (x k) u_k))
          (castVec sys.hout (fPred k)) ∧
        inBox sys.iaOutputBounds.1 sys.iaOutputBounds.2 (fPred k) := by
  dsimp [IsLRMPCFeasible]; exact Iff.rfl

/-- Optimality predicate for the LR MPC problem `\eqref{OP:LR mpc}`. -/
def IsLRMPCOptimal {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) : Prop :=
  sys.IsLRMPCFeasible N xInit xStar uStar K H h x c fPred ∧
    ∀ x' c' fPred', sys.IsLRMPCFeasible N xInit xStar uStar K H h x' c' fPred' →
      mpcCost N xStar uStar K Q R P x c ≤ mpcCost N xStar uStar K Q R P x' c'

/-- Every trajectory feasible for `\eqref{OP:origin mpc}` (and `\eqref{OP:MIP mpc}`) is also
feasible for the linear relaxation `\eqref{OP:LR mpc}`. -/
theorem originMPC_feasible_imp_lrMPC_feasible {q : ℕ} {N : ℕ} {xInit : Fin n → ℝ}
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {x : ℕ → Fin n → ℝ} {c : ℕ → Fin m → ℝ} {fPred : ℕ → Fin s → ℝ}
    (hfeas : sys.IsOriginMPCFeasible N xInit xStar uStar K H h x c fPred) :
    sys.IsLRMPCFeasible N xInit xStar uStar K H h x c fPred := by
  rcases (sys.isOriginMPCFeasible_iff N xInit xStar uStar K H h x c fPred).mp hfeas with
    ⟨hx0, hxN, hstep⟩
  rw [sys.isLRMPCFeasible_iff]
  refine ⟨hx0, hxN, fun k hk ↦ ?_⟩
  rcases hstep k hk with ⟨hxdyn, hu, hx, htrace, hfbox⟩
  have h0 : inBox
      (castVec sys.hin (concatStateInput sys.xLower sys.uLower))
      (castVec sys.hin (concatStateInput sys.xUpper sys.uUpper))
      (castVec sys.hin (concatStateInput (x k) (dualModeControl K xStar uStar (x k) (c k)))) := by
    rw [inBox_iff]
    intro r
    simp only [castVec_apply]
    exact (inBox_iff.mp (inBox_concatStateInput_iff.mpr
      ⟨sys.mem_stateConstraintSet_iff.mp hx, sys.mem_inputConstraintSet_iff.mp hu⟩))
      (r.cast sys.hin)
  exact ⟨hxdyn, hu, hx,
    exact_imp_chainLRTrace sys.net.chain h0 _ ((chainRelTrace_exact_iff _ _ _).mp htrace), hfbox⟩

/-- Lower-bound property of LR: the optimal LR cost satisfies `V_LR^* ≤ V_MIP^* = V_origin^*`. -/
theorem lrMPC_cost_le_mipMPC_cost {q : ℕ} {N : ℕ} {xInit : Fin n → ℝ}
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {xLR xMIP : ℕ → Fin n → ℝ} {cLR cMIP : ℕ → Fin m → ℝ} {fLR fMIP : ℕ → Fin s → ℝ}
    (hlr : sys.IsLRMPCOptimal N xInit xStar uStar K H h Q R P xLR cLR fLR)
    (hmip : sys.IsMIPMPCFeasible N xInit xStar uStar K H h xMIP cMIP fMIP) :
    mpcCost N xStar uStar K Q R P xLR cLR ≤ mpcCost N xStar uStar K Q R P xMIP cMIP := by
  have horig := (sys.mipMPC_feasible_iff_originMPC_feasible N xInit xStar uStar K H h
    xMIP cMIP fMIP).mp hmip
  exact hlr.2 xMIP cMIP fMIP (sys.originMPC_feasible_imp_lrMPC_feasible horig)

/-! ### Enhanced Linear Relaxation (`\eqref{eq:new cost function}`, `\eqref{OP:enhanced LR mpc}`) -/

/-- Enhanced linear relaxation objective `J_t` (`\eqref{eq:new cost function}`):
`J_t = V_t + ∑_{k=0}^{N-1} ‖f_nn(k|t) - f_nn(x^*, u^*)‖_Φ²`. -/
def enhancedMPCCost (N : ℕ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (Phi : Matrix (Fin s) (Fin s) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) : ℝ :=
  mpcCost N xStar uStar K Q R P x c +
    ∑ k ∈ Finset.range N, weightedNormSq Phi (fPred k - sys.nnEval xStar uStar)

lemma enhancedMPCCost_def (N : ℕ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (Phi : Matrix (Fin s) (Fin s) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    sys.enhancedMPCCost N xStar uStar K Q R P Phi x c fPred =
      mpcCost N xStar uStar K Q R P x c +
        ∑ k ∈ Finset.range N, weightedNormSq Phi (fPred k - sys.nnEval xStar uStar) := by
  dsimp [enhancedMPCCost]

/-- Optimality predicate for the enhanced linear relaxation MPC problem
`\eqref{OP:enhanced LR mpc}`. -/
def IsEnhancedLRMPCOptimal {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (Phi : Matrix (Fin s) (Fin s) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) : Prop :=
  sys.IsLRMPCFeasible N xInit xStar uStar K H h x c fPred ∧
    ∀ x' c' fPred', sys.IsLRMPCFeasible N xInit xStar uStar K H h x' c' fPred' →
      sys.enhancedMPCCost N xStar uStar K Q R P Phi x c fPred ≤
        sys.enhancedMPCCost N xStar uStar K Q R P Phi x' c' fPred'

/-- Inequality `V_t ≤ J_t` (`sections/method.tex`, line 72) whenever `Φ ⪰ 0`. -/
theorem mpcCost_le_enhancedMPCCost (N : ℕ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) {Phi : Matrix (Fin s) (Fin s) ℝ} (hPhi : Phi.PosSemidef)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    mpcCost N xStar uStar K Q R P x c ≤
      sys.enhancedMPCCost N xStar uStar K Q R P Phi x c fPred := by
  rw [enhancedMPCCost_def]
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, weightedNormSq Phi (fPred k - sys.nnEval xStar uStar) :=
    Finset.sum_nonneg fun k _ ↦ weightedNormSq_nonneg hPhi _
  linarith

/-- Optimal LR objective is bounded above by optimal eLR objective (`V_LR^* ≤ J_eLR^*`) when
`Φ ⪰ 0`. -/
theorem lrMPC_cost_le_eLRMPC_cost {q : ℕ} {N : ℕ} {xInit : Fin n → ℝ}
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Phi : Matrix (Fin s) (Fin s) ℝ} (hPhi : Phi.PosSemidef)
    {xLR xELR : ℕ → Fin n → ℝ} {cLR cELR : ℕ → Fin m → ℝ} {fLR fELR : ℕ → Fin s → ℝ}
    (hlr : sys.IsLRMPCOptimal N xInit xStar uStar K H h Q R P xLR cLR fLR)
    (helr : sys.IsLRMPCFeasible N xInit xStar uStar K H h xELR cELR fELR) :
    mpcCost N xStar uStar K Q R P xLR cLR ≤
      sys.enhancedMPCCost N xStar uStar K Q R P Phi xELR cELR fELR :=
  (hlr.2 xELR cELR fELR helr).trans
    (sys.mpcCost_le_enhancedMPCCost N xStar uStar K Q R P hPhi xELR cELR fELR)

/-- Exact steady-state tracking when `J_t = 0` (`sections/method.tex`, line 85): if `Q, R, P, Φ ≻ 0`
and `J_t = 0`, then `x(k) = x^*`, `u(k) = u^*`, `f_nn(k|t) = f_nn(x^*, u^*)`, and `y(k) = C x^*`
for all `k < N`, and `x(N) = x^*`. -/
theorem zero_enhancedMPCCost_imp_steadyState {N : ℕ} {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Phi : Matrix (Fin s) (Fin s) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosDef) (hPhi : Phi.PosDef)
    {x : ℕ → Fin n → ℝ} {c : ℕ → Fin m → ℝ} {fPred : ℕ → Fin s → ℝ}
    (hJ0 : sys.enhancedMPCCost N xStar uStar K Q R P Phi x c fPred = 0) :
    (∀ k < N,
      x k = xStar ∧
      dualModeControl K xStar uStar (x k) (c k) = uStar ∧
      fPred k = sys.nnEval xStar uStar ∧
      sys.outputAt (x k) = sys.outputAt xStar) ∧
    x N = xStar := by
  rw [enhancedMPCCost_def, mpcCost_def] at hJ0
  have hsum1 : 0 ≤ ∑ k ∈ Finset.range N,
      (weightedNormSq Q (x k - xStar) +
        weightedNormSq R (dualModeControl K xStar uStar (x k) (c k) - uStar)) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg
      (weightedNormSq_nonneg hQ.posSemidef _) (weightedNormSq_nonneg hR.posSemidef _)
  have hP0 : weightedNormSq P (x N - xStar) = 0 := by
    have hP_nonneg := weightedNormSq_nonneg hP.posSemidef (x N - xStar)
    have hsum2 : 0 ≤ ∑ k ∈ Finset.range N,
        weightedNormSq Phi (fPred k - sys.nnEval xStar uStar) :=
      Finset.sum_nonneg fun k _ ↦ weightedNormSq_nonneg hPhi.posSemidef _
    linarith
  have hsum1_zero : ∑ k ∈ Finset.range N,
      (weightedNormSq Q (x k - xStar) +
        weightedNormSq R (dualModeControl K xStar uStar (x k) (c k) - uStar)) = 0 := by
    have hsum2 : 0 ≤ ∑ k ∈ Finset.range N,
        weightedNormSq Phi (fPred k - sys.nnEval xStar uStar) :=
      Finset.sum_nonneg fun k _ ↦ weightedNormSq_nonneg hPhi.posSemidef _
    linarith
  have hsum2_zero : ∑ k ∈ Finset.range N,
      weightedNormSq Phi (fPred k - sys.nnEval xStar uStar) = 0 := by
    linarith
  have hxN : x N = xStar := sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hP _).mp hP0)
  refine ⟨fun k hk ↦ ?_, hxN⟩
  have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr hk
  have hterm1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ add_nonneg
    (weightedNormSq_nonneg hQ.posSemidef _) (weightedNormSq_nonneg hR.posSemidef _))).mp
    hsum1_zero k hk_mem
  have hterm2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    weightedNormSq_nonneg hPhi.posSemidef _)).mp hsum2_zero k hk_mem
  have hQx : weightedNormSq Q (x k - xStar) = 0 := by
    have := weightedNormSq_nonneg hQ.posSemidef (x k - xStar)
    have := weightedNormSq_nonneg hR.posSemidef (dualModeControl K xStar uStar (x k) (c k) - uStar)
    linarith
  have hRu : weightedNormSq R (dualModeControl K xStar uStar (x k) (c k) - uStar) = 0 := by
    have := weightedNormSq_nonneg hR.posSemidef (dualModeControl K xStar uStar (x k) (c k) - uStar)
    linarith
  have hxk : x k = xStar := sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hQ _).mp hQx)
  have huk : dualModeControl K xStar uStar (x k) (c k) = uStar :=
    sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hR _).mp hRu)
  have hfk : fPred k = sys.nnEval xStar uStar :=
    sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hPhi _).mp hterm2)
  exact ⟨hxk, huk, hfk, by rw [hxk]⟩

/-! ### Solution Quality Comparison (`Proposition \ref{proposition:comparison}`) -/

/-- Exact closed-loop state trajectory generated by applying the dual-mode policy sequence `c`
to the true nonlinear system `sys.stateStep`. -/
def exactRollout (xInit : Fin n → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (c : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => xInit
  | k + 1 =>
    let xk := exactRollout xInit K xStar uStar c k
    sys.stateStep xk (dualModeControl K xStar uStar xk (c k))

@[simp, grind =]
lemma exactRollout_zero (xInit : Fin n → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (c : ℕ → Fin m → ℝ) :
    sys.exactRollout xInit K xStar uStar c 0 = xInit := by
  dsimp [exactRollout]

@[simp, grind =]
lemma exactRollout_succ (xInit : Fin n → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (c : ℕ → Fin m → ℝ) (k : ℕ) :
    sys.exactRollout xInit K xStar uStar c (k + 1) =
      sys.stateStep (sys.exactRollout xInit K xStar uStar c k)
        (dualModeControl K xStar uStar (sys.exactRollout xInit K xStar uStar c k) (c k)) := by
  dsimp [exactRollout]

/-- True closed-loop quadratic MPC cost of a policy sequence `c` rolled out on the exact
nonlinear dynamics (`S_method = -trueMPCObjective`). -/
def trueMPCObjective (N : ℕ) (xInit : Fin n → ℝ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (c : ℕ → Fin m → ℝ) : ℝ :=
  mpcCost N xStar uStar K Q R P (sys.exactRollout xInit K xStar uStar c) c

/-- Every trajectory `(x, c, fPred)` feasible for `\eqref{OP:origin mpc}` coincides with
`sys.exactRollout` on `0 ≤ k ≤ N`, so its predicted cost equals `sys.trueMPCObjective`. -/
theorem originMPCFeasible_eq_exactRollout {q : ℕ} {N : ℕ} {xInit : Fin n → ℝ}
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {x : ℕ → Fin n → ℝ} {c : ℕ → Fin m → ℝ} {fPred : ℕ → Fin s → ℝ}
    (hfeas : sys.IsOriginMPCFeasible N xInit xStar uStar K H h x c fPred) :
    ∀ k ≤ N, x k = sys.exactRollout xInit K xStar uStar c k := by
  rcases (sys.isOriginMPCFeasible_iff N xInit xStar uStar K H h x c fPred).mp hfeas with
    ⟨hx0, _, hstep⟩
  intro k
  induction k with
  | zero =>
    intro _
    rw [hx0, exactRollout_zero]
  | succ k ih =>
    intro hk
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hxk := ih hkN.le
    rcases hstep k hkN with ⟨hdyn, _, _, _, _⟩
    have hf := NNDynamicSystem.IsOriginMPCFeasible.fPred_eq_nnEval sys hfeas hkN
    rw [hdyn, hf, ← stateStep_def, hxk, exactRollout_succ]

private lemma mpcCost_eq_trueMPCObjective_of_feasible {q : ℕ} {N : ℕ} {xInit : Fin n → ℝ}
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    {x : ℕ → Fin n → ℝ} {c : ℕ → Fin m → ℝ} {fPred : ℕ → Fin s → ℝ}
    (hfeas : sys.IsOriginMPCFeasible N xInit xStar uStar K H h x c fPred) :
    mpcCost N xStar uStar K Q R P x c =
      sys.trueMPCObjective N xInit xStar uStar K Q R P c := by
  dsimp [trueMPCObjective]
  rw [mpcCost_def, mpcCost_def]
  have hroll := sys.originMPCFeasible_eq_exactRollout hfeas
  rw [hroll N le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hroll k (Finset.mem_range.mp hk).le]

/-- Right-hand inequality and equality of `Proposition \ref{proposition:comparison}`
(`S_method ≤ S_MIP = S_origin`): an optimal MIP policy `c_MIP` achieves the exact same true
closed-loop cost as an optimal original nonlinear MPC policy `c_origin`, and achieves no higher
true cost than any other true-system-feasible policy `c_other` (in particular LR or eLR when
true-feasible). -/
theorem mip_dominates_true_feasible_policy {q : ℕ} {N : ℕ} {xInit : Fin n → ℝ}
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {xMIP xOrig xOther : ℕ → Fin n → ℝ}
    {cMIP cOrig cOther : ℕ → Fin m → ℝ}
    {fMIP fOrig fOther : ℕ → Fin s → ℝ}
    (hmip : sys.IsMIPMPCOptimal N xInit xStar uStar K H h Q R P xMIP cMIP fMIP)
    (horig : sys.IsOriginMPCOptimal N xInit xStar uStar K H h Q R P xOrig cOrig fOrig)
    (hother : sys.IsOriginMPCFeasible N xInit xStar uStar K H h xOther cOther fOther) :
    -sys.trueMPCObjective N xInit xStar uStar K Q R P cOther ≤
      -sys.trueMPCObjective N xInit xStar uStar K Q R P cMIP ∧
    -sys.trueMPCObjective N xInit xStar uStar K Q R P cMIP =
      -sys.trueMPCObjective N xInit xStar uStar K Q R P cOrig := by
  have hmip_orig := (sys.isOriginMPCOptimal_iff N xInit xStar uStar K H h Q R P
    xMIP cMIP fMIP).mp ((sys.mipMPC_optimal_iff_originMPC_optimal N xInit xStar uStar K H h Q R P
      xMIP cMIP fMIP).mp hmip)
  have horig' := (sys.isOriginMPCOptimal_iff N xInit xStar uStar K H h Q R P
    xOrig cOrig fOrig).mp horig
  have hle1 : mpcCost N xStar uStar K Q R P xMIP cMIP ≤
      mpcCost N xStar uStar K Q R P xOther cOther := hmip_orig.2 xOther cOther fOther hother
  have heq : mpcCost N xStar uStar K Q R P xMIP cMIP =
      mpcCost N xStar uStar K Q R P xOrig cOrig :=
    le_antisymm (hmip_orig.2 xOrig cOrig fOrig horig'.1) (horig'.2 xMIP cMIP fMIP hmip_orig.1)
  rw [sys.mpcCost_eq_trueMPCObjective_of_feasible Q R P hmip_orig.1,
      sys.mpcCost_eq_trueMPCObjective_of_feasible Q R P hother] at hle1
  rw [sys.mpcCost_eq_trueMPCObjective_of_feasible Q R P hmip_orig.1,
      sys.mpcCost_eq_trueMPCObjective_of_feasible Q R P horig'.1] at heq
  exact ⟨neg_le_neg hle1, congrArg Neg.neg heq⟩

/-- Left-hand inequality of `Proposition \ref{proposition:comparison}` (`S_LR ≤ S_eLR`):
when the eLR objective bounds the true closed-loop cost gap no worse than on the LR optimizer
(in particular when `J_eLR^* = 0` under positive-definite weights), the eLR policy achieves at
least the solution quality of the LR policy (`-trueMPCObjective c_LR ≤ -trueMPCObjective c_eLR`). -/
theorem elr_dominates_lr_under_gap_bound {q : ℕ} {N : ℕ} {xInit : Fin n → ℝ}
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Phi : Matrix (Fin s) (Fin s) ℝ}
    {xLR xELR : ℕ → Fin n → ℝ} {cLR cELR : ℕ → Fin m → ℝ} {fLR fELR : ℕ → Fin s → ℝ}
    (helr : sys.IsEnhancedLRMPCOptimal N xInit xStar uStar K H h Q R P Phi xELR cELR fELR)
    (hlr : sys.IsLRMPCFeasible N xInit xStar uStar K H h xLR cLR fLR)
    (hgap :
      sys.trueMPCObjective N xInit xStar uStar K Q R P cELR -
        sys.enhancedMPCCost N xStar uStar K Q R P Phi xELR cELR fELR ≤
      sys.trueMPCObjective N xInit xStar uStar K Q R P cLR -
        sys.enhancedMPCCost N xStar uStar K Q R P Phi xLR cLR fLR) :
    -sys.trueMPCObjective N xInit xStar uStar K Q R P cLR ≤
      -sys.trueMPCObjective N xInit xStar uStar K Q R P cELR := by
  have hJ : sys.enhancedMPCCost N xStar uStar K Q R P Phi xELR cELR fELR ≤
      sys.enhancedMPCCost N xStar uStar K Q R P Phi xLR cLR fLR :=
    helr.2 xLR cLR fLR hlr
  linarith

end NNDynamicSystem

/-! ### Stable-Neuron Pruning Equivalence (`sections/method.tex`, lines 96–98) -/

/-- Strictly inactive neuron pruning (`û_{i,j} ≤ 0`): when `l̂ ≤ ẑ ≤ û ≤ 0`, exact ReLU,
MIP constraints, and LR triangle constraints all uniquely force `z = 0`. -/
theorem inactive_neuron_fixed_zero {lHat uHat zHat z : ℝ}
    (hl : lHat ≤ zHat) (hu : zHat ≤ uHat) (hu0 : uHat ≤ 0) :
    relu zHat = 0 ∧
    ((∃ δ : Bool, IsMIPNeuronFeasible lHat uHat zHat z δ) ↔ z = 0) ∧
    (IsLRNeuronFeasible lHat uHat zHat z ↔ z = 0) := by
  have hz0 : zHat ≤ 0 := hu.trans hu0
  have hl0 : lHat ≤ 0 := hl.trans hz0
  refine ⟨relu_eq_zero_of_nonpos hz0, ?_, ?_⟩
  · rw [exists_mipNeuron_iff_relu hl hu, relu_eq_zero_of_nonpos hz0]
  · dsimp [IsLRNeuronFeasible]
    rw [relu_eq_zero_of_nonpos hl0]
    rcases eq_or_lt_of_le (hl.trans hu) with rfl | hlu
    · simp only [triangleSlope_self, zero_mul, add_zero]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ le_antisymm h3 h1, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
    · rw [triangleSlope_of_ne hlu.ne, relu_eq_zero_of_nonpos hu0, relu_eq_zero_of_nonpos hl0]
      simp only [sub_self, zero_div, zero_mul, add_zero]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ le_antisymm h3 h1, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Strictly active neuron pruning (`l̂_{i,j} ≥ 0`): when `0 ≤ l̂ ≤ ẑ ≤ û`, exact ReLU,
MIP constraints, and LR triangle constraints all uniquely force `z = ẑ`. -/
theorem active_neuron_fixed_id {lHat uHat zHat z : ℝ}
    (hl0 : 0 ≤ lHat) (hl : lHat ≤ zHat) (hu : zHat ≤ uHat) :
    relu zHat = zHat ∧
    ((∃ δ : Bool, IsMIPNeuronFeasible lHat uHat zHat z δ) ↔ z = zHat) ∧
    (IsLRNeuronFeasible lHat uHat zHat z ↔ z = zHat) := by
  have hz0 : 0 ≤ zHat := hl0.trans hl
  have hu0 : 0 ≤ uHat := hz0.trans hu
  refine ⟨relu_eq_self_of_nonneg hz0, ?_, ?_⟩
  · rw [exists_mipNeuron_iff_relu hl hu, relu_eq_self_of_nonneg hz0]
  · dsimp [IsLRNeuronFeasible]
    rw [relu_eq_self_of_nonneg hl0]
    rcases eq_or_lt_of_le (hl.trans hu) with rfl | hlu
    · have hzl : zHat = lHat := le_antisymm hu hl
      subst hzl
      simp only [triangleSlope_self, zero_mul, sub_self, zero_add]
      exact ⟨fun ⟨_, h2, h3⟩ ↦ le_antisymm h3 h2, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
    · rw [triangleSlope_of_ne hlu.ne, relu_eq_self_of_nonneg hu0, relu_eq_self_of_nonneg hl0,
        div_self (sub_ne_zero.mpr hlu.ne'), one_mul, sub_add_cancel]
      exact ⟨fun ⟨_, h2, h3⟩ ↦ le_antisymm h3 h2, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩

end Papers.arxiv_2405_10372
