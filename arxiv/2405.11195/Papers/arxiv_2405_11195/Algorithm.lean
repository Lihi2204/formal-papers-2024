module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Trustworthy Actionable Perturbations", arXiv:2405.11195 (v1),
   https://arxiv.org/abs/2405.11195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2405_11195.TargetDifferentiability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Finset.Max

/-!
# Generating Trustworthy Actionable Perturbations: Algorithm 1, Penalties, and Calibration

Section 3 (`\label{sec:creation}`, Algorithm `\ref{alg:ap_gen}`) and Appendix `\ref{APP_datasets}`
/ `\ref{APP:objective}` of `arXiv:2405.11195v1`: box actionable sets and gradient masking,
penalties and categorical transition cost, Step-1 objectives (`tapSmoothObjective`,
`tapSurrogateObjective`) with Fréchet/$C^1$ regularity, masked GD and `Optimization.adamRollout`
invariants, coherence and conditioner projection (`IsCoherent`, `roundCoherent`), Step-2 quantile
calibration, Algorithm 1 soundness (`algorithm_step_sound`), and a `Fin 4` witness.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter InformationTheory Matrix MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2405_11195

/-! ### 1. Box Actionable Set, Immutability, and Gradient Masking -/

section BoxActionableAndMask
variable {ι : Type*}

/-- Box actionable set $\mathcal{A}(x) = \{\tilde{x} \mid \forall i,\; l_i \le \tilde{x}_i \le
u_i\}$ from Section 3. -/
def boxActionableSet (l u : ι → ℝ) : Set (ι → ℝ) := {x' | ∀ i, l i ≤ x' i ∧ x' i ≤ u i}
theorem boxActionableSet_def (l u : ι → ℝ) :
    boxActionableSet l u = {x' | ∀ i, l i ≤ x' i ∧ x' i ≤ u i} := by rfl
@[simp] theorem mem_boxActionableSet_iff {l u x' : ι → ℝ} :
    x' ∈ boxActionableSet l u ↔ ∀ i, l i ≤ x' i ∧ x' i ≤ u i := by rw [boxActionableSet_def]; rfl

theorem nonempty_boxActionableSet_iff (l u : ι → ℝ) :
    (boxActionableSet l u).Nonempty ↔ ∀ i, l i ≤ u i :=
  ⟨fun ⟨_, hx'⟩ i ↦ ((mem_boxActionableSet_iff.mp hx') i).1.trans
      ((mem_boxActionableSet_iff.mp hx') i).2,
    fun hlu ↦ ⟨l, mem_boxActionableSet_iff.mpr fun i ↦ ⟨le_rfl, hlu i⟩⟩⟩

theorem immutable_eq_of_mem_boxActionableSet {l u x x' : ι → ℝ} (hx : x ∈ boxActionableSet l u)
    (hx' : x' ∈ boxActionableSet l u) {j : ι} (hj : l j = u j) : x' j = x j := by
  rw [mem_boxActionableSet_iff] at hx hx'; linarith [hx j, hx' j]

/-- Gradient masking (`Algorithm 1`): zeros out gradient coordinates where `l i = u i`. -/
def maskedGrad (l u : ι → ℝ) [∀ i, Decidable (l i = u i)] (g : ι → ℝ) (i : ι) : ℝ :=
  if l i = u i then 0 else g i
theorem maskedGrad_def (l u : ι → ℝ) [∀ i, Decidable (l i = u i)] (g : ι → ℝ) :
    maskedGrad l u g = fun i ↦ if l i = u i then 0 else g i := by rfl
@[simp] theorem maskedGrad_apply (l u : ι → ℝ) [∀ i, Decidable (l i = u i)] (g : ι → ℝ) (i : ι) :
    maskedGrad l u g i = if l i = u i then 0 else g i := by rfl

theorem maskedGrad_eq_zero_of_eq (l u : ι → ℝ) [∀ i, Decidable (l i = u i)] (g : ι → ℝ)
    {j : ι} (hj : l j = u j) : maskedGrad l u g j = 0 := by
  rw [maskedGrad_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

theorem maskedGrad_eq_self_of_ne (l u : ι → ℝ) [∀ i, Decidable (l i = u i)] (g : ι → ℝ)
    {j : ι} (hj : l j ≠ u j) : maskedGrad l u g j = g j := by
  rw [maskedGrad_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
end BoxActionableAndMask

/-! ### 2. Penalties, Categorical Transition Cost, and Surrogate Objectives -/

section Penalties
variable {ι : Type*}

/-- Actionability penalty $b(\tilde{x}) = G \sum_i (\max(0, \tilde{x}_i - u_i) + \max(0, l_i -
\tilde{x}_i))$ from Appendix A.3. -/
def actionabilityPenalty [Fintype ι] (G : ℝ) (l u x' : ι → ℝ) : ℝ :=
  G * ∑ i : ι, (max 0 (x' i - u i) + max 0 (l i - x' i))
theorem actionabilityPenalty_def [Fintype ι] (G : ℝ) (l u x' : ι → ℝ) :
    actionabilityPenalty G l u x' = G * ∑ i : ι, (max 0 (x' i - u i) + max 0 (l i - x' i)) := by
  rfl

theorem actionabilityPenalty_nonneg [Fintype ι] {G : ℝ} (hG : 0 ≤ G) (l u x' : ι → ℝ) :
    0 ≤ actionabilityPenalty G l u x' :=
  mul_nonneg hG (Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _))

theorem actionabilityPenalty_eq_zero_iff [Fintype ι] {G : ℝ} (hG : 0 < G) (l u x' : ι → ℝ) :
    actionabilityPenalty G l u x' = 0 ↔ x' ∈ boxActionableSet l u := by
  rw [actionabilityPenalty_def, mul_eq_zero, or_iff_right hG.ne', Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _), mem_boxActionableSet_iff]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i ↦ by rw [add_eq_zero_iff_of_nonneg (le_max_left _ _)
    (le_max_left _ _), max_eq_left_iff, max_eq_left_iff, sub_nonpos, sub_nonpos, and_comm]

theorem actionabilityPenalty_eq_zero_of_mem [Fintype ι] (G : ℝ) {l u x' : ι → ℝ}
    (hx' : x' ∈ boxActionableSet l u) : actionabilityPenalty G l u x' = 0 := by
  rw [mem_boxActionableSet_iff] at hx'
  rw [actionabilityPenalty_def, Finset.sum_eq_zero fun i _ ↦ by
    rw [max_eq_left (sub_nonpos.mpr (hx' i).2), max_eq_left (sub_nonpos.mpr (hx' i).1),
      add_zero], mul_zero]

theorem continuous_actionabilityPenalty [Fintype ι] (G : ℝ) (l u : ι → ℝ) :
    Continuous (actionabilityPenalty G l u) := by
  rw [funext (actionabilityPenalty_def G l u)]; fun_prop

/-- One-hot coherence penalty $p(\tilde{x}) = P \sum_c (1 - \sum_{j \in \mathcal{C}_c}
\tilde{x}_j)^2$ from Appendix A.3. -/
def coherencePenalty {C : ℕ} (P : ℝ) (groups : Fin C → Finset ι) (x' : ι → ℝ) : ℝ :=
  P * ∑ c : Fin C, (1 - ∑ j ∈ groups c, x' j) ^ 2
theorem coherencePenalty_def {C : ℕ} (P : ℝ) (groups : Fin C → Finset ι) (x' : ι → ℝ) :
    coherencePenalty P groups x' = P * ∑ c : Fin C, (1 - ∑ j ∈ groups c, x' j) ^ 2 := by rfl

theorem coherencePenalty_nonneg {C : ℕ} {P : ℝ} (hP : 0 ≤ P) (groups : Fin C → Finset ι)
    (x' : ι → ℝ) : 0 ≤ coherencePenalty P groups x' :=
  mul_nonneg hP (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem coherencePenalty_eq_zero_iff {C : ℕ} {P : ℝ} (hP : 0 < P) (groups : Fin C → Finset ι)
    (x' : ι → ℝ) : coherencePenalty P groups x' = 0 ↔ ∀ c : Fin C, ∑ j ∈ groups c, x' j = 1 := by
  rw [coherencePenalty_def, mul_eq_zero, or_iff_right hP.ne', Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _]; simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun c ↦ by rw [sq_eq_zero_iff, sub_eq_zero, eq_comm]

theorem contDiff_coherencePenalty [Fintype ι] {C : ℕ} (P : ℝ) (groups : Fin C → Finset ι) :
    ContDiff ℝ ⊤ (coherencePenalty P groups) := by
  rw [show coherencePenalty P groups = fun x' ↦ P * ∑ c : Fin C, (1 - classMassCLM (groups c)
    x') ^ 2 from funext fun x' ↦ by simp [coherencePenalty_def, classMass_def]]
  exact contDiff_const.mul (ContDiff.sum fun c _ ↦
    (contDiff_const.sub (classMassCLM (groups c)).contDiff).pow 2)

theorem hasFDerivAt_coherencePenalty [Finite ι] {C : ℕ} (P : ℝ) (groups : Fin C → Finset ι)
    (x' : ι → ℝ) : HasFDerivAt (coherencePenalty P groups)
      (fderiv ℝ (coherencePenalty P groups) x') x' := by
  cases nonempty_fintype ι
  exact ((contDiff_coherencePenalty P groups).differentiable (by simp) x').hasFDerivAt
end Penalties

section CatTransition
variable {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ)

/-- Differentiable categorical transition cost $\mathbf{z}^T A \tilde{\mathbf{z}} =
\sum_{i,j} z_i A_{i,j} \tilde{z}_j$ from Appendix A.3. -/
def catTransitionCost (z z' : κ → ℝ) : ℝ := ∑ i : κ, ∑ j : κ, z i * A i j * z' j
theorem catTransitionCost_def (z z' : κ → ℝ) :
    catTransitionCost A z z' = ∑ i : κ, ∑ j : κ, z i * A i j * z' j := by rfl

theorem catTransitionCost_eq_dotProduct (z z' : κ → ℝ) :
    catTransitionCost A z z' = dotProduct z (A.mulVec z') := by
  rw [catTransitionCost_def, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem catTransitionCost_transpose (z z' : κ → ℝ) :
    catTransitionCost Aᵀ z' z = catTransitionCost A z z' := by
  rw [catTransitionCost_def, catTransitionCost_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; dsimp; ring

theorem catTransitionCost_basis [DecidableEq κ] (i j : κ) :
    catTransitionCost A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [catTransitionCost_def, Pi.single_apply]

/-- Continuous linear map `z ↦ catTransitionCost A z z'` with fixed `z'`. -/
def catTransitionCostLeftCLM (z' : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  ∑ i : κ, ∑ j : κ, (A i j * z' j) • ContinuousLinearMap.proj i
theorem catTransitionCostLeftCLM_def (z' : κ → ℝ) : catTransitionCostLeftCLM A z' =
    ∑ i : κ, ∑ j : κ, (A i j * z' j) • ContinuousLinearMap.proj i := by rfl
@[simp] theorem catTransitionCostLeftCLM_apply (z z' : κ → ℝ) :
    catTransitionCostLeftCLM A z' z = catTransitionCost A z z' := by
  rw [catTransitionCostLeftCLM_def, catTransitionCost_def]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem hasFDerivAt_catTransitionCost (z z' : κ → ℝ) :
    HasFDerivAt (fun w ↦ catTransitionCost A w z') (catTransitionCostLeftCLM A z') z := by
  rw [funext fun w ↦ (catTransitionCostLeftCLM_apply A w z').symm]
  exact (catTransitionCostLeftCLM A z').hasFDerivAt

theorem hasFDerivAt_catTransitionCost_right (z z' : κ → ℝ) :
    HasFDerivAt (fun w' ↦ catTransitionCost A z w') (catTransitionCostLeftCLM Aᵀ z) z' := by
  simpa [catTransitionCost_transpose] using hasFDerivAt_catTransitionCost Aᵀ z' z

theorem contDiff_catTransitionCost :
    ContDiff ℝ ⊤ (fun p : (κ → ℝ) × (κ → ℝ) ↦ catTransitionCost A p.1 p.2) := by
  let fst := ContinuousLinearMap.fst ℝ (κ → ℝ) (κ → ℝ)
  let snd := ContinuousLinearMap.snd ℝ (κ → ℝ) (κ → ℝ)
  rw [show (fun p : (κ → ℝ) × (κ → ℝ) ↦ catTransitionCost A p.1 p.2) = fun p ↦ ∑ i, ∑ j,
    ((ContinuousLinearMap.proj i).comp fst p) * A i j * ((ContinuousLinearMap.proj j).comp
      snd p) from funext fun p ↦ by simp [catTransitionCost_def, fst, snd]]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ((((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : κ ↦ ℝ) i).comp fst).contDiff.mul contDiff_const).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp snd).contDiff)
end CatTransition

section TapObjective
variable {ι κ : Type*} {C : ℕ}

/-- Smooth part of the Step-1 TAP objective (omitting the piecewise-linear penalty $b$). -/
def tapSmoothObjective (f : ℝ → ℝ) (W U : Finset κ) (p q : ℝ) (M : (ι → ℝ) → StdSimplex ℝ κ)
    (lam : ℝ) (dX : (ι → ℝ) → (ι → ℝ) → ℝ) (P : ℝ) (groups : Fin C → Finset ι)
    (x x' : ι → ℝ) : ℝ :=
  closedFormDist f W U p q (M x').weights + lam * dX x' x + coherencePenalty P groups x'
theorem tapSmoothObjective_def (f : ℝ → ℝ) (W U : Finset κ) (p q : ℝ)
    (M : (ι → ℝ) → StdSimplex ℝ κ) (lam : ℝ) (dX : (ι → ℝ) → (ι → ℝ) → ℝ) (P : ℝ)
    (groups : Fin C → Finset ι) (x x' : ι → ℝ) : tapSmoothObjective f W U p q M lam dX P groups x
      x' = closedFormDist f W U p q (M x').weights + lam * dX x' x +
      coherencePenalty P groups x' := by rfl

/-- Full Step-1 TAP surrogate objective (`Algorithm 1`, line 380). -/
def tapSurrogateObjective [Fintype ι] (f : ℝ → ℝ) (W U : Finset κ) (p q : ℝ)
    (M : (ι → ℝ) → StdSimplex ℝ κ) (lam : ℝ) (dX : (ι → ℝ) → (ι → ℝ) → ℝ) (G : ℝ)
    (l u : ι → ℝ) (P : ℝ) (groups : Fin C → Finset ι) (x x' : ι → ℝ) : ℝ :=
  closedFormDist f W U p q (M x').weights + lam * dX x' x +
    actionabilityPenalty G l u x' + coherencePenalty P groups x'
theorem tapSurrogateObjective_def [Fintype ι] (f : ℝ → ℝ) (W U : Finset κ) (p q : ℝ)
    (M : (ι → ℝ) → StdSimplex ℝ κ) (lam : ℝ) (dX : (ι → ℝ) → (ι → ℝ) → ℝ) (G : ℝ)
    (l u : ι → ℝ) (P : ℝ) (groups : Fin C → Finset ι) (x x' : ι → ℝ) :
    tapSurrogateObjective f W U p q M lam dX G l u P groups x x' = closedFormDist f W U p q
      (M x').weights + lam * dX x' x + actionabilityPenalty G l u x' +
      coherencePenalty P groups x' := by rfl

theorem tapSurrogateObjective_eq_tapSmoothObjective_of_mem_box [Fintype ι] (f : ℝ → ℝ)
    (W U : Finset κ) (p q : ℝ) (M : (ι → ℝ) → StdSimplex ℝ κ) (lam : ℝ)
    (dX : (ι → ℝ) → (ι → ℝ) → ℝ) (G : ℝ) (l u : ι → ℝ) (P : ℝ) (groups : Fin C → Finset ι)
    (x : ι → ℝ) {x' : ι → ℝ} (hx' : x' ∈ boxActionableSet l u) : tapSurrogateObjective f W U p q
      M lam dX G l u P groups x x' = tapSmoothObjective f W U p q M lam dX P groups x x' := by
  rw [tapSurrogateObjective_def, tapSmoothObjective_def,
    actionabilityPenalty_eq_zero_of_mem G hx']; ring

theorem continuous_tapSurrogateObjective [Fintype ι] {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : f 1 = 0) (W U : Finset κ) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {M : (ι → ℝ) → StdSimplex ℝ κ} (hM : Continuous fun x' ↦ ((M x').weights : κ → ℝ)) (lam : ℝ)
    {dX : (ι → ℝ) → (ι → ℝ) → ℝ} (x : ι → ℝ) (hdX : Continuous fun x' ↦ dX x' x) (G : ℝ)
    (l u : ι → ℝ) (P : ℝ) (groups : Fin C → Finset ι) :
    Continuous (tapSurrogateObjective f W U p q M lam dX G l u P groups x) := by
  rw [funext (tapSurrogateObjective_def f W U p q M lam dX G l u P groups x)]
  exact ((((continuous_closedFormDist hf_cont hf1 W U hp0 hq0 hpq).comp hM).add
    (continuous_const.mul hdX)).add (continuous_actionabilityPenalty G l u)).add
    (contDiff_coherencePenalty P groups).continuous

private lemma hasFDerivAt_tapSmoothObjective_aux [Finite ι] [Finite κ] {f : ℝ → ℝ}
    {W U : Finset κ} {p q : ℝ} {M : (ι → ℝ) → StdSimplex ℝ κ} {L : (κ → ℝ) →L[ℝ] ℝ}
    {dM : (ι → ℝ) →L[ℝ] (κ → ℝ)} {x' : ι → ℝ}
    (hcf : HasFDerivAt (closedFormDist f W U p q) L (M x').weights)
    (hM : HasFDerivAt (fun z ↦ ((M z).weights : κ → ℝ)) dM x') (lam : ℝ)
    {dX : (ι → ℝ) → (ι → ℝ) → ℝ} {ddX : (ι → ℝ) →L[ℝ] ℝ} {x : ι → ℝ}
    (hdX : HasFDerivAt (fun z ↦ dX z x) ddX x') (P : ℝ) (groups : Fin C → Finset ι) :
    HasFDerivAt (tapSmoothObjective f W U p q M lam dX P groups x)
      (L.comp dM + lam • ddX + fderiv ℝ (coherencePenalty P groups) x') x' := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  rw [funext (tapSmoothObjective_def f W U p q M lam dX P groups x)]
  exact ((hcf.comp x' hM).add (hdX.const_mul lam)).add (hasFDerivAt_coherencePenalty P groups x')

theorem hasFDerivAt_tapSmoothObjective [Finite ι] [Finite κ] {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf1 : f 1 = 0) (W U : Finset κ) {p q : ℝ} (hp0 : 0 < p)
    (hq0 : 0 < q) (hpq : p + q < 1) {M : (ι → ℝ) → StdSimplex ℝ κ} {dM : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x' : ι → ℝ} (hM : HasFDerivAt (fun z ↦ ((M z).weights : κ → ℝ)) dM x') (lam : ℝ)
    {dX : (ι → ℝ) → (ι → ℝ) → ℝ} {ddX : (ι → ℝ) →L[ℝ] ℝ} {x : ι → ℝ}
    (hdX : HasFDerivAt (fun z ↦ dX z x) ddX x') (P : ℝ) (groups : Fin C → Finset ι) :
    HasFDerivAt (tapSmoothObjective f W U p q M lam dX P groups x)
      (((closedForm2DPartialW f p q (classMass W (M x').weights) (classMass U (M x').weights) •
        classMassCLM W + closedForm2DPartialU f p q (classMass W (M x').weights)
        (classMass U (M x').weights) • classMassCLM U).comp dM) + lam • ddX +
        fderiv ℝ (coherencePenalty P groups) x') x' :=
  hasFDerivAt_tapSmoothObjective_aux
    (hasFDerivAt_closedFormDist hf hf1 W U hp0 hq0 hpq (M x').weights) hM lam hdX P groups

theorem hasFDerivAt_tapSmoothObjective_of_pos [Finite ι] [Finite κ] {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0) (W U : Finset κ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {M : (ι → ℝ) → StdSimplex ℝ κ}
    {dM : (ι → ℝ) →L[ℝ] (κ → ℝ)} {x' : ι → ℝ} (hpos : ((M x').weights : κ → ℝ) ∈
      {y : κ → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧ classMass W y + classMass U y < 1})
    (hM : HasFDerivAt (fun z ↦ ((M z).weights : κ → ℝ)) dM x') (lam : ℝ)
    {dX : (ι → ℝ) → (ι → ℝ) → ℝ} {ddX : (ι → ℝ) →L[ℝ] ℝ} {x : ι → ℝ}
    (hdX : HasFDerivAt (fun z ↦ dX z x) ddX x') (P : ℝ) (groups : Fin C → Finset ι) :
    HasFDerivAt (tapSmoothObjective f W U p q M lam dX P groups x)
      (((closedForm2DPartialW f p q (classMass W (M x').weights) (classMass U (M x').weights) •
        classMassCLM W + closedForm2DPartialU f p q (classMass W (M x').weights)
        (classMass U (M x').weights) • classMassCLM U).comp dM) + lam • ddX +
        fderiv ℝ (coherencePenalty P groups) x') x' :=
  hasFDerivAt_tapSmoothObjective_aux
    (hasFDerivAt_closedFormDist_of_pos hf hf1 W U hp0 hq0 hpq hpos) hM lam hdX P groups

theorem contDiff_tapSmoothObjective [Fintype ι] [Fintype κ] {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf1 : f 1 = 0) (W U : Finset κ) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {M : (ι → ℝ) → StdSimplex ℝ κ} (hM : ContDiff ℝ 1 fun z ↦ ((M z).weights : κ → ℝ)) (lam : ℝ)
    {dX : (ι → ℝ) → (ι → ℝ) → ℝ} (x : ι → ℝ) (hdX : ContDiff ℝ 1 fun z ↦ dX z x) (P : ℝ)
    (groups : Fin C → Finset ι) :
    ContDiff ℝ 1 (tapSmoothObjective f W U p q M lam dX P groups x) := by
  rw [funext (tapSmoothObjective_def f W U p q M lam dX P groups x)]
  exact (((contDiff_closedFormDist hf hf1 W U hp0 hq0 hpq).comp hM).add
    (contDiff_const.mul hdX)).add ((contDiff_coherencePenalty P groups).of_le le_top)

theorem contDiffOn_tapSmoothObjective_of_pos [Fintype ι] [Fintype κ] {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf1 : f 1 = 0) (W U : Finset κ) {p q : ℝ} (hp0 : 0 < p)
    (hq0 : 0 < q) (hpq : p + q < 1) {M : (ι → ℝ) → StdSimplex ℝ κ} {s : Set (ι → ℝ)}
    (hpos : ∀ x' ∈ s, ((M x').weights : κ → ℝ) ∈
      {y : κ → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧ classMass W y + classMass U y < 1})
    (hM : ContDiffOn ℝ 1 (fun z ↦ ((M z).weights : κ → ℝ)) s) (lam : ℝ)
    {dX : (ι → ℝ) → (ι → ℝ) → ℝ} (x : ι → ℝ) (hdX : ContDiffOn ℝ 1 (fun z ↦ dX z x) s)
    (P : ℝ) (groups : Fin C → Finset ι) :
    ContDiffOn ℝ 1 (tapSmoothObjective f W U p q M lam dX P groups x) s := by
  rw [funext (tapSmoothObjective_def f W U p q M lam dX P groups x)]
  exact (((contDiffOn_closedFormDist_of_pos hf hf1 W U hp0 hq0 hpq).comp hM hpos).add
    (contDiffOn_const.mul hdX)).add
    ((contDiff_coherencePenalty P groups).of_le le_top).contDiffOn

theorem contDiffOn_tapSmoothObjective_kl [Fintype ι] [Fintype κ] (W U : Finset κ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {M : (ι → ℝ) → StdSimplex ℝ κ}
    {s : Set (ι → ℝ)} (hpos : ∀ x' ∈ s, ((M x').weights : κ → ℝ) ∈
      {y : κ → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧ classMass W y + classMass U y < 1})
    (hM : ContDiffOn ℝ 1 (fun z ↦ ((M z).weights : κ → ℝ)) s) (lam : ℝ)
    {dX : (ι → ℝ) → (ι → ℝ) → ℝ} (x : ι → ℝ) (hdX : ContDiffOn ℝ 1 (fun z ↦ dX z x) s)
    (P : ℝ) (groups : Fin C → Finset ι) : ContDiffOn ℝ 1
      (tapSmoothObjective (fun t ↦ t * Real.log t) W U p q M lam dX P groups x) s := by
  rw [funext (tapSmoothObjective_def (fun t ↦ t * Real.log t) W U p q M lam dX P groups x)]
  exact (((contDiffOn_closedFormDist_kl W U hp0 hq0 hpq).comp hM hpos).add
    (contDiffOn_const.mul hdX)).add
    ((contDiff_coherencePenalty P groups).of_le le_top).contDiffOn
end TapObjective

/-! ### 3. Masked Gradient Descent and Masked Adam Rollout Invariants -/

section MaskedGD
variable {ι : Type*} (l u : ι → ℝ) [∀ i, Decidable (l i = u i)]

/-- Single masked gradient descent step leaving immutable coordinates (`l i = u i`) fixed. -/
def maskedGdStep (α : ℝ) (g x : ι → ℝ) : ι → ℝ := fun i ↦ x i - α * maskedGrad l u g i
theorem maskedGdStep_def (α : ℝ) (g x : ι → ℝ) :
    maskedGdStep l u α g x = fun i ↦ x i - α * maskedGrad l u g i := by rfl
@[simp] theorem maskedGdStep_apply (α : ℝ) (g x : ι → ℝ) (i : ι) :
    maskedGdStep l u α g x i = x i - α * maskedGrad l u g i := by rfl

theorem maskedGdStep_immutable_eq (α : ℝ) (g x : ι → ℝ) {j : ι} (hj : l j = u j) :
    maskedGdStep l u α g x j = x j := by
  rw [maskedGdStep_apply, maskedGrad_eq_zero_of_eq l u g hj, mul_zero, sub_zero]

/-- `n`-step masked gradient descent rollout (`Algorithm 1`, lines 379–386). -/
def maskedGdRollout (α : ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, x => x
  | n + 1, x => let cur := maskedGdRollout α grad n x; maskedGdStep l u α (grad n cur) cur
@[simp] theorem maskedGdRollout_zero (α : ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    maskedGdRollout l u α grad 0 x = x := by rw [maskedGdRollout]
@[simp] theorem maskedGdRollout_succ (α : ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ)
    (x : ι → ℝ) : maskedGdRollout l u α grad (n + 1) x = maskedGdStep l u α
      (grad n (maskedGdRollout l u α grad n x)) (maskedGdRollout l u α grad n x) := by
  rw [maskedGdRollout]

theorem maskedGdRollout_immutable_eq (α : ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ)
    (x : ι → ℝ) {j : ι} (hj : l j = u j) : maskedGdRollout l u α grad n x j = x j := by
  induction n with
  | zero => simp
  | succ n ih => rw [maskedGdRollout_succ, maskedGdStep_immutable_eq l u α _ _ hj, ih]
end MaskedGD

theorem maskedAdamRollout_firstMoment_eq_zero {ι : Type*} (cfg : AdamParams) (l u : ι → ℝ)
    [∀ i, Decidable (l i = u i)] (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (x : ι → ℝ) {j : ι}
    (hj : l j = u j) : (adamRollout cfg (fun k θ ↦ maskedGrad l u (grad k θ)) n
      (AdamState.init x)).firstMoment j = 0 := by
  induction n with | zero => simp | succ n ih =>
    rw [adamRollout_succ]
    exact adamStep_firstMoment_of_zero cfg _ _ j ih (maskedGrad_eq_zero_of_eq l u _ hj)

theorem maskedAdamRollout_immutable_eq {ι : Type*} (cfg : AdamParams) (l u : ι → ℝ)
    [∀ i, Decidable (l i = u i)] (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (x : ι → ℝ) {j : ι}
    (hj : l j = u j) : (adamRollout cfg (fun k θ ↦ maskedGrad l u (grad k θ)) n
      (AdamState.init x)).params j = x j := by
  induction n with | zero => simp | succ n ih =>
    rw [adamRollout_succ]; exact (adamStep_params_of_zero cfg _ _ j
      (maskedAdamRollout_firstMoment_eq_zero cfg l u grad n x hj)
      (maskedGrad_eq_zero_of_eq l u _ hj)).trans ih

theorem maskedAdamFeedback_immutable_eq {ι : Type*} (cfg : AdamParams) (l u : ι → ℝ)
    [∀ i, Decidable (l i = u i)] (grad : (ι → ℝ) → (ι → ℝ)) (n : ℕ) (x : ι → ℝ) {j : ι}
    (hj : l j = u j) :
    (adamFeedback cfg (fun θ ↦ maskedGrad l u (grad θ)) n x).params j = x j := by
  rw [adamFeedback_def]; exact maskedAdamRollout_immutable_eq cfg l u (fun _ ↦ grad) n x hj

theorem abs_maskedAdamRollout_params_sub_le {ι : Type*} (cfg : AdamParams) (l u : ι → ℝ)
    [∀ i, Decidable (l i = u i)] (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (x : ι → ℝ) (i : ι)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) : |(adamRollout cfg
      (fun k θ ↦ maskedGrad l u (grad k θ)) n (AdamState.init x)).params i - x i| ≤
      (n : ℝ) * cfg.lr :=
  abs_adamRollout_init_params_sub_le_of_beta_eq cfg _ n x i hcfg hβ

/-! ### 4. Coherence Specification and Conditioner Projection `cond` -/

/-- Coherence predicate (`main.tex`, lines 365 & 1206). -/
def IsCoherent {ι : Type*} {C : ℕ} (boolCoords intCoords : Finset ι)
    (groups : Fin C → Finset ι) (x : ι → ℝ) : Prop :=
  (∀ i ∈ boolCoords, x i = 0 ∨ x i = 1) ∧ (∀ i ∈ intCoords, ∃ k : ℤ, x i = k) ∧
    (∀ c : Fin C, ∃ j₀ ∈ groups c, x j₀ = 1 ∧ ∀ j ∈ groups c, j ≠ j₀ → x j = 0)
theorem isCoherent_def {ι : Type*} {C : ℕ} (boolCoords intCoords : Finset ι)
    (groups : Fin C → Finset ι) (x : ι → ℝ) : IsCoherent boolCoords intCoords groups x =
      ((∀ i ∈ boolCoords, x i = 0 ∨ x i = 1) ∧ (∀ i ∈ intCoords, ∃ k : ℤ, x i = k) ∧
        (∀ c : Fin C, ∃ j₀ ∈ groups c, x j₀ = 1 ∧ ∀ j ∈ groups c, j ≠ j₀ → x j = 0)) := by rfl

theorem isCoherent_iff_ite {ι : Type*} [DecidableEq ι] {C : ℕ} (boolCoords intCoords : Finset ι)
    (groups : Fin C → Finset ι) (x : ι → ℝ) : IsCoherent boolCoords intCoords groups x ↔
      (∀ i ∈ boolCoords, x i = 0 ∨ x i = 1) ∧ (∀ i ∈ intCoords, ∃ k : ℤ, x i = k) ∧
        (∀ c : Fin C, ∃ j₀ ∈ groups c, ∀ j ∈ groups c, x j = if j = j₀ then 1 else 0) := by
  rw [isCoherent_def]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun c ↦ exists_congr fun j₀ ↦ and_congr_right fun hj₀ ↦
      ⟨fun ⟨h1, h0⟩ j hj ↦ by split_ifs with heq <;> [exact heq ▸ h1; exact h0 j hj heq],
       fun h ↦ ⟨by simpa using h j₀ hj₀, fun j hj hne ↦ by simpa [hne] using h j hj⟩⟩

/-- Argmax coordinate in a nonempty categorical group `s`. -/
def argmaxGroup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) : ι :=
  Classical.choose (Finset.exists_max_image s x hs)
theorem argmaxGroup_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) :
    argmaxGroup s hs x = Classical.choose (Finset.exists_max_image s x hs) := by rfl
theorem argmaxGroup_mem {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) :
    argmaxGroup s hs x ∈ s := (Classical.choose_spec (Finset.exists_max_image s x hs)).1
theorem le_argmaxGroup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) :
    ∀ j ∈ s, x j ≤ x (argmaxGroup s hs x) :=
  (Classical.choose_spec (Finset.exists_max_image s x hs)).2

theorem argmaxGroup_eq_of_one_hot {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x : ι → ℝ}
    {j₀ : ι} (hj₀ : j₀ ∈ s) (h1 : x j₀ = 1) (h0 : ∀ j ∈ s, j ≠ j₀ → x j = 0) :
    argmaxGroup s hs x = j₀ := by
  by_contra hne; have := le_argmaxGroup s hs x j₀ hj₀; have := h0 _ (argmaxGroup_mem s hs x) hne
  linarith

theorem int_le_round_le_of_mem_Icc {a b : ℤ} {t : ℝ} (hla : (a : ℝ) ≤ t) (htb : t ≤ (b : ℝ)) :
    a ≤ round t ∧ round t ≤ b := by
  rw [round_eq t]; have hlt : ⌊t + 1 / 2⌋ < b + 1 := Int.floor_lt.mpr (by push_cast; linarith)
  exact ⟨Int.le_floor.mpr (by linarith), by omega⟩

section RoundCoherent
variable {ι : Type*} [DecidableEq ι] {C : ℕ}
  (boolCoords intCoords : Finset ι) (groups : Fin C → Finset ι)

/-- Conditioner projection `cond` (`main.tex`, lines 371, 387, 1206). -/
def roundCoherent (x : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ boolCoords then if (1 / 2 : ℝ) ≤ x i then 1 else 0
  else if i ∈ intCoords then (round (x i) : ℝ)
  else if h : ∃ c : Fin C, i ∈ groups c then
    if i = argmaxGroup (groups (Classical.choose h)) ⟨i, Classical.choose_spec h⟩ x then 1 else 0
  else x i
theorem roundCoherent_def (x : ι → ℝ) (i : ι) : roundCoherent boolCoords intCoords groups x i =
    if i ∈ boolCoords then if (1 / 2 : ℝ) ≤ x i then 1 else 0
    else if i ∈ intCoords then (round (x i) : ℝ)
    else if h : ∃ c : Fin C, i ∈ groups c then if i = argmaxGroup
      (groups (Classical.choose h)) ⟨i, Classical.choose_spec h⟩ x then 1 else 0
    else x i := by rfl

theorem roundCoherent_apply_bool (x : ι → ℝ) {i : ι} (hi : i ∈ boolCoords) :
    roundCoherent boolCoords intCoords groups x i = if (1 / 2 : ℝ) ≤ x i then 1 else 0 := by
  rw [roundCoherent_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

theorem roundCoherent_apply_int (x : ι → ℝ) {i : ι} (hiB : i ∉ boolCoords) (hiI : i ∈ intCoords) :
    roundCoherent boolCoords intCoords groups x i = (round (x i) : ℝ) := by
  rw [roundCoherent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hiB,
    ite_eq_left_iff.mpr fun h ↦ absurd hiI h]

theorem roundCoherent_apply_group (hgg : Pairwise fun c₁ c₂ ↦ Disjoint (groups c₁) (groups c₂))
    (x : ι → ℝ) {c : Fin C} {i : ι} (hiB : i ∉ boolCoords) (hiI : i ∉ intCoords)
    (hic : i ∈ groups c) (hs : (groups c).Nonempty) :
    roundCoherent boolCoords intCoords groups x i =
      if i = argmaxGroup (groups c) hs x then 1 else 0 := by
  rw [roundCoherent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hiB,
    ite_eq_right_iff.mpr fun h ↦ absurd h hiI]
  split
  · rename_i hex; obtain rfl : Classical.choose hex = c := by
      by_contra hne; exact Finset.disjoint_left.mp (hgg hne) (Classical.choose_spec hex) hic
    rfl
  · rename_i hnex; exact absurd ⟨c, hic⟩ hnex

theorem roundCoherent_apply_other (x : ι → ℝ) {i : ι} (hiB : i ∉ boolCoords) (hiI : i ∉ intCoords)
    (hiG : ∀ c : Fin C, i ∉ groups c) : roundCoherent boolCoords intCoords groups x i = x i := by
  rw [roundCoherent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hiB,
    ite_eq_right_iff.mpr fun h ↦ absurd h hiI]
  split
  · rename_i hex; exact absurd (Classical.choose_spec hex) (hiG (Classical.choose hex))
  · rfl

theorem roundCoherent_isCoherent (hbi : Disjoint boolCoords intCoords)
    (hbg : ∀ c, Disjoint boolCoords (groups c)) (hig : ∀ c, Disjoint intCoords (groups c))
    (hgg : Pairwise fun c₁ c₂ ↦ Disjoint (groups c₁) (groups c₂))
    (hne : ∀ c, (groups c).Nonempty) (x : ι → ℝ) :
    IsCoherent boolCoords intCoords groups (roundCoherent boolCoords intCoords groups x) ∧
      (∀ c : Fin C, ∀ j ∈ groups c,
        roundCoherent boolCoords intCoords groups x j = 1 → ∀ k ∈ groups c, x k ≤ x j) := by
  have hg : ∀ c j, j ∈ groups c → roundCoherent boolCoords intCoords groups x j =
      if j = argmaxGroup (groups c) (hne c) x then 1 else 0 := fun c j hj ↦
    roundCoherent_apply_group boolCoords intCoords groups hgg x
      (Finset.disjoint_right.mp (hbg c) hj) (Finset.disjoint_right.mp (hig c) hj) hj (hne c)
  refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun c ↦ ?_⟩, fun c j hj hj1 k hk ↦ ?_⟩
  · rw [roundCoherent_apply_bool boolCoords intCoords groups x hi]; split_ifs <;> simp
  · exact ⟨round (x i), roundCoherent_apply_int boolCoords intCoords groups x
      (Finset.disjoint_right.mp hbi hi) hi⟩
  · exact ⟨argmaxGroup (groups c) (hne c) x, argmaxGroup_mem _ (hne c) x,
      by rw [hg c _ (argmaxGroup_mem _ _ _)]; simp,
      fun j hj hne_j ↦ by rw [hg c j hj]; simp [hne_j]⟩
  · rw [hg c j hj] at hj1; split_ifs at hj1 with harg
    · exact harg ▸ le_argmaxGroup (groups c) (hne c) x k hk
    · norm_num at hj1

theorem roundCoherent_immutable_eq (hgg : Pairwise fun c₁ c₂ ↦ Disjoint (groups c₁) (groups c₂))
    {x x' : ι → ℝ} (hx : IsCoherent boolCoords intCoords groups x) {j : ι}
    (hxeq : x' j = x j) (hgrp : ∀ c, j ∈ groups c → ∀ i ∈ groups c, x' i = x i) :
    roundCoherent boolCoords intCoords groups x' j = x j := by
  rw [isCoherent_def] at hx; rcases hx with ⟨hxB, hxI, hxG⟩
  by_cases hjB : j ∈ boolCoords
  · rw [roundCoherent_apply_bool boolCoords intCoords groups x' hjB, hxeq]
    rcases hxB j hjB with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  · by_cases hjI : j ∈ intCoords
    · obtain ⟨k, hk⟩ := hxI j hjI
      rw [roundCoherent_apply_int boolCoords intCoords groups x' hjB hjI, hxeq, hk, round_intCast]
    · by_cases hjG : ∃ c : Fin C, j ∈ groups c
      · obtain ⟨c, hjc⟩ := hjG; obtain ⟨j₀, hj₀, h1, h0⟩ := hxG c
        rw [roundCoherent_apply_group boolCoords intCoords groups hgg x' hjB hjI hjc ⟨j, hjc⟩,
          argmaxGroup_eq_of_one_hot ⟨j, hjc⟩ hj₀ ((hgrp c hjc j₀ hj₀).trans h1)
            fun i hi hne ↦ (hgrp c hjc i hi).trans (h0 i hi hne)]
        split_ifs with h <;> [exact (h ▸ h1).symm; exact (h0 j hjc h).symm]
      · push Not at hjG
        rw [roundCoherent_apply_other boolCoords intCoords groups x' hjB hjI hjG, hxeq]

theorem roundCoherent_eq_self_of_isCoherent
    (hgg : Pairwise fun c₁ c₂ ↦ Disjoint (groups c₁) (groups c₂)) {x : ι → ℝ}
    (hx : IsCoherent boolCoords intCoords groups x) :
    roundCoherent boolCoords intCoords groups x = x := funext fun _ ↦
  roundCoherent_immutable_eq boolCoords intCoords groups hgg hx rfl fun _ _ _ _ ↦ rfl

theorem roundCoherent_idem (hbi : Disjoint boolCoords intCoords)
    (hbg : ∀ c, Disjoint boolCoords (groups c)) (hig : ∀ c, Disjoint intCoords (groups c))
    (hgg : Pairwise fun c₁ c₂ ↦ Disjoint (groups c₁) (groups c₂))
    (hne : ∀ c, (groups c).Nonempty) (x : ι → ℝ) :
    roundCoherent boolCoords intCoords groups (roundCoherent boolCoords intCoords groups x) =
      roundCoherent boolCoords intCoords groups x :=
  roundCoherent_eq_self_of_isCoherent boolCoords intCoords groups hgg
    (roundCoherent_isCoherent boolCoords intCoords groups hbi hbg hig hgg hne x).1

theorem roundCoherent_bool_mem_box {l u x' : ι → ℝ} {j : ι} (hj : j ∈ boolCoords)
    (hl : l j = 0) (hu : u j = 1) : l j ≤ roundCoherent boolCoords intCoords groups x' j ∧
      roundCoherent boolCoords intCoords groups x' j ≤ u j := by
  rw [roundCoherent_apply_bool boolCoords intCoords groups x' hj, hl, hu]; split_ifs <;> norm_num

theorem roundCoherent_int_mem_box {l u x' : ι → ℝ} {j : ι} (hjB : j ∉ boolCoords)
    (hjI : j ∈ intCoords) {a b : ℤ} (hl : l j = a) (hu : u j = b)
    (hxj : l j ≤ x' j ∧ x' j ≤ u j) : l j ≤ roundCoherent boolCoords intCoords groups x' j ∧
      roundCoherent boolCoords intCoords groups x' j ≤ u j := by
  rw [roundCoherent_apply_int boolCoords intCoords groups x' hjB hjI, hl, hu]
  have hr := int_le_round_le_of_mem_Icc (hl ▸ hxj.1) (hu ▸ hxj.2)
  exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩

theorem roundCoherent_mem_boxActionableSet {l u x' : ι → ℝ} (hx' : x' ∈ boxActionableSet l u)
    (hbool : ∀ j ∈ boolCoords, l j = 0 ∧ u j = 1)
    (hint : ∀ j ∈ intCoords, (∃ a : ℤ, l j = a) ∧ (∃ b : ℤ, u j = b))
    (hgrp : ∀ c, ∀ j ∈ groups c, l j = 0 ∧ u j = 1) :
    roundCoherent boolCoords intCoords groups x' ∈ boxActionableSet l u := by
  rw [mem_boxActionableSet_iff] at hx' ⊢; intro j
  by_cases hjB : j ∈ boolCoords
  · exact roundCoherent_bool_mem_box boolCoords intCoords groups hjB
      (hbool j hjB).1 (hbool j hjB).2
  · by_cases hjI : j ∈ intCoords
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hint j hjI
      exact roundCoherent_int_mem_box boolCoords intCoords groups hjB hjI ha hb (hx' j)
    · by_cases hjG : ∃ c : Fin C, j ∈ groups c
      · rw [roundCoherent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjB,
          ite_eq_right_iff.mpr fun h ↦ absurd h hjI]
        split
        · rename_i hex; obtain ⟨hl, hu⟩ := hgrp _ j (Classical.choose_spec hex)
          rw [hl, hu]; split_ifs <;> norm_num
        · rename_i hnex; exact absurd hjG hnex
      · push Not at hjG
        rw [roundCoherent_apply_other boolCoords intCoords groups x' hjB hjI hjG]; exact hx' j
end RoundCoherent

/-! ### 5. Step-2 Calibration, Algorithm 1 Soundness, and Non-Vacuity Witness -/

section Calibration
variable {𝒳 ι : Type*} [Fintype ι] {N : ℕ}
variable (V : 𝒳 → 𝒳 → ℝ) (M : 𝒳 → StdSimplex ℝ ι) (pairs : Fin N → 𝒳 × 𝒳)

/-- Number of calibration pairs failing verification at cutoff `γ` (`main.tex`, line 415). -/
def calibrationEmpiricalExceedCount (γ : ℝ) : ℕ :=
  (Finset.univ.filter fun r : Fin N ↦ γ ≤ verifierDiscrepancy V M (pairs r).1 (pairs r).2).card
theorem calibrationEmpiricalExceedCount_def (γ : ℝ) :
    calibrationEmpiricalExceedCount V M pairs γ = (Finset.univ.filter fun r : Fin N ↦
      γ ≤ verifierDiscrepancy V M (pairs r).1 (pairs r).2).card := by rfl

theorem calibrationEmpiricalExceedCount_antitone {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    calibrationEmpiricalExceedCount V M pairs γ₂ ≤
      calibrationEmpiricalExceedCount V M pairs γ₁ := by
  rw [calibrationEmpiricalExceedCount_def, calibrationEmpiricalExceedCount_def]
  exact Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, hγ.trans (Finset.mem_filter.mp hr).2⟩

/-- Empirical calibration criterion (`main.tex`, line 415). -/
def IsValidVerificationThreshold (α γ : ℝ) : Prop :=
  (calibrationEmpiricalExceedCount V M pairs γ : ℝ) ≤ α * (N : ℝ)
theorem isValidVerificationThreshold_def (α γ : ℝ) :
    IsValidVerificationThreshold V M pairs α γ =
      ((calibrationEmpiricalExceedCount V M pairs γ : ℝ) ≤ α * (N : ℝ)) := by rfl
@[simp] theorem isValidVerificationThreshold_iff {V : 𝒳 → 𝒳 → ℝ} {M : 𝒳 → StdSimplex ℝ ι}
    {pairs : Fin N → 𝒳 × 𝒳} {α γ : ℝ} : IsValidVerificationThreshold V M pairs α γ ↔
      (calibrationEmpiricalExceedCount V M pairs γ : ℝ) ≤ α * (N : ℝ) := by
  rw [isValidVerificationThreshold_def]

theorem IsValidVerificationThreshold.mono_threshold {V : 𝒳 → 𝒳 → ℝ} {M : 𝒳 → StdSimplex ℝ ι}
    {pairs : Fin N → 𝒳 × 𝒳} {α γ₁ γ₂ : ℝ} (h : IsValidVerificationThreshold V M pairs α γ₁)
    (hγ : γ₁ ≤ γ₂) : IsValidVerificationThreshold V M pairs α γ₂ := by
  rw [isValidVerificationThreshold_iff] at h ⊢
  exact le_trans (Nat.cast_le.mpr (calibrationEmpiricalExceedCount_antitone V M pairs hγ)) h

private lemma exists_split_finset_top (f : Fin N → ℝ) (k : ℕ) :
    ∃ S : Finset (Fin N), S.card = N - min k N ∧ ∀ r ∈ S, ∀ u ∉ S, f r ≤ f u := by
  induction k with
  | zero => exact ⟨Finset.univ, by simp, fun _ _ u hu ↦ absurd (Finset.mem_univ u) hu⟩
  | succ k ih =>
    obtain ⟨S, hcard, hmax⟩ := ih
    by_cases hS : S.Nonempty
    · have hklt : k < N := by have : 0 < N - min k N := hcard ▸ Finset.card_pos.mpr hS; omega
      obtain ⟨u₀, hu₀, hu₀_max⟩ := Finset.exists_max_image S f hS
      refine ⟨S.erase u₀, by rw [Finset.card_erase_of_mem hu₀, hcard]; omega, fun r hr u hu ↦ ?_⟩
      have hrS := Finset.mem_of_mem_erase hr
      rcases eq_or_ne u u₀ with rfl | hu0
      · exact hu₀_max r hrS
      · exact hmax r hrS u (fun h ↦ hu (Finset.mem_erase.mpr ⟨hu0, h⟩))
    · have h0 : N - min k N = 0 := by
        rw [← hcard, Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact ⟨S, by rw [show min (k + 1) N = min k N by omega]; exact hcard, hmax⟩

theorem exists_isValidVerificationThreshold {α : ℝ} (hα : 0 ≤ α) :
    ∃ γ > 0, IsValidVerificationThreshold V M pairs α γ := by
  let γ : ℝ := 1 + ∑ r : Fin N, verifierDiscrepancy V M (pairs r).1 (pairs r).2
  have hzero : calibrationEmpiricalExceedCount V M pairs γ = 0 := by
    rw [calibrationEmpiricalExceedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _; rw [not_le]; linarith [Finset.single_le_sum
      (fun s _ ↦ verifierDiscrepancy_nonneg V M (pairs s).1 (pairs s).2) (Finset.mem_univ r)]
  exact ⟨γ, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun r _ ↦
    verifierDiscrepancy_nonneg V M (pairs r).1 (pairs r).2),
    isValidVerificationThreshold_iff.mpr (by
      rw [hzero, Nat.cast_zero]; exact mul_nonneg hα (Nat.cast_nonneg N))⟩

/-- Empirical `(1 - α)`-quantile calibration (`main.tex`, line 415). -/
theorem exists_quantile_threshold (hN : 0 < N) {α η : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hη : 0 < η) :
    ∃ (γ : ℝ) (r₀ : Fin N), 0 < γ ∧ IsValidVerificationThreshold V M pairs α γ ∧
      verifierDiscrepancy V M (pairs r₀).1 (pairs r₀).2 < γ ∧
      γ ≤ verifierDiscrepancy V M (pairs r₀).1 (pairs r₀).2 + η ∧
      N - Nat.floor (α * (N : ℝ)) ≤ (Finset.univ.filter fun r : Fin N ↦
        verifierDiscrepancy V M (pairs r).1 (pairs r).2 < γ).card ∧
      Nat.floor (α * (N : ℝ)) ≤ (Finset.univ.filter fun r : Fin N ↦
        γ - η ≤ verifierDiscrepancy V M (pairs r).1 (pairs r).2).card := by
  let d : Fin N → ℝ := fun r ↦ verifierDiscrepancy V M (pairs r).1 (pairs r).2
  let k : ℕ := Nat.floor (α * (N : ℝ))
  have hk_lt : k < N := (Nat.floor_lt (mul_nonneg hα0 (Nat.cast_nonneg N))).mpr
    (by nlinarith [show (0 : ℝ) < (N : ℝ) by exact_mod_cast hN])
  obtain ⟨S, hcard, hmax⟩ := exists_split_finset_top d k
  have hScard : S.card = N - k := by rw [hcard, min_eq_left hk_lt.le]
  obtain ⟨r₀, hr₀, hr₀_max⟩ := Finset.exists_max_image S d (Finset.card_pos.mp (by omega))
  let γ : ℝ := d r₀ + η
  have hS_pass : S ⊆ Finset.univ.filter fun r : Fin N ↦ d r < γ := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, (hr₀_max r hr).trans_lt (lt_add_of_pos_right _ hη)⟩
  have hSc_tail : Sᶜ ⊆ Finset.univ.filter fun r : Fin N ↦ γ - η ≤ d r := fun r hr ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, by simpa [γ] using hmax r₀ hr₀ r (Finset.mem_compl.mp hr)⟩
  have hSc_card : Sᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
  have hexceed : calibrationEmpiricalExceedCount V M pairs γ ≤ k := by
    rw [calibrationEmpiricalExceedCount_def]
    exact (Finset.card_le_card fun r hr ↦ Finset.mem_compl.mpr fun hrS ↦ not_le_of_gt
      (Finset.mem_filter.mp (hS_pass hrS)).2 (Finset.mem_filter.mp hr).2).trans_eq hSc_card
  exact ⟨γ, r₀, add_pos_of_nonneg_of_pos (verifierDiscrepancy_nonneg _ _ _ _) hη,
    isValidVerificationThreshold_iff.mpr ((Nat.cast_le.mpr hexceed).trans
      (Nat.floor_le (mul_nonneg hα0 (Nat.cast_nonneg N)))),
    lt_add_of_pos_right _ hη, le_rfl, hScard ▸ Finset.card_le_card hS_pass,
    hSc_card.symm.trans_le (Finset.card_le_card hSc_tail)⟩
end Calibration

/-- **Algorithm 1 end-to-end soundness**. -/
theorem algorithm_step_sound {ι κ : Type*} [Fintype κ] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {W U : Finset κ} (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (dX : (ι → ℝ) → (ι → ℝ) → ℝ) (l u : ι → ℝ) (y M : (ι → ℝ) → StdSimplex ℝ κ)
    (V : (ι → ℝ) → (ι → ℝ) → ℝ) {ε δM η δ γ : ℝ} {x x' : ι → ℝ} (hdX : dX x x' ≤ ε)
    (hbox : x' ∈ boxActionableSet l u) (hM : closedFormDist f W U p q (M x').weights ≤ δM)
    (hverif : IsVerified V M γ x x') (hη : 0 ≤ η) (hδ : δM + η ≤ δ)
    (hbridge : IsVerified V M γ x x' → targetDistance f (y x') (targetSet W U p q) ≤
      targetDistance f (M x') (targetSet W U p q) + ENNReal.ofReal η) :
    IsTrustworthyActionablePerturbation dX (fun _ ↦ boxActionableSet l u) y f
        (targetSet W U p q) ε δ x x' ∧ |V x x' - sameClassProbEst M x x'| < γ := by
  have hδM0 : 0 ≤ δM := (closedFormDist_nonneg hf_cvx hf1 hWU hp0 hq0 hpq (M x')).trans hM
  have hM_dist : targetDistance f (M x') (targetSet W U p q) ≤ ENNReal.ofReal δM := by
    rw [targetDistance_eq_ofReal_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq (M x')]
    exact ENNReal.ofReal_le_ofReal hM
  have hy_dist : targetDistance f (y x') (targetSet W U p q) ≤ ENNReal.ofReal δ :=
    (hbridge hverif).trans <| (add_le_add hM_dist le_rfl).trans <|
      (ENNReal.ofReal_add hδM0 hη).symm.trans_le (ENNReal.ofReal_le_ofReal hδ)
  exact ⟨isTrustworthyActionablePerturbation_iff.mpr ⟨hdX, ⟨by linarith, hy_dist⟩, hbox⟩,
    by simpa [isVerified_iff, verifierDiscrepancy_def] using hverif⟩

/-- KL-divergence specialization of `algorithm_step_sound`. -/
theorem algorithm_step_sound_kl {ι κ : Type*} [Fintype κ] {W U : Finset κ}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (dX : (ι → ℝ) → (ι → ℝ) → ℝ) (l u : ι → ℝ) (y M : (ι → ℝ) → StdSimplex ℝ κ)
    (V : (ι → ℝ) → (ι → ℝ) → ℝ) {ε δM η δ γ : ℝ} {x x' : ι → ℝ} (hdX : dX x x' ≤ ε)
    (hbox : x' ∈ boxActionableSet l u)
    (hM : closedFormDist (fun t ↦ t * Real.log t) W U p q (M x').weights ≤ δM)
    (hverif : IsVerified V M γ x x') (hη : 0 ≤ η) (hδ : δM + η ≤ δ)
    (hbridge : IsVerified V M γ x x' → targetDistance (fun t ↦ t * Real.log t) (y x')
      (targetSet W U p q) ≤ targetDistance (fun t ↦ t * Real.log t) (M x') (targetSet W U p q) +
      ENNReal.ofReal η) : IsTrustworthyActionablePerturbation dX (fun _ ↦ boxActionableSet l u) y
        (fun t ↦ t * Real.log t) (targetSet W U p q) ε δ x x' ∧
      |V x x' - sameClassProbEst M x x'| < γ := by
  refine algorithm_step_sound Real.convexOn_mul_log (by norm_num) ?_ hWU hW hp0 hq0 hpq dX l u y M
    V hdX hbox hM hverif hη hδ hbridge
  simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- End-to-end concrete `Fin 4` non-vacuity witness exercising `boxActionableSet`,
`maskedAdamRollout`, `roundCoherent`, `IsCoherent`, `IsVerified`, and
`IsTrustworthyActionablePerturbation`. -/
theorem exists_fin_four_tap_algorithm_witness :
    let boolCoords : Finset (Fin 4) := {1}; let intCoords : Finset (Fin 4) := {0}
    let groups : Fin 1 → Finset (Fin 4) := fun _ ↦ {2, 3}
    let l : Fin 4 → ℝ := ![5, 0, 0, 0]; let u : Fin 4 → ℝ := ![5, 1, 1, 1]
    let x : Fin 4 → ℝ := ![5, 0, 1, 0]
    let cfg : AdamParams := { lr := 1, beta1 := 1 / 2, beta2 := 1 / 2, eps := 1 }
    let grad : ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun _ _ ↦ ![7, -1, 1, -2]
    let xRaw : Fin 4 → ℝ :=
      (adamRollout cfg (fun k θ ↦ maskedGrad l u (grad k θ)) 1 (AdamState.init x)).params
    let x' : Fin 4 → ℝ := roundCoherent boolCoords intCoords groups xRaw
    let pM : (Fin 4 → ℝ) → ℝ := fun z ↦ max 0 (min 1 ((1 + z 1 + z 3) / 4))
    let hMprob : ∀ z, IsProbDist (![pM z, 1 - pM z] : Fin 2 → ℝ) := fun z ↦ isProbDist_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith [le_max_left (0 : ℝ) (min 1 ((1 + z 1 +
          z 3) / 4)), max_le (by norm_num : (0 : ℝ) ≤ 1) (min_le_left 1 ((1 + z 1 + z 3) / 4))],
        by simp [Fin.sum_univ_two]⟩
    let M : (Fin 4 → ℝ) → StdSimplex ℝ (Fin 2) := fun z ↦ probDistToSimplex (hMprob z)
    let V : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun _ _ ↦ 2 / 5
    let dX : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun z' z ↦ ∑ i : Fin 4, |z' i - z i|
    x ∈ boxActionableSet l u ∧ xRaw 0 = x 0 ∧ x' = ![5, 1, 0, 1] ∧ x' ≠ x ∧
      x' ∈ boxActionableSet l u ∧ IsCoherent boolCoords intCoords groups x' ∧
      IsVerified V M (1 / 10) x x' ∧
      IsTrustworthyActionablePerturbation dX (fun _ ↦ boxActionableSet l u) M
        (fun t ↦ t * Real.log t) (targetSet {0} {1} (3 / 4) (1 / 4)) 3 0 x x' := by
  intro boolCoords intCoords groups l u x cfg grad xRaw x' pM hMprob M V dX
  have hx_box : x ∈ boxActionableSet l u :=
    mem_boxActionableSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [l, u, x]
  have hraw : xRaw 0 = 5 ∧ xRaw 1 = 1 / 2 ∧ xRaw 2 = 1 / 2 ∧ xRaw 3 = 2 / 3 := by
    refine ⟨(maskedAdamRollout_immutable_eq cfg l u grad 1 x (j := 0)
      (by norm_num [l, u])).trans (by norm_num [x]), ?_, ?_, ?_⟩
    all_goals
      dsimp [xRaw]
      rw [maskedGrad_eq_self_of_ne l u _ (by norm_num [l, u])]; norm_num [x, grad, cfg]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hgg : Pairwise fun c₁ c₂ : Fin 1 ↦ Disjoint (groups c₁) (groups c₂) :=
    fun c₁ c₂ hne ↦ absurd (Subsingleton.elim c₁ c₂) hne
  have harg : argmaxGroup (groups 0) ⟨3, by simp [groups]⟩ xRaw = 3 := by
    by_contra hne
    have hm := argmaxGroup_mem (groups 0) ⟨3, by simp [groups]⟩ xRaw
    have hl := le_argmaxGroup (groups 0) ⟨3, by simp [groups]⟩ xRaw 3 (by simp [groups])
    simp only [groups, Finset.mem_insert, Finset.mem_singleton] at hm
    rw [hm.resolve_right hne, hraw.2.2.1, hraw.2.2.2] at hl; norm_num at hl
  have hx'_eq : x' = ![5, 1, 0, 1] := by
    ext i; fin_cases i
    · dsimp [x']; rw [roundCoherent_apply_int boolCoords intCoords groups xRaw
        (by simp [boolCoords]) (by simp [intCoords]), hraw.1]; norm_num
    · dsimp [x']; rw [roundCoherent_apply_bool boolCoords intCoords groups xRaw
        (by simp [boolCoords]), hraw.2.1]; norm_num
    all_goals
      dsimp [x']
      rw [roundCoherent_apply_group (c := 0) boolCoords intCoords groups hgg xRaw
        (by simp [boolCoords]) (by simp [intCoords]) (by simp [groups]) ⟨3, by simp [groups]⟩,
        harg]; norm_num
  have hx'_box : x' ∈ boxActionableSet l u :=
    mem_boxActionableSet_iff.mpr fun i ↦ by rw [hx'_eq]; fin_cases i <;> norm_num [l, u]
  have hMx : (M x).weights 0 = 1 / 4 ∧ (M x).weights 1 = 3 / 4 := by
    simp only [M, weights_probDistToSimplex, pM]; norm_num [x]
  have hMx' : (M x').weights 0 = 3 / 4 ∧ (M x').weights 1 = 1 / 4 := by
    simp only [M, weights_probDistToSimplex, pM, hx'_eq]; norm_num
  have hdist0 := targetDistance_eq_zero_of_mem (f := fun t ↦ t * Real.log t) (by norm_num)
    (mem_targetSet_iff.mpr ⟨by simp [hMx'.1], by simp [hMx'.2]⟩ :
      M x' ∈ targetSet {0} {1} (3 / 4) (1 / 4))
  refine ⟨hx_box, hraw.1.trans (by norm_num [x]), hx'_eq, fun h ↦ by
      have h1 := congrFun h 1; rw [hx'_eq] at h1; norm_num [x] at h1, hx'_box,
    (roundCoherent_isCoherent boolCoords intCoords groups (by simp [boolCoords, intCoords])
      (fun _ ↦ by simp [boolCoords, groups]) (fun _ ↦ by simp [intCoords, groups])
      hgg (fun _ ↦ ⟨3, by simp [groups]⟩) xRaw).1,
    by rw [isVerified_iff, verifierDiscrepancy_def, sameClassProbEst_def, Fin.sum_univ_two,
      hMx.1, hMx.2, hMx'.1, hMx'.2]; norm_num [V],
    isTrustworthyActionablePerturbation_iff.mpr ⟨?_, ⟨le_rfl, by rw [hdist0]; simp⟩, hx'_box⟩⟩
  rw [show dX x x' = ∑ i, |x i - x' i| from rfl, Fin.sum_univ_four, hx'_eq]; norm_num [x]

end Papers.arxiv_2405_11195
