module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, "Learning WENO
   for Entropy Stable Schemes to Solve Conservation Laws", arXiv:2403.14848,
   https://arxiv.org/abs/2403.14848, DOI: https://doi.org/10.1137/24m1697566. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2403_14848.EntropyStable
public import Papers.arxiv_2403_14848.EulerKepec
public import Papers.arxiv_2403_14848.SpWeno
public import Papers.arxiv_2403_14848.VertexSelection
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deep Sign-Preserving WENO (DSP-WENO), Stability Estimate, and TeCNO4 Entropy Stability

Formalizes under standard Lean axioms the deep sign-preserving WENO (DSP-WENO) neural
reconstruction pipeline, training objective, interface error metric, structural properties,
smooth-stencil error and jump-stability bounds, mirror-symmetry and positivity counterexamples,
and end-to-end semi-discrete TeCNO4 entropy stability theorems:

1. **MLP and softmax network**: `dspWenoMlpSpec` (`finrank ℝ dspWenoMlpSpec.Parameters = 120`) and
   `dspWenoNetwork`.
2. **Pipeline**: `dspWenoPerturbations`, `dspWenoRecon`, `dspWenoJump`, `dspWenoGridRecon`,
   `dspWenoGridJump`, and `dspWenoScaledJump`.
3. **Loss and error metric**: `dspWenoSampleLoss`, `dspWenoLoss`, and `reconErrorEh`.
4. **Properties, accuracy, stability, counterexamples**: convex-hull membership, sign-feasibility,
   consistency, scalar/vector sign properties, negation symmetry, inner-jump monotonicity, affine
   exactness, `reconMapP_smooth_error_le` and Case 2/3 bounds, three-jump stability bounds,
   mirror-symmetry counterexamples, and non-positivity witness.
5. **TeCNO4 + DSP-WENO entropy stability**: general local and periodic global entropy stability,
   linear advection, Burgers, 1D Euler KEPEC (Roe/Rusanov), and Modified Sod witness.

## Source correspondence

Formalizes `arXiv:2403.14848`: `manuscript.tex` Section 4 (`\label{sec:SP-WENO-DL}`,
`\eqref{eqn:C1_C2_calculation}`, `\eqref{eqn:net_recon}`, `\eqref{eqn:loss_func}`, Remark 2,
Sections 4.3–4.4, `\eqref{eqn:stab}`, Remark 5 `\label{rem:pos_pre}`), Section 5.1 ($\mathcal{E}_h$,
line 406), and `supplement.tex` Section SM3 (`\label{sec:sm_stability}`, `\label{lem:stability}`,
`\eqref{eqn:stability}`).
-/

@[expose] public section
open scoped Matrix
noncomputable section

namespace Papers.arxiv_2403_14848

open CompressibleEuler NumericalAnalysis.SummationByParts TauCeti.Neuromanifold

private lemma ite_true_eq' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
private lemma ite_false_eq' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

/-! ### 1. DSP-WENO ReLU MLP Architecture and Softmax Output -/

/-- Multilayer perceptron specification for DSP-WENO: depth `4`, uniform width `5` across input,
three ReLU hidden layers, and affine output layer. -/
def dspWenoMlpSpec : MLPSpec ℝ 4 := ⟨fun _ ↦ 5, fun _ x ↦ max 0 x⟩
theorem dspWenoMlpSpec_def : dspWenoMlpSpec = ⟨fun _ ↦ 5, fun _ x ↦ max 0 x⟩ := rfl
@[simp, grind =] theorem dspWenoMlpSpec_width (i : Fin 5) : dspWenoMlpSpec.width i = 5 := rfl
@[simp, grind =] theorem dspWenoMlpSpec_activation (j : Fin 3) (x : ℝ) :
    dspWenoMlpSpec.activation j x = max 0 x := rfl
/-- The trainable parameter space of `dspWenoMlpSpec` has real vector-space dimension `120`. -/
theorem finrank_dspWenoMlpSpec_parameters : Module.finrank ℝ dspWenoMlpSpec.Parameters = 120 := by
  change Module.finrank ℝ ((i : Fin 4) → Matrix (Fin 5) (Fin 5) ℝ × (Fin 5 → ℝ)) = 120
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- DSP-WENO neural network $\mathcal{N}_{\boldsymbol{\Phi}} : \mathbb{R}^5 \to \mathbb{R}^5$
applying softmax to the output logits of `dspWenoMlpSpec`. -/
def dspWenoNetwork (Φ : dspWenoMlpSpec.Parameters) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  (Finset.univ : Finset (Fin 5)).softmax (dspWenoMlpSpec.realize Φ x)
theorem dspWenoNetwork_def (Φ : dspWenoMlpSpec.Parameters) : dspWenoNetwork Φ =
    fun x ↦ (Finset.univ : Finset (Fin 5)).softmax (dspWenoMlpSpec.realize Φ x) := rfl
@[simp, grind =] theorem dspWenoNetwork_apply (Φ : dspWenoMlpSpec.Parameters) (x : Fin 5 → ℝ)
    (s : Fin 5) : dspWenoNetwork Φ x s =
      (Finset.univ : Finset (Fin 5)).softmax (dspWenoMlpSpec.realize Φ x) s := rfl
theorem dspWenoNetwork_pos (Φ : dspWenoMlpSpec.Parameters) (x : Fin 5 → ℝ) (s : Fin 5) :
    0 < dspWenoNetwork Φ x s :=
  Finset.softmax_pos (Finset.univ_nonempty (α := Fin 5)) (dspWenoMlpSpec.realize Φ x) s
theorem dspWenoNetwork_nonneg (Φ : dspWenoMlpSpec.Parameters) (x : Fin 5 → ℝ) (s : Fin 5) :
    0 ≤ dspWenoNetwork Φ x s :=
  Finset.softmax_nonneg (Finset.univ : Finset (Fin 5)) (dspWenoMlpSpec.realize Φ x) s
theorem dspWenoNetwork_le_one (Φ : dspWenoMlpSpec.Parameters) (x : Fin 5 → ℝ) (s : Fin 5) :
    dspWenoNetwork Φ x s ≤ 1 :=
  Finset.softmax_le_one (s := (Finset.univ : Finset (Fin 5))) _ (Finset.mem_univ s)
theorem sum_dspWenoNetwork (Φ : dspWenoMlpSpec.Parameters) (x : Fin 5 → ℝ) :
    ∑ s : Fin 5, dspWenoNetwork Φ x s = 1 :=
  Finset.sum_softmax (Finset.univ_nonempty (α := Fin 5)) (dspWenoMlpSpec.realize Φ x)
theorem dspWenoNetwork_isSimplexWeightOn (Φ : dspWenoMlpSpec.Parameters) (x : Fin 5 → ℝ) :
    Finset.univ.IsSimplexWeightOn (dspWenoNetwork Φ x) :=
  Finset.isSimplexWeightOn_softmax (Finset.univ_nonempty (α := Fin 5)) _

private lemma dspWenoMlpSpec_realize_of_last_weight_zero {Φ : dspWenoMlpSpec.Parameters}
    (hW : (Φ (Fin.last 3)).1 = 0) (x : Fin 5 → ℝ) :
    (dspWenoMlpSpec.realize Φ x : Fin 5 → ℝ) = (Φ (Fin.last 3)).2 := by
  have h : (dspWenoMlpSpec.realize Φ x : Fin 5 → ℝ) =
      (Φ (Fin.last 3)).1 *ᵥ dspWenoMlpSpec.evalPrefix Φ x (Fin.last 3).castSucc +
        (Φ (Fin.last 3)).2 := MLPSpec.realize_succ dspWenoMlpSpec Φ x
  rw [h, hW, Matrix.zero_mulVec, zero_add]

/-- At zero network parameters, `dspWenoNetwork 0 x` outputs the uniform simplex weight `1 / 5`. -/
theorem dspWenoNetwork_zeroParams (x : Fin 5 → ℝ) (s : Fin 5) : dspWenoNetwork 0 x s = 1 / 5 := by
  have hreal : (dspWenoMlpSpec.realize (0 : dspWenoMlpSpec.Parameters) x : Fin 5 → ℝ) =
      fun _ : Fin 5 ↦ (0 : ℝ) := dspWenoMlpSpec_realize_of_last_weight_zero rfl x
  rw [dspWenoNetwork_apply, congrFun (congrArg (Finset.univ : Finset (Fin 5)).softmax hreal) s,
    Finset.softmax_const (Finset.univ_nonempty (α := Fin 5)) (0 : ℝ) s, Finset.card_univ,
    Fintype.card_fin]; norm_num

/-! ### 2. Full DSP-WENO Reconstruction Pipeline -/

/-- DSP-WENO weight perturbation pair $(C_1, C_2) = \mathcal{V}(\mathcal{S}(X))
\mathcal{N}_{\boldsymbol{\Phi}}(\mathcal{F}(X))$ on a four-cell stencil $X$. -/
def dspWenoPerturbations (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) : ℝ × ℝ :=
  vertexConvexComb (vertexMapV X) (dspWenoNetwork Φ (featureMapF X))
theorem dspWenoPerturbations_def (Φ : dspWenoMlpSpec.Parameters) : dspWenoPerturbations Φ =
    fun X ↦ vertexConvexComb (vertexMapV X) (dspWenoNetwork Φ (featureMapF X)) := rfl
@[simp, grind =] theorem dspWenoPerturbations_apply (Φ : dspWenoMlpSpec.Parameters)
    (X : Fin 4 → ℝ) : dspWenoPerturbations Φ X =
      vertexConvexComb (vertexMapV X) (dspWenoNetwork Φ (featureMapF X)) := rfl
/-- Guarded DSP-WENO interface reconstruction $(z_{i+1/2}^-, z_{i+1/2}^+)$ on stencil $X$. -/
def dspWenoRecon (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) : ℝ × ℝ :=
  guardedRecon X (dspWenoPerturbations Φ X)
theorem dspWenoRecon_def (Φ : dspWenoMlpSpec.Parameters) :
    dspWenoRecon Φ = fun X ↦ guardedRecon X (dspWenoPerturbations Φ X) := rfl
@[simp, grind =] theorem dspWenoRecon_apply (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    dspWenoRecon Φ X = guardedRecon X (dspWenoPerturbations Φ X) := rfl
/-- Guarded DSP-WENO reconstructed interface jump $\llbracket z \rrbracket_{i+1/2}$. -/
def dspWenoJump (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) : ℝ :=
  guardedReconJump X (dspWenoPerturbations Φ X)
theorem dspWenoJump_def (Φ : dspWenoMlpSpec.Parameters) :
    dspWenoJump Φ = fun X ↦ guardedReconJump X (dspWenoPerturbations Φ X) := rfl
@[simp, grind =] theorem dspWenoJump_apply (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    dspWenoJump Φ X = guardedReconJump X (dspWenoPerturbations Φ X) := rfl
/-- Grid-level DSP-WENO interface reconstruction evaluated at interface $i + 1/2$. -/
def dspWenoGridRecon (Φ : dspWenoMlpSpec.Parameters) (z : ℤ → ℝ) (i : ℤ) : ℝ × ℝ :=
  dspWenoRecon Φ (gridStencil z i)
theorem dspWenoGridRecon_def (Φ : dspWenoMlpSpec.Parameters) :
    dspWenoGridRecon Φ = fun z i ↦ dspWenoRecon Φ (gridStencil z i) := rfl
@[simp, grind =] theorem dspWenoGridRecon_apply (Φ : dspWenoMlpSpec.Parameters) (z : ℤ → ℝ)
    (i : ℤ) : dspWenoGridRecon Φ z i = dspWenoRecon Φ (gridStencil z i) := rfl
/-- Grid-level DSP-WENO reconstructed jump $\llbracket z \rrbracket_{i+1/2}$. -/
def dspWenoGridJump (Φ : dspWenoMlpSpec.Parameters) (z : ℤ → ℝ) (i : ℤ) : ℝ :=
  dspWenoJump Φ (gridStencil z i)
theorem dspWenoGridJump_def (Φ : dspWenoMlpSpec.Parameters) :
    dspWenoGridJump Φ = fun z i ↦ dspWenoJump Φ (gridStencil z i) := rfl
@[simp, grind =] theorem dspWenoGridJump_apply (Φ : dspWenoMlpSpec.Parameters) (z : ℤ → ℝ)
    (i : ℤ) : dspWenoGridJump Φ z i = dspWenoJump Φ (gridStencil z i) := rfl
/-- Componentwise DSP-WENO reconstructed jump $\llbracket \bm{w} \rrbracket_{i+1/2}$ of scaled
entropy variables $\bm{w}_j = \mathbf{R}_{i+1/2}^\top \bm{v}_j$ in a $d$-component system. -/
def dspWenoScaledJump {d : ℕ} (Φ : dspWenoMlpSpec.Parameters) (vGrid : ℤ → Fin d → ℝ)
    (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) : Fin d → ℝ :=
  fun m ↦ dspWenoGridJump Φ (fun j ↦ ((R i)ᵀ *ᵥ vGrid j) m) i
theorem dspWenoScaledJump_def {d : ℕ} (Φ : dspWenoMlpSpec.Parameters) :
    dspWenoScaledJump (d := d) Φ =
      fun vGrid R i m ↦ dspWenoGridJump Φ (fun j ↦ ((R i)ᵀ *ᵥ vGrid j) m) i := rfl
@[simp, grind =] theorem dspWenoScaledJump_apply {d : ℕ} (Φ : dspWenoMlpSpec.Parameters)
    (vGrid : ℤ → Fin d → ℝ) (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) (m : Fin d) :
    dspWenoScaledJump Φ vGrid R i m = dspWenoGridJump Φ (fun j ↦ ((R i)ᵀ *ᵥ vGrid j) m) i := rfl

/-! ### 3. Training Objective $\Pi(\boldsymbol{\Phi})$ and Interface Error $\mathcal{E}_h$ -/

/-- Sample Euclidean reconstruction loss
$\Pi_k(\boldsymbol{\Phi}) = \|\widehat{\boldsymbol{Y}}^{(k)} - \boldsymbol{Y}^{(k)}\|_2$. -/
def dspWenoSampleLoss (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) (Y : ℝ × ℝ) : ℝ :=
  ‖(WithLp.toLp 2 ![(dspWenoRecon Φ X).1 - Y.1, (dspWenoRecon Φ X).2 - Y.2] :
    EuclideanSpace ℝ (Fin 2))‖
theorem dspWenoSampleLoss_def (Φ : dspWenoMlpSpec.Parameters) : dspWenoSampleLoss Φ = fun X Y ↦
    ‖(WithLp.toLp 2 ![(dspWenoRecon Φ X).1 - Y.1, (dspWenoRecon Φ X).2 - Y.2] :
      EuclideanSpace ℝ (Fin 2))‖ := rfl
@[simp, grind =] theorem dspWenoSampleLoss_apply (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ)
    (Y : ℝ × ℝ) : dspWenoSampleLoss Φ X Y = ‖(WithLp.toLp 2
      ![(dspWenoRecon Φ X).1 - Y.1, (dspWenoRecon Φ X).2 - Y.2] : EuclideanSpace ℝ (Fin 2))‖ := rfl
theorem dspWenoSampleLoss_nonneg (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) (Y : ℝ × ℝ) :
    0 ≤ dspWenoSampleLoss Φ X Y := norm_nonneg _
theorem dspWenoSampleLoss_eq_zero_iff (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) (Y : ℝ × ℝ) :
    dspWenoSampleLoss Φ X Y = 0 ↔ dspWenoRecon Φ X = Y := by
  rw [dspWenoSampleLoss_apply, norm_eq_zero, Prod.ext_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).injective ?_⟩
  · have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    have h1 := congr_fun (congrArg WithLp.ofLp h) 1
    simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  · ext j; change ![(dspWenoRecon Φ X).1 - Y.1, (dspWenoRecon Φ X).2 - Y.2] j = 0
    fin_cases j
    · exact sub_eq_zero.mpr h1
    · exact sub_eq_zero.mpr h2

/-- Empirical training objective
$\Pi(\boldsymbol{\Phi}) = \frac{1}{K} \sum_{k=1}^K \Pi_k(\boldsymbol{\Phi})$ over $K$ samples. -/
def dspWenoLoss {K : ℕ} (Φ : dspWenoMlpSpec.Parameters) (X : Fin K → Fin 4 → ℝ)
    (Y : Fin K → ℝ × ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, dspWenoSampleLoss Φ (X k) (Y k)
theorem dspWenoLoss_def {K : ℕ} (Φ : dspWenoMlpSpec.Parameters) : dspWenoLoss (K := K) Φ =
    fun X Y ↦ (1 / (K : ℝ)) * ∑ k : Fin K, dspWenoSampleLoss Φ (X k) (Y k) := rfl
@[simp, grind =] theorem dspWenoLoss_apply {K : ℕ} (Φ : dspWenoMlpSpec.Parameters)
    (X : Fin K → Fin 4 → ℝ) (Y : Fin K → ℝ × ℝ) :
    dspWenoLoss Φ X Y = (1 / (K : ℝ)) * ∑ k : Fin K, dspWenoSampleLoss Φ (X k) (Y k) := rfl
theorem dspWenoLoss_nonneg {K : ℕ} (Φ : dspWenoMlpSpec.Parameters) (X : Fin K → Fin 4 → ℝ)
    (Y : Fin K → ℝ × ℝ) : 0 ≤ dspWenoLoss Φ X Y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ dspWenoSampleLoss_nonneg Φ (X k) (Y k))
theorem dspWenoLoss_eq_zero_iff {K : ℕ} (hK : 0 < K) (Φ : dspWenoMlpSpec.Parameters)
    (X : Fin K → Fin 4 → ℝ) (Y : Fin K → ℝ × ℝ) :
    dspWenoLoss Φ X Y = 0 ↔ ∀ k : Fin K, dspWenoRecon Φ (X k) = Y k := by
  rw [dspWenoLoss_apply, mul_eq_zero, or_iff_right (one_div_ne_zero (Nat.cast_pos.mpr hK).ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ dspWenoSampleLoss_nonneg Φ (X k) (Y k))]
  exact ⟨fun h k ↦ (dspWenoSampleLoss_eq_zero_iff Φ (X k) (Y k)).mp (h k (Finset.mem_univ k)),
    fun h k _ ↦ (dspWenoSampleLoss_eq_zero_iff Φ (X k) (Y k)).mpr (h k)⟩

/-- Averaged left and right interface reconstruction error $\mathcal{E}_h$ over $N$ grid cells. -/
def reconErrorEh (N : ℕ) (uLeft uRight uExact : ℤ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℤ) N, |uLeft i - uExact i| +
    (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℤ) N, |uRight (i - 1) - uExact (i - 1)|
theorem reconErrorEh_def (N : ℕ) : reconErrorEh N = fun uLeft uRight uExact ↦
    (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℤ) N, |uLeft i - uExact i| +
      (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℤ) N, |uRight (i - 1) - uExact (i - 1)| := rfl
@[simp, grind =] theorem reconErrorEh_apply (N : ℕ) (uLeft uRight uExact : ℤ → ℝ) :
    reconErrorEh N uLeft uRight uExact =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℤ) N, |uLeft i - uExact i| +
        (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℤ) N, |uRight (i - 1) - uExact (i - 1)| := rfl
theorem reconErrorEh_nonneg (N : ℕ) (uLeft uRight uExact : ℤ → ℝ) :
    0 ≤ reconErrorEh N uLeft uRight uExact :=
  add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
theorem reconErrorEh_eq_zero_of_exact {N : ℕ} {uLeft uRight uExact : ℤ → ℝ}
    (hL : ∀ i ∈ Finset.Icc (1 : ℤ) N, uLeft i = uExact i)
    (hR : ∀ i ∈ Finset.Icc (1 : ℤ) N, uRight (i - 1) = uExact (i - 1)) :
    reconErrorEh N uLeft uRight uExact = 0 := by
  rw [reconErrorEh_apply,
    Finset.sum_eq_zero (fun i hi ↦ by rw [hL i hi, sub_self, abs_zero]),
    Finset.sum_eq_zero (fun i hi ↦ by rw [hR i hi, sub_self, abs_zero]), mul_zero, add_zero]

/-! ### 4. Structural Properties, Third-Order Error Bound, Stability, and Counterexamples -/

/-- `dspWenoPerturbations Φ X` lies in the convex hull of the five vertices `vertexMapV X`. -/
theorem dspWenoPerturbations_mem_convexHull (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    dspWenoPerturbations Φ X ∈ convexHull ℝ (Set.range (vertexMapV X)) :=
  vertexConvexComb_mem_convexHull (vertexMapV X)
    (dspWenoNetwork_isSimplexWeightOn Φ (featureMapF X))
/-- Universal sign-feasibility of `dspWenoPerturbations Φ X` for every `Φ`. -/
theorem dspWenoPerturbations_isSignFeasible (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    IsSignFeasible (jumpRatioPlus X) (jumpRatioMinusNext X) (dspWenoPerturbations Φ X) :=
  vertexConvexComb_vertexMapV_isSignFeasible X (dspWenoNetwork_isSimplexWeightOn Φ (featureMapF X))
/-- Universal WENO weight consistency of `dspWenoPerturbations Φ X` for every `Φ`. -/
theorem dspWenoPerturbations_consistent (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    IsConsistentPerturbation (dspWenoPerturbations Φ X) :=
  vertexConvexComb_vertexMapV_isConsistent X (dspWenoNetwork_isSimplexWeightOn Φ (featureMapF X))
/-- Universal scalar sign property of `dspWenoJump Φ X` for every `Φ`. -/
theorem dspWenoJump_hasSignProperty (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    HasSignProperty (stencilJumpMid X) (dspWenoJump Φ X) :=
  hasSignProperty_guardedReconJump_of_signPropFactor_nonneg
    ((isSignFeasible_def _ _ _).mp (dspWenoPerturbations_isSignFeasible Φ X)).2
theorem dspWenoGridJump_hasSignProperty (Φ : dspWenoMlpSpec.Parameters) (z : ℤ → ℝ) (i : ℤ) :
    HasSignProperty (ifaceJump z i) (dspWenoGridJump Φ z i) := by
  simpa only [dspWenoGridJump_apply, stencilJumpMid_gridStencil] using
    dspWenoJump_hasSignProperty Φ (gridStencil z i)
/-- Universal componentwise sign property of `dspWenoScaledJump Φ vGrid R i`. -/
theorem dspWenoScaledJump_hasVecSignProperty {d : ℕ} (Φ : dspWenoMlpSpec.Parameters)
    (vGrid : ℤ → Fin d → ℝ) (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) :
    HasVecSignProperty ((R i)ᵀ *ᵥ ifaceJump vGrid i) (dspWenoScaledJump Φ vGrid R i) := by
  rw [hasVecSignProperty_iff]; intro m
  have hjump : ((R i)ᵀ *ᵥ ifaceJump vGrid i) m = ifaceJump (fun j ↦ ((R i)ᵀ *ᵥ vGrid j) m) i := by
    rw [ifaceJump_apply, Matrix.mulVec_sub, Pi.sub_apply, ifaceJump_apply]
  rw [hjump, dspWenoScaledJump_apply]
  exact dspWenoGridJump_hasSignProperty Φ (fun j ↦ ((R i)ᵀ *ᵥ vGrid j) m) i
theorem dspWenoPerturbations_neg (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    dspWenoPerturbations Φ (-X) = dspWenoPerturbations Φ X := by
  rw [dspWenoPerturbations_apply, dspWenoPerturbations_apply, vertexMapV_neg, featureMapF_neg]
theorem dspWenoRecon_neg (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    dspWenoRecon Φ (-X) = -dspWenoRecon Φ X := by
  rw [dspWenoRecon_apply, dspWenoRecon_apply, dspWenoPerturbations_neg, guardedRecon_neg]
theorem dspWenoJump_neg (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    dspWenoJump Φ (-X) = -dspWenoJump Φ X := by
  rw [dspWenoJump_apply, dspWenoJump_apply, dspWenoPerturbations_neg, guardedReconJump_neg]
theorem dspWeno_innerJump_sign_eq (Φ : dspWenoMlpSpec.Parameters) (z : ℤ → ℝ) (i : ℤ)
    (hSign : Real.sign (ifaceJump z i) = Real.sign (ifaceJump z (i - 1))) :
    Real.sign ((dspWenoGridRecon Φ z i).1 - (dspWenoGridRecon Φ z (i - 1)).2) =
      Real.sign (ifaceJump z i) :=
  guardedRecon_innerJump_sign_eq z i (dspWenoPerturbations_consistent Φ _)
    (dspWenoPerturbations_consistent Φ _) hSign
theorem dspWenoRecon_affine (Φ : dspWenoMlpSpec.Parameters) (b d x0 h : ℝ) :
    let p : ℝ → ℝ := fun x ↦ b * (x - x0) + d
    dspWenoRecon Φ ![p (x0 - 3 * h / 2), p (x0 - h / 2), p (x0 + h / 2), p (x0 + 3 * h / 2)] =
      (p x0, p x0) := guardedRecon_affine b d x0 h _
theorem dspWenoJump_affine (Φ : dspWenoMlpSpec.Parameters) (b d x0 h : ℝ) :
    let p : ℝ → ℝ := fun x ↦ b * (x - x0) + d
    dspWenoJump Φ ![p (x0 - 3 * h / 2), p (x0 - h / 2), p (x0 + h / 2), p (x0 + 3 * h / 2)] = 0 :=
  guardedReconJump_affine b d x0 h _

private lemma abs_weno3_quad_err_le {a h c u v w E : ℝ}
    (hu : |u| ≤ E) (hv : |v| ≤ E) (hw : |w| ≤ E) :
    |(-u + 6 * v + 3 * w) / 8 + c * (2 * a * h ^ 2 + (w - 2 * v + u))| ≤
      2 * |c| * |a| * h ^ 2 + (5 / 4 + 4 * |c|) * E := by
  have hres : |(-u + 6 * v + 3 * w) / 8| ≤ (5 / 4) * E := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have t1 := abs_add_le (-u + 6 * v) (3 * w); have t2 := abs_add_le (-u) (6 * v)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t1
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t2; linarith
  have hsd : |2 * a * h ^ 2 + (w - 2 * v + u)| ≤ 2 * |a| * h ^ 2 + 4 * E := by
    have t1 := abs_add_le (2 * a * h ^ 2) (w - 2 * v + u)
    have t2 := abs_add_le (w - 2 * v) u; have t3 := abs_sub w (2 * v)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg h)] at t1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t3; linarith
  have htri := abs_add_le ((-u + 6 * v + 3 * w) / 8) (c * (2 * a * h ^ 2 + (w - 2 * v + u)))
  rw [abs_mul] at htri; linarith [mul_le_mul_of_nonneg_left hsd (abs_nonneg c)]

/-- Quantitative third-order accuracy estimate for `reconMapP X c` on a stencil approximating a
quadratic Taylor polynomial `p(x) = a (x - x0)^2 + b (x - x0) + d` up to pointwise residual `E`.
When `|c.1|, |c.2| = O(h)` and `E = O(h^3)`, both interface reconstruction errors are `O(h^3)`. -/
theorem reconMapP_smooth_error_le {a b d x0 h E : ℝ} {X : Fin 4 → ℝ} (c : ℝ × ℝ)
    (h0 : |X 0 - (a * (-3 * h / 2) ^ 2 + b * (-3 * h / 2) + d)| ≤ E)
    (h1 : |X 1 - (a * (-h / 2) ^ 2 + b * (-h / 2) + d)| ≤ E)
    (h2 : |X 2 - (a * (h / 2) ^ 2 + b * (h / 2) + d)| ≤ E)
    (h3 : |X 3 - (a * (3 * h / 2) ^ 2 + b * (3 * h / 2) + d)| ≤ E) :
    let p : ℝ → ℝ := fun x ↦ a * (x - x0) ^ 2 + b * (x - x0) + d
    |(reconMapP X c).1 - p x0| ≤ 2 * |c.1| * |a| * h ^ 2 + (5 / 4 + 4 * |c.1|) * E ∧
      |(reconMapP X c).2 - p x0| ≤ 2 * |c.2| * |a| * h ^ 2 + (5 / 4 + 4 * |c.2|) * E := by
  intro p
  set δ0 := X 0 - (a * (-3 * h / 2) ^ 2 + b * (-3 * h / 2) + d)
  set δ1 := X 1 - (a * (-h / 2) ^ 2 + b * (-h / 2) + d)
  set δ2 := X 2 - (a * (h / 2) ^ 2 + b * (h / 2) + d)
  set δ3 := X 3 - (a * (3 * h / 2) ^ 2 + b * (3 * h / 2) + d)
  refine ⟨?_, ?_⟩
  · rw [show (reconMapP X c).1 - p x0 =
      (-δ0 + 6 * δ1 + 3 * δ2) / 8 + c.1 * (2 * a * h ^ 2 + (δ2 - 2 * δ1 + δ0)) by
      rw [reconMapP_fst_eq, stencilJumpMid_def, stencilJumpLeft_def]; dsimp only [p, δ0, δ1, δ2]
      ring]
    exact abs_weno3_quad_err_le h0 h1 h2
  · rw [show (reconMapP X c).2 - p x0 =
      (-δ3 + 6 * δ2 + 3 * δ1) / 8 + c.2 * (2 * a * h ^ 2 + (δ1 - 2 * δ2 + δ3)) by
      rw [reconMapP_snd_eq, stencilJumpRight_def, stencilJumpMid_def]; dsimp only [p, δ1, δ2, δ3]
      ring]
    exact abs_weno3_quad_err_le h3 h2 h1

private lemma dspWenoPerturbations_abs_le_of_verts (Φ : dspWenoMlpSpec.Parameters) {X : Fin 4 → ℝ}
    {B : ℝ} (hv : ∀ k : Fin 5, |(vertexSelectionAlg (featureMapS X) k).1| ≤ B ∧
      |(vertexSelectionAlg (featureMapS X) k).2| ≤ B) :
    |(dspWenoPerturbations Φ X).1| ≤ B ∧ |(dspWenoPerturbations Φ X).2| ≤ B := by
  simpa only [dspWenoPerturbations_apply, vertexMapV_def] using
    vertexConvexComb_abs_le_of_vertex_abs_le (dspWenoNetwork_isSimplexWeightOn Φ (featureMapF X)) hv

/-- Perturbation bound for DSP-WENO in the Case 2 box and pentagonal branches. -/
theorem dspWenoPerturbations_case2_pentagon_bound (Φ : dspWenoMlpSpec.Parameters) {X : Fin 4 → ℝ}
    (h0 : 1 < jumpRatioMinusNext X) (h1 : jumpRatioPlus X < 1)
    (hp : -1 ≤ psiRatioPlus (jumpRatioPlus X) (jumpRatioMinusNext X)) :
    let M := maxAbsJump |stencilJumpLeft (scaledStencil X)| |stencilJumpMid (scaledStencil X)|
      |stencilJumpRight (scaledStencil X)|
    |(dspWenoPerturbations Φ X).1| ≤ M ∧ |(dspWenoPerturbations Φ X).2| ≤ M :=
  dspWenoPerturbations_abs_le_of_verts Φ fun k ↦ by
    simpa only [featureMapS_two, featureMapS_three, featureMapS_four] using
      (vertexSelectionAlg_case2_pentagon_bound (s := featureMapS X) (by rwa [featureMapS_zero])
        (by rwa [featureMapS_one]) (by rwa [featureMapS_one, featureMapS_zero])
        (maxAbsJump_nonneg (featureMapS_jumps_nonneg X).1) k).2
/-- Perturbation bound for DSP-WENO in the Case 2 flipped-triangular branch. -/
theorem dspWenoPerturbations_case2_triangle_bound (Φ : dspWenoMlpSpec.Parameters) {X : Fin 4 → ℝ}
    (h0 : 1 < jumpRatioMinusNext X) (h1 : jumpRatioPlus X < 1)
    (hp : psiRatioPlus (jumpRatioPlus X) (jumpRatioMinusNext X) < -1)
    (hx : vertexGamma2 (featureMapS X 2) (featureMapS X 3) (featureMapS X 4) ≤
      (1 / 8) * (1 + psiRatioPlus (jumpRatioPlus X) (jumpRatioMinusNext X)) -
        vertexGamma1 (featureMapS X 2) (featureMapS X 3) (featureMapS X 4) *
          psiRatioPlus (jumpRatioPlus X) (jumpRatioMinusNext X)) :
    let M := maxAbsJump |stencilJumpLeft (scaledStencil X)| |stencilJumpMid (scaledStencil X)|
      |stencilJumpRight (scaledStencil X)|
    |(dspWenoPerturbations Φ X).1| ≤ 3 * M ∧ |(dspWenoPerturbations Φ X).2| ≤ 3 * M :=
  dspWenoPerturbations_abs_le_of_verts Φ fun k ↦ by
    simpa only [featureMapS_two, featureMapS_three, featureMapS_four] using
      vertexSelectionAlg_case2_triangle_bound (s := featureMapS X) (by rwa [featureMapS_zero])
        (by rwa [featureMapS_one]) (by rwa [featureMapS_one, featureMapS_zero])
        (by rwa [featureMapS_one, featureMapS_zero])
        (maxAbsJump_nonneg (featureMapS_jumps_nonneg X).1) k
/-- Perturbation bound for DSP-WENO in the Case 3 box and pentagonal branches. -/
theorem dspWenoPerturbations_case3_pentagon_bound (Φ : dspWenoMlpSpec.Parameters) {X : Fin 4 → ℝ}
    (h0 : jumpRatioMinusNext X < 1) (h1 : 1 < jumpRatioPlus X)
    (hp : psiRatioPlus (jumpRatioPlus X) (jumpRatioMinusNext X) < -1) :
    let M := maxAbsJump |stencilJumpLeft (scaledStencil X)| |stencilJumpMid (scaledStencil X)|
      |stencilJumpRight (scaledStencil X)|
    |(dspWenoPerturbations Φ X).1| ≤ M ∧ |(dspWenoPerturbations Φ X).2| ≤ M :=
  dspWenoPerturbations_abs_le_of_verts Φ fun k ↦ by
    simpa only [featureMapS_two, featureMapS_three, featureMapS_four] using
      (vertexSelectionAlg_case3_pentagon_bound (s := featureMapS X) (by rwa [featureMapS_zero])
        (by rwa [featureMapS_one]) (by rwa [featureMapS_one, featureMapS_zero])
        (maxAbsJump_nonneg (featureMapS_jumps_nonneg X).1) k).2
/-- Perturbation bound for DSP-WENO in the Case 3 flipped-triangular branch. -/
theorem dspWenoPerturbations_case3_triangle_bound (Φ : dspWenoMlpSpec.Parameters) {X : Fin 4 → ℝ}
    (h0 : jumpRatioMinusNext X < 1) (h1 : 1 < jumpRatioPlus X)
    (hp : -1 ≤ psiRatioPlus (jumpRatioPlus X) (jumpRatioMinusNext X))
    (hy : vertexGamma2 (featureMapS X 2) (featureMapS X 3) (featureMapS X 4) ≤
      (1 / 8) * (1 + psiRatioMinus (jumpRatioPlus X) (jumpRatioMinusNext X)) -
        vertexGamma1 (featureMapS X 2) (featureMapS X 3) (featureMapS X 4) *
          psiRatioMinus (jumpRatioPlus X) (jumpRatioMinusNext X)) :
    let M := maxAbsJump |stencilJumpLeft (scaledStencil X)| |stencilJumpMid (scaledStencil X)|
      |stencilJumpRight (scaledStencil X)|
    |(dspWenoPerturbations Φ X).1| ≤ 3 * M ∧ |(dspWenoPerturbations Φ X).2| ≤ 3 * M :=
  dspWenoPerturbations_abs_le_of_verts Φ fun k ↦ by
    simpa only [featureMapS_two, featureMapS_three, featureMapS_four] using
      vertexSelectionAlg_case3_triangle_bound (s := featureMapS X) (by rwa [featureMapS_zero])
        (by rwa [featureMapS_one]) (by rwa [featureMapS_one, featureMapS_zero])
        (by rwa [featureMapS_one, featureMapS_zero])
        (maxAbsJump_nonneg (featureMapS_jumps_nonneg X).1) k
theorem dspWenoRecon_smooth_error_le (Φ : dspWenoMlpSpec.Parameters) {a b d x0 h E : ℝ}
    {X : Fin 4 → ℝ} (hM : stencilJumpMid X ≠ 0)
    (h0 : |X 0 - (a * (-3 * h / 2) ^ 2 + b * (-3 * h / 2) + d)| ≤ E)
    (h1 : |X 1 - (a * (-h / 2) ^ 2 + b * (-h / 2) + d)| ≤ E)
    (h2 : |X 2 - (a * (h / 2) ^ 2 + b * (h / 2) + d)| ≤ E)
    (h3 : |X 3 - (a * (3 * h / 2) ^ 2 + b * (3 * h / 2) + d)| ≤ E) :
    let p : ℝ → ℝ := fun x ↦ a * (x - x0) ^ 2 + b * (x - x0) + d
    |(dspWenoRecon Φ X).1 - p x0| ≤ 2 * |(dspWenoPerturbations Φ X).1| * |a| * h ^ 2 +
        (5 / 4 + 4 * |(dspWenoPerturbations Φ X).1|) * E ∧
      |(dspWenoRecon Φ X).2 - p x0| ≤ 2 * |(dspWenoPerturbations Φ X).2| * |a| * h ^ 2 +
        (5 / 4 + 4 * |(dspWenoPerturbations Φ X).2|) * E := by
  rw [dspWenoRecon_apply, guardedRecon_of_ne_zero hM]
  exact reconMapP_smooth_error_le (dspWenoPerturbations Φ X) h0 h1 h2 h3

/-- Three-jump stability estimate for the DSP-WENO reconstructed stencil jump. -/
theorem dspWenoJump_stability_bound (Φ : dspWenoMlpSpec.Parameters) (X : Fin 4 → ℝ) :
    |dspWenoJump Φ X| ≤
      (1 / 2) * |stencilJumpLeft X| + |stencilJumpMid X| + (1 / 2) * |stencilJumpRight X| :=
  abs_guardedReconJump_le (dspWenoPerturbations_consistent Φ X)
/-- Grid-level three-jump stability estimate for DSP-WENO at every interface $i \in \mathbb{Z}$. -/
theorem dspWenoGridJump_stability_bound (Φ : dspWenoMlpSpec.Parameters) (z : ℤ → ℝ) (i : ℤ) :
    |dspWenoGridJump Φ z i| ≤
      (1 / 2) * |ifaceJump z (i - 1)| + |ifaceJump z i| + (1 / 2) * |ifaceJump z (i + 1)| := by
  simpa only [dspWenoGridJump_apply, stencilJumpLeft_gridStencil, stencilJumpMid_gridStencil,
    stencilJumpRight_gridStencil] using dspWenoJump_stability_bound Φ (gridStencil z i)

private lemma dspWenoPerturbations_zero_of_le_one {X : Fin 4 → ℝ}
    (h0 : jumpRatioMinusNext X ≤ 1) (h1 : jumpRatioPlus X ≤ 1) :
    dspWenoPerturbations 0 X = (-1 / 8, -1 / 8) := by
  have hv : vertexMapV X =
      ![(1 / 8, 1 / 8), (1 / 8, -3 / 8), (-3 / 8, -3 / 8), (-3 / 8, 1 / 8), (-1 / 8, -1 / 8)] := by
    rw [vertexMapV_def, vertexSelectionAlg_def]; simp only [featureMapS_zero, featureMapS_one]
    rw [ite_false_eq' (fun h ↦ by linarith [h.1]), ite_false_eq' (fun h ↦ by linarith [h.1]),
      ite_false_eq' (fun h ↦ by linarith [h.2]), ite_false_eq' (fun h ↦ by linarith [h.2]),
      ite_false_eq' (fun h ↦ by linarith [h.2])]
  ext <;> (rw [dspWenoPerturbations_apply, hv]; simp only [vertexConvexComb_fst,
    vertexConvexComb_snd, Fin.sum_univ_five, dspWenoNetwork_zeroParams, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; norm_num)

/-- Explicit MLP parameter vector with zero weights, zero hidden biases, and output bias
`![1, 0, 0, 0, 0]`, witnessing failure of mirror symmetry for DSP-WENO perturbations. -/
def dspWenoMirrorCounterexampleParams : dspWenoMlpSpec.Parameters :=
  fun i ↦ if i = Fin.last 3 then (0, ![1, 0, 0, 0, 0]) else (0, 0)
theorem dspWenoMirrorCounterexampleParams_def : dspWenoMirrorCounterexampleParams =
    fun i ↦ if i = Fin.last 3 then (0, ![1, 0, 0, 0, 0]) else (0, 0) := rfl
/-- Explicit stencil `![0, 2, 3, 4]` witnessing failure of mirror symmetry under
`dspWenoMirrorCounterexampleParams`. -/
def dspWenoMirrorCounterexampleStencil : Fin 4 → ℝ := ![0, 2, 3, 4]
theorem dspWenoMirrorCounterexampleStencil_def :
    dspWenoMirrorCounterexampleStencil = ![0, 2, 3, 4] := rfl
/-- Failure of the mirror property for DSP-WENO perturbations on
`dspWenoMirrorCounterexampleStencil` with `dspWenoMirrorCounterexampleParams`. -/
theorem dspWeno_not_mirror_symmetric :
    dspWenoPerturbations dspWenoMirrorCounterexampleParams
        (mirrorStencil dspWenoMirrorCounterexampleStencil) ≠
      (dspWenoPerturbations dspWenoMirrorCounterexampleParams
        dspWenoMirrorCounterexampleStencil).swap := by
  set Φ := dspWenoMirrorCounterexampleParams; set X := dspWenoMirrorCounterexampleStencil
  have hlast : Φ (Fin.last 3) = (0, ![1, 0, 0, 0, 0]) := by
    simp [Φ, dspWenoMirrorCounterexampleParams_def]
  set α : Fin 5 → ℝ := (Finset.univ : Finset (Fin 5)).softmax ![1, 0, 0, 0, 0]
  have hnet : ∀ x : Fin 5 → ℝ, dspWenoNetwork Φ x = α := fun x ↦ by
    ext s
    rw [dspWenoNetwork_apply, dspWenoMlpSpec_realize_of_last_weight_zero (by rw [hlast]) x, hlast]
  have hX_jp : jumpRatioPlus X = 2 := by simp [X, dspWenoMirrorCounterexampleStencil_def]; norm_num
  have hX_jm : jumpRatioMinusNext X = 1 := by
    simp [X, dspWenoMirrorCounterexampleStencil_def]; norm_num
  have hvX : vertexMapV X =
      ![(1 / 8, -3 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, -3 / 8), (1 / 8, -1 / 8)] := by
    rw [vertexMapV_def, vertexSelectionAlg_def]; simp only [featureMapS_zero, featureMapS_one,
      hX_jm, hX_jp]
    rw [ite_false_eq' (fun h ↦ by linarith [h.1]), ite_false_eq' (fun h ↦ by linarith [h.1]),
      ite_false_eq' (fun h ↦ by linarith [h.1]), ite_true_eq' ⟨trivial, by norm_num⟩]
  have hvMX : vertexMapV (mirrorStencil X) =
      ![(1 / 8, 1 / 8), (1 / 8, 1 / 8), (-3 / 8, 1 / 8), (-3 / 8, 1 / 8), (-1 / 8, 1 / 8)] := by
    rw [vertexMapV_def, vertexSelectionAlg_def]; simp only [featureMapS_zero, featureMapS_one,
      jumpRatioMinusNext_mirrorStencil, jumpRatioPlus_mirrorStencil, hX_jm, hX_jp]
    rw [ite_false_eq' (fun h ↦ by linarith [h.2]), ite_false_eq' (fun h ↦ by linarith [h.2]),
      ite_false_eq' (fun h ↦ by linarith [h.1]), ite_false_eq' (fun h ↦ by linarith [h.1]),
      ite_true_eq' ⟨trivial, by norm_num⟩]
  have hα_lt : α 2 < α 0 := by
    dsimp only [α]; rw [Finset.softmax_apply, Finset.softmax_apply]
    refine div_lt_div_of_pos_right ?_ (Finset.sum_exp_pos (Finset.univ_nonempty (α := Fin 5)) _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val]; exact Real.exp_lt_exp.mpr zero_lt_one
  intro heq; have hfst := congrArg Prod.fst heq
  rw [Prod.fst_swap, dspWenoPerturbations_apply, dspWenoPerturbations_apply, hnet, hnet, hvMX,
    hvX, vertexConvexComb_fst, vertexConvexComb_snd, Fin.sum_univ_five, Fin.sum_univ_five] at hfst
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hfst; linarith

/-- For every parameter vector `Φ`, `dspWenoRecon Φ` fails mirror symmetry on `![0, 0, 1, 3]`. -/
theorem dspWenoRecon_not_mirror_symmetric (Φ : dspWenoMlpSpec.Parameters) :
    dspWenoRecon Φ (mirrorStencil ![0, 0, 1, 3]) ≠ (dspWenoRecon Φ ![0, 0, 1, 3]).swap := by
  set X : Fin 4 → ℝ := ![0, 0, 1, 3]
  have hjp : jumpRatioPlus X = 0 := by simp [X]
  have hjm : jumpRatioMinusNext X = 2 := by simp [X]; norm_num
  have hsc : stencilScaleDenom X = 3 := by
    simp only [stencilScaleDenom_apply, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  have hM : maxAbsJump (featureMapS X 2) (featureMapS X 3) (featureMapS X 4) = 2 / 3 := by
    simp only [maxAbsJump_apply, featureMapS_two, featureMapS_three, featureMapS_four,
      stencilJumpLeft_scaledStencil, stencilJumpMid_scaledStencil, stencilJumpRight_scaledStencil,
      hsc, X, stencilJumpLeft_vecCons, stencilJumpMid_vecCons, stencilJumpRight_vecCons]; norm_num
  have hMM : maxAbsJump (featureMapS (mirrorStencil X) 2) (featureMapS (mirrorStencil X) 3)
      (featureMapS (mirrorStencil X) 4) = 2 / 3 := by
    simp only [maxAbsJump_apply, featureMapS_two, featureMapS_three, featureMapS_four,
      stencilJumpLeft_scaledStencil, stencilJumpMid_scaledStencil, stencilJumpRight_scaledStencil,
      stencilScaleDenom_mirrorStencil, hsc, stencilJumpLeft_mirrorStencil,
      stencilJumpMid_mirrorStencil, stencilJumpRight_mirrorStencil, X, stencilJumpLeft_vecCons,
      stencilJumpMid_vecCons, stencilJumpRight_vecCons]; norm_num
  have hvX : vertexMapV X =
      ![(-3 / 8, 1 / 8), (1 / 8, 1 / 8), (-3 / 8, -3 / 8), (1 / 8, 1 / 8), (-3 / 8, -3 / 8)] := by
    rw [vertexMapV_def, vertexSelectionAlg_def]; simp only [featureMapS_zero, featureMapS_one,
      hjm, hjp, vertexGamma1_apply, vertexGamma2_apply, hM, psiRatioPlus_apply, psiRatioMinus_apply]
    rw [ite_false_eq' (fun h ↦ by norm_num at h), ite_true_eq' (by norm_num),
      ite_false_eq' (by norm_num), ite_false_eq' (by norm_num)]
    ext k <;> (fin_cases k <;> norm_num)
  have hvMX : vertexMapV (mirrorStencil X) =
      ![(1 / 8, -3 / 8), (1 / 8, -3 / 8), (1 / 8, 1 / 8), (1 / 8, -5 / 24), (1 / 8, -5 / 24)] := by
    rw [vertexMapV_def, vertexSelectionAlg_def]; simp only [featureMapS_zero, featureMapS_one,
      jumpRatioMinusNext_mirrorStencil, jumpRatioPlus_mirrorStencil, hjm, hjp, vertexGamma1_apply,
      vertexGamma2_apply, hMM, psiRatioPlus_apply, psiRatioMinus_apply]
    rw [ite_false_eq' (fun h ↦ by norm_num at h), ite_false_eq' (fun h ↦ by norm_num at h),
      ite_true_eq' (by norm_num), ite_false_eq' (by norm_num), ite_false_eq' (by norm_num)]
    ext k <;> (fin_cases k <;> norm_num)
  have hc1_MX : (dspWenoPerturbations Φ (mirrorStencil X)).1 = 1 / 8 := by
    have hs := sum_dspWenoNetwork Φ (featureMapF (mirrorStencil X)); rw [Fin.sum_univ_five] at hs
    rw [dspWenoPerturbations_apply, vertexConvexComb_fst, hvMX, Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hc2_X_lt : (dspWenoPerturbations Φ X).2 < 1 / 8 := by
    have hs := sum_dspWenoNetwork Φ (featureMapF X); rw [Fin.sum_univ_five] at hs
    rw [dspWenoPerturbations_apply, vertexConvexComb_snd, hvX, Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [dspWenoNetwork_pos Φ (featureMapF X) 2, dspWenoNetwork_pos Φ (featureMapF X) 4]
  have hmid : stencilJumpMid X ≠ 0 := by simp [X]
  intro heq; have hfst := congrArg Prod.fst heq
  rw [Prod.fst_swap, dspWenoRecon_apply, dspWenoRecon_apply,
    guardedRecon_of_ne_zero (by rw [stencilJumpMid_mirrorStencil]; exact neg_ne_zero.mpr hmid),
    guardedRecon_of_ne_zero hmid, reconMapP_fst_eq, reconMapP_snd_eq,
    stencilJumpMid_mirrorStencil, stencilJumpLeft_mirrorStencil] at hfst
  simp only [X, mirrorStencil_zero, mirrorStencil_one, mirrorStencil_two, stencilJumpMid_vecCons,
    stencilJumpRight_vecCons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hfst
  linarith

/-- Strictly positive four-cell stencil `![20, 1, 5, 6]` witnessing non-positivity-preservation. -/
def dspWenoPositivityCounterexampleStencil : Fin 4 → ℝ := ![20, 1, 5, 6]
theorem dspWenoPositivityCounterexampleStencil_def :
    dspWenoPositivityCounterexampleStencil = ![20, 1, 5, 6] := rfl
/-- DSP-WENO is not positivity-preserving: on `![20, 1, 5, 6]` with zero parameters, the left
reconstructed interface value is strictly negative (`-11 / 4 < 0`). -/
theorem dspWeno_not_positivity_preserving :
    (∀ j : Fin 4, 0 < dspWenoPositivityCounterexampleStencil j) ∧
      (dspWenoRecon 0 dspWenoPositivityCounterexampleStencil).1 < 0 := by
  set X := dspWenoPositivityCounterexampleStencil
  have hc := dspWenoPerturbations_zero_of_le_one (X := X)
    (by simp [X, dspWenoPositivityCounterexampleStencil_def]; norm_num)
    (by simp [X, dspWenoPositivityCounterexampleStencil_def]; norm_num)
  refine ⟨fun j ↦ by fin_cases j <;> simp [X, dspWenoPositivityCounterexampleStencil_def], ?_⟩
  rw [dspWenoRecon_apply, guardedRecon_of_ne_zero
    (by simp [X, dspWenoPositivityCounterexampleStencil_def]; norm_num), reconMapP_fst_eq, hc]
  simp only [X, dspWenoPositivityCounterexampleStencil_def, stencilJumpMid_vecCons,
    stencilJumpLeft_vecCons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-! ### 5. End-to-End Semi-Discrete TeCNO4 + DSP-WENO Entropy Stability -/

/-- Local semi-discrete entropy stability of the fourth-order TeCNO4 + DSP-WENO scheme for any
`d`-component conservation law, any entropy-conservative flux `fEC`, and every `Φ`. -/
theorem dspWeno_tecno4_semiDiscrete_entropy_stable {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ} {η : (Fin d → ℝ) → ℝ}
    {v : (Fin d → ℝ) → (Fin d → ℝ)} {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f q v fEC) (Φ : dspWenoMlpSpec.Parameters)
    {u : ℤ → ℝ → Fin d → ℝ} {i : ℤ} {t h : ℝ} (hh : 0 < h)
    {R : ℤ → Matrix (Fin d) (Fin d) ℝ} {lam : ℤ → Fin d → ℝ}
    (hm2 : u (i - 2) t ∈ Ω) (hm1 : u (i - 1) t ∈ Ω) (h0 : u i t ∈ Ω)
    (hp1 : u (i + 1) t ∈ Ω) (hp2 : u (i + 2) t ∈ Ω)
    (hode : HasDerivAt (u i) (-(h⁻¹ • (tecnoFlux (ecFlux4 fEC (fun j ↦ u j t)) R lam
        (dspWenoScaledJump Φ (fun j ↦ v (u j t)) R) i -
      tecnoFlux (ecFlux4 fEC (fun j ↦ u j t)) R lam
        (dspWenoScaledJump Φ (fun j ↦ v (u j t)) R) (i - 1)))) t)
    (hη : DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hlam_i : ∀ m : Fin d, 0 ≤ lam i m) (hlam_im1 : ∀ m : Fin d, 0 ≤ lam (i - 1) m) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ η (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 f q v fEC (fun j ↦ u j t)) (fun j ↦ v (u j t)) R lam
          (dspWenoScaledJump Φ (fun j ↦ v (u j t)) R) i -
        tecnoEntropyFlux (ecEntropyFlux4 f q v fEC (fun j ↦ u j t)) (fun j ↦ v (u j t)) R lam
          (dspWenoScaledJump Φ (fun j ↦ v (u j t)) R) (i - 1)) ≤ 0 :=
  tecno4_semiDiscrete_entropy_stable hEC hh hm2 hm1 h0 hp1 hp2 hode hη hgrad hlam_i hlam_im1
    (dspWenoScaledJump_hasVecSignProperty Φ (fun j ↦ v (u j t)) R i)
    (dspWenoScaledJump_hasVecSignProperty Φ (fun j ↦ v (u j t)) R (i - 1))
/-- Global periodic semi-discrete total entropy decay for TeCNO4 + DSP-WENO for every `Φ`. -/
theorem dspWeno_tecno4_periodic_total_entropy_nonpos {d : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ}
    {η : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f q v fEC) (Φ : dspWenoMlpSpec.Parameters)
    {u : ℤ → ℝ → Fin d → ℝ} {t h : ℝ} (hh : 0 < h)
    {R : ℤ → Matrix (Fin d) (Fin d) ℝ} {lam : ℤ → Fin d → ℝ}
    (hadm : ∀ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 2), u i t ∈ Ω)
    (hode : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), HasDerivAt (u i) (-(h⁻¹ •
      (tecnoFlux (ecFlux4 fEC (fun j ↦ u j t)) R lam
          (dspWenoScaledJump Φ (fun j ↦ v (u j t)) R) i -
        tecnoFlux (ecFlux4 fEC (fun j ↦ u j t)) R lam
          (dspWenoScaledJump Φ (fun j ↦ v (u j t)) R) (i - 1)))) t)
    (hη : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hlam : ∀ i ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ m : Fin d, 0 ≤ lam i m)
    (hper : tecnoEntropyFlux (ecEntropyFlux4 f q v fEC (fun j ↦ u j t)) (fun j ↦ v (u j t))
        R lam (dspWenoScaledJump Φ (fun j ↦ v (u j t)) R) (N : ℤ) =
      tecnoEntropyFlux (ecEntropyFlux4 f q v fEC (fun j ↦ u j t)) (fun j ↦ v (u j t))
        R lam (dspWenoScaledJump Φ (fun j ↦ v (u j t)) R) 0) :
    ∃ dTot : ℝ, HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), η (u i τ)) dTot t ∧
      dTot ≤ 0 := by
  refine tecno_periodic_total_entropy_deriv_nonpos hN hh hode hη hgrad (fun i hi ↦ ?_) hlam
    (fun i _ ↦ dspWenoScaledJump_hasVecSignProperty Φ (fun j ↦ v (u j t)) R i) hper
  have hb := Finset.mem_Icc.mp hi
  have hm (k : ℤ) (a : -1 ≤ k) (b : k ≤ N + 2) := hadm k (Finset.mem_Icc.mpr ⟨a, b⟩)
  exact ecFlux4_local_entropy_balance (u := fun j ↦ u j t) hEC (hm _ (by omega) (by omega))
    (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))
    (hm _ (by omega) (by omega))
/-- Semi-discrete TeCNO4 + DSP-WENO entropy stability for 1D linear advection for every `Φ`. -/
theorem dspWeno_scalarTecno4_linAdv_entropy_stable (c : ℝ) (Φ : dspWenoMlpSpec.Parameters)
    {u : ℤ → ℝ → Fin 1 → ℝ} {i : ℤ} {t h : ℝ} (hh : 0 < h)
    (hode : HasDerivAt (u i) (-(h⁻¹ • (scalarTecno4Flux (linAdvECFlux c) (fun _ ↦ c)
      (fun j ↦ u j t) (dspWenoGridJump Φ (fun j ↦ u j t 0)) i -
        scalarTecno4Flux (linAdvECFlux c) (fun _ ↦ c) (fun j ↦ u j t)
          (dspWenoGridJump Φ (fun j ↦ u j t 0)) (i - 1)))) t) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ burgersEntropy (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 (linAdvFlux c) (linAdvEntropyFlux c) id (linAdvECFlux c)
          (fun j ↦ u j t)) (fun j ↦ u j t) (fun _ ↦ 1) (fun _ _ ↦ |c| + |c|)
          (fun j _ ↦ dspWenoGridJump Φ (fun k ↦ u k t 0) j) i -
        tecnoEntropyFlux (ecEntropyFlux4 (linAdvFlux c) (linAdvEntropyFlux c) id (linAdvECFlux c)
          (fun j ↦ u j t)) (fun j ↦ u j t) (fun _ ↦ 1) (fun _ _ ↦ |c| + |c|)
          (fun j _ ↦ dspWenoGridJump Φ (fun k ↦ u k t 0) j) (i - 1)) ≤ 0 :=
  scalarTecno4_linAdv_entropy_stable c hh hode
    (dspWenoGridJump_hasSignProperty Φ (fun j ↦ u j t 0) i)
    (dspWenoGridJump_hasSignProperty Φ (fun j ↦ u j t 0) (i - 1))
/-- Semi-discrete TeCNO4 + DSP-WENO entropy stability for 1D inviscid Burgers for every `Φ`. -/
theorem dspWeno_scalarTecno4_burgers_entropy_stable (Φ : dspWenoMlpSpec.Parameters)
    {u : ℤ → ℝ → Fin 1 → ℝ} {i : ℤ} {t h : ℝ} (hh : 0 < h)
    (hode : HasDerivAt (u i) (-(h⁻¹ • (scalarTecno4Flux burgersECFlux (fun x ↦ x)
      (fun j ↦ u j t) (dspWenoGridJump Φ (fun j ↦ u j t 0)) i -
        scalarTecno4Flux burgersECFlux (fun x ↦ x) (fun j ↦ u j t)
          (dspWenoGridJump Φ (fun j ↦ u j t 0)) (i - 1)))) t) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ burgersEntropy (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 burgersFlux burgersEntropyFlux id burgersECFlux
          (fun j ↦ u j t)) (fun j ↦ u j t) (fun _ ↦ 1) (fun j _ ↦ |u j t 0| + |u (j + 1) t 0|)
          (fun j _ ↦ dspWenoGridJump Φ (fun k ↦ u k t 0) j) i -
        tecnoEntropyFlux (ecEntropyFlux4 burgersFlux burgersEntropyFlux id burgersECFlux
          (fun j ↦ u j t)) (fun j ↦ u j t) (fun _ ↦ 1) (fun j _ ↦ |u j t 0| + |u (j + 1) t 0|)
          (fun j _ ↦ dspWenoGridJump Φ (fun k ↦ u k t 0) j) (i - 1)) ≤ 0 :=
  scalarTecno4_burgers_entropy_stable hh hode
    (dspWenoGridJump_hasSignProperty Φ (fun j ↦ u j t 0) i)
    (dspWenoGridJump_hasSignProperty Φ (fun j ↦ u j t 0) (i - 1))
/-- Semi-discrete TeCNO4 + DSP-WENO entropy stability for 1D Euler KEPEC with Roe dissipation. -/
theorem dspWeno_euler1D_kepec_tecno4_roe_entropy_stable {γ : ℝ} (hγ : 1 < γ)
    (Φ : dspWenoMlpSpec.Parameters) {u : ℤ → ℝ → Fin 3 → ℝ} {i : ℤ} {t h : ℝ} (hh : 0 < h)
    {R : ℤ → Matrix (Fin 3) (Fin 3) ℝ} {rhoBar velBar pBar : ℤ → ℝ}
    (hm2 : u (i - 2) t ∈ euler1DAdmissibleSet) (hm1 : u (i - 1) t ∈ euler1DAdmissibleSet)
    (h0 : u i t ∈ euler1DAdmissibleSet) (hp1 : u (i + 1) t ∈ euler1DAdmissibleSet)
    (hp2 : u (i + 2) t ∈ euler1DAdmissibleSet)
    (hode : HasDerivAt (u i) (-(h⁻¹ • (tecnoFlux (ecFlux4 (kepecFlux1D γ) (fun j ↦ u j t)) R
        (fun j ↦ euler1DRoeWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
        (dspWenoScaledJump Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R) i -
      tecnoFlux (ecFlux4 (kepecFlux1D γ) (fun j ↦ u j t)) R
        (fun j ↦ euler1DRoeWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
        (dspWenoScaledJump Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R) (i - 1)))) t) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ euler1DEntropy γ (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux γ) (euler1DEntropyFlux γ)
          (euler1DEntropyVar γ) (kepecFlux1D γ) (fun j ↦ u j t))
          (fun j ↦ euler1DEntropyVar γ (u j t)) R
          (fun j ↦ euler1DRoeWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
          (dspWenoScaledJump Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R) i -
        tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux γ) (euler1DEntropyFlux γ)
          (euler1DEntropyVar γ) (kepecFlux1D γ) (fun j ↦ u j t))
          (fun j ↦ euler1DEntropyVar γ (u j t)) R
          (fun j ↦ euler1DRoeWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
          (dspWenoScaledJump Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R) (i - 1)) ≤ 0 :=
  euler1D_kepec_tecno4_roe_entropy_stable hγ hh hm2 hm1 h0 hp1 hp2 hode
    (dspWenoScaledJump_hasVecSignProperty Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R i)
    (dspWenoScaledJump_hasVecSignProperty Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R (i - 1))
/-- Semi-discrete TeCNO4 + DSP-WENO entropy stability for 1D Euler KEPEC with Rusanov
dissipation. -/
theorem dspWeno_euler1D_kepec_tecno4_rusanov_entropy_stable {γ : ℝ} (hγ : 1 < γ)
    (Φ : dspWenoMlpSpec.Parameters) {u : ℤ → ℝ → Fin 3 → ℝ} {i : ℤ} {t h : ℝ} (hh : 0 < h)
    {R : ℤ → Matrix (Fin 3) (Fin 3) ℝ} {rhoBar velBar pBar : ℤ → ℝ}
    (hm2 : u (i - 2) t ∈ euler1DAdmissibleSet) (hm1 : u (i - 1) t ∈ euler1DAdmissibleSet)
    (h0 : u i t ∈ euler1DAdmissibleSet) (hp1 : u (i + 1) t ∈ euler1DAdmissibleSet)
    (hp2 : u (i + 2) t ∈ euler1DAdmissibleSet)
    (hode : HasDerivAt (u i) (-(h⁻¹ • (tecnoFlux (ecFlux4 (kepecFlux1D γ) (fun j ↦ u j t)) R
        (fun j ↦ euler1DRusanovWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
        (dspWenoScaledJump Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R) i -
      tecnoFlux (ecFlux4 (kepecFlux1D γ) (fun j ↦ u j t)) R
        (fun j ↦ euler1DRusanovWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
        (dspWenoScaledJump Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R) (i - 1)))) t) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ euler1DEntropy γ (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux γ) (euler1DEntropyFlux γ)
          (euler1DEntropyVar γ) (kepecFlux1D γ) (fun j ↦ u j t))
          (fun j ↦ euler1DEntropyVar γ (u j t)) R
          (fun j ↦ euler1DRusanovWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
          (dspWenoScaledJump Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R) i -
        tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux γ) (euler1DEntropyFlux γ)
          (euler1DEntropyVar γ) (kepecFlux1D γ) (fun j ↦ u j t))
          (fun j ↦ euler1DEntropyVar γ (u j t)) R
          (fun j ↦ euler1DRusanovWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
          (dspWenoScaledJump Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R) (i - 1)) ≤ 0 :=
  euler1D_kepec_tecno4_rusanov_entropy_stable hγ hh hm2 hm1 h0 hp1 hp2 hode
    (dspWenoScaledJump_hasVecSignProperty Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R i)
    (dspWenoScaledJump_hasVecSignProperty Φ (fun j ↦ euler1DEntropyVar γ (u j t)) R (i - 1))

/-- Concrete Modified Sod shock-tube non-vacuity witness for `dspWenoScaledJump` at `Φ = 0`:
every cell state is admissible, the DSP-WENO scaled jump satisfies `HasVecSignProperty` and equals
`-1 / 8` on the energy entropy-variable component at interface `0`, and TeCNO4 Rusanov local
entropy dissipation across cell `0` is strictly positive. -/
theorem modSod_dspWeno_tecno4_witness :
    let u : ℤ → Fin 3 → ℝ := fun j ↦ if j ≤ 0 then modSodLeftCons else modSodRightCons
    let vGrid : ℤ → Fin 3 → ℝ := fun j ↦ euler1DEntropyVar airGamma (u j)
    let R : ℤ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let lam : ℤ → Fin 3 → ℝ := fun _ ↦ euler1DRusanovWaveSpeeds airGamma 1 (3 / 4) 1
    let jumpZ : ℤ → Fin 3 → ℝ := dspWenoScaledJump (0 : dspWenoMlpSpec.Parameters) vGrid R
    (∀ j : ℤ, u j ∈ euler1DAdmissibleSet) ∧
      HasVecSignProperty ((R 0)ᵀ *ᵥ ifaceJump vGrid 0) (jumpZ 0) ∧
      jumpZ 0 2 = -1 / 8 ∧
      0 < vGrid 0 ⬝ᵥ (tecnoFlux (ecFlux4 (kepecFlux1D airGamma) u) R lam jumpZ 0 -
            tecnoFlux (ecFlux4 (kepecFlux1D airGamma) u) R lam jumpZ (-1)) -
          (tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux airGamma) (euler1DEntropyFlux airGamma)
              (euler1DEntropyVar airGamma) (kepecFlux1D airGamma) u) vGrid R lam jumpZ 0 -
            tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux airGamma) (euler1DEntropyFlux airGamma)
              (euler1DEntropyVar airGamma) (kepecFlux1D airGamma) u) vGrid R lam jumpZ (-1)) := by
  intro u vGrid R lam jumpZ
  have hMod := modSod_ecFlux4_entropy_balance_witness
  have hsp : ∀ i : ℤ, HasVecSignProperty ((R i)ᵀ *ᵥ ifaceJump vGrid i) (jumpZ i) :=
    fun i ↦ dspWenoScaledJump_hasVecSignProperty 0 vGrid R i
  have hvL2 : euler1DEntropyVar airGamma modSodLeftCons 2 = -1 := by
    have hp := (euler1DConsOfPrim_mem_admissible (vel := 3 / 4) airGamma_gt_one
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).2
    rw [(euler1DEntropyVar_components _ _).2.2, euler1DBeta_apply, eulerBeta_apply,
      modSodLeftCons_def, hp.1, hp.2.2]; norm_num
  have hvR2 : euler1DEntropyVar airGamma modSodRightCons 2 = -5 / 4 := by
    have hp := (euler1DConsOfPrim_mem_admissible (vel := 0) airGamma_gt_one
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 1 / 10)).2
    rw [(euler1DEntropyVar_components _ _).2.2, euler1DBeta_apply, eulerBeta_apply,
      modSodRightCons_def, hp.1, hp.2.2]; norm_num
  set X2 : Fin 4 → ℝ := gridStencil (fun j ↦ ((R 0)ᵀ *ᵥ vGrid j) 2) 0
  have hX2_eq : X2 = ![-1, -1, -5 / 4, -5 / 4] := by
    dsimp only [X2]; rw [gridStencil_def]
    simp only [R, Matrix.transpose_one, Matrix.one_mulVec, vGrid, u, zero_sub, zero_add,
      ite_true_eq' (by norm_num : (-1 : ℤ) ≤ 0), ite_true_eq' (le_refl (0 : ℤ)),
      ite_false_eq' (by norm_num : ¬((1 : ℤ) ≤ 0)),
      ite_false_eq' (by norm_num : ¬((2 : ℤ) ≤ 0)), hvL2, hvR2]
  have hc_X2 : dspWenoPerturbations 0 X2 = (-1 / 8, -1 / 8) :=
    dspWenoPerturbations_zero_of_le_one (by rw [hX2_eq]; simp) (by rw [hX2_eq]; simp)
  have hj2 : jumpZ 0 2 = -1 / 8 := by
    rw [show jumpZ 0 2 = dspWenoJump 0 X2 from rfl, dspWenoJump_apply,
      guardedReconJump_eq_linear_of_ne_zero (by rw [hX2_eq]; norm_num), hc_X2, hX2_eq]; norm_num
  have hdz2 : ((R 0)ᵀ *ᵥ ifaceJump vGrid 0) 2 = -1 / 4 := by
    simp only [R, Matrix.transpose_one, Matrix.one_mulVec, ifaceJump_apply, Pi.sub_apply, vGrid, u,
      zero_add, ite_false_eq' (by norm_num : ¬((1 : ℤ) ≤ 0)), ite_true_eq' (le_refl (0 : ℤ)),
      hvR2, hvL2]; norm_num
  have hbal := tecno_entropy_balance_eq (ecFlux4 (kepecFlux1D airGamma) u)
    (ecEntropyFlux4 (euler1DFlux airGamma) (euler1DEntropyFlux airGamma)
      (euler1DEntropyVar airGamma) (kepecFlux1D airGamma) u) vGrid R lam jumpZ 0 hMod.2.2
  rw [show (0 : ℤ) - 1 = -1 by ring] at hbal; refine ⟨hMod.1, hsp 0, hj2, ?_⟩; rw [hbal]
  have hnn : ∀ i m, 0 ≤ lam i m * (((R i)ᵀ *ᵥ ifaceJump vGrid i) m * jumpZ i m) := fun i m ↦
    mul_nonneg (euler1DRusanovWaveSpeeds_nonneg _ _ _ _ m)
      ((hasSignProperty_iff _ _).mp ((hasVecSignProperty_iff _ _).mp (hsp i) m)).1
  have hlam2_pos : 0 < lam 0 2 := by
    dsimp only [lam]; rw [euler1DRusanovWaveSpeeds_apply]
    linarith [eulerSoundSpeed_pos airGamma_gt_one zero_lt_one zero_lt_one, abs_nonneg (3 / 4 : ℝ)]
  have hsum_m1 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3))) fun m _ ↦ hnn (-1) m
  have hsum_0 := Finset.single_le_sum (f := fun m : Fin 3 ↦
      lam 0 m * (((R 0)ᵀ *ᵥ ifaceJump vGrid 0) m * jumpZ 0 m))
    (fun m _ ↦ hnn 0 m) (Finset.mem_univ 2)
  rw [hdz2, hj2] at hsum_0; nlinarith

end Papers.arxiv_2403_14848
