module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrishabh Patil, Kara Hoppe, Yonatan Mintz,
   "Applications of 0-1 Neural Networks in Prescription and Prediction", arXiv:2402.18851 (v1),
   https://arxiv.org/abs/2402.18851, DOI: https://doi.org/10.1007/s10729-025-09751-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.JumpRelu
public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.BigM.Sos1McCormick
public import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BinaryExpansion
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# 0-1 Neural Network Architecture and Mixed-Integer Linear Reformulation

This module formalizes the 0-1 feedforward neural network architecture, compact parameter space,
and mixed-integer linear programming (MIP) reformulation from Section 3, Section 3.1, Section 3.3
(Assumption 3), Appendix B.1, and Appendix B.4 of Vrishabh Patil, Kara Hoppe, and Yonatan Mintz,
*"Applications of 0-1 Neural Networks in Prescription and Prediction"* (`arXiv:2402.18851v1`),
under standard Lean axioms:

1. **Binary step activation, canonical product parameter space, and Assumption 3**: uses the
   canonical threshold activation `NeuralNetwork.heaviside` ($\sigma(z) = \mathbb{1}[z \ge 0]$ from
   `PaperLib.NumericalAnalysis.NeuralNetwork.JumpRelu`), establishes its upper semicontinuity
   (`upperSemicontinuous_heaviside`) and failure of lower semicontinuity at $0$
   (`not_lowerSemicontinuous_heaviside`), and defines the canonical product-space parameter
   carrier `NetworkParams` with projections `inputWeights`..`outputBias`, coordinate continuity
   lemmas, layer evaluations `hiddenEval`, `outputLinearEval`, and `outputStepEval`, finite
   input-weight alphabet condition `HasFiniteInputAlphabet` (Assumption 3), and compact parameter
   box `paramBox` (`isCompact_paramBox`).
2. **McCormick bilinear and disjunctive step linearizations**: `IsBilinearMIP` (bridged to
   `Optimization.IsMcCormickBinaryProduct`) and `IsStepMIP` (bridged to
   `Optimization.SatisfiesLowerBigM`), with $\varepsilon > 0$ soundness and exactness away from
   $[0, \varepsilon)$, strip infeasibility on $(0, \varepsilon)$ (`not_isStepMIP_of_mem_Ioo`),
   boundary mismatch at $a = 0$ (`isStepMIP_zero_eq_zero`), and $\varepsilon = 0$ feasibility and
   boundary ambiguity (`isStepMIP_zero_eps_of_le`, `isStepMIP_zero_eps_zero_both`).
3. **Multi-layer MIP reformulation (Proposition 1)**: `IsNetworkMIP`,
   unconditional soundness (`IsNetworkMIP.eq_eval`), unique existence on bounded
   $\varepsilon$-separated networks (`prop_reform_bin`), $\varepsilon = 0$ feasibility
   (`isNetworkMIP_zero_eps`), and genuine-carrier counterexamples
   (`not_exists_isNetworkMIP_of_mem_Ioo`, `exists_isNetworkMIP_ne_outputStepEval_at_zero`).
4. **Input-layer SOS1 linearization (Appendix B.4)**: `IsInputLayerSOS1` via `Optimization.IsSos1`,
   product recovery (`IsInputLayerSOS1.z0_eq`), soundness (`IsInputLayerSOS1.eq_eval`), and
   completeness (`exists_isInputLayerSOS1`, `exists_isInputLayerSOS1_zero_eps`).

## Main declarations

- `Papers.arxiv_2402_18851.upperSemicontinuous_heaviside`,
  `Papers.arxiv_2402_18851.not_lowerSemicontinuous_heaviside`,
  `Papers.arxiv_2402_18851.NetworkParams`,
  `Papers.arxiv_2402_18851.HasFiniteInputAlphabet`, `Papers.arxiv_2402_18851.paramBox`,
  `Papers.arxiv_2402_18851.isCompact_paramBox`, `Papers.arxiv_2402_18851.hiddenEval`,
  `Papers.arxiv_2402_18851.outputLinearEval`, `Papers.arxiv_2402_18851.outputStepEval`
- `Papers.arxiv_2402_18851.IsBilinearMIP`, `Papers.arxiv_2402_18851.IsStepMIP`,
  `Papers.arxiv_2402_18851.IsNetworkMIP`, `Papers.arxiv_2402_18851.prop_reform_bin`,
  `Papers.arxiv_2402_18851.not_exists_isNetworkMIP_of_mem_Ioo`,
  `Papers.arxiv_2402_18851.exists_isNetworkMIP_ne_outputStepEval_at_zero`,
  `Papers.arxiv_2402_18851.IsInputLayerSOS1`, `Papers.arxiv_2402_18851.exists_isInputLayerSOS1`

## Source correspondence

- Section 3 (`lines 225–238`): `NeuralNetwork.heaviside`,
  `NetworkParams`, `hiddenEval`, `outputLinearEval`, `outputStepEval`.
- Section 3.1 (Proposition 1, Eqs. (2)–(13)) and
  Appendix B.1 (`lines 740–754`): `IsBilinearMIP`, `IsStepMIP`, `IsNetworkMIP`, `prop_reform_bin`.
- Section 3.3 (`lines 390–395`, Assumption 3):
  `HasFiniteInputAlphabet`, `paramBox`, `isCompact_paramBox`.
- Appendix B.4 (`lines 806–817`): `IsInputLayerSOS1`, `IsInputLayerSOS1.eq_eval`,
  `exists_isInputLayerSOS1`, `exists_isInputLayerSOS1_zero_eps`.

## Formalization Notes

- Section 3.1 (Proposition 1, Eqs. (2)–(5) and Eqs. (9)–(10)) and
  Appendix B.5 (`line 823`) in `arXiv:2402.18851v1`: for $\varepsilon > 0$, the disjunctive step
  inequalities require $a \le 0$ when $h = 0$ and $a \ge \varepsilon$ when $h = 1$. Hence no
  binary assignment exists when a unit pre-activation lands in $(0, \varepsilon)$
  (`not_isStepMIP_of_mem_Ioo`, `not_exists_isNetworkMIP_of_mem_Ioo`, disproving universal MIP
  feasibility on `line 823`), and at $a = 0$ only $h = 0$ is feasible whereas
  $\mathbb{1}[0 \ge 0] = 1$ (`isStepMIP_zero_eq_zero`,
  `exists_isNetworkMIP_ne_outputStepEval_at_zero`). Exact equivalence holds on bounded
  $\varepsilon$-separated pre-activations (`prop_reform_bin`), while setting $\varepsilon = 0$
  restores universal feasibility at the cost of boundary non-uniqueness at $a = 0$
  (`isStepMIP_zero_eps_of_le`, `isStepMIP_zero_eps_zero_both`, `isNetworkMIP_zero_eps`).
-/

public section

namespace Papers.arxiv_2402_18851

open Filter PaperLib Topology

/-! ### 1. Binary Step Activation, Parameter Space, and Architecture -/

section HeavisideStep

private lemma isBinary_heaviside (z : ℝ) : Optimization.IsBinary (NeuralNetwork.heaviside z) :=
  (Optimization.isBinary_iff _).mpr (NeuralNetwork.heaviside_eq_zero_or_one z)

/-- The binary step activation `NeuralNetwork.heaviside` ($\mathbb{1}[z \ge 0]$) is upper
semicontinuous on `ℝ`. -/
theorem upperSemicontinuous_heaviside : UpperSemicontinuous NeuralNetwork.heaviside := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy1 : 1 < y
  · convert isOpen_univ using 1
    ext z; simp [(NeuralNetwork.heaviside_le_one z).trans_lt hy1]
  · by_cases hy0 : 0 < y
    · convert isOpen_Iio (a := (0 : ℝ)) using 1
      ext z
      by_cases hz : 0 ≤ z
      · simp [NeuralNetwork.heaviside_of_nonneg hz, hy1, not_lt.mpr hz]
      · have hzlt : z < 0 := not_le.mp hz
        simp [hy0, hzlt]
    · convert isOpen_empty using 1
      ext z
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (le_of_not_gt hy0).trans (NeuralNetwork.heaviside_nonneg z)

/-- The binary step activation `NeuralNetwork.heaviside` ($\mathbb{1}[z \ge 0]$) is not lower
semicontinuous on `ℝ`. -/
theorem not_lowerSemicontinuous_heaviside : ¬ LowerSemicontinuous NeuralNetwork.heaviside := by
  intro hlsc
  have hev := hlsc 0 (1 / 2) (by simp; norm_num)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
  have hpt : dist (-(δ / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hval := hδ hpt
  dsimp only at hval
  rw [NeuralNetwork.heaviside_of_neg (by linarith)] at hval
  norm_num at hval

end HeavisideStep

section Architecture

/-- Parameters `θ = (α₀, β₀, α_{1..m}, β_{1..m}, α_{out}, β_{out})` of an `(m + 1)`-hidden-layer
feedforward neural network with input feature type `F`, hidden width `K`, and output index type
`T`, represented as a product type so normed, topological, and Borel measurable structures are
inherited directly from `Mathlib`. -/
abbrev NetworkParams (F T : Type*) (K m : ℕ) : Type _ :=
  (Fin K → F → ℝ) × (Fin K → ℝ) × (Fin m → Fin K → Fin K → ℝ) ×
    (Fin m → Fin K → ℝ) × (T → Fin K → ℝ) × (T → ℝ)

variable {F T : Type*} {K m : ℕ}

/-- Input-layer weight matrix `Fin K → F → ℝ` of network parameters `θ`. -/
def inputWeights (θ : NetworkParams F T K m) : Fin K → F → ℝ := θ.1

/-- Input-layer bias vector `Fin K → ℝ` of network parameters `θ`. -/
def inputBias (θ : NetworkParams F T K m) : Fin K → ℝ := θ.2.1

/-- Interior hidden-layer weight tensors `Fin m → Fin K → Fin K → ℝ` of network parameters `θ`. -/
def hiddenWeights (θ : NetworkParams F T K m) : Fin m → Fin K → Fin K → ℝ := θ.2.2.1

/-- Interior hidden-layer bias vectors `Fin m → Fin K → ℝ` of network parameters `θ`. -/
def hiddenBias (θ : NetworkParams F T K m) : Fin m → Fin K → ℝ := θ.2.2.2.1

/-- Output-layer weight matrix `T → Fin K → ℝ` of network parameters `θ`. -/
def outputWeights (θ : NetworkParams F T K m) : T → Fin K → ℝ := θ.2.2.2.2.1

/-- Output-layer bias vector `T → ℝ` of network parameters `θ`. -/
def outputBias (θ : NetworkParams F T K m) : T → ℝ := θ.2.2.2.2.2

/-- Constructor assembling `NetworkParams F T K m` from its six weight and bias components. -/
def mkNetworkParams (w0 : Fin K → F → ℝ) (b0 : Fin K → ℝ)
    (wH : Fin m → Fin K → Fin K → ℝ) (bH : Fin m → Fin K → ℝ)
    (wOut : T → Fin K → ℝ) (bOut : T → ℝ) : NetworkParams F T K m :=
  (w0, b0, wH, bH, wOut, bOut)

theorem inputWeights_def (θ : NetworkParams F T K m) : inputWeights θ = θ.1 := by rfl
theorem inputBias_def (θ : NetworkParams F T K m) : inputBias θ = θ.2.1 := by rfl
theorem hiddenWeights_def (θ : NetworkParams F T K m) : hiddenWeights θ = θ.2.2.1 := by rfl
theorem hiddenBias_def (θ : NetworkParams F T K m) : hiddenBias θ = θ.2.2.2.1 := by rfl
theorem outputWeights_def (θ : NetworkParams F T K m) : outputWeights θ = θ.2.2.2.2.1 := by rfl
theorem outputBias_def (θ : NetworkParams F T K m) : outputBias θ = θ.2.2.2.2.2 := by rfl

section MkProjections

variable (w0 : Fin K → F → ℝ) (b0 : Fin K → ℝ) (wH : Fin m → Fin K → Fin K → ℝ)
  (bH : Fin m → Fin K → ℝ) (wOut : T → Fin K → ℝ) (bOut : T → ℝ)

theorem mkNetworkParams_def :
    mkNetworkParams w0 b0 wH bH wOut bOut = (w0, b0, wH, bH, wOut, bOut) := by rfl

@[simp, grind =]
theorem inputWeights_mkNetworkParams :
    inputWeights (mkNetworkParams w0 b0 wH bH wOut bOut) = w0 := by rfl

@[simp, grind =]
theorem inputBias_mkNetworkParams :
    inputBias (mkNetworkParams w0 b0 wH bH wOut bOut) = b0 := by rfl

@[simp, grind =]
theorem hiddenWeights_mkNetworkParams :
    hiddenWeights (mkNetworkParams w0 b0 wH bH wOut bOut) = wH := by rfl

@[simp, grind =]
theorem hiddenBias_mkNetworkParams :
    hiddenBias (mkNetworkParams w0 b0 wH bH wOut bOut) = bH := by rfl

@[simp, grind =]
theorem outputWeights_mkNetworkParams :
    outputWeights (mkNetworkParams w0 b0 wH bH wOut bOut) = wOut := by rfl

@[simp, grind =]
theorem outputBias_mkNetworkParams :
    outputBias (mkNetworkParams w0 b0 wH bH wOut bOut) = bOut := by rfl

end MkProjections

@[simp]
theorem mkNetworkParams_eta (θ : NetworkParams F T K m) :
    mkNetworkParams (inputWeights θ) (inputBias θ) (hiddenWeights θ)
      (hiddenBias θ) (outputWeights θ) (outputBias θ) = θ := by rfl

/-- Coordinate evaluation `θ ↦ inputWeights θ k d` is continuous on `NetworkParams F T K m`. -/
theorem continuous_inputWeights_apply (k : Fin K) (d : F) :
    Continuous (fun θ : NetworkParams F T K m ↦ inputWeights θ k d) :=
  (continuous_apply d).comp ((continuous_apply k).comp continuous_fst)

/-- Coordinate evaluation `θ ↦ inputBias θ k` is continuous on `NetworkParams F T K m`. -/
theorem continuous_inputBias_apply (k : Fin K) :
    Continuous (fun θ : NetworkParams F T K m ↦ inputBias θ k) :=
  (continuous_apply k).comp (continuous_fst.comp continuous_snd)

/-- Coordinate evaluation `θ ↦ hiddenWeights θ ℓ k k'` is continuous on `NetworkParams F T K m`. -/
theorem continuous_hiddenWeights_apply (ℓ : Fin m) (k k' : Fin K) :
    Continuous (fun θ : NetworkParams F T K m ↦ hiddenWeights θ ℓ k k') :=
  (continuous_apply k').comp ((continuous_apply k).comp
    ((continuous_apply ℓ).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))

/-- Coordinate evaluation `θ ↦ hiddenBias θ ℓ k` is continuous on `NetworkParams F T K m`. -/
theorem continuous_hiddenBias_apply (ℓ : Fin m) (k : Fin K) :
    Continuous (fun θ : NetworkParams F T K m ↦ hiddenBias θ ℓ k) :=
  (continuous_apply k).comp ((continuous_apply ℓ).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))

/-- Coordinate evaluation `θ ↦ outputWeights θ t k'` is continuous on `NetworkParams F T K m`. -/
theorem continuous_outputWeights_apply (t : T) (k' : Fin K) :
    Continuous (fun θ : NetworkParams F T K m ↦ outputWeights θ t k') :=
  (continuous_apply k').comp ((continuous_apply t).comp (continuous_fst.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

/-- Coordinate evaluation `θ ↦ outputBias θ t` is continuous on `NetworkParams F T K m`. -/
theorem continuous_outputBias_apply (t : T) :
    Continuous (fun θ : NetworkParams F T K m ↦ outputBias θ t) :=
  (continuous_apply t).comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))

/-- Finite-alphabet restriction on first-layer input weights: every weight `inputWeights θ k d`
belongs to the finite set `A`. -/
def HasFiniteInputAlphabet (A : Finset ℝ) (θ : NetworkParams F T K m) : Prop :=
  ∀ k d, inputWeights θ k d ∈ A

theorem hasFiniteInputAlphabet_def (A : Finset ℝ) (θ : NetworkParams F T K m) :
    HasFiniteInputAlphabet A θ = ∀ k d, inputWeights θ k d ∈ A := by rfl

@[simp, grind =]
theorem hasFiniteInputAlphabet_iff (A : Finset ℝ) (θ : NetworkParams F T K m) :
    HasFiniteInputAlphabet A θ ↔ ∀ k d, inputWeights θ k d ∈ A := by rfl

/-- Parameter box where input weights take values in a finite alphabet `A`, interior hidden and
output weights lie in `[αL, αU]`, and all biases lie in `[βL, βU]`. -/
def paramBox (A : Finset ℝ) (αL αU βL βU : ℝ) : Set (NetworkParams F T K m) :=
  {θ | (∀ k d, inputWeights θ k d ∈ (A : Set ℝ)) ∧
    (∀ k, inputBias θ k ∈ Set.Icc βL βU) ∧
    (∀ ℓ k k', hiddenWeights θ ℓ k k' ∈ Set.Icc αL αU) ∧
    (∀ ℓ k, hiddenBias θ ℓ k ∈ Set.Icc βL βU) ∧
    (∀ t k', outputWeights θ t k' ∈ Set.Icc αL αU) ∧
    (∀ t, outputBias θ t ∈ Set.Icc βL βU)}

theorem paramBox_def (A : Finset ℝ) (αL αU βL βU : ℝ) :
    paramBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU =
      {θ | (∀ k d, inputWeights θ k d ∈ (A : Set ℝ)) ∧
        (∀ k, inputBias θ k ∈ Set.Icc βL βU) ∧
        (∀ ℓ k k', hiddenWeights θ ℓ k k' ∈ Set.Icc αL αU) ∧
        (∀ ℓ k, hiddenBias θ ℓ k ∈ Set.Icc βL βU) ∧
        (∀ t k', outputWeights θ t k' ∈ Set.Icc αL αU) ∧
        (∀ t, outputBias θ t ∈ Set.Icc βL βU)} := by rfl

@[simp, grind =]
theorem mem_paramBox_iff {A : Finset ℝ} {αL αU βL βU : ℝ} {θ : NetworkParams F T K m} :
    θ ∈ paramBox A αL αU βL βU ↔
      (∀ k d, inputWeights θ k d ∈ A) ∧
      (∀ k, inputBias θ k ∈ Set.Icc βL βU) ∧
      (∀ ℓ k k', hiddenWeights θ ℓ k k' ∈ Set.Icc αL αU) ∧
      (∀ ℓ k, hiddenBias θ ℓ k ∈ Set.Icc βL βU) ∧
      (∀ t k', outputWeights θ t k' ∈ Set.Icc αL αU) ∧
      (∀ t, outputBias θ t ∈ Set.Icc βL βU) := by
  simp [paramBox]

/-- Every parameter tuple in `paramBox A αL αU βL βU` satisfies `HasFiniteInputAlphabet A`. -/
theorem hasFiniteInputAlphabet_of_mem_paramBox {A : Finset ℝ} {αL αU βL βU : ℝ}
    {θ : NetworkParams F T K m} (hθ : θ ∈ paramBox A αL αU βL βU) :
    HasFiniteInputAlphabet A θ :=
  (mem_paramBox_iff.mp hθ).1

/-- The parameter box `paramBox A αL αU βL βU` is nonempty whenever `A` is nonempty, `αL ≤ αU`,
and `βL ≤ βU`. -/
theorem nonempty_paramBox {A : Finset ℝ} {αL αU βL βU : ℝ}
    (hA : A.Nonempty) (hα : αL ≤ αU) (hβ : βL ≤ βU) :
    (paramBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU).Nonempty := by
  rcases hA with ⟨a₀, ha₀⟩
  refine ⟨mkNetworkParams (fun _ _ ↦ a₀) (fun _ ↦ βL) (fun _ _ _ ↦ αL)
    (fun _ _ ↦ βL) (fun _ _ ↦ αL) (fun _ ↦ βL), ?_⟩
  simp [ha₀, hα, hβ]

/-- Compactness of `paramBox A αL αU βL βU` in the product topology on `NetworkParams F T K m`. -/
theorem isCompact_paramBox (A : Finset ℝ) (αL αU βL βU : ℝ) :
    IsCompact (paramBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU) := by
  have heq : paramBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU =
      (Set.univ.pi fun _ : Fin K ↦ Set.univ.pi fun _ : F ↦ (A : Set ℝ)) ×ˢ
        ((Set.univ.pi fun _ : Fin K ↦ Set.Icc βL βU) ×ˢ
          ((Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin K ↦
              Set.univ.pi fun _ : Fin K ↦ Set.Icc αL αU) ×ˢ
            ((Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin K ↦ Set.Icc βL βU) ×ˢ
              ((Set.univ.pi fun _ : T ↦ Set.univ.pi fun _ : Fin K ↦ Set.Icc αL αU) ×ˢ
                (Set.univ.pi fun _ : T ↦ Set.Icc βL βU))))) := by
    ext ⟨w0, b0, wH, bH, wOut, bOut⟩
    simp only [paramBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ_pi]
    rfl
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ A.finite_toSet.isCompact).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
          isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)))))

/-- First-layer affine pre-activation for hidden unit `k` at input `x`. -/
def inputPreactivation [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (k : Fin K) : ℝ :=
  (∑ d : F, inputWeights θ k d * x d) + inputBias θ k

theorem inputPreactivation_def [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (k : Fin K) :
    inputPreactivation θ x k = (∑ d : F, inputWeights θ k d * x d) + inputBias θ k := by rfl

/-- Continuity of `θ ↦ inputPreactivation θ x k` on `NetworkParams F T K m`. -/
theorem continuous_inputPreactivation [Fintype F] (x : F → ℝ) (k : Fin K) :
    Continuous (fun θ : NetworkParams F T K m ↦ inputPreactivation θ x k) :=
  (continuous_finsetSum _ fun d _ ↦ (continuous_inputWeights_apply k d).mul continuous_const).add
    (continuous_inputBias_apply k)

/-- Output of hidden unit `k` in layer `ℓ : Fin (m + 1)` at input `x`. -/
noncomputable def hiddenEval [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ)
    (ℓ : Fin (m + 1)) (k : Fin K) : ℝ :=
  Nat.rec
    (fun k' ↦ NeuralNetwork.heaviside (inputPreactivation θ x k'))
    (fun j prev k' ↦
      if h : j < m then
        NeuralNetwork.heaviside
          ((∑ k'' : Fin K, hiddenWeights θ ⟨j, h⟩ k' k'' * prev k'') + hiddenBias θ ⟨j, h⟩ k')
      else 0)
    ℓ.1 k

theorem hiddenEval_def [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ)
    (ℓ : Fin (m + 1)) (k : Fin K) :
    hiddenEval θ x ℓ k =
      Nat.rec
        (fun k' ↦ NeuralNetwork.heaviside (inputPreactivation θ x k'))
        (fun j prev k' ↦
          if h : j < m then
            NeuralNetwork.heaviside
              ((∑ k'' : Fin K, hiddenWeights θ ⟨j, h⟩ k' k'' * prev k'') +
                hiddenBias θ ⟨j, h⟩ k')
          else 0)
        ℓ.1 k := by rfl

/-- Pre-activation of hidden unit `k` in interior layer `ℓ.succ` (`ℓ : Fin m`) at input `x`. -/
noncomputable def hiddenPreactivation [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ)
    (ℓ : Fin m) (k : Fin K) : ℝ :=
  (∑ k' : Fin K, hiddenWeights θ ℓ k k' * hiddenEval θ x ℓ.castSucc k') + hiddenBias θ ℓ k

theorem hiddenPreactivation_def [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ)
    (ℓ : Fin m) (k : Fin K) :
    hiddenPreactivation θ x ℓ k =
      (∑ k' : Fin K, hiddenWeights θ ℓ k k' * hiddenEval θ x ℓ.castSucc k') +
        hiddenBias θ ℓ k := by rfl

@[simp, grind =]
theorem hiddenEval_zero [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (k : Fin K) :
    hiddenEval θ x 0 k = NeuralNetwork.heaviside (inputPreactivation θ x k) := by rfl

@[simp, grind =]
theorem hiddenEval_succ [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ)
    (ℓ : Fin m) (k : Fin K) :
    hiddenEval θ x ℓ.succ k = NeuralNetwork.heaviside (hiddenPreactivation θ x ℓ k) := by
  simp [hiddenEval, hiddenPreactivation]

/-- Every hidden unit output takes binary values in `{0, 1}`. -/
theorem isBinary_hiddenEval [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ)
    (ℓ : Fin (m + 1)) (k : Fin K) : Optimization.IsBinary (hiddenEval θ x ℓ k) := by
  obtain ⟨j, hj⟩ := ℓ
  induction j with
  | zero => exact isBinary_heaviside _
  | succ j _ =>
    have hjm : j < m := Nat.lt_of_succ_lt_succ hj
    change Optimization.IsBinary (hiddenEval θ x (Fin.succ ⟨j, hjm⟩) k)
    rw [hiddenEval_succ]
    exact isBinary_heaviside _

/-- Final-layer affine pre-activation for output unit `t` at input `x`. -/
noncomputable def outputPreactivation [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (t : T) :
    ℝ :=
  (∑ k' : Fin K, outputWeights θ t k' * hiddenEval θ x ⟨m, Nat.lt_succ_self m⟩ k') +
    outputBias θ t

theorem outputPreactivation_def [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (t : T) :
    outputPreactivation θ x t =
      (∑ k' : Fin K, outputWeights θ t k' * hiddenEval θ x ⟨m, Nat.lt_succ_self m⟩ k') +
        outputBias θ t := by rfl

/-- Linear output layer evaluation without threshold activation at output unit `t`. -/
noncomputable def outputLinearEval [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (t : T) :
    ℝ :=
  outputPreactivation θ x t

theorem outputLinearEval_def [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) :
    outputLinearEval θ x = fun t ↦ outputPreactivation θ x t := by rfl

@[simp, grind =]
theorem outputLinearEval_apply [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (t : T) :
    outputLinearEval θ x t = outputPreactivation θ x t := by rfl

/-- Binary-activated output layer evaluation
`NeuralNetwork.heaviside (outputPreactivation θ x t)`. -/
noncomputable def outputStepEval [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (t : T) :
    ℝ :=
  NeuralNetwork.heaviside (outputPreactivation θ x t)

theorem outputStepEval_def [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) :
    outputStepEval θ x = fun t ↦ NeuralNetwork.heaviside (outputPreactivation θ x t) := by rfl

@[simp, grind =]
theorem outputStepEval_apply [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (t : T) :
    outputStepEval θ x t = NeuralNetwork.heaviside (outputPreactivation θ x t) := by rfl

/-- Binary-activated output units always take values in `{0, 1}`. -/
theorem isBinary_outputStepEval [Fintype F] (θ : NetworkParams F T K m) (x : F → ℝ) (t : T) :
    Optimization.IsBinary (outputStepEval θ x t) :=
  isBinary_heaviside _

end Architecture

/-! ### 2. McCormick Bilinear and Big-$M$ Disjunctive Step Constraints -/

section LinearizationBlocks

/-- Big-$M$ McCormick linearization of the bilinear product `z = α * h` for bounded continuous `α`
and binary `h`. -/
def IsBilinearMIP (M α h z : ℝ) : Prop :=
  z ≤ α + M * (1 - h) ∧ z ≥ α - M * (1 - h) ∧ -M * h ≤ z ∧ z ≤ M * h

theorem isBilinearMIP_def (M α h z : ℝ) :
    IsBilinearMIP M α h z =
      (z ≤ α + M * (1 - h) ∧ z ≥ α - M * (1 - h) ∧ -M * h ≤ z ∧ z ≤ M * h) := by rfl

@[simp, grind =]
theorem isBilinearMIP_iff (M α h z : ℝ) :
    IsBilinearMIP M α h z ↔
      z ≤ α + M * (1 - h) ∧ z ≥ α - M * (1 - h) ∧ -M * h ≤ z ∧ z ≤ M * h := by rfl

/-- Exactness of `IsBilinearMIP`: when `|α| ≤ M` and `h ∈ {0, 1}`, the McCormick constraints hold
if and only if `z = α * h`. -/
theorem isBilinearMIP_iff_eq_mul {M α h z : ℝ} (hM : |α| ≤ M) (hh : Optimization.IsBinary h) :
    IsBilinearMIP M α h z ↔ z = α * h := by
  have hle : -M ≤ α ∧ α ≤ M := abs_le.mp hM
  rcases hh with rfl | rfl
  · simp only [isBilinearMIP_iff, sub_zero, mul_one, mul_zero]
    exact ⟨fun ⟨_, _, h3, h4⟩ ↦ by linarith, fun h ↦ h ▸ ⟨by linarith, by linarith, le_rfl, le_rfl⟩⟩
  · simp only [isBilinearMIP_iff, sub_self, mul_zero, add_zero, sub_zero, mul_one]
    exact ⟨fun ⟨h1, h2, _, _⟩ ↦ by linarith, fun h ↦ by
      rw [h]
      exact ⟨le_rfl, le_rfl, by linarith, hle.2⟩⟩

/-- Bridge from `Optimization.IsMcCormickBinaryProduct` on nonnegative bounded factors
`0 ≤ α ≤ M` to `IsBilinearMIP`. -/
theorem isBilinearMIP_of_isMcCormickBinaryProduct {M α h z : ℝ}
    (hα0 : 0 ≤ α) (hαM : α ≤ M) (hh : Optimization.IsBinary h)
    (hmc : Optimization.IsMcCormickBinaryProduct M α h z) :
    IsBilinearMIP M α h z := by
  rw [isBilinearMIP_iff_eq_mul (abs_le.mpr ⟨by linarith, hαM⟩) hh]
  exact (Optimization.isMcCormickBinaryProduct_iff_eq_mul hα0 hαM hh).mp hmc

/-- Big-$M$ disjunctive linearization of binary step activation:
`a ≤ M * h` and `a ≥ ε + (-M - ε) * (1 - h)`. -/
def IsStepMIP (M ε a h : ℝ) : Prop :=
  a ≤ M * h ∧ a ≥ ε + (-M - ε) * (1 - h)

theorem isStepMIP_def (M ε a h : ℝ) :
    IsStepMIP M ε a h = (a ≤ M * h ∧ a ≥ ε + (-M - ε) * (1 - h)) := by rfl

@[simp, grind =]
theorem isStepMIP_iff (M ε a h : ℝ) :
    IsStepMIP M ε a h ↔ a ≤ M * h ∧ a ≥ ε + (-M - ε) * (1 - h) := by rfl

/-- Exact bridge between `IsStepMIP` and `Optimization.SatisfiesLowerBigM`:
`IsStepMIP M ε a h` holds if and only if `SatisfiesLowerBigM ε a ε M (M + ε) h` holds. -/
theorem isStepMIP_iff_satisfiesLowerBigM (M ε a h : ℝ) :
    IsStepMIP M ε a h ↔ Optimization.SatisfiesLowerBigM ε a ε M (M + ε) h := by
  simp only [isStepMIP_iff, Optimization.satisfiesLowerBigM_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Unconditional soundness of `IsStepMIP` for `ε > 0` on binary `h`: `h = 1 ↔ ε ≤ a`. -/
theorem IsStepMIP.eq_one_iff_le {M ε a h : ℝ}
    (hε : 0 < ε) (hh : Optimization.IsBinary h) (hstep : IsStepMIP M ε a h) :
    h = 1 ↔ ε ≤ a :=
  ((isStepMIP_iff_satisfiesLowerBigM M ε a h).mp hstep).eq_one_iff_le_of_pos hε hh

/-- Unconditional soundness of `IsStepMIP` for `ε > 0` on binary `h`: `h = 0 ↔ a ≤ 0`. -/
theorem IsStepMIP.eq_zero_iff_nonpos {M ε a h : ℝ}
    (hε : 0 < ε) (hh : Optimization.IsBinary h) (hstep : IsStepMIP M ε a h) :
    h = 0 ↔ a ≤ 0 := by
  rcases hh with rfl | rfl
  · simp only [isStepMIP_iff, mul_zero, sub_zero, mul_one] at hstep
    exact ⟨fun _ ↦ hstep.1, fun _ ↦ rfl⟩
  · simp only [isStepMIP_iff, mul_one, sub_self, mul_zero, add_zero] at hstep
    exact ⟨fun h10 ↦ by norm_num at h10, fun ha0 ↦ by linarith⟩

/-- Any feasible binary solution to `IsStepMIP` with `ε > 0` forces `a ∉ (0, ε)`. -/
theorem IsStepMIP.not_mem_Ioo {M ε a h : ℝ}
    (hε : 0 < ε) (hh : Optimization.IsBinary h) (hstep : IsStepMIP M ε a h) :
    a ∉ Set.Ioo 0 ε := by
  rintro ⟨ha0, haε⟩
  rcases hh with rfl | rfl
  · linarith [(hstep.eq_zero_iff_nonpos hε Optimization.isBinary_zero).mp rfl]
  · linarith [(hstep.eq_one_iff_le hε Optimization.isBinary_one).mp rfl]

/-- Any feasible binary solution to `IsStepMIP` with `ε > 0` and `a ≠ 0` agrees with
`NeuralNetwork.heaviside a`. -/
theorem IsStepMIP.eq_heaviside {M ε a h : ℝ}
    (hε : 0 < ε) (hh : Optimization.IsBinary h) (hstep : IsStepMIP M ε a h) (ha0 : a ≠ 0) :
    h = NeuralNetwork.heaviside a := by
  by_cases ha : 0 ≤ a
  · have ha_ge : ε ≤ a := by
      by_contra hlt
      exact hstep.not_mem_Ioo hε hh ⟨lt_of_le_of_ne ha ha0.symm, not_le.mp hlt⟩
    rw [NeuralNetwork.heaviside_of_nonneg ha]
    exact (hstep.eq_one_iff_le hε hh).mpr ha_ge
  · have halt : a < 0 := not_le.mp ha
    rw [NeuralNetwork.heaviside_of_neg halt]
    exact (hstep.eq_zero_iff_nonpos hε hh).mpr halt.le

/-- Exact equivalence for `IsStepMIP` on `ε`-separated bounded pre-activations: when `0 < ε`,
`|a| ≤ M`, `a < 0 ∨ ε ≤ a`, and `h ∈ {0, 1}`,
`IsStepMIP M ε a h ↔ h = NeuralNetwork.heaviside a`. -/
theorem isStepMIP_iff_eq_heaviside {M ε a h : ℝ}
    (hε : 0 < ε) (hM : |a| ≤ M) (hsep : a < 0 ∨ ε ≤ a) (hh : Optimization.IsBinary h) :
    IsStepMIP M ε a h ↔ h = NeuralNetwork.heaviside a := by
  have ha0 : a ≠ 0 := by rcases hsep with hlt | hle <;> linarith
  refine ⟨fun hs ↦ hs.eq_heaviside hε hh ha0, ?_⟩
  rintro rfl
  have hle : -M ≤ a ∧ a ≤ M := abs_le.mp hM
  rcases hsep with ha0 | haε
  · rw [NeuralNetwork.heaviside_of_neg ha0, isStepMIP_iff]
    exact ⟨by linarith, by linarith⟩
  · rw [NeuralNetwork.heaviside_of_nonneg (hε.le.trans haε), isStepMIP_iff]
    exact ⟨by linarith [hle.2], by linarith⟩

/-- Infeasibility of `IsStepMIP` on the open strip `(0, ε)`: no binary `h` satisfies
`IsStepMIP M ε a h` when `0 < a < ε`. -/
theorem not_isStepMIP_of_mem_Ioo {M ε a h : ℝ}
    (ha : a ∈ Set.Ioo 0 ε) (hh : Optimization.IsBinary h) :
    ¬ IsStepMIP M ε a h :=
  fun hstep ↦ hstep.not_mem_Ioo (ha.1.trans ha.2) hh ha

/-- Boundary mismatch at `a = 0`: for `ε > 0` and `M ≥ 0`, `h = 0` satisfies `IsStepMIP M ε 0 0`
and `h = 1` does not, whereas `NeuralNetwork.heaviside 0 = 1`. -/
theorem isStepMIP_zero_eq_zero {M ε : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    IsStepMIP M ε 0 0 ∧ ¬ IsStepMIP M ε 0 1 ∧ NeuralNetwork.heaviside 0 = 1 := by
  rw [isStepMIP_iff, isStepMIP_iff, NeuralNetwork.heaviside_of_nonneg le_rfl]
  exact ⟨⟨by linarith, by linarith⟩, fun ⟨_, h2⟩ ↦ by linarith, rfl⟩

/-- At tolerance `ε = 0`, `NeuralNetwork.heaviside a` always satisfies
`IsStepMIP M 0 a (NeuralNetwork.heaviside a)` whenever `|a| ≤ M`, including at `a = 0`. -/
theorem isStepMIP_zero_eps_of_le {M a : ℝ} (hM : |a| ≤ M) :
    IsStepMIP M 0 a (NeuralNetwork.heaviside a) := by
  have hle : -M ≤ a ∧ a ≤ M := abs_le.mp hM
  by_cases ha : 0 ≤ a
  · rw [NeuralNetwork.heaviside_of_nonneg ha, isStepMIP_iff]
    exact ⟨by linarith [hle.2], by linarith⟩
  · rw [NeuralNetwork.heaviside_of_neg (not_le.mp ha), isStepMIP_iff]
    exact ⟨by linarith, by linarith⟩

/-- Boundary ambiguity at `ε = 0` and `a = 0`: whenever `0 ≤ M`, both `h = 0` and `h = 1` satisfy
`IsStepMIP M 0 0 h`. -/
theorem isStepMIP_zero_eps_zero_both {M : ℝ} (hM : 0 ≤ M) :
    IsStepMIP M 0 0 0 ∧ IsStepMIP M 0 0 1 := by
  rw [isStepMIP_iff, isStepMIP_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end LinearizationBlocks

/-! ### 3. Multi-Layer Binary Network MIP Reformulation -/

section MultiLayerMIP

variable {F T : Type*} {K m n : ℕ}

/-- Full mixed-integer linear reformulation of an `(m + 1)`-hidden-layer 0-1 neural network with
parameters `θ`, inputs `x : Fin n → F → ℝ`, big-$M$ constant `M`, tolerance `ε`, hidden unit
variables `h`, hidden bilinear variables `zH`, output variables `hOut`, and output bilinear
variables `zOut`. -/
def IsNetworkMIP [Fintype F] (θ : NetworkParams F T K m) (x : Fin n → F → ℝ) (M ε : ℝ)
    (h : Fin n → Fin (m + 1) → Fin K → ℝ) (zH : Fin n → Fin m → Fin K → Fin K → ℝ)
    (hOut : Fin n → T → ℝ) (zOut : Fin n → T → Fin K → ℝ) : Prop :=
  (∀ i ℓ k, Optimization.IsBinary (h i ℓ k)) ∧
  (∀ i t, Optimization.IsBinary (hOut i t)) ∧
  (∀ i k, IsStepMIP M ε ((∑ d : F, inputWeights θ k d * x i d) + inputBias θ k) (h i 0 k)) ∧
  (∀ i (ℓ : Fin m) k,
    IsStepMIP M ε ((∑ k' : Fin K, zH i ℓ k k') + hiddenBias θ ℓ k) (h i ℓ.succ k)) ∧
  (∀ i (ℓ : Fin m) k k', IsBilinearMIP M (hiddenWeights θ ℓ k k') (h i ℓ.castSucc k')
    (zH i ℓ k k')) ∧
  (∀ i t, IsStepMIP M ε ((∑ k' : Fin K, zOut i t k') + outputBias θ t) (hOut i t)) ∧
  (∀ i t k', IsBilinearMIP M (outputWeights θ t k') (h i ⟨m, Nat.lt_succ_self m⟩ k')
    (zOut i t k'))

theorem isNetworkMIP_def [Fintype F] (θ : NetworkParams F T K m) (x : Fin n → F → ℝ) (M ε : ℝ)
    (h : Fin n → Fin (m + 1) → Fin K → ℝ) (zH : Fin n → Fin m → Fin K → Fin K → ℝ)
    (hOut : Fin n → T → ℝ) (zOut : Fin n → T → Fin K → ℝ) :
    IsNetworkMIP θ x M ε h zH hOut zOut =
      ((∀ i ℓ k, Optimization.IsBinary (h i ℓ k)) ∧
      (∀ i t, Optimization.IsBinary (hOut i t)) ∧
      (∀ i k, IsStepMIP M ε ((∑ d : F, inputWeights θ k d * x i d) + inputBias θ k) (h i 0 k)) ∧
      (∀ i (ℓ : Fin m) k,
        IsStepMIP M ε ((∑ k' : Fin K, zH i ℓ k k') + hiddenBias θ ℓ k) (h i ℓ.succ k)) ∧
      (∀ i (ℓ : Fin m) k k', IsBilinearMIP M (hiddenWeights θ ℓ k k') (h i ℓ.castSucc k')
        (zH i ℓ k k')) ∧
      (∀ i t, IsStepMIP M ε ((∑ k' : Fin K, zOut i t k') + outputBias θ t) (hOut i t)) ∧
      (∀ i t k', IsBilinearMIP M (outputWeights θ t k') (h i ⟨m, Nat.lt_succ_self m⟩ k')
        (zOut i t k'))) := by rfl

@[simp, grind =]
theorem isNetworkMIP_iff [Fintype F] (θ : NetworkParams F T K m) (x : Fin n → F → ℝ) (M ε : ℝ)
    (h : Fin n → Fin (m + 1) → Fin K → ℝ) (zH : Fin n → Fin m → Fin K → Fin K → ℝ)
    (hOut : Fin n → T → ℝ) (zOut : Fin n → T → Fin K → ℝ) :
    IsNetworkMIP θ x M ε h zH hOut zOut ↔
      (∀ i ℓ k, Optimization.IsBinary (h i ℓ k)) ∧
      (∀ i t, Optimization.IsBinary (hOut i t)) ∧
      (∀ i k, IsStepMIP M ε ((∑ d : F, inputWeights θ k d * x i d) + inputBias θ k) (h i 0 k)) ∧
      (∀ i (ℓ : Fin m) k,
        IsStepMIP M ε ((∑ k' : Fin K, zH i ℓ k k') + hiddenBias θ ℓ k) (h i ℓ.succ k)) ∧
      (∀ i (ℓ : Fin m) k k', IsBilinearMIP M (hiddenWeights θ ℓ k k') (h i ℓ.castSucc k')
        (zH i ℓ k k')) ∧
      (∀ i t, IsStepMIP M ε ((∑ k' : Fin K, zOut i t k') + outputBias θ t) (hOut i t)) ∧
      (∀ i t k', IsBilinearMIP M (outputWeights θ t k') (h i ⟨m, Nat.lt_succ_self m⟩ k')
        (zOut i t k')) := by rfl

/-- Unconditional soundness of `IsNetworkMIP`: whenever `ε > 0`, all hidden and output weights are
bounded in magnitude by `M`, and no unit pre-activation vanishes, any feasible MIP assignment
`(h, zH, hOut, zOut)` agrees identically with the forward evaluation of `θ`. -/
theorem IsNetworkMIP.eq_eval [Fintype F] {θ : NetworkParams F T K m} {x : Fin n → F → ℝ}
    {M ε : ℝ} {h : Fin n → Fin (m + 1) → Fin K → ℝ}
    {zH : Fin n → Fin m → Fin K → Fin K → ℝ} {hOut : Fin n → T → ℝ}
    {zOut : Fin n → T → Fin K → ℝ}
    (hmip : IsNetworkMIP θ x M ε h zH hOut zOut) (hε : 0 < ε)
    (hwH : ∀ ℓ k k', |hiddenWeights θ ℓ k k'| ≤ M)
    (hwOut : ∀ t k', |outputWeights θ t k'| ≤ M)
    (hz0 : ∀ i k, inputPreactivation θ (x i) k ≠ 0)
    (hzH : ∀ i ℓ k, hiddenPreactivation θ (x i) ℓ k ≠ 0)
    (hzOut : ∀ i t, outputPreactivation θ (x i) t ≠ 0) :
    (∀ i ℓ k, h i ℓ k = hiddenEval θ (x i) ℓ k) ∧
    (∀ i ℓ k k', zH i ℓ k k' = hiddenWeights θ ℓ k k' * hiddenEval θ (x i) ℓ.castSucc k') ∧
    (∀ i t, hOut i t = outputStepEval θ (x i) t) ∧
    (∀ i t k',
      zOut i t k' = outputWeights θ t k' * hiddenEval θ (x i) ⟨m, Nat.lt_succ_self m⟩ k') := by
  rcases hmip with ⟨hhBin, hOutBin, h0Step, hStep, hBilin, hOutStep, hOutBilin⟩
  have hhEq : ∀ i (ℓ : Fin (m + 1)) k, h i ℓ k = hiddenEval θ (x i) ℓ k := by
    intro i ⟨j, hj⟩ k
    induction j generalizing k with
    | zero =>
      change h i 0 k = hiddenEval θ (x i) 0 k
      rw [hiddenEval_zero]
      exact (h0Step i k).eq_heaviside hε (hhBin i 0 k) (hz0 i k)
    | succ j ih =>
      have hjm : j < m := Nat.lt_of_succ_lt_succ hj
      let ℓ : Fin m := ⟨j, hjm⟩
      have hz : ∀ k',
          zH i ℓ k k' = hiddenWeights θ ℓ k k' * hiddenEval θ (x i) ℓ.castSucc k' := fun k' ↦ by
        have ih' : h i ℓ.castSucc k' = hiddenEval θ (x i) ℓ.castSucc k' :=
          ih (Nat.lt_trans hjm (Nat.lt_succ_self m)) k'
        rw [(isBilinearMIP_iff_eq_mul (hwH ℓ k k') (hhBin i ℓ.castSucc k')).mp (hBilin i ℓ k k'),
          ih']
      have hpre : (∑ k' : Fin K, zH i ℓ k k') + hiddenBias θ ℓ k =
          hiddenPreactivation θ (x i) ℓ k := by
        simp only [hiddenPreactivation]; congr 1; exact Finset.sum_congr rfl fun k' _ ↦ hz k'
      have hs := hpre ▸ hStep i ℓ k
      change h i ℓ.succ k = hiddenEval θ (x i) ℓ.succ k
      rw [hiddenEval_succ]
      exact hs.eq_heaviside hε (hhBin i ℓ.succ k) (hzH i ℓ k)
  have hzHEq : ∀ i ℓ k k',
      zH i ℓ k k' = hiddenWeights θ ℓ k k' * hiddenEval θ (x i) ℓ.castSucc k' := fun i ℓ k k' ↦ by
    rw [(isBilinearMIP_iff_eq_mul (hwH ℓ k k') (hhBin i ℓ.castSucc k')).mp (hBilin i ℓ k k'),
      hhEq i ℓ.castSucc k']
  have hzOutEq : ∀ i t k',
      zOut i t k' = outputWeights θ t k' * hiddenEval θ (x i) ⟨m, Nat.lt_succ_self m⟩ k' :=
    fun i t k' ↦ by
      rw [(isBilinearMIP_iff_eq_mul (hwOut t k')
        (hhBin i ⟨m, Nat.lt_succ_self m⟩ k')).mp (hOutBilin i t k'),
        hhEq i ⟨m, Nat.lt_succ_self m⟩ k']
  refine ⟨hhEq, hzHEq, fun i t ↦ ?_, hzOutEq⟩
  have hpre : (∑ k' : Fin K, zOut i t k') + outputBias θ t = outputPreactivation θ (x i) t := by
    simp only [outputPreactivation]; congr 1; exact Finset.sum_congr rfl fun k' _ ↦ hzOutEq i t k'
  rw [outputStepEval_apply]
  exact (hpre ▸ hOutStep i t).eq_heaviside hε (hOutBin i t) (hzOut i t)

/-- Under `0 < ε`, weight bounds `|w| ≤ M`, pre-activation bounds `|pre| ≤ M`, and `ε`-separation
`pre < 0 ∨ ε ≤ pre` at every unit, there exists a unique feasible MIP assignment
`(h, zH, hOut, zOut)`, and it equals the exact forward network evaluation of `θ`. -/
theorem prop_reform_bin [Fintype F] {θ : NetworkParams F T K m} {x : Fin n → F → ℝ}
    {M ε : ℝ} (hε : 0 < ε)
    (hwH : ∀ ℓ k k', |hiddenWeights θ ℓ k k'| ≤ M)
    (hwOut : ∀ t k', |outputWeights θ t k'| ≤ M)
    (hb0 : ∀ i k, |inputPreactivation θ (x i) k| ≤ M ∧
      (inputPreactivation θ (x i) k < 0 ∨ ε ≤ inputPreactivation θ (x i) k))
    (hbH : ∀ i ℓ k, |hiddenPreactivation θ (x i) ℓ k| ≤ M ∧
      (hiddenPreactivation θ (x i) ℓ k < 0 ∨ ε ≤ hiddenPreactivation θ (x i) ℓ k))
    (hbOut : ∀ i t, |outputPreactivation θ (x i) t| ≤ M ∧
      (outputPreactivation θ (x i) t < 0 ∨ ε ≤ outputPreactivation θ (x i) t)) :
    let hStar : Fin n → Fin (m + 1) → Fin K → ℝ := fun i ℓ k ↦ hiddenEval θ (x i) ℓ k
    let zHStar : Fin n → Fin m → Fin K → Fin K → ℝ :=
      fun i ℓ k k' ↦ hiddenWeights θ ℓ k k' * hiddenEval θ (x i) ℓ.castSucc k'
    let hOutStar : Fin n → T → ℝ := fun i t ↦ outputStepEval θ (x i) t
    let zOutStar : Fin n → T → Fin K → ℝ :=
      fun i t k' ↦ outputWeights θ t k' * hiddenEval θ (x i) ⟨m, Nat.lt_succ_self m⟩ k'
    IsNetworkMIP θ x M ε hStar zHStar hOutStar zOutStar ∧
      ∀ h zH hOut zOut, IsNetworkMIP θ x M ε h zH hOut zOut →
        h = hStar ∧ zH = zHStar ∧ hOut = hOutStar ∧ zOut = zOutStar := by
  intro hStar zHStar hOutStar zOutStar
  refine ⟨⟨fun i ℓ k ↦ isBinary_hiddenEval θ (x i) ℓ k,
    fun i t ↦ isBinary_outputStepEval θ (x i) t, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i k
    change IsStepMIP M ε (inputPreactivation θ (x i) k) (hiddenEval θ (x i) 0 k)
    rw [isStepMIP_iff_eq_heaviside hε (hb0 i k).1 (hb0 i k).2
      (isBinary_hiddenEval θ (x i) 0 k), hiddenEval_zero]
  · intro i ℓ k
    change IsStepMIP M ε (hiddenPreactivation θ (x i) ℓ k) (hiddenEval θ (x i) ℓ.succ k)
    rw [isStepMIP_iff_eq_heaviside hε (hbH i ℓ k).1 (hbH i ℓ k).2
      (isBinary_hiddenEval θ (x i) ℓ.succ k), hiddenEval_succ]
  · exact fun i ℓ k k' ↦ (isBilinearMIP_iff_eq_mul (hwH ℓ k k')
      (isBinary_hiddenEval θ (x i) ℓ.castSucc k')).mpr rfl
  · intro i t
    change IsStepMIP M ε (outputPreactivation θ (x i) t) (outputStepEval θ (x i) t)
    rw [isStepMIP_iff_eq_heaviside hε (hbOut i t).1 (hbOut i t).2
      (isBinary_outputStepEval θ (x i) t), outputStepEval_apply]
  · exact fun i t k' ↦ (isBilinearMIP_iff_eq_mul (hwOut t k')
      (isBinary_hiddenEval θ (x i) ⟨m, Nat.lt_succ_self m⟩ k')).mpr rfl
  · intro h zH hOut zOut hmip
    have hz0 : ∀ i k, inputPreactivation θ (x i) k ≠ 0 := fun i k ↦ by
      rcases (hb0 i k).2 with hlt | hle <;> linarith
    have hzH : ∀ i ℓ k, hiddenPreactivation θ (x i) ℓ k ≠ 0 := fun i ℓ k ↦ by
      rcases (hbH i ℓ k).2 with hlt | hle <;> linarith
    have hzOut : ∀ i t, outputPreactivation θ (x i) t ≠ 0 := fun i t ↦ by
      rcases (hbOut i t).2 with hlt | hle <;> linarith
    rcases hmip.eq_eval hε hwH hwOut hz0 hzH hzOut with ⟨h1, h2, h3, h4⟩
    exact ⟨by ext i ℓ k; exact h1 i ℓ k, by ext i ℓ k k'; exact h2 i ℓ k k',
      by ext i t; exact h3 i t, by ext i t k'; exact h4 i t k'⟩

/-- At tolerance `ε = 0`, the forward network evaluation of `θ` always satisfies `IsNetworkMIP`
whenever all interior weights, output weights, and unit pre-activations have magnitude at most
`M`. -/
theorem isNetworkMIP_zero_eps [Fintype F] {θ : NetworkParams F T K m} {x : Fin n → F → ℝ}
    {M : ℝ} (hwH : ∀ ℓ k k', |hiddenWeights θ ℓ k k'| ≤ M)
    (hwOut : ∀ t k', |outputWeights θ t k'| ≤ M)
    (hb0 : ∀ i k, |inputPreactivation θ (x i) k| ≤ M)
    (hbH : ∀ i ℓ k, |hiddenPreactivation θ (x i) ℓ k| ≤ M)
    (hbOut : ∀ i t, |outputPreactivation θ (x i) t| ≤ M) :
    IsNetworkMIP θ x M 0 (fun i ℓ k ↦ hiddenEval θ (x i) ℓ k)
      (fun i ℓ k k' ↦ hiddenWeights θ ℓ k k' * hiddenEval θ (x i) ℓ.castSucc k')
      (fun i t ↦ outputStepEval θ (x i) t)
      (fun i t k' ↦ outputWeights θ t k' * hiddenEval θ (x i) ⟨m, Nat.lt_succ_self m⟩ k') := by
  refine ⟨fun i ℓ k ↦ isBinary_hiddenEval θ (x i) ℓ k,
    fun i t ↦ isBinary_outputStepEval θ (x i) t, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    change IsStepMIP M 0 (inputPreactivation θ (x i) k) (hiddenEval θ (x i) 0 k)
    rw [hiddenEval_zero]; exact isStepMIP_zero_eps_of_le (hb0 i k)
  · intro i ℓ k
    change IsStepMIP M 0 (hiddenPreactivation θ (x i) ℓ k) (hiddenEval θ (x i) ℓ.succ k)
    rw [hiddenEval_succ]; exact isStepMIP_zero_eps_of_le (hbH i ℓ k)
  · exact fun i ℓ k k' ↦ (isBilinearMIP_iff_eq_mul (hwH ℓ k k')
      (isBinary_hiddenEval θ (x i) ℓ.castSucc k')).mpr rfl
  · intro i t
    change IsStepMIP M 0 (outputPreactivation θ (x i) t) (outputStepEval θ (x i) t)
    rw [outputStepEval_apply]; exact isStepMIP_zero_eps_of_le (hbOut i t)
  · exact fun i t k' ↦ (isBilinearMIP_iff_eq_mul (hwOut t k')
      (isBinary_hiddenEval θ (x i) ⟨m, Nat.lt_succ_self m⟩ k')).mpr rfl

/-- Network-level infeasibility counterexample: for any `0 < ε ≤ M`, there exist concrete
parameters `θ : NetworkParams (Fin 1) Bool 1 0` and input `x : Fin 1 → Fin 1 → ℝ` with all weights,
biases, and unit pre-activations bounded in `[-M, M]` such that no feasible `IsNetworkMIP`
assignment exists because the input pre-activation equals `ε / 2 ∈ (0, ε)`. -/
theorem not_exists_isNetworkMIP_of_mem_Ioo {M ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    ∃ (θ : NetworkParams (Fin 1) Bool 1 0) (x : Fin 1 → Fin 1 → ℝ),
      (∀ k d, |inputWeights θ k d| ≤ M) ∧ (∀ k, |inputBias θ k| ≤ M) ∧
      (∀ ℓ k k', |hiddenWeights θ ℓ k k'| ≤ M) ∧ (∀ t k', |outputWeights θ t k'| ≤ M) ∧
      (∀ i k, |inputPreactivation θ (x i) k| ≤ M) ∧
      (∀ i ℓ k, |hiddenPreactivation θ (x i) ℓ k| ≤ M) ∧
      (∀ i t, |outputPreactivation θ (x i) t| ≤ M) ∧
      ¬ ∃ h zH hOut zOut, IsNetworkMIP θ x M ε h zH hOut zOut := by
  let θ : NetworkParams (Fin 1) Bool 1 0 :=
    mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ ε / 2) Fin.elim0 Fin.elim0 (fun _ _ ↦ 0) (fun _ ↦ ε / 2)
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hM0 : 0 ≤ M := hε.le.trans hεM
  have hhalf : |ε / 2| ≤ M := by rw [abs_of_pos (half_pos hε)]; linarith
  refine ⟨θ, x, fun _ _ ↦ by simpa [θ] using hM0, fun _ ↦ by simpa [θ] using hhalf,
    fun ℓ ↦ ℓ.elim0, fun _ _ ↦ by simpa [θ] using hM0,
    fun _ _ ↦ by simpa [θ, x, inputPreactivation_def] using hhalf, fun _ ℓ ↦ ℓ.elim0,
    fun _ _ ↦ by simpa [θ, x, outputPreactivation_def] using hhalf, ?_⟩
  rintro ⟨h, _, _, _, hhBin, _, h0Step, _, _, _, _⟩
  exact not_isStepMIP_of_mem_Ioo ⟨half_pos hε, half_lt_self hε⟩ (hhBin 0 0 0)
    (by simpa [θ, x] using h0Step 0 0)

/-- Network-level boundary mismatch counterexample: for any `0 < ε ≤ M`, there exist concrete
parameters `θ : NetworkParams (Fin 1) Bool 1 0` and input `x : Fin 1 → Fin 1 → ℝ` with all weights
and pre-activations in `[-M, M]` such that `IsNetworkMIP` is feasible, `outputStepEval` equals `1`
at output `true`, and every feasible MIP solution forces `hOut 0 true = 0 ≠ 1`. -/
theorem exists_isNetworkMIP_ne_outputStepEval_at_zero {M ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    ∃ (θ : NetworkParams (Fin 1) Bool 1 0) (x : Fin 1 → Fin 1 → ℝ),
      (∀ k d, |inputWeights θ k d| ≤ M) ∧ (∀ t k', |outputWeights θ t k'| ≤ M) ∧
      (∀ i k, |inputPreactivation θ (x i) k| ≤ M) ∧
      (∀ i t, |outputPreactivation θ (x i) t| ≤ M) ∧
      outputStepEval θ (x 0) true = 1 ∧
      (∃ h zH hOut zOut, IsNetworkMIP θ x M ε h zH hOut zOut) ∧
      (∀ h zH hOut zOut, IsNetworkMIP θ x M ε h zH hOut zOut →
        hOut 0 true = 0 ∧ hOut 0 true ≠ outputStepEval θ (x 0) true) := by
  let θ : NetworkParams (Fin 1) Bool 1 0 :=
    mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ -ε) Fin.elim0 Fin.elim0 (fun _ _ ↦ 0) (fun _ ↦ 0)
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hM0 : 0 ≤ M := hε.le.trans hεM
  have hout1 : outputStepEval θ (x 0) true = 1 := by simp [θ, x, outputPreactivation_def]
  refine ⟨θ, x, fun _ _ ↦ by simpa [θ] using hM0, fun _ _ ↦ by simpa [θ] using hM0,
    fun _ _ ↦ by simpa [θ, x, inputPreactivation_def, abs_of_pos hε] using hεM,
    fun _ _ ↦ by simpa [θ, x, outputPreactivation_def] using hM0, hout1, ?_, ?_⟩
  · refine ⟨fun _ _ _ ↦ 0, fun _ ℓ ↦ ℓ.elim0, fun _ _ ↦ 0, fun _ _ _ ↦ 0,
      fun _ _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
      ?_, fun _ ℓ ↦ ℓ.elim0, fun _ ℓ ↦ ℓ.elim0, ?_, fun _ _ _ ↦ by simpa [θ] using hM0⟩
    · intro i k
      simp only [θ, x, inputWeights_mkNetworkParams, inputBias_mkNetworkParams,
        Finset.sum_const_zero, zero_add, isStepMIP_iff, mul_zero, sub_zero, mul_one]
      exact ⟨by linarith, by linarith⟩
    · intro i t
      simpa [θ] using (isStepMIP_zero_eq_zero hε hM0).1
  · intro h zH hOut zOut ⟨hhBin, hOutBin, _, _, _, hOutStep, hOutBilin⟩
    have hz0 : zOut 0 true 0 = 0 := by
      have hw0 : |outputWeights θ true 0| ≤ M := by simpa [θ] using hM0
      have hm := (isBilinearMIP_iff_eq_mul hw0 (hhBin 0 ⟨0, Nat.lt_succ_self 0⟩ 0)).mp
        (hOutBilin 0 true 0)
      simpa [θ] using hm
    have hsum : (∑ k' : Fin 1, zOut 0 true k') + outputBias θ true = 0 := by simp [θ, hz0]
    have hs : IsStepMIP M ε 0 (hOut 0 true) := hsum ▸ hOutStep 0 true
    have hh0 : hOut 0 true = 0 := (hs.eq_zero_iff_nonpos hε (hOutBin 0 true)).mpr le_rfl
    exact ⟨hh0, by rw [hh0, hout1]; norm_num⟩

end MultiLayerMIP

/-! ### 4. Input-Layer SOS1 McCormick Reformulation -/

section InputLayerSOS1

variable {F T : Type*} {K m : ℕ}

/-- Input-layer mixed-integer linear reformulation when input weights belong to a finite alphabet
`A : Finset ℝ`, using SOS1 binary selection variables `ν d k : A → ℝ` (`Optimization.IsSos1`) and
McCormick product variables `z0Atom d k : A → ℝ`. -/
def IsInputLayerSOS1 [Fintype F] (A : Finset ℝ) (M : ℝ) (θ : NetworkParams F T K m)
    (x : F → ℝ) (h0 : Fin K → ℝ) (z0 : F → Fin K → ℝ)
    (z0Atom : F → Fin K → A → ℝ) (ν : F → Fin K → A → ℝ) (ε : ℝ) : Prop :=
  (∀ k, Optimization.IsBinary (h0 k)) ∧
  (∀ k, IsStepMIP M ε ((∑ d : F, z0 d k) + inputBias θ k) (h0 k)) ∧
  (∀ d k (a : A), IsBilinearMIP M ((a : ℝ) * x d) (ν d k a) (z0Atom d k a)) ∧
  (∀ d k, Optimization.IsSos1 (ν d k)) ∧
  (∀ d k, ∑ a : A, z0Atom d k a = z0 d k) ∧
  (∀ d k, ∑ a : A, (a : ℝ) * ν d k a = inputWeights θ k d)

theorem isInputLayerSOS1_def [Fintype F] (A : Finset ℝ) (M : ℝ) (θ : NetworkParams F T K m)
    (x : F → ℝ) (h0 : Fin K → ℝ) (z0 : F → Fin K → ℝ)
    (z0Atom : F → Fin K → A → ℝ) (ν : F → Fin K → A → ℝ) (ε : ℝ) :
    IsInputLayerSOS1 A M θ x h0 z0 z0Atom ν ε =
      ((∀ k, Optimization.IsBinary (h0 k)) ∧
      (∀ k, IsStepMIP M ε ((∑ d : F, z0 d k) + inputBias θ k) (h0 k)) ∧
      (∀ d k (a : A), IsBilinearMIP M ((a : ℝ) * x d) (ν d k a) (z0Atom d k a)) ∧
      (∀ d k, Optimization.IsSos1 (ν d k)) ∧
      (∀ d k, ∑ a : A, z0Atom d k a = z0 d k) ∧
      (∀ d k, ∑ a : A, (a : ℝ) * ν d k a = inputWeights θ k d)) := by rfl

@[simp, grind =]
theorem isInputLayerSOS1_iff [Fintype F] (A : Finset ℝ) (M : ℝ) (θ : NetworkParams F T K m)
    (x : F → ℝ) (h0 : Fin K → ℝ) (z0 : F → Fin K → ℝ)
    (z0Atom : F → Fin K → A → ℝ) (ν : F → Fin K → A → ℝ) (ε : ℝ) :
    IsInputLayerSOS1 A M θ x h0 z0 z0Atom ν ε ↔
      (∀ k, Optimization.IsBinary (h0 k)) ∧
      (∀ k, IsStepMIP M ε ((∑ d : F, z0 d k) + inputBias θ k) (h0 k)) ∧
      (∀ d k (a : A), IsBilinearMIP M ((a : ℝ) * x d) (ν d k a) (z0Atom d k a)) ∧
      (∀ d k, Optimization.IsSos1 (ν d k)) ∧
      (∀ d k, ∑ a : A, z0Atom d k a = z0 d k) ∧
      (∀ d k, ∑ a : A, (a : ℝ) * ν d k a = inputWeights θ k d) := by rfl

/-- Unconditional product recovery for `IsInputLayerSOS1` at any tolerance `ε`: whenever
`|a * x d| ≤ M` for all `a ∈ A`, every feasible assignment satisfies
`z0 d k = inputWeights θ k d * x d`. -/
theorem IsInputLayerSOS1.z0_eq [Fintype F] {A : Finset ℝ} {M : ℝ}
    {θ : NetworkParams F T K m} {x : F → ℝ} {h0 : Fin K → ℝ} {z0 : F → Fin K → ℝ}
    {z0Atom : F → Fin K → A → ℝ} {ν : F → Fin K → A → ℝ} {ε : ℝ}
    (hsos : IsInputLayerSOS1 A M θ x h0 z0 z0Atom ν ε)
    (hBound : ∀ d : F, ∀ a ∈ A, |a * x d| ≤ M) :
    ∀ d k, z0 d k = inputWeights θ k d * x d := by
  rcases hsos with ⟨_, _, hBilin, hSos, hSumZ, hSumW⟩
  intro d k
  rw [← hSumZ d k, ← hSumW d k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hbin := ((Optimization.isSos1_iff (ν d k)).mp (hSos d k)).1 a
  rw [(isBilinearMIP_iff_eq_mul (hBound d a.1 a.2) hbin).mp (hBilin d k a)]
  ring

/-- Soundness of the input-layer SOS1 McCormick linearization: when `0 < ε`, `|a * x d| ≤ M`
for all `a ∈ A`, and no input pre-activation vanishes, any feasible assignment recovers
`z0 d k = inputWeights θ k d * x d` and
`h0 k = NeuralNetwork.heaviside (inputPreactivation θ x k)`. -/
theorem IsInputLayerSOS1.eq_eval [Fintype F] {A : Finset ℝ} {M : ℝ}
    {θ : NetworkParams F T K m} {x : F → ℝ} {h0 : Fin K → ℝ} {z0 : F → Fin K → ℝ}
    {z0Atom : F → Fin K → A → ℝ} {ν : F → Fin K → A → ℝ} {ε : ℝ}
    (hsos : IsInputLayerSOS1 A M θ x h0 z0 z0Atom ν ε) (hε : 0 < ε)
    (hBound : ∀ d : F, ∀ a ∈ A, |a * x d| ≤ M)
    (hz0 : ∀ k, inputPreactivation θ x k ≠ 0) :
    (∀ d k, z0 d k = inputWeights θ k d * x d) ∧
    (∀ k, h0 k = NeuralNetwork.heaviside (inputPreactivation θ x k)) := by
  have hz0_eq := hsos.z0_eq hBound
  rcases hsos with ⟨hh0Bin, hh0Step, _, _, _, _⟩
  refine ⟨hz0_eq, fun k ↦ ?_⟩
  have hpre : (∑ d : F, z0 d k) + inputBias θ k = inputPreactivation θ x k := by
    rw [inputPreactivation_def]; congr 1; exact Finset.sum_congr rfl fun d _ ↦ hz0_eq d k
  exact (hpre ▸ hh0Step k).eq_heaviside hε (hh0Bin k) (hz0 k)

private lemma exists_isInputLayerSOS1_of_step [Fintype F] {A : Finset ℝ} {M : ℝ}
    {θ : NetworkParams F T K m} {x : F → ℝ} {ε : ℝ} (hwA : HasFiniteInputAlphabet A θ)
    (hBound : ∀ d : F, ∀ a ∈ A, |a * x d| ≤ M)
    (hStep : ∀ k, IsStepMIP M ε (inputPreactivation θ x k)
      (NeuralNetwork.heaviside (inputPreactivation θ x k))) :
    ∃ h0 z0 z0Atom ν, IsInputLayerSOS1 A M θ x h0 z0 z0Atom ν ε := by
  classical
  let aStar : Fin K → F → A := fun k d ↦ ⟨inputWeights θ k d, hwA k d⟩
  let ν : F → Fin K → A → ℝ := fun d k a ↦ if a = aStar k d then 1 else 0
  refine ⟨fun k ↦ NeuralNetwork.heaviside (inputPreactivation θ x k),
    fun d k ↦ inputWeights θ k d * x d, fun d k a ↦ ((a : ℝ) * x d) * ν d k a, ν,
    fun _ ↦ isBinary_heaviside _, fun k ↦ by simpa [inputPreactivation_def] using hStep k,
    fun d k a ↦ (isBilinearMIP_iff_eq_mul (hBound d a.1 a.2)
      (Optimization.isBinary_ite _)).mpr rfl,
    fun d k ↦ Optimization.isSos1_single (aStar k d),
    fun d k ↦ by simp [ν, aStar], fun d k ↦ by simp [ν, aStar]⟩

/-- Completeness of the input-layer SOS1 linearization for `0 < ε`: if `HasFiniteInputAlphabet A θ`,
`|a * x d| ≤ M` for all `a ∈ A`, and `inputPreactivation θ x k` is bounded by `M` and avoids
`[0, ε)`, then an explicit SOS1 witness exists. -/
theorem exists_isInputLayerSOS1 [Fintype F] (A : Finset ℝ) (M : ℝ)
    (θ : NetworkParams F T K m) (x : F → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hwA : HasFiniteInputAlphabet A θ)
    (hBound : ∀ d : F, ∀ a ∈ A, |a * x d| ≤ M)
    (hb0 : ∀ k, |inputPreactivation θ x k| ≤ M ∧
      (inputPreactivation θ x k < 0 ∨ ε ≤ inputPreactivation θ x k)) :
    ∃ h0 z0 z0Atom ν, IsInputLayerSOS1 A M θ x h0 z0 z0Atom ν ε :=
  exists_isInputLayerSOS1_of_step hwA hBound fun k ↦
    (isStepMIP_iff_eq_heaviside hε (hb0 k).1 (hb0 k).2 (isBinary_heaviside _)).mpr rfl

/-- Completeness of the input-layer SOS1 linearization at tolerance `ε = 0`: whenever
`HasFiniteInputAlphabet A θ`, `|a * x d| ≤ M` for all `a ∈ A`, and
`|inputPreactivation θ x k| ≤ M`, an explicit SOS1 witness exists without `ε`-separation. -/
theorem exists_isInputLayerSOS1_zero_eps [Fintype F] (A : Finset ℝ) (M : ℝ)
    (θ : NetworkParams F T K m) (x : F → ℝ)
    (hwA : HasFiniteInputAlphabet A θ)
    (hBound : ∀ d : F, ∀ a ∈ A, |a * x d| ≤ M)
    (hb0 : ∀ k, |inputPreactivation θ x k| ≤ M) :
    ∃ h0 z0 z0Atom ν, IsInputLayerSOS1 A M θ x h0 z0 z0Atom ν 0 :=
  exists_isInputLayerSOS1_of_step hwA hBound fun k ↦ isStepMIP_zero_eps_of_le (hb0 k)

end InputLayerSOS1

end Papers.arxiv_2402_18851
