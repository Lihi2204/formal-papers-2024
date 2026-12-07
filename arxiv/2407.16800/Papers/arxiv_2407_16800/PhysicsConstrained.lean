module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pallage, Antoine Lesage-Landry,
   "Wasserstein Distributionally Robust Shallow Convex Neural Networks", arXiv:2407.16800 (v3),
   https://arxiv.org/abs/2407.16800. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16800.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# SNN–SCNN Weight Recovery and Physics-Constrained Shallow Convex Neural Networks

Formalization of the Pilanci–Ergen / Mishkin weight-recovery mappings and global equivalence
between non-convex ReLU shallow neural networks (`SNNT`) and shallow convex neural networks
(`SCNNT`) from Section 2.2 (`main.tex:409–425`), together with Section 5 on physics-constrained
shallow convex neural networks (`PCSCNNT`, `main.tex:644–681`):

1. **Active cone count and Pilanci–Ergen mappings (`eq:map1`, `eq:map2`)**: `activeConeCount`,
   `posMappedDir`, `posMappedWeight`, `negMappedDir`, `negMappedWeight`, `scnnToSNN2P`,
   `scnnToSNNOfWidth`, cone-ReLU evaluation, SNN-to-SCNN compression, and `snnOptVal = scnnOptVal`.
2. **Physics-constrained SCNNs (`PCSCNNT`) and convex physical sets**: per-sample and trajectory
   formulations, convexity of feasible sets and objectives, box (`eq:const_bounds`), ramping
   (`eq:const_ramp`), linear history (`eq:const_linear`), and non-negativity (`nonnegPhysSet`).
3. **Proposition 4 (`pr:pcscnn`), regularized & WaDiRo-PCSCNN remarks, and non-vacuity witness**:
   exact equivalence of physics-constrained SCNN and SNN training (`‖·‖₁`, `‖·‖₂²`, regularized),
   WaDiRo-PCSCNN feasible-set convexity, and a joint `N = 3, d = 2` witness.

## Source correspondence

- `main.tex` (`arXiv:2407.16800v3`): Section 2.2 (`main.tex:409–425`)
  and Section 5 (`\label{sec:pcscnn}`,
  `main.tex:644–681`).

## Formalization Notes

See `README.md#formalization-notes` (Section 5) for the out-of-sample SNN–SCNN agreement
remark (`main.tex:424`): on unseen inputs `x` not in `X`, `snnPredict (scnnToSNNOfWidth ν ω hm) x`
and `scnnPredict S ν ω x` can differ even under `CoversActivationPatterns X S` and
`IsSCNNOptimal` (`exists_snnPredict_scnnToSNNOfWidth_ne_scnnPredict`), requiring the per-sample cone
hypotheses `hν` and `hω` in `snnPredict_scnnToSNN2P_eq_scnnPredict` and
`snnPredict_scnnToSNNOfWidth_eq_scnnPredict`. Note also that `rampPhysSet` interprets
`main.tex:655` using consecutive `0`-indexed differences `|ŷ_{j+1} - ŷ_j| ≤ r_j`
(`j : Fin (N - 1)`), and `scnnToSNNOfWidth` packs `activeConeCount ν ω` active neurons directly
without assuming equal or even `m^\star / 2` cone counts (`main.tex:671`).
-/

public section

namespace Papers.arxiv_2407_16800

open scoped InnerProductSpace

noncomputable section

/-! ### 1. Active cone count and Pilanci–Ergen weight-recovery mappings -/

section WeightRecovery

private def activeSupport {P d : ℕ} (u : Fin P → EuclideanSpace ℝ (Fin d)) : Finset (Fin P) :=
  @Finset.filter (Fin P) (fun i ↦ u i ≠ 0) (Classical.decPred _) Finset.univ

private lemma mem_activeSupport_iff {P d : ℕ} {u : Fin P → EuclideanSpace ℝ (Fin d)} {i : Fin P} :
    i ∈ activeSupport u ↔ u i ≠ 0 := by simp [activeSupport]

/-- Number `m^\star = #{i | ν i ≠ 0} + #{i | ω i ≠ 0}` of active cone vectors (`main.tex:413`). -/
def activeConeCount {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (@Finset.filter (Fin P) (fun i ↦ ν i ≠ 0) (Classical.decPred _) Finset.univ).card +
    (@Finset.filter (Fin P) (fun i ↦ ω i ≠ 0) (Classical.decPred _) Finset.univ).card

/-- Set-cardinality characterization of `activeConeCount`. -/
theorem activeConeCount_eq_ncard {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    activeConeCount ν ω = {i : Fin P | ν i ≠ 0}.ncard + {i : Fin P | ω i ≠ 0}.ncard := by
  have h (u : Fin P → EuclideanSpace ℝ (Fin d)) :
      (activeSupport u).card = {i : Fin P | u i ≠ 0}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [mem_activeSupport_iff]
  exact congrArg₂ (· + ·) (h ν) (h ω)

/-- Active cone-neuron count is bounded above by `2 * P`. -/
theorem activeConeCount_le_two_mul {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    activeConeCount ν ω ≤ 2 * P := by
  have h₁ : (activeSupport ν).card ≤ P := (Finset.card_le_univ _).trans_eq (Fintype.card_fin P)
  have h₂ : (activeSupport ω).card ≤ P := (Finset.card_le_univ _).trans_eq (Fintype.card_fin P)
  change (activeSupport ν).card + (activeSupport ω).card ≤ 2 * P; omega

@[simp]
theorem activeConeCount_zero (P d : ℕ) :
    activeConeCount (0 : Fin P → EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  have h0 : activeSupport (0 : Fin P → EuclideanSpace ℝ (Fin d)) = ∅ := by
    ext i; simp [mem_activeSupport_iff]
  change (activeSupport 0).card + (activeSupport 0).card = 0; simp [h0]

/-- First-layer direction `ν_i / √‖ν_i‖_2` (`0` at `0`) of `eq:map1` (`main.tex:415`). -/
def posMappedDir {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if v = 0 then 0 else (Real.sqrt ‖v‖)⁻¹ • v

/-- Second-layer weight `√‖ν_i‖_2` of `eq:map1` (`main.tex:415`). -/
def posMappedWeight {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sqrt ‖v‖

/-- First-layer direction `ω_i / √‖ω_i‖_2` (`0` at `0`) of `eq:map2` (`main.tex:416`). -/
def negMappedDir {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if w = 0 then 0 else (Real.sqrt ‖w‖)⁻¹ • w

/-- Second-layer weight `-√‖ω_i‖_2` of `eq:map2` (`main.tex:416`). -/
def negMappedWeight {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : ℝ := -Real.sqrt ‖w‖

@[simp] theorem posMappedDir_zero (d : ℕ) : posMappedDir (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [posMappedDir]
@[simp] theorem posMappedWeight_zero (d : ℕ) :
    posMappedWeight (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [posMappedWeight]
@[simp] theorem negMappedDir_zero (d : ℕ) : negMappedDir (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [negMappedDir]
@[simp] theorem negMappedWeight_zero (d : ℕ) :
    negMappedWeight (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [negMappedWeight]

/-- Positive homogeneous ReLU rescaling identity for `eq:map1`. -/
theorem posMapped_relu_eq {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    posMappedWeight v * NeuralNetwork.relu ⟪posMappedDir v, x⟫_ℝ =
      NeuralNetwork.relu ⟪x, v⟫_ℝ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < Real.sqrt ‖v‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hv)
    rw [posMappedWeight, show posMappedDir v = (Real.sqrt ‖v‖)⁻¹ • v by simp [posMappedDir, hv],
      inner_smul_left, RCLike.conj_to_real, real_inner_comm x v,
      NeuralNetwork.relu_mul_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul]

/-- Negative homogeneous ReLU rescaling identity for `eq:map2`. -/
theorem negMapped_relu_eq {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    negMappedWeight w * NeuralNetwork.relu ⟪negMappedDir w, x⟫_ℝ =
      -NeuralNetwork.relu ⟪x, w⟫_ℝ := by
  change -posMappedWeight w * NeuralNetwork.relu ⟪posMappedDir w, x⟫_ℝ = _
  rw [neg_mul, posMapped_relu_eq]

/-- Squared-parameter norm identity `(‖W_{1i}‖_2^2 + w_{2i}^2) / 2 = ‖ν_i‖_2` for `eq:map1`. -/
theorem posMapped_norm_sq_add_weight_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (‖posMappedDir v‖ ^ 2 + (posMappedWeight v) ^ 2) = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hs : 0 < Real.sqrt ‖v‖ := Real.sqrt_pos.mpr hn
    rw [show posMappedDir v = (Real.sqrt ‖v‖)⁻¹ • v by simp [posMappedDir, hv], posMappedWeight,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow,
      Real.sq_sqrt hn.le]
    field_simp [hn.ne']; ring

/-- Squared-parameter norm identity `(‖W_{1,i+P}‖_2^2 + w_{2,i+P}^2) / 2 = ‖ω_i‖_2` (`eq:map2`). -/
theorem negMapped_norm_sq_add_weight_sq {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (‖negMappedDir w‖ ^ 2 + (negMappedWeight w) ^ 2) = ‖w‖ := by
  rw [show negMappedDir w = posMappedDir w from rfl,
    show (negMappedWeight w) ^ 2 = (posMappedWeight w) ^ 2 from neg_sq _,
    posMapped_norm_sq_add_weight_sq]

private lemma relu_inner_eq_actBit_mul_of_cone {d : ℕ} {x s u : EuclideanSpace ℝ (Fin d)}
    (hu : 0 ≤ (2 * actBit x s - 1) * ⟪x, u⟫_ℝ) :
    NeuralNetwork.relu ⟪x, u⟫_ℝ = actBit x s * ⟪x, u⟫_ℝ := by
  rcases actBit_eq_zero_or_one x s with hb | hb <;> rw [hb] at hu ⊢
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos (by linarith), zero_mul]
  · rw [NeuralNetwork.relu_eq_self_of_nonneg (by linarith), one_mul]

/-- Pointwise cone-ReLU identity for positive mapped neurons (`main.tex:424, 672`). -/
theorem posMapped_relu_eq_actBit_mul_of_cone {d : ℕ} {x s u : EuclideanSpace ℝ (Fin d)}
    (hu : 0 ≤ (2 * actBit x s - 1) * ⟪x, u⟫_ℝ) :
    posMappedWeight u * NeuralNetwork.relu ⟪posMappedDir u, x⟫_ℝ = actBit x s * ⟪x, u⟫_ℝ := by
  rw [posMapped_relu_eq, relu_inner_eq_actBit_mul_of_cone hu]

/-- Pointwise cone-ReLU identity for negative mapped neurons (`main.tex:424, 672`). -/
theorem negMapped_relu_eq_neg_actBit_mul_of_cone {d : ℕ} {x s u : EuclideanSpace ℝ (Fin d)}
    (hu : 0 ≤ (2 * actBit x s - 1) * ⟪x, u⟫_ℝ) :
    negMappedWeight u * NeuralNetwork.relu ⟪negMappedDir u, x⟫_ℝ =
      -(actBit x s * ⟪x, u⟫_ℝ) := by
  rw [negMapped_relu_eq, relu_inner_eq_actBit_mul_of_cone hu]

/-- Dataset cone-ReLU evaluation for `u ∈ activationCone X (actDiag X (S i))` (`main.tex:672`). -/
theorem posMapped_relu_eq_actBit_mul {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} {i : Fin P} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ activationCone X (actDiag X (S i))) (j : Fin N) :
    posMappedWeight u * NeuralNetwork.relu ⟪posMappedDir u, X j⟫_ℝ =
      actBit (X j) (S i) * ⟪X j, u⟫_ℝ := by
  have hj := (mem_activationCone_iff.mp hu) j; rw [actDiag_apply_same] at hj
  exact posMapped_relu_eq_actBit_mul_of_cone hj

/-- Dataset cone-ReLU evaluation for negative neurons `u ∈ 𝒦_i` (`main.tex:672`). -/
theorem negMapped_relu_eq_neg_actBit_mul {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} {i : Fin P} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ activationCone X (actDiag X (S i))) (j : Fin N) :
    negMappedWeight u * NeuralNetwork.relu ⟪negMappedDir u, X j⟫_ℝ =
      -(actBit (X j) (S i) * ⟪X j, u⟫_ℝ) := by
  have hj := (mem_activationCone_iff.mp hu) j; rw [actDiag_apply_same] at hj
  exact negMapped_relu_eq_neg_actBit_mul_of_cone hj

/-- Width-`2P` zero-bias ReLU network assembled directly via `eq:map1` and `eq:map2`. -/
def scnnToSNN2P {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    ShallowNetwork.Params d (2 * P) where
  weights r := if hr : r.val < P then posMappedWeight (ν ⟨r.val, hr⟩)
    else negMappedWeight (ω ⟨r.val - P, by omega⟩)
  dirs r := if hr : r.val < P then posMappedDir (ν ⟨r.val, hr⟩)
    else negMappedDir (ω ⟨r.val - P, by omega⟩)
  biases := 0

/-- `scnnToSNN2P` has zero first-layer biases. -/
theorem hasZeroBiases_scnnToSNN2P {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    HasZeroBiases (scnnToSNN2P ν ω) := by rw [hasZeroBiases_iff]; rfl

private def packedSignedParams {P d : ℕ} (sgn : ℝ) (u : Fin P → EuclideanSpace ℝ (Fin d)) :
    ShallowNetwork.Params d (activeSupport u).card where
  weights k := sgn * posMappedWeight (u ((activeSupport u).equivFin.symm k).1)
  dirs k := posMappedDir (u ((activeSupport u).equivFin.symm k).1)
  biases := 0

private lemma eval_packedSignedParams {P d : ℕ} (sgn : ℝ)
    (u : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ShallowNetwork.eval NeuralNetwork.relu (packedSignedParams sgn u) x =
      ∑ i : Fin P,
        (sgn * posMappedWeight (u i)) * NeuralNetwork.relu ⟪posMappedDir (u i), x⟫_ℝ := by
  rw [ShallowNetwork.eval_def, ← (activeSupport u).equivFin.sum_comp]
  simp only [Equiv.symm_apply_apply, packedSignedParams, ShallowNetwork.ridgeAtom_def,
    Pi.zero_apply, add_zero]
  rw [Finset.sum_coe_sort (activeSupport u)
    (fun i ↦ (sgn * posMappedWeight (u i)) * NeuralNetwork.relu ⟪posMappedDir (u i), x⟫_ℝ)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp [show u i = 0 by simpa [mem_activeSupport_iff] using hi]

private lemma weightDecay_packedSignedParams {P d : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (u : Fin P → EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (∑ k : Fin (activeSupport u).card,
      (‖(packedSignedParams sgn u).dirs k‖ ^ 2 +
        ((packedSignedParams sgn u).weights k) ^ 2)) = ∑ i : Fin P, ‖u i‖ := by
  rw [Finset.mul_sum, ← (activeSupport u).equivFin.sum_comp]
  have ht : ∀ x : ↥(activeSupport u),
      (1 / 2 : ℝ) * (‖(packedSignedParams sgn u).dirs ((activeSupport u).equivFin x)‖ ^ 2 +
        ((packedSignedParams sgn u).weights ((activeSupport u).equivFin x)) ^ 2) = ‖u x.1‖ :=
    fun x ↦ by
      simp only [packedSignedParams, Equiv.symm_apply_apply, mul_pow, hsgn, one_mul]
      exact posMapped_norm_sq_add_weight_sq (u x.1)
  simp_rw [ht]; rw [Finset.sum_coe_sort (activeSupport u) (fun i ↦ ‖u i‖)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp [show u i = 0 by simpa [mem_activeSupport_iff] using hi]

/-- Compressed width-`m` zero-bias ReLU network packing the `activeConeCount ν ω` active neurons
and zero-padding to width `m` (`main.tex:413–416`). -/
def scnnToSNNOfWidth {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (_hm : activeConeCount ν ω ≤ m) : ShallowNetwork.Params d m :=
  ((packedSignedParams 1 ν).append (packedSignedParams (-1) ω)).pad m

/-- `scnnToSNNOfWidth` has zero first-layer biases. -/
theorem hasZeroBiases_scnnToSNNOfWidth {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d))
    {m : ℕ} (hm : activeConeCount ν ω ≤ m) :
    HasZeroBiases (scnnToSNNOfWidth ν ω hm) := by
  have hm' : (activeSupport ν).card + (activeSupport ω).card ≤ m := hm
  rw [hasZeroBiases_iff]; ext r; rw [Pi.zero_apply, scnnToSNNOfWidth]
  by_cases hr : r.val < (activeSupport ν).card + (activeSupport ω).card
  · rw [show r = Fin.castLE hm' ⟨r.val, hr⟩ from rfl, ShallowNetwork.Params.pad_biases_castLE]
    exact Fin.addCases (fun _ ↦ by simp [packedSignedParams])
      (fun _ ↦ by simp [packedSignedParams]) ⟨r.val, hr⟩
  · exact ShallowNetwork.Params.pad_biases_of_ge _ (not_lt.mp hr)

private lemma snnPredict_scnnToSNN2P_sum {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    snnPredict (scnnToSNN2P ν ω) x =
      (∑ i : Fin P, posMappedWeight (ν i) * NeuralNetwork.relu ⟪posMappedDir (ν i), x⟫_ℝ) +
        ∑ i : Fin P, negMappedWeight (ω i) * NeuralNetwork.relu ⟪negMappedDir (ω i), x⟫_ℝ := by
  rw [snnPredict_of_hasZeroBiases (hasZeroBiases_scnnToSNN2P ν ω)]
  let e : Fin P ⊕ Fin P ≃ Fin (2 * P) := finSumFinEquiv.trans (finCongr (two_mul P).symm)
  rw [← e.sum_comp, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (e (Sum.inl i)).val = i.val := rfl; simp [scnnToSNN2P, hi, i.isLt]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (e (Sum.inr i)).val = P + i.val := rfl
    simp [scnnToSNN2P, hi, show ¬ P + i.val < P by omega, show P + i.val - P = i.val by omega]

/-- `scnnToSNNOfWidth` evaluates identically to `scnnToSNN2P` at every input `x`. -/
theorem snnPredict_scnnToSNNOfWidth_eq_scnnToSNN2P {P d : ℕ}
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : activeConeCount ν ω ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) :
    snnPredict (scnnToSNNOfWidth ν ω hm) x = snnPredict (scnnToSNN2P ν ω) x := by
  have hm' : (activeSupport ν).card + (activeSupport ω).card ≤ m := hm
  rw [snnPredict_def, scnnToSNNOfWidth, ShallowNetwork.eval_pad _ _ hm',
    ShallowNetwork.eval_append, eval_packedSignedParams, eval_packedSignedParams,
    snnPredict_scnnToSNN2P_sum]
  simp only [one_mul, neg_one_mul]; rfl

/-- Out-of-sample agreement (`main.tex:424` repaired) for `scnnToSNN2P`: holds at unseen `x` under
the per-sample cone conditions `hν` and `hω` (`(2 actBit x (S i) - 1) ⟪x, ν i⟫ ≥ 0`). See
`exists_snnPredict_scnnToSNNOfWidth_ne_scnnPredict` for necessity when `x ∉ range X`. -/
theorem snnPredict_scnnToSNN2P_eq_scnnPredict {P d : ℕ}
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hν : ∀ i : Fin P, 0 ≤ (2 * actBit x (S i) - 1) * ⟪x, ν i⟫_ℝ)
    (hω : ∀ i : Fin P, 0 ≤ (2 * actBit x (S i) - 1) * ⟪x, ω i⟫_ℝ) :
    snnPredict (scnnToSNN2P ν ω) x = scnnPredict S ν ω x := by
  rw [snnPredict_scnnToSNN2P_sum, scnnPredict_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [posMapped_relu_eq_actBit_mul_of_cone (hν i), negMapped_relu_eq_neg_actBit_mul_of_cone (hω i),
    inner_sub_right]; ring

/-- Out-of-sample agreement (`main.tex:424` repaired) for `scnnToSNNOfWidth`: holds at unseen `x`
under the per-sample cone conditions `hν` and `hω`. See
`exists_snnPredict_scnnToSNNOfWidth_ne_scnnPredict` for failure when `hν` fails off `X`. -/
theorem snnPredict_scnnToSNNOfWidth_eq_scnnPredict {P d : ℕ}
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : activeConeCount ν ω ≤ m)
    {x : EuclideanSpace ℝ (Fin d)}
    (hν : ∀ i : Fin P, 0 ≤ (2 * actBit x (S i) - 1) * ⟪x, ν i⟫_ℝ)
    (hω : ∀ i : Fin P, 0 ≤ (2 * actBit x (S i) - 1) * ⟪x, ω i⟫_ℝ) :
    snnPredict (scnnToSNNOfWidth ν ω hm) x = scnnPredict S ν ω x := by
  rw [snnPredict_scnnToSNNOfWidth_eq_scnnToSNN2P, snnPredict_scnnToSNN2P_eq_scnnPredict S ν ω hν hω]

/-- Dataset prediction identity for `scnnToSNN2P` on cone-feasible `(ν, ω)`. -/
theorem snnDatasetPredict_scnnToSNN2P_eq {N P d : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)}
    (hfeas : scnnConeFeasible X S ν ω) :
    snnDatasetPredict (scnnToSNN2P ν ω) X = scnnDatasetPredict X S ν ω := by
  ext j; rw [snnDatasetPredict_apply, scnnDatasetPredict_apply]
  refine snnPredict_scnnToSNN2P_eq_scnnPredict S ν ω (fun i ↦ ?_) (fun i ↦ ?_)
  · have h := (mem_activationCone_iff.mp ((scnnConeFeasible_iff.mp hfeas) i).1) j
    rwa [actDiag_apply_same] at h
  · have h := (mem_activationCone_iff.mp ((scnnConeFeasible_iff.mp hfeas) i).2) j
    rwa [actDiag_apply_same] at h

/-- Dataset prediction identity for `scnnToSNNOfWidth` on cone-feasible `(ν, ω)`. -/
theorem snnDatasetPredict_scnnToSNNOfWidth_eq {N P d : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)}
    (hfeas : scnnConeFeasible X S ν ω) {m : ℕ} (hm : activeConeCount ν ω ≤ m) :
    snnDatasetPredict (scnnToSNNOfWidth ν ω hm) X = scnnDatasetPredict X S ν ω := by
  ext j; rw [snnDatasetPredict_apply, snnPredict_scnnToSNNOfWidth_eq_scnnToSNN2P,
    ← snnDatasetPredict_apply, snnDatasetPredict_scnnToSNN2P_eq hfeas]

/-- Weight-decay / group-norm identity for `scnnToSNNOfWidth` (`main.tex:680`). -/
theorem weightDecay_scnnToSNNOfWidth_eq {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d))
    {m : ℕ} (hm : activeConeCount ν ω ≤ m) :
    (1 / 2 : ℝ) * (∑ r : Fin m, (‖(scnnToSNNOfWidth ν ω hm).dirs r‖ ^ 2 +
        ((scnnToSNNOfWidth ν ω hm).weights r) ^ 2)) = ∑ i : Fin P, (‖ν i‖ + ‖ω i‖) := by
  have hm' : (activeSupport ν).card + (activeSupport ω).card ≤ m := hm
  let P₀ := (packedSignedParams 1 ν).append (packedSignedParams (-1) ω)
  have hpad : ∑ r : Fin m, (‖(P₀.pad m).dirs r‖ ^ 2 + ((P₀.pad m).weights r) ^ 2) =
      ∑ r : Fin ((activeSupport ν).card + (activeSupport ω).card),
        (‖P₀.dirs r‖ ^ 2 + (P₀.weights r) ^ 2) := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hm')) (Finset.subset_univ _)
      fun r _ hr ↦ by
        have hge : (activeSupport ν).card + (activeSupport ω).card ≤ r.val := by
          by_contra hlt; push Not at hlt
          exact hr (Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [ShallowNetwork.Params.pad_dirs_of_ge P₀ hge,
          ShallowNetwork.Params.pad_weights_of_ge P₀ hge]]
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ‖(P₀.pad m).dirs (Fin.castLE hm' r)‖ ^ 2 +
      ((P₀.pad m).weights (Fin.castLE hm' r)) ^ 2 = _
    rw [ShallowNetwork.Params.pad_dirs_castLE, ShallowNetwork.Params.pad_weights_castLE]
  change (1 / 2 : ℝ) * (∑ r : Fin m, (‖(P₀.pad m).dirs r‖ ^ 2 + ((P₀.pad m).weights r) ^ 2)) = _
  rw [hpad, Fin.sum_univ_add, mul_add]
  simp only [P₀, ShallowNetwork.Params.append_dirs_castAdd,
    ShallowNetwork.Params.append_weights_castAdd, ShallowNetwork.Params.append_dirs_natAdd,
    ShallowNetwork.Params.append_weights_natAdd]
  rw [weightDecay_packedSignedParams (by norm_num) ν,
    weightDecay_packedSignedParams (by norm_num) ω, ← Finset.sum_add_distrib]

end WeightRecovery

/-! ### 2. Converse SNN-to-SCNN compression and Pilanci–Ergen / Mishkin equivalence -/

section Equivalence

/-- Full hyperplane arrangement coverage (`\label{eq:dmatrices}`, `main.tex:403, 412`). -/
def CoversActivationPatterns {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s : EuclideanSpace ℝ (Fin d), ∃ i : Fin P, actDiag X (S i) = actDiag X s

/-- Mishkin's subsampled coverage condition (`main.tex:422`). -/
def CoversNetActivations {N P d m : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (net : ShallowNetwork.Params d m) : Prop :=
  ∀ r : Fin m, net.weights r ≠ 0 → ∃ i : Fin P, actDiag X (S i) = actDiag X (net.dirs r)

/-- Full arrangement coverage implies subsampled coverage for every network. -/
theorem CoversActivationPatterns.coversNetActivations {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) (net : ShallowNetwork.Params d m) :
    CoversNetActivations X S net := fun r _ ↦ hcov (net.dirs r)

/-- Existence of a finite full arrangement of size `(activationPatternSet X).ncard ≤ 2 ^ N`. -/
theorem exists_full_activationArrangement {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ S : Fin (activationPatternSet X).ncard → EuclideanSpace ℝ (Fin d),
      CoversActivationPatterns X S ∧ Function.Injective (fun i ↦ actDiag X (S i)) ∧
        (activationPatternSet X).ncard ≤ 2 ^ N := by
  obtain ⟨hfin, hcard⟩ := finite_activationPatternSet X
  have : Finite ↥(activationPatternSet X) := hfin.to_subtype
  let e : Fin (activationPatternSet X).ncard ≃ ↥(activationPatternSet X) :=
    (finCongr rfl).trans (Finite.equivFin ↥(activationPatternSet X)).symm
  let S : Fin (activationPatternSet X).ncard → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ Classical.choose (mem_activationPatternSet_iff.mp (e i).2)
  have hS : ∀ i, actDiag X (S i) = (e i).1 :=
    fun i ↦ Classical.choose_spec (mem_activationPatternSet_iff.mp (e i).2)
  refine ⟨S, fun s ↦ ⟨e.symm ⟨actDiag X s, actDiag_mem_activationPatternSet X s⟩, by simp [hS]⟩,
    fun i₁ i₂ heq ↦ e.injective (Subtype.ext (by rw [← hS i₁, ← hS i₂]; exact heq)), hcard⟩

private lemma sum_mem_activationCone {N d : ℕ} {ι : Type*} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin N) (Fin N) ℝ) (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d))
    (hf : ∀ r ∈ s, f r ∈ activationCone X D) : (∑ r ∈ s, f r) ∈ activationCone X D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_activationCone (hf a (Finset.mem_insert_self a s))
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma actBit_mul_inner_self {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) :
    actBit x s * ⟪x, s⟫_ℝ = NeuralNetwork.relu ⟪s, x⟫_ℝ := by
  rw [real_inner_comm x s]
  by_cases h : 0 ≤ ⟪x, s⟫_ℝ
  · rw [actBit_of_nonneg h, one_mul, NeuralNetwork.relu_eq_self_of_nonneg h]
  · have hlt := lt_of_not_ge h
    rw [actBit_of_neg hlt, zero_mul, NeuralNetwork.relu_eq_zero_of_nonpos hlt.le]

private lemma compressBranch {N P d m : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} (dirs : Fin m → EuclideanSpace ℝ (Fin d))
    (R : Finset (Fin m)) (w : Fin m → ℝ) (hw : ∀ r ∈ R, 0 ≤ w r)
    (hcov : ∀ r ∈ R, ∃ i : Fin P, actDiag X (S i) = actDiag X (dirs r)) :
    ∃ u : Fin P → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin P, u i ∈ activationCone X (actDiag X (S i))) ∧
      (activeSupport u).card ≤ R.card ∧
      (∀ j : Fin N, (∑ i : Fin P, actBit (X j) (S i) * ⟪X j, u i⟫_ℝ) =
        ∑ r ∈ R, w r * NeuralNetwork.relu ⟪dirs r, X j⟫_ℝ) ∧
      (∑ i : Fin P, ‖u i‖) ≤ ∑ r ∈ R, w r * ‖dirs r‖ := by
  classical
  let idx : ↥R → Fin P := fun r ↦ Classical.choose (hcov r.1 r.2)
  have hidx : ∀ r : ↥R, actDiag X (S (idx r)) = actDiag X (dirs r.1) :=
    fun r ↦ Classical.choose_spec (hcov r.1 r.2)
  let u : Fin P → EuclideanSpace ℝ (Fin d) := fun i ↦
    ∑ r : ↥R, if idx r = i then w r.1 • dirs r.1 else 0
  have hcone : ∀ i, u i ∈ activationCone X (actDiag X (S i)) := fun i ↦
    sum_mem_activationCone X _ Finset.univ _ fun r _ ↦ by
      split_ifs with hri
      · rw [← hri, hidx r]
        exact smul_mem_activationCone (hw r.1 r.2) (self_mem_activationCone_actDiag X (dirs r.1))
      · exact zero_mem_activationCone X _
  have hcard : (activeSupport u).card ≤ R.card := by
    have hsub : activeSupport u ⊆ Finset.univ.image idx := fun i hi ↦ by
      by_contra himg; apply mem_activeSupport_iff.mp hi
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp [show idx r ≠ i from fun h ↦ himg (Finset.mem_image.mpr ⟨r, by simp, h⟩)]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
  have hpred : ∀ j : Fin N, (∑ i : Fin P, actBit (X j) (S i) * ⟪X j, u i⟫_ℝ) =
      ∑ r ∈ R, w r * NeuralNetwork.relu ⟪dirs r, X j⟫_ℝ := fun j ↦ by
    simp_rw [u, inner_sum, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_coe_sort R]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have ht : ∀ i : Fin P, actBit (X j) (S i) * ⟪X j, if idx r = i then w r.1 • dirs r.1 else 0⟫_ℝ =
        if idx r = i then w r.1 * (actBit (X j) (S i) * ⟪X j, dirs r.1⟫_ℝ) else 0 :=
      fun i ↦ by split_ifs <;> simp [inner_smul_right, mul_left_comm]
    simp_rw [ht]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hbit : actBit (X j) (S (idx r)) = actBit (X j) (dirs r.1) := by
      simpa [actDiag_apply_same] using congr_fun (congr_fun (hidx r) j) j
    rw [hbit, actBit_mul_inner_self]
  have hnorm : (∑ i : Fin P, ‖u i‖) ≤ ∑ r ∈ R, w r * ‖dirs r‖ := by
    calc ∑ i : Fin P, ‖u i‖
        ≤ ∑ i : Fin P, ∑ r : ↥R, ‖if idx r = i then w r.1 • dirs r.1 else 0‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ = ∑ r ∈ R, w r * ‖dirs r‖ := by
          rw [Finset.sum_comm, ← Finset.sum_coe_sort R]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          have ht : ∀ i : Fin P, ‖if idx r = i then w r.1 • dirs r.1 else 0‖ =
              if idx r = i then w r.1 * ‖dirs r.1‖ else 0 := fun i ↦ by
            split_ifs <;> simp [norm_smul, abs_of_nonneg (hw r.1 r.2)]
          simp_rw [ht]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact ⟨u, hcone, hcard, hpred, hnorm⟩

/-- Converse SNN-to-SCNN compression (`main.tex:409–422`): any zero-bias ReLU network covered by
`S` compresses to cone-feasible `(ν, ω)` with `activeConeCount ν ω ≤ m`, matching dataset
predictions, and group-norm bounded by half the squared parameter norm. -/
theorem exists_scnn_of_coversNetActivations {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    {net : ShallowNetwork.Params d m} (hb : HasZeroBiases net)
    (hcov : CoversNetActivations X S net) :
    ∃ ν ω : Fin P → EuclideanSpace ℝ (Fin d),
      scnnConeFeasible X S ν ω ∧ activeConeCount ν ω ≤ m ∧
      scnnDatasetPredict X S ν ω = snnDatasetPredict net X ∧
      (∑ i : Fin P, (‖ν i‖ + ‖ω i‖)) ≤
        (1 / 2 : ℝ) * ∑ r : Fin m, (‖net.dirs r‖ ^ 2 + (net.weights r) ^ 2) := by
  classical
  let Rpos : Finset (Fin m) := Finset.univ.filter fun r ↦ 0 < net.weights r
  let Rneg : Finset (Fin m) := Finset.univ.filter fun r ↦ net.weights r < 0
  have hdisj : Disjoint Rpos Rneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  obtain ⟨ν, hνK, hνC, hνP, hνN⟩ := compressBranch net.dirs Rpos net.weights
    (fun _ hr ↦ (Finset.mem_filter.mp hr).2.le)
    (fun r hr ↦ hcov r (ne_of_gt (Finset.mem_filter.mp hr).2))
  obtain ⟨ω, hωK, hωC, hωP, hωN⟩ := compressBranch net.dirs Rneg (fun r ↦ -net.weights r)
    (fun _ hr ↦ neg_nonneg.mpr (Finset.mem_filter.mp hr).2.le)
    (fun r hr ↦ hcov r (ne_of_lt (Finset.mem_filter.mp hr).2))
  refine ⟨ν, ω, scnnConeFeasible_iff.mpr fun i ↦ ⟨hνK i, hωK i⟩, ?_, ?_, ?_⟩
  · calc activeConeCount ν ω ≤ Rpos.card + Rneg.card := add_le_add hνC hωC
      _ = (Rpos ∪ Rneg).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  · ext j; rw [scnnDatasetPredict_apply, snnDatasetPredict_apply, scnnPredict_def,
      snnPredict_of_hasZeroBiases hb]
    have hsub : (∑ i : Fin P, actBit (X j) (S i) * ⟪X j, ν i - ω i⟫_ℝ) =
        (∑ i : Fin P, actBit (X j) (S i) * ⟪X j, ν i⟫_ℝ) -
          ∑ i : Fin P, actBit (X j) (S i) * ⟪X j, ω i⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sub_right]; ring
    rw [hsub, hνP j, hωP j, sub_eq_add_neg, show -(∑ r ∈ Rneg, -net.weights r *
        NeuralNetwork.relu ⟪net.dirs r, X j⟫_ℝ) =
        ∑ r ∈ Rneg, net.weights r * NeuralNetwork.relu ⟪net.dirs r, X j⟫_ℝ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← Finset.sum_union hdisj]
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    simp only [Finset.mem_union, Rpos, Rneg, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hr
    rw [show net.weights r = 0 by linarith, zero_mul]
  · have hPabs : ∑ r ∈ Rpos, net.weights r * ‖net.dirs r‖ =
        ∑ r ∈ Rpos, |net.weights r| * ‖net.dirs r‖ :=
      Finset.sum_congr rfl fun r hr ↦ by rw [abs_of_pos (Finset.mem_filter.mp hr).2]
    have hNabs : ∑ r ∈ Rneg, -net.weights r * ‖net.dirs r‖ =
        ∑ r ∈ Rneg, |net.weights r| * ‖net.dirs r‖ :=
      Finset.sum_congr rfl fun r hr ↦ by rw [abs_of_neg (Finset.mem_filter.mp hr).2]
    calc ∑ i : Fin P, (‖ν i‖ + ‖ω i‖)
        = (∑ i : Fin P, ‖ν i‖) + ∑ i : Fin P, ‖ω i‖ := Finset.sum_add_distrib
      _ ≤ ∑ r ∈ Rpos ∪ Rneg, |net.weights r| * ‖net.dirs r‖ := by
          rw [Finset.sum_union hdisj]; exact add_le_add (hνN.trans_eq hPabs) (hωN.trans_eq hNabs)
      _ ≤ ∑ r : Fin m, |net.weights r| * ‖net.dirs r‖ :=
          Finset.sum_le_univ_sum_of_nonneg fun r ↦ by positivity
      _ ≤ (1 / 2 : ℝ) * ∑ r : Fin m, (‖net.dirs r‖ ^ 2 + (net.weights r) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
          nlinarith [sq_nonneg (‖net.dirs r‖ - |net.weights r|), sq_abs (net.weights r)]

/-- Full-arrangement SNN-to-SCNN compression (`main.tex:409–413`). -/
theorem exists_scnn_of_coversActivationPatterns {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) {net : ShallowNetwork.Params d m}
    (hb : HasZeroBiases net) :
    ∃ ν ω : Fin P → EuclideanSpace ℝ (Fin d),
      scnnConeFeasible X S ν ω ∧ activeConeCount ν ω ≤ m ∧
      scnnDatasetPredict X S ν ω = snnDatasetPredict net X := by
  obtain ⟨ν, ω, h1, h2, h3, _⟩ :=
    exists_scnn_of_coversNetActivations hb (hcov.coversNetActivations net)
  exact ⟨ν, ω, h1, h2, h3⟩

/-- Exact equality of attainable dataset prediction vectors when `2 * P ≤ m`. -/
theorem snnDatasetPredict_range_eq_scnnDatasetPredict_range {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) (hm : 2 * P ≤ m) :
    {ŷ : Fin N → ℝ | ∃ net : ShallowNetwork.Params d m,
        HasZeroBiases net ∧ snnDatasetPredict net X = ŷ} =
      {ŷ : Fin N → ℝ | ∃ ν ω : Fin P → EuclideanSpace ℝ (Fin d),
        scnnConeFeasible X S ν ω ∧ scnnDatasetPredict X S ν ω = ŷ} := by
  ext ŷ; constructor
  · rintro ⟨net, hb, rfl⟩
    obtain ⟨ν, ω, hf, _, hp⟩ := exists_scnn_of_coversActivationPatterns hcov hb
    exact ⟨ν, ω, hf, hp⟩
  · rintro ⟨ν, ω, hf, rfl⟩
    have hm' := (activeConeCount_le_two_mul ν ω).trans hm
    exact ⟨scnnToSNNOfWidth ν ω hm', hasZeroBiases_scnnToSNNOfWidth ν ω hm',
      snnDatasetPredict_scnnToSNNOfWidth_eq hf hm'⟩

private lemma csInf_eq_of_isLeast {s : Set ℝ} {v : ℝ} (hv : v ∈ s) (hmin : ∀ x ∈ s, v ≤ x) :
    sInf s = v :=
  le_antisymm (csInf_le ⟨v, hmin⟩ hv) (le_csInf ⟨v, hv⟩ hmin)

/-- Global optimality predicate for zero-bias `SNNT` (`\label{eq:SNNT}`, `main.tex:397`). -/
def IsSNNOptimal {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (L : (Fin N → ℝ) → ℝ) (net : ShallowNetwork.Params d m) : Prop :=
  HasZeroBiases net ∧ ∀ net' : ShallowNetwork.Params d m, HasZeroBiases net' →
    L (snnDatasetPredict net X) ≤ L (snnDatasetPredict net' X)

/-- Global optimality predicate for `SCNNT` (`\label{eq:SCNNT}`, `main.tex:409`). -/
def IsSCNNOptimal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (L : (Fin N → ℝ) → ℝ)
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : Prop :=
  scnnConeFeasible X S ν ω ∧ ∀ ν' ω' : Fin P → EuclideanSpace ℝ (Fin d),
    scnnConeFeasible X S ν' ω' →
      L (scnnDatasetPredict X S ν ω) ≤ L (scnnDatasetPredict X S ν' ω')

/-- A global minimizer of `SNNT` attains `snnOptVal`. -/
theorem IsSNNOptimal.snnOptVal_eq {N d m : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {L : (Fin N → ℝ) → ℝ} {net : ShallowNetwork.Params d m} (hopt : IsSNNOptimal m X L net) :
    snnOptVal m X L = L (snnDatasetPredict net X) := by
  rw [snnOptVal_def]
  exact csInf_eq_of_isLeast ⟨net, hopt.1, rfl⟩ fun _ ⟨net', hb', hEq⟩ ↦ hEq ▸ hopt.2 net' hb'

/-- A global minimizer of `SCNNT` attains `scnnOptVal`. -/
theorem IsSCNNOptimal.scnnOptVal_eq {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} {L : (Fin N → ℝ) → ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)} (hopt : IsSCNNOptimal X S L ν ω) :
    scnnOptVal X S L = L (scnnDatasetPredict X S ν ω) := by
  rw [scnnOptVal_def]
  exact csInf_eq_of_isLeast ⟨(ν, ω), hopt.1, rfl⟩ fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hopt.2 p.1 p.2 hp

/-- **Pilanci–Ergen equivalence (`main.tex:413–416`)**: if `CoversActivationPatterns X S` and
`(ν, ω)` minimizes `SCNNT` with `activeConeCount ν ω ≤ m`, then `scnnToSNNOfWidth ν ω hm`
minimizes `SNNT` and `snnOptVal m X L = scnnOptVal X S L`. -/
theorem snnOptVal_eq_scnnOptVal_of_optimal {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) {L : (Fin N → ℝ) → ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)} (hopt : IsSCNNOptimal X S L ν ω)
    (hm : activeConeCount ν ω ≤ m) :
    IsSNNOptimal m X L (scnnToSNNOfWidth ν ω hm) ∧ snnOptVal m X L = scnnOptVal X S L := by
  have hsnn : IsSNNOptimal m X L (scnnToSNNOfWidth ν ω hm) := by
    refine ⟨hasZeroBiases_scnnToSNNOfWidth ν ω hm, fun net' hb' ↦ ?_⟩
    obtain ⟨ν', ω', hfeas', _, hpred'⟩ := exists_scnn_of_coversActivationPatterns hcov hb'
    rw [snnDatasetPredict_scnnToSNNOfWidth_eq hopt.1 hm, ← hpred']
    exact hopt.2 ν' ω' hfeas'
  exact ⟨hsnn, by rw [hsnn.snnOptVal_eq, hopt.scnnOptVal_eq,
    snnDatasetPredict_scnnToSNNOfWidth_eq hopt.1 hm]⟩

/-- **Mishkin subsampled equivalence (`main.tex:421–422`)**. -/
theorem snnOptVal_eq_scnnOptVal_of_subsampled {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    {L : (Fin N → ℝ) → ℝ} {ν ω : Fin P → EuclideanSpace ℝ (Fin d)}
    (hopt : IsSCNNOptimal X S L ν ω) (hm : activeConeCount ν ω ≤ m)
    {netOpt : ShallowNetwork.Params d m} (hnetOpt : IsSNNOptimal m X L netOpt)
    (hcov : CoversNetActivations X S netOpt) :
    IsSNNOptimal m X L (scnnToSNNOfWidth ν ω hm) ∧ snnOptVal m X L = scnnOptVal X S L := by
  obtain ⟨ν₀, ω₀, hfeas₀, _, hpred₀, _⟩ := exists_scnn_of_coversNetActivations hnetOpt.1 hcov
  have heq : L (scnnDatasetPredict X S ν ω) = L (snnDatasetPredict netOpt X) :=
    le_antisymm (by rw [← hpred₀]; exact hopt.2 ν₀ ω₀ hfeas₀)
      (by rw [← snnDatasetPredict_scnnToSNNOfWidth_eq hopt.1 hm]
          exact hnetOpt.2 _ (hasZeroBiases_scnnToSNNOfWidth ν ω hm))
  have hsnn : IsSNNOptimal m X L (scnnToSNNOfWidth ν ω hm) :=
    ⟨hasZeroBiases_scnnToSNNOfWidth ν ω hm, fun net' hb' ↦ by
      rw [snnDatasetPredict_scnnToSNNOfWidth_eq hopt.1 hm, heq]; exact hnetOpt.2 net' hb'⟩
  exact ⟨hsnn, by rw [hsnn.snnOptVal_eq, hopt.scnnOptVal_eq,
    snnDatasetPredict_scnnToSNNOfWidth_eq hopt.1 hm]⟩

/-- **Uniform width equivalence (`2 * P ≤ m`)**: `snnOptVal m X L = scnnOptVal X S L`. -/
theorem snnOptVal_eq_scnnOptVal_of_two_mul_le {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) (hm : 2 * P ≤ m) (L : (Fin N → ℝ) → ℝ) :
    snnOptVal m X L = scnnOptVal X S L := by
  have hrange := snnDatasetPredict_range_eq_scnnDatasetPredict_range hcov hm
  rw [snnOptVal_def, scnnOptVal_def]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨net, hb, rfl⟩
    have hmem : snnDatasetPredict net X ∈
        {ŷ | ∃ ν ω, scnnConeFeasible X S ν ω ∧ scnnDatasetPredict X S ν ω = ŷ} :=
      hrange ▸ ⟨net, hb, rfl⟩
    obtain ⟨ν, ω, hfeas, hpred⟩ := hmem
    exact ⟨ν, ω, hfeas, congrArg L hpred⟩
  · rintro ⟨ν, ω, hfeas, rfl⟩
    have hmem : scnnDatasetPredict X S ν ω ∈
        {ŷ | ∃ net : ShallowNetwork.Params d m, HasZeroBiases net ∧ snnDatasetPredict net X = ŷ} :=
      hrange.symm ▸ ⟨ν, ω, hfeas, rfl⟩
    obtain ⟨net, hb, hpred⟩ := hmem
    exact ⟨net, hb, congrArg L hpred⟩

/-- **Out-of-sample SNN–SCNN counterexample (`main.tex:424`)**: on `N = 1, P = 2, d = 2` with
`X = ![(1, 0)]`, `S = ![(1, 0), (-1, 0)]`, `ν = ![(1, 1), 0]`, `ω = 0`, and unseen
`x = (1, -2)`, full arrangement coverage (`CoversActivationPatterns X S`) and global `SCNNT`
optimality (`IsSCNNOptimal X S (fun ŷ ↦ ∑ j, (ŷ j - 1) ^ 2) ν ω`) both hold with
`activeConeCount ν ω ≤ 1`, yet `snnPredict (scnnToSNNOfWidth ν ω hm) x = 0 ≠ -1` while
`scnnPredict S ν ω x = -1`. This confirms that the cone conditions `(hν, hω)` at the unseen
query `x` in `snnPredict_scnnToSNNOfWidth_eq_scnnPredict` cannot be omitted under `SCNNT`
coverage/optimality alone. -/
theorem exists_snnPredict_scnnToSNNOfWidth_ne_scnnPredict :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 2)) (S ν ω : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (y : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (hm : activeConeCount ν ω ≤ 1),
      (∀ j : Fin 1, x ≠ X j) ∧
      CoversActivationPatterns X S ∧
      IsSCNNOptimal X S (fun ŷ ↦ ∑ j : Fin 1, (ŷ j - y j) ^ 2) ν ω ∧
      snnPredict (scnnToSNNOfWidth ν ω hm) x ≠ scnnPredict S ν ω x := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0]]
  let S : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
  let ν : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 1], 0]
  let ω : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  let y : Fin 1 → ℝ := ![1]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  have hcov : CoversActivationPatterns X S := by
    intro s
    by_cases hs : 0 ≤ ⟪X 0, s⟫_ℝ
    · refine ⟨0, ?_⟩
      ext j k
      fin_cases j; fin_cases k
      have hxs : 0 ≤ ⟪X 0, S 0⟫_ℝ := by simp [X, S]
      simp [actDiag_apply_same, actBit_of_nonneg hs, actBit_of_nonneg hxs]
    · refine ⟨1, ?_⟩
      ext j k
      fin_cases j; fin_cases k
      have hs' : ⟪X 0, s⟫_ℝ < 0 := lt_of_not_ge hs
      have hxs : ⟪X 0, S 1⟫_ℝ < 0 := by
        simp [X, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [actDiag_apply_same, actBit_of_neg hs', actBit_of_neg hxs]
  have hfeas : scnnConeFeasible X S ν ω := by
    rw [scnnConeFeasible_iff]
    intro i; fin_cases i
    · refine ⟨mem_activationCone_iff.mpr fun j ↦ ?_, zero_mem_activationCone _ _⟩
      rw [Fin.eq_zero j]
      change 0 ≤ (2 * actDiag X (S 0) 0 0 - 1) * ⟪X 0, ν 0⟫_ℝ
      have hxs : actBit (X 0) (S 0) = 1 := actBit_of_nonneg (by simp [X, S])
      rw [actDiag_apply_same, hxs]
      simp [X, ν, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · exact ⟨zero_mem_activationCone _ _, zero_mem_activationCone _ _⟩
  have hν0 : ν 0 ≠ 0 := fun h ↦ by
    have hc := congr_fun (congrArg WithLp.ofLp h) 0
    norm_num [ν] at hc
  have hsuppν : activeSupport ν = {0} := by
    ext i; fin_cases i <;> simp [mem_activeSupport_iff, ν]
  have hsuppω : activeSupport ω = ∅ := by
    ext i; simp [mem_activeSupport_iff, ω]
  have hm : activeConeCount ν ω ≤ 1 := by
    change (activeSupport ν).card + (activeSupport ω).card ≤ 1
    rw [hsuppν, hsuppω, Finset.card_singleton, Finset.card_empty]
  have hopt : IsSCNNOptimal X S (fun ŷ ↦ ∑ j : Fin 1, (ŷ j - y j) ^ 2) ν ω := by
    refine ⟨hfeas, fun ν' ω' _ ↦ ?_⟩
    have hzero : scnnDatasetPredict X S ν ω 0 - y 0 = 0 := by
      rw [scnnDatasetPredict_apply, scnnPredict_def, Fin.sum_univ_two]
      have h0 : actBit (X 0) (S 0) = 1 := actBit_of_nonneg (by simp [X, S])
      have h1 : actBit (X 0) (S 1) = 0 := actBit_of_neg
        (by simp [X, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two])
      rw [h0, h1]
      simp [X, ν, ω, y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change (∑ j : Fin 1, (scnnDatasetPredict X S ν ω j - y j) ^ 2) ≤
      ∑ j : Fin 1, (scnnDatasetPredict X S ν' ω' j - y j) ^ 2
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hzero, zero_pow two_ne_zero]
    exact sq_nonneg _
  have hxX : ∀ j : Fin 1, x ≠ X j := fun j h ↦ by
    fin_cases j
    have hc := congr_fun (congrArg WithLp.ofLp h) 1
    norm_num [x, X] at hc
  have hsnn : snnPredict (scnnToSNNOfWidth ν ω hm) x = 0 := by
    rw [snnPredict_scnnToSNNOfWidth_eq_scnnToSNN2P, snnPredict_scnnToSNN2P_sum, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have h1 : posMappedWeight (ν 1) = 0 := by simp [ν]
    have hω0 : negMappedWeight (ω 0) = 0 := by simp [ω]
    have hω1 : negMappedWeight (ω 1) = 0 := by simp [ω]
    have hneg : ⟪posMappedDir (ν 0), x⟫_ℝ ≤ 0 := by
      by_cases h0 : ν 0 = 0
      · exact absurd h0 hν0
      · rw [show posMappedDir (ν 0) = (Real.sqrt ‖ν 0‖)⁻¹ • ν 0 by simp [posMappedDir, h0],
          inner_smul_left, RCLike.conj_to_real]
        have hinv : 0 ≤ (Real.sqrt ‖ν 0‖)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
        have hin : ⟪ν 0, x⟫_ℝ ≤ 0 := by
          simp [ν, x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        exact mul_nonpos_of_nonneg_of_nonpos hinv hin
    rw [h1, hω0, hω1, NeuralNetwork.relu_eq_zero_of_nonpos hneg]
    ring
  have hscnn : scnnPredict S ν ω x = -1 := by
    rw [scnnPredict_def, Fin.sum_univ_two]
    have h0 : actBit x (S 0) = 1 := actBit_of_nonneg (by
      simp [x, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two])
    have h1 : actBit x (S 1) = 0 := actBit_of_neg (by
      simp [x, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two])
    rw [h0, h1]
    simp [x, ν, ω, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨X, S, ν, ω, y, x, hm, hxX, hcov, hopt, ?_⟩
  rw [hsnn, hscnn]
  norm_num

end Equivalence

/-! ### 3. Section 5 physics-constrained SCNNs (`PCSCNNT`), convexity, and physical sets -/

section PhysicsConstraints

/-- Modified-feature representation `ŷ_j = (vec(ν), vec(-ω))ᵀ x̂_j` (`main.tex:646`). -/
theorem scnnDatasetPredict_eq_dotProduct_modifiedFeature {N P d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (S ν ω : Fin P → EuclideanSpace ℝ (Fin d))
    (j : Fin N) :
    scnnDatasetPredict X S ν ω j =
      dotProduct (scnnFeatureWeight ν ω) (modifiedFeature S (X j)) := by
  rw [scnnDatasetPredict_apply, dotProduct_scnnFeatureWeight_modifiedFeature]

/-- Real-linear map `(ν, ω) ↦ scnnDatasetPredict X S ν ω`. -/
def scnnDatasetPredictLinearMap {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    ((Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
      (Fin N → ℝ) where
  toFun p := scnnDatasetPredict X S p.1 p.2
  map_add' p q := by
    ext j; simp only [scnnDatasetPredict_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      scnnPredict_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show p.1 i + q.1 i - (p.2 i + q.2 i) = (p.1 i - p.2 i) + (q.1 i - q.2 i) by abel,
      inner_add_right, mul_add]
  map_smul' c p := by
    ext j; simp only [scnnDatasetPredict_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, scnnPredict_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show c • p.1 i - c • p.2 i = c • (p.1 i - p.2 i) by simp [smul_sub],
      inner_smul_right]; ring

/-- Trajectory physics-constrained SCNN feasibility (`scnnDatasetPredict X S ν ω ∈ Ytraj`). -/
def PCSCNNTrajFeasible {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Ytraj : Set (Fin N → ℝ))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : Prop :=
  scnnConeFeasible X S ν ω ∧ scnnDatasetPredict X S ν ω ∈ Ytraj

/-- Per-sample physics-constrained SCNN feasibility (`\label{eq:pcscnnt}`, `main.tex:649–650`). -/
def PCSCNNFeasible {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Y : Fin N → Set ℝ)
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : Prop :=
  scnnConeFeasible X S ν ω ∧ ∀ j : Fin N, scnnDatasetPredict X S ν ω j ∈ Y j

/-- Trajectory physics-constrained zero-bias SNN feasibility (`main.tex:666`). -/
def PCSNNTrajFeasible {N d m : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (Ytraj : Set (Fin N → ℝ)) (net : ShallowNetwork.Params d m) : Prop :=
  HasZeroBiases net ∧ snnDatasetPredict net X ∈ Ytraj

/-- Per-sample physics-constrained zero-bias SNN feasibility (`main.tex:666`). -/
def PCSNNFeasible {N d m : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → Set ℝ) (net : ShallowNetwork.Params d m) : Prop :=
  HasZeroBiases net ∧ ∀ j : Fin N, snnDatasetPredict net X j ∈ Y j

/-- Per-sample `PCSCNNFeasible` is trajectory feasibility for `Set.pi Set.univ Y`. -/
theorem pcscnnFeasible_iff_traj {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} {Y : Fin N → Set ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)} :
    PCSCNNFeasible X S Y ν ω ↔ PCSCNNTrajFeasible X S (Set.pi Set.univ Y) ν ω := by
  simp [PCSCNNFeasible, PCSCNNTrajFeasible, Set.mem_pi]

/-- Per-sample `PCSNNFeasible` is trajectory feasibility for `Set.pi Set.univ Y`. -/
theorem pcsnnFeasible_iff_traj {N d m : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {Y : Fin N → Set ℝ} {net : ShallowNetwork.Params d m} :
    PCSNNFeasible X Y net ↔ PCSNNTrajFeasible X (Set.pi Set.univ Y) net := by
  simp [PCSNNFeasible, PCSNNTrajFeasible, Set.mem_pi]

/-- Additive SCNN objective `∑_j ℓ_j(ŷ_j)` (`\label{eq:pcscnnt}`, `main.tex:648`). -/
def pcscnnObj {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ℓ : Fin N → ℝ → ℝ)
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, ℓ j (scnnDatasetPredict X S ν ω j)

/-- Additive SNN objective `∑_j ℓ_j(ŷ_j)` (`main.tex:665`). -/
def pcsnnObj {N d m : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (ℓ : Fin N → ℝ → ℝ)
    (net : ShallowNetwork.Params d m) : ℝ :=
  ∑ j : Fin N, ℓ j (snnDatasetPredict net X j)

/-- Optimal value of trajectory `PCSCNNT`. -/
def pcscnnTrajOptVal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Ytraj : Set (Fin N → ℝ)) (ℓ : Fin N → ℝ → ℝ) : ℝ :=
  sInf ((fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
      pcscnnObj X S ℓ p.1 p.2) '' {p | PCSCNNTrajFeasible X S Ytraj p.1 p.2})

/-- Optimal value of per-sample `PCSCNNT` (`\label{eq:pcscnnt}`, `main.tex:648–651`). -/
def pcscnnOptVal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Y : Fin N → Set ℝ) (ℓ : Fin N → ℝ → ℝ) : ℝ :=
  sInf ((fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
      pcscnnObj X S ℓ p.1 p.2) '' {p | PCSCNNFeasible X S Y p.1 p.2})

/-- Optimal value of trajectory physics-constrained `SNNT`. -/
def pcsnnTrajOptVal {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (Ytraj : Set (Fin N → ℝ)) (ℓ : Fin N → ℝ → ℝ) : ℝ :=
  sInf ((pcsnnObj X ℓ) '' {net : ShallowNetwork.Params d m | PCSNNTrajFeasible X Ytraj net})

/-- Optimal value of per-sample physics-constrained `SNNT` (`main.tex:665–666`). -/
def pcsnnOptVal {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → Set ℝ) (ℓ : Fin N → ℝ → ℝ) : ℝ :=
  sInf ((pcsnnObj X ℓ) '' {net : ShallowNetwork.Params d m | PCSNNFeasible X Y net})

/-- Convexity of the cone-feasible set `{ (ν, ω) | scnnConeFeasible X S ν ω }`. -/
theorem convex_scnnConeFeasibleSet {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) |
      scnnConeFeasible X S p.1 p.2} :=
  fun _ hp _ hq _ _ ha hb hab ↦ scnnConeFeasible_iff.mpr fun i ↦
    ⟨convex_activationCone X _ ((scnnConeFeasible_iff.mp hp) i).1
        ((scnnConeFeasible_iff.mp hq) i).1 ha hb hab,
      convex_activationCone X _ ((scnnConeFeasible_iff.mp hp) i).2
        ((scnnConeFeasible_iff.mp hq) i).2 ha hb hab⟩

/-- Convexity of the trajectory `PCSCNNT` feasible set (`main.tex:648–652`). -/
theorem convex_pcscnnTrajFeasibleSet {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {Ytraj : Set (Fin N → ℝ)} (hY : Convex ℝ Ytraj) :
    Convex ℝ {p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) |
      PCSCNNTrajFeasible X S Ytraj p.1 p.2} :=
  (convex_scnnConeFeasibleSet X S).inter (hY.linear_preimage (scnnDatasetPredictLinearMap X S))

/-- Convexity of the per-sample `PCSCNNT` feasible set (`main.tex:648–652`). -/
theorem convex_pcscnnFeasibleSet {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {Y : Fin N → Set ℝ}
    (hY : ∀ j : Fin N, Convex ℝ (Y j)) :
    Convex ℝ {p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) |
      PCSCNNFeasible X S Y p.1 p.2} := by
  have hpi := convex_pcscnnTrajFeasibleSet X S (convex_pi (s := Set.univ) fun j _ ↦ hY j)
  exact fun _ hp _ hq _ _ ha hb hab ↦ pcscnnFeasible_iff_traj.mpr
    (hpi (pcscnnFeasible_iff_traj.mp hp) (pcscnnFeasible_iff_traj.mp hq) ha hb hab)

/-- Convexity of the `PCSCNNT` additive objective `(ν, ω) ↦ pcscnnObj X S ℓ ν ω`. -/
theorem convexOn_pcscnnObj {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {ℓ : Fin N → ℝ → ℝ}
    (hℓ : ∀ j : Fin N, ConvexOn ℝ Set.univ (ℓ j)) :
    ConvexOn ℝ Set.univ
      (fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        pcscnnObj X S ℓ p.1 p.2) := by
  suffices ∀ s : Finset (Fin N), ConvexOn ℝ Set.univ
      (fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        ∑ j ∈ s, ℓ j (scnnDatasetPredict X S p.1 p.2 j)) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((hℓ j).comp_linearMap
      ((LinearMap.proj (R := ℝ) j).comp (scnnDatasetPredictLinearMap X S))).add ih

/-- Box bounds `{ŷ | ∀ j, l j ≤ ŷ j ∧ ŷ j ≤ u j}` (`\label{eq:const_bounds}`, `main.tex:654`). -/
def boxPhysSet {N : ℕ} (l u : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {ŷ | ∀ j : Fin N, l j ≤ ŷ j ∧ ŷ j ≤ u j}

/-- Box-bound physical set is convex (`main.tex:654`). -/
theorem convex_boxPhysSet {N : ℕ} (l u : Fin N → ℝ) : Convex ℝ (boxPhysSet l u) := by
  intro x hx y hy a b ha hb hab j
  dsimp only [boxPhysSet] at hx hy ⊢; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := add_le_add (mul_le_mul_of_nonneg_left (hx j).1 ha)
    (mul_le_mul_of_nonneg_left (hy j).1 hb)
  have h2 := add_le_add (mul_le_mul_of_nonneg_left (hx j).2 ha)
    (mul_le_mul_of_nonneg_left (hy j).2 hb)
  exact ⟨by linear_combination h1 - l j * hab, by linear_combination h2 + u j * hab⟩

/-- Ramping constraints `{ŷ | ∀ j, |ŷ_{j+1} - ŷ_j| ≤ r_j}` (`\label{eq:const_ramp}`,
`main.tex:655`). -/
def rampPhysSet {N : ℕ} (r : Fin (N - 1) → ℝ) : Set (Fin N → ℝ) :=
  {ŷ | ∀ j : Fin (N - 1), |ŷ ⟨j.val + 1, by omega⟩ - ŷ ⟨j.val, by omega⟩| ≤ r j}

/-- Ramping physical set is convex (`main.tex:655`). -/
theorem convex_rampPhysSet {N : ℕ} (r : Fin (N - 1) → ℝ) : Convex ℝ (rampPhysSet r) := by
  intro x hx y hy a b ha hb hab j
  let i₁ : Fin N := ⟨j.val + 1, by omega⟩; let i₀ : Fin N := ⟨j.val, by omega⟩
  have hsplit : (a • x + b • y) i₁ - (a • x + b • y) i₀ =
      a * (x i₁ - x i₀) + b * (y i₁ - y i₀) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  calc |(a • x + b • y) i₁ - (a • x + b • y) i₀|
      = |a * (x i₁ - x i₀) + b * (y i₁ - y i₀)| := congrArg abs hsplit
    _ ≤ a * |x i₁ - x i₀| + b * |y i₁ - y i₀| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ ≤ a * r j + b * r j :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j) ha) (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = r j := by rw [← add_mul, hab, one_mul]

/-- Discrete-time linear history constraint (`\label{eq:const_linear}`, `main.tex:656`). -/
def linearHistoryPhysSet {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (η : Fin N → EuclideanSpace ℝ (Fin d)) (γ ξLo ξHi : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {ŷ | ∀ j : Fin N,
    ξLo j ≤ ((∑ i : Fin N with i ≤ j, ⟪η i, X i⟫_ℝ) + ∑ i : Fin N with i ≤ j, γ i * ŷ i) ∧
      ((∑ i : Fin N with i ≤ j, ⟪η i, X i⟫_ℝ) + ∑ i : Fin N with i ≤ j, γ i * ŷ i) ≤ ξHi j}

/-- Linear input-output history physical set is convex (`main.tex:656`). -/
theorem convex_linearHistoryPhysSet {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (η : Fin N → EuclideanSpace ℝ (Fin d)) (γ ξLo ξHi : Fin N → ℝ) :
    Convex ℝ (linearHistoryPhysSet X η γ ξLo ξHi) := by
  intro x hx y hy a b ha hb hab j
  have hcomb : ((∑ i : Fin N with i ≤ j, ⟪η i, X i⟫_ℝ) +
        ∑ i : Fin N with i ≤ j, γ i * (a • x + b • y) i) =
      a * ((∑ i : Fin N with i ≤ j, ⟪η i, X i⟫_ℝ) + ∑ i : Fin N with i ≤ j, γ i * x i) +
        b * ((∑ i : Fin N with i ≤ j, ⟪η i, X i⟫_ℝ) + ∑ i : Fin N with i ≤ j, γ i * y i) := by
    have hlin : (∑ i : Fin N with i ≤ j, γ i * (a • x + b • y) i) =
        a * (∑ i : Fin N with i ≤ j, γ i * x i) + b * ∑ i : Fin N with i ≤ j, γ i * y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin]; linear_combination -hab * ∑ i : Fin N with i ≤ j, ⟪η i, X i⟫_ℝ
  rw [hcomb]
  have h1 := add_le_add (mul_le_mul_of_nonneg_left (hx j).1 ha)
    (mul_le_mul_of_nonneg_left (hy j).1 hb)
  have h2 := add_le_add (mul_le_mul_of_nonneg_left (hx j).2 ha)
    (mul_le_mul_of_nonneg_left (hy j).2 hb)
  exact ⟨by linear_combination h1 - ξLo j * hab, by linear_combination h2 + ξHi j * hab⟩

/-- Non-negative energy consumption constraint (`main.tex:346, 884, 894`). -/
def nonnegPhysSet (N : ℕ) : Set (Fin N → ℝ) := {ŷ | ∀ j : Fin N, 0 ≤ ŷ j}

/-- Non-negativity physical set is convex. -/
theorem convex_nonnegPhysSet (N : ℕ) : Convex ℝ (nonnegPhysSet N) :=
  fun _ hx _ hy _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

end PhysicsConstraints

/-! ### 4. Proposition 4 (`pr:pcscnn`), regularized & WaDiRo extensions, and witness -/

section Proposition4AndExtensions

/-- Global optimality predicate for trajectory `PCSCNNT`. -/
def IsPCSCNNTrajOptimal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Ytraj : Set (Fin N → ℝ))
    (ℓ : Fin N → ℝ → ℝ) (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : Prop :=
  PCSCNNTrajFeasible X S Ytraj ν ω ∧ ∀ ν' ω' : Fin P → EuclideanSpace ℝ (Fin d),
    PCSCNNTrajFeasible X S Ytraj ν' ω' → pcscnnObj X S ℓ ν ω ≤ pcscnnObj X S ℓ ν' ω'

/-- Global optimality predicate for per-sample `PCSCNNT` (`\label{eq:pcscnnt}`, `main.tex:648`). -/
def IsPCSCNNOptimal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Y : Fin N → Set ℝ)
    (ℓ : Fin N → ℝ → ℝ) (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : Prop :=
  PCSCNNFeasible X S Y ν ω ∧ ∀ ν' ω' : Fin P → EuclideanSpace ℝ (Fin d),
    PCSCNNFeasible X S Y ν' ω' → pcscnnObj X S ℓ ν ω ≤ pcscnnObj X S ℓ ν' ω'

/-- Global optimality predicate for trajectory physics-constrained `SNNT`. -/
def IsPCSNNTrajOptimal {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (Ytraj : Set (Fin N → ℝ)) (ℓ : Fin N → ℝ → ℝ) (net : ShallowNetwork.Params d m) : Prop :=
  PCSNNTrajFeasible X Ytraj net ∧ ∀ net' : ShallowNetwork.Params d m,
    PCSNNTrajFeasible X Ytraj net' → pcsnnObj X ℓ net ≤ pcsnnObj X ℓ net'

/-- Global optimality predicate for per-sample physics-constrained `SNNT` (`main.tex:665`). -/
def IsPCSNNOptimal {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → Set ℝ) (ℓ : Fin N → ℝ → ℝ) (net : ShallowNetwork.Params d m) : Prop :=
  PCSNNFeasible X Y net ∧ ∀ net' : ShallowNetwork.Params d m,
    PCSNNFeasible X Y net' → pcsnnObj X ℓ net ≤ pcsnnObj X ℓ net'

/-- **Proposition 4 — Trajectory Form (`\label{pr:pcscnn}`, `main.tex:660–678`)**. -/
theorem pcsnnTrajOptVal_eq_pcscnnTrajOptVal_of_optimal {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) {Ytraj : Set (Fin N → ℝ)} {ℓ : Fin N → ℝ → ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)} (hopt : IsPCSCNNTrajOptimal X S Ytraj ℓ ν ω)
    (hm : activeConeCount ν ω ≤ m) :
    IsPCSNNTrajOptimal m X Ytraj ℓ (scnnToSNNOfWidth ν ω hm) ∧
      pcsnnTrajOptVal m X Ytraj ℓ = pcscnnTrajOptVal X S Ytraj ℓ := by
  let netStar := scnnToSNNOfWidth ν ω hm
  have hpred := snnDatasetPredict_scnnToSNNOfWidth_eq hopt.1.1 hm
  have hobj : pcsnnObj X ℓ netStar = pcscnnObj X S ℓ ν ω := by rw [pcsnnObj, pcscnnObj, hpred]
  have hfeas : PCSNNTrajFeasible X Ytraj netStar :=
    ⟨hasZeroBiases_scnnToSNNOfWidth ν ω hm, hpred ▸ hopt.1.2⟩
  have hpcsnn : IsPCSNNTrajOptimal m X Ytraj ℓ netStar :=
    ⟨hfeas, fun net' hfeas' ↦ by
      obtain ⟨ν', ω', hcone', _, hpred'⟩ := exists_scnn_of_coversActivationPatterns hcov hfeas'.1
      rw [hobj, show pcsnnObj X ℓ net' = pcscnnObj X S ℓ ν' ω' by rw [pcscnnObj, pcsnnObj, hpred']]
      exact hopt.2 ν' ω' ⟨hcone', hpred'.symm ▸ hfeas'.2⟩⟩
  have hv₁ : pcsnnTrajOptVal m X Ytraj ℓ = pcsnnObj X ℓ netStar :=
    csInf_eq_of_isLeast ⟨netStar, hfeas, rfl⟩ fun _ ⟨net', hf', hEq⟩ ↦ hEq ▸ hpcsnn.2 net' hf'
  have hv₂ : pcscnnTrajOptVal X S Ytraj ℓ = pcscnnObj X S ℓ ν ω :=
    csInf_eq_of_isLeast ⟨(ν, ω), hopt.1, rfl⟩ fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hopt.2 p.1 p.2 hp
  exact ⟨hpcsnn, by rw [hv₁, hv₂, hobj]⟩

/-- **Proposition 4 — Coordinatewise Form (`\label{pr:pcscnn}`, `main.tex:660–678`)**. -/
theorem pcsnnOptVal_eq_pcscnnOptVal_of_optimal {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) {Y : Fin N → Set ℝ} {ℓ : Fin N → ℝ → ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)} (hopt : IsPCSCNNOptimal X S Y ℓ ν ω)
    (hm : activeConeCount ν ω ≤ m) :
    IsPCSNNOptimal m X Y ℓ (scnnToSNNOfWidth ν ω hm) ∧
      pcsnnOptVal m X Y ℓ = pcscnnOptVal X S Y ℓ := by
  have htraj : IsPCSCNNTrajOptimal X S (Set.pi Set.univ Y) ℓ ν ω :=
    ⟨pcscnnFeasible_iff_traj.mp hopt.1,
      fun ν' ω' h' ↦ hopt.2 ν' ω' (pcscnnFeasible_iff_traj.mpr h')⟩
  obtain ⟨hsnnT, hvalT⟩ := pcsnnTrajOptVal_eq_pcscnnTrajOptVal_of_optimal hcov htraj hm
  have heq₁ : pcsnnOptVal m X Y ℓ = pcsnnTrajOptVal m X (Set.pi Set.univ Y) ℓ := by
    simp only [pcsnnOptVal, pcsnnTrajOptVal]; congr 2; ext net; exact pcsnnFeasible_iff_traj
  have heq₂ : pcscnnOptVal X S Y ℓ = pcscnnTrajOptVal X S (Set.pi Set.univ Y) ℓ := by
    simp only [pcscnnOptVal, pcscnnTrajOptVal]; congr 2; ext p; exact pcscnnFeasible_iff_traj
  exact ⟨⟨pcsnnFeasible_iff_traj.mpr hsnnT.1,
    fun net' hf' ↦ hsnnT.2 net' (pcsnnFeasible_iff_traj.mp hf')⟩, by rw [heq₁, heq₂, hvalT]⟩

/-- **Proposition 4 — Uniform Width Trajectory Form (`2 * P ≤ m`)**. -/
theorem pcsnnTrajOptVal_eq_pcscnnTrajOptVal_of_two_mul_le {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) (hm : 2 * P ≤ m)
    (Ytraj : Set (Fin N → ℝ)) (ℓ : Fin N → ℝ → ℝ) :
    pcsnnTrajOptVal m X Ytraj ℓ = pcscnnTrajOptVal X S Ytraj ℓ := by
  simp only [pcsnnTrajOptVal, pcscnnTrajOptVal]; congr 1; apply Set.Subset.antisymm
  · rintro _ ⟨net, ⟨hb, hy⟩, rfl⟩
    obtain ⟨ν, ω, hcone, _, hpred⟩ := exists_scnn_of_coversActivationPatterns hcov hb
    exact ⟨(ν, ω), ⟨hcone, hpred.symm ▸ hy⟩, by dsimp only; rw [pcscnnObj, pcsnnObj, hpred]⟩
  · rintro _ ⟨⟨ν, ω⟩, ⟨hcone, hy⟩, rfl⟩
    have hm' := (activeConeCount_le_two_mul ν ω).trans hm
    have hpred := snnDatasetPredict_scnnToSNNOfWidth_eq hcone hm'
    exact ⟨scnnToSNNOfWidth ν ω hm', ⟨hasZeroBiases_scnnToSNNOfWidth ν ω hm', hpred ▸ hy⟩,
      by dsimp only; rw [pcsnnObj, pcscnnObj, hpred]⟩

/-- **Proposition 4 — Uniform Width Coordinatewise Form (`2 * P ≤ m`)**. -/
theorem pcsnnOptVal_eq_pcscnnOptVal_of_two_mul_le {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) (hm : 2 * P ≤ m)
    (Y : Fin N → Set ℝ) (ℓ : Fin N → ℝ → ℝ) :
    pcsnnOptVal m X Y ℓ = pcscnnOptVal X S Y ℓ := by
  have heq₁ : pcsnnOptVal m X Y ℓ = pcsnnTrajOptVal m X (Set.pi Set.univ Y) ℓ := by
    simp only [pcsnnOptVal, pcsnnTrajOptVal]; congr 2; ext net; exact pcsnnFeasible_iff_traj
  have heq₂ : pcscnnOptVal X S Y ℓ = pcscnnTrajOptVal X S (Set.pi Set.univ Y) ℓ := by
    simp only [pcscnnOptVal, pcscnnTrajOptVal]; congr 2; ext p; exact pcscnnFeasible_iff_traj
  rw [heq₁, heq₂, pcsnnTrajOptVal_eq_pcscnnTrajOptVal_of_two_mul_le hcov hm]

/-- Per-sample `‖·‖₁` loss `u ↦ |u - y_j|` (`main.tex:661`). -/
def l1SampleLoss {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ → ℝ := fun j u ↦ |u - y j|

/-- Per-sample `‖·‖₂²` loss `u ↦ (u - y_j)^2` (`main.tex:661`). -/
def l2SqSampleLoss {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ → ℝ := fun j u ↦ (u - y j) ^ 2

/-- Convexity of `l1SampleLoss`. -/
theorem convexOn_l1SampleLoss {N : ℕ} (y : Fin N → ℝ) (j : Fin N) :
    ConvexOn ℝ Set.univ (l1SampleLoss y j) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only [l1SampleLoss, smul_eq_mul]
  have hs : a * u + b * v - y j = a * (u - y j) + b * (v - y j) := by linear_combination hab * y j
  exact (congrArg abs hs).trans_le ((abs_add_le _ _).trans_eq
    (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]))

/-- Convexity of `l2SqSampleLoss`. -/
theorem convexOn_l2SqSampleLoss {N : ℕ} (y : Fin N → ℝ) (j : Fin N) :
    ConvexOn ℝ Set.univ (l2SqSampleLoss y j) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only [l2SqSampleLoss, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hid : a * (u - y j) ^ 2 + (1 - a) * (v - y j) ^ 2 - (a * u + (1 - a) * v - y j) ^ 2 =
      a * (1 - a) * (u - v) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

/-- Proposition 4 specialized to `‖·‖₁` sample loss (`main.tex:661`). -/
theorem pcsnnOptVal_l1_eq_pcscnnOptVal_of_optimal {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) {Y : Fin N → Set ℝ} {y : Fin N → ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)}
    (hopt : IsPCSCNNOptimal X S Y (l1SampleLoss y) ν ω) (hm : activeConeCount ν ω ≤ m) :
    IsPCSNNOptimal m X Y (l1SampleLoss y) (scnnToSNNOfWidth ν ω hm) ∧
      pcsnnOptVal m X Y (l1SampleLoss y) = pcscnnOptVal X S Y (l1SampleLoss y) :=
  pcsnnOptVal_eq_pcscnnOptVal_of_optimal hcov hopt hm

/-- Proposition 4 specialized to `‖·‖₂²` sample loss (`main.tex:661`). -/
theorem pcsnnOptVal_l2Sq_eq_pcscnnOptVal_of_optimal {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) {Y : Fin N → Set ℝ} {y : Fin N → ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)}
    (hopt : IsPCSCNNOptimal X S Y (l2SqSampleLoss y) ν ω) (hm : activeConeCount ν ω ≤ m) :
    IsPCSNNOptimal m X Y (l2SqSampleLoss y) (scnnToSNNOfWidth ν ω hm) ∧
      pcsnnOptVal m X Y (l2SqSampleLoss y) = pcscnnOptVal X S Y (l2SqSampleLoss y) :=
  pcsnnOptVal_eq_pcscnnOptVal_of_optimal hcov hopt hm

/-- Group-norm regularized `PCSCNNT` objective (`main.tex:680`). -/
def regPcscnnObj {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ℓ : Fin N → ℝ → ℝ) (lam : ℝ)
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : ℝ :=
  pcscnnObj X S ℓ ν ω + lam * ∑ i : Fin P, (‖ν i‖ + ‖ω i‖)

/-- Weight-decay regularized physics-constrained `SNNT` objective (`main.tex:680`). -/
def regPcsnnObj {N d m : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (ℓ : Fin N → ℝ → ℝ)
    (lam : ℝ) (net : ShallowNetwork.Params d m) : ℝ :=
  pcsnnObj X ℓ net + (lam / 2) * ∑ r : Fin m, (‖net.dirs r‖ ^ 2 + (net.weights r) ^ 2)

/-- Optimal value of regularized trajectory `PCSCNNT` (`main.tex:680`). -/
def regPcscnnTrajOptVal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Ytraj : Set (Fin N → ℝ))
    (ℓ : Fin N → ℝ → ℝ) (lam : ℝ) : ℝ :=
  sInf ((fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
      regPcscnnObj X S ℓ lam p.1 p.2) '' {p | PCSCNNTrajFeasible X S Ytraj p.1 p.2})

/-- Optimal value of regularized trajectory physics-constrained `SNNT` (`main.tex:680`). -/
def regPcsnnTrajOptVal {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (Ytraj : Set (Fin N → ℝ)) (ℓ : Fin N → ℝ → ℝ) (lam : ℝ) : ℝ :=
  sInf ((regPcsnnObj X ℓ lam) '' {net : ShallowNetwork.Params d m | PCSNNTrajFeasible X Ytraj net})

/-- Global optimality predicate for regularized trajectory `PCSCNNT`. -/
def IsRegPCSCNNTrajOptimal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Ytraj : Set (Fin N → ℝ))
    (ℓ : Fin N → ℝ → ℝ) (lam : ℝ) (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : Prop :=
  PCSCNNTrajFeasible X S Ytraj ν ω ∧ ∀ ν' ω' : Fin P → EuclideanSpace ℝ (Fin d),
    PCSCNNTrajFeasible X S Ytraj ν' ω' → regPcscnnObj X S ℓ lam ν ω ≤ regPcscnnObj X S ℓ lam ν' ω'

/-- Global optimality predicate for regularized trajectory physics-constrained `SNNT`. -/
def IsRegPCSNNTrajOptimal {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (Ytraj : Set (Fin N → ℝ)) (ℓ : Fin N → ℝ → ℝ) (lam : ℝ)
    (net : ShallowNetwork.Params d m) : Prop :=
  PCSNNTrajFeasible X Ytraj net ∧ ∀ net' : ShallowNetwork.Params d m,
    PCSNNTrajFeasible X Ytraj net' → regPcsnnObj X ℓ lam net ≤ regPcsnnObj X ℓ lam net'

/-- Convexity of the regularized `PCSCNNT` objective when `0 ≤ lam` (`main.tex:680`). -/
theorem convexOn_regPcscnnObj {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {ℓ : Fin N → ℝ → ℝ}
    (hℓ : ∀ j : Fin N, ConvexOn ℝ Set.univ (ℓ j)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ
      (fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        regPcscnnObj X S ℓ lam p.1 p.2) := by
  have hreg : ConvexOn ℝ Set.univ
      (fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        ∑ i : Fin P, (‖p.1 i‖ + ‖p.2 i‖)) := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖a • p.1 i + b • q.1 i‖ + ‖a • p.2 i + b • q.2 i‖ ≤ _
    have h₁ : ‖a • p.1 i + b • q.1 i‖ ≤ a * ‖p.1 i‖ + b * ‖q.1 i‖ :=
      (norm_add_le _ _).trans_eq (by simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h₂ : ‖a • p.2 i + b • q.2 i‖ ≤ a * ‖p.2 i‖ + b * ‖q.2 i‖ :=
      (norm_add_le _ _).trans_eq (by simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith
  exact (convexOn_pcscnnObj X S hℓ).add (hreg.smul hlam)

/-- **Regularized PCSCNN Equivalence (`main.tex:680`)**. -/
theorem regPcsnnTrajOptVal_eq_regPcscnnTrajOptVal_of_optimal {N P d m : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hcov : CoversActivationPatterns X S) {Ytraj : Set (Fin N → ℝ)} {ℓ : Fin N → ℝ → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {ν ω : Fin P → EuclideanSpace ℝ (Fin d)}
    (hopt : IsRegPCSCNNTrajOptimal X S Ytraj ℓ lam ν ω) (hm : activeConeCount ν ω ≤ m) :
    IsRegPCSNNTrajOptimal m X Ytraj ℓ lam (scnnToSNNOfWidth ν ω hm) ∧
      regPcsnnTrajOptVal m X Ytraj ℓ lam = regPcscnnTrajOptVal X S Ytraj ℓ lam := by
  let netStar := scnnToSNNOfWidth ν ω hm
  have hpred := snnDatasetPredict_scnnToSNNOfWidth_eq hopt.1.1 hm
  have hobj : regPcsnnObj X ℓ lam netStar = regPcscnnObj X S ℓ lam ν ω := by
    rw [regPcsnnObj, regPcscnnObj, show pcsnnObj X ℓ netStar = pcscnnObj X S ℓ ν ω by
      rw [pcsnnObj, pcscnnObj, hpred], show (lam / 2) * ∑ r : Fin m,
        (‖netStar.dirs r‖ ^ 2 + (netStar.weights r) ^ 2) = lam * ((1 / 2 : ℝ) *
        ∑ r : Fin m, (‖netStar.dirs r‖ ^ 2 + (netStar.weights r) ^ 2)) by ring,
      weightDecay_scnnToSNNOfWidth_eq ν ω hm]
  have hfeas : PCSNNTrajFeasible X Ytraj netStar :=
    ⟨hasZeroBiases_scnnToSNNOfWidth ν ω hm, hpred ▸ hopt.1.2⟩
  have hsnn : IsRegPCSNNTrajOptimal m X Ytraj ℓ lam netStar :=
    ⟨hfeas, fun net' hf' ↦ by
      obtain ⟨ν', ω', hcone', _, hpred', hnorm'⟩ :=
        exists_scnn_of_coversNetActivations hf'.1 (hcov.coversNetActivations net')
      have hle : regPcscnnObj X S ℓ lam ν' ω' ≤ regPcsnnObj X ℓ lam net' := by
        rw [regPcscnnObj, regPcsnnObj, show pcscnnObj X S ℓ ν' ω' = pcsnnObj X ℓ net' by
          rw [pcscnnObj, pcsnnObj, hpred'], show (lam / 2) * ∑ r : Fin m,
            (‖net'.dirs r‖ ^ 2 + (net'.weights r) ^ 2) = lam * ((1 / 2 : ℝ) *
            ∑ r : Fin m, (‖net'.dirs r‖ ^ 2 + (net'.weights r) ^ 2)) by ring]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm' hlam)
      exact (hobj.trans_le (hopt.2 ν' ω' ⟨hcone', hpred'.symm ▸ hf'.2⟩)).trans hle⟩
  have hv₁ : regPcsnnTrajOptVal m X Ytraj ℓ lam = regPcsnnObj X ℓ lam netStar :=
    csInf_eq_of_isLeast ⟨netStar, hfeas, rfl⟩ fun _ ⟨net', hf', hEq⟩ ↦ hEq ▸ hsnn.2 net' hf'
  have hv₂ : regPcscnnTrajOptVal X S Ytraj ℓ lam = regPcscnnObj X S ℓ lam ν ω :=
    csInf_eq_of_isLeast ⟨(ν, ω), hopt.1, rfl⟩ fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hopt.2 p.1 p.2 hp
  exact ⟨hsnn, by rw [hv₁, hv₂, hobj]⟩

private lemma scnnRegWeight_affine {P d : ℕ} (ν₁ ω₁ ν₂ ω₂ : Fin P → EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (hab : a + b = 1) :
    scnnRegWeight (a • ν₁ + b • ν₂) (a • ω₁ + b • ω₂) =
      a • scnnRegWeight ν₁ ω₁ + b • scnnRegWeight ν₂ ω₂ := by
  ext idx; refine Fin.lastCases ?_ (fun k ↦ ?_) idx
  · simp only [scnnRegWeight_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp only [scnnRegWeight_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨⟨i, r⟩ | ⟨i, r⟩, rfl⟩ := (modFeatureIdxEquiv P d).surjective k
    · simp [scnnFeatureWeight_inl]
    · simp only [scnnFeatureWeight_inr, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add,
        WithLp.ofLp_smul, smul_eq_mul]; ring

/-- Physics-constrained `WDR1-SCNNT` feasible predicate (`main.tex:527–533, 658`). -/
def WDR1PCSCNNFeasible {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Y : Fin N → Set ℝ)
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (a : ℝ) (c : Fin N → ℝ) : Prop :=
  (∀ k : Fin (2 * (P * d) + 1), scnnRegWeight ν ω k ≤ a ∧ -scnnRegWeight ν ω k ≤ a) ∧
    (∀ j : Fin N, dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j ∧
      -dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
    PCSCNNFeasible X S Y ν ω

/-- Physics-constrained `WDR2-SCNNT` feasible predicate (`main.tex:537–543, 658`). -/
def WDR2PCSCNNFeasible {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (Y : Fin N → Set ℝ)
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (a : ℝ) (c : Fin N → ℝ) : Prop :=
  ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖ ^ 2 ≤ a ^ 2 ∧ 0 ≤ a ∧
    (∀ j : Fin N, dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j ∧
      -dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
    PCSCNNFeasible X S Y ν ω

/-- Joint convexity of the physics-constrained `WDR1-SCNNT` feasible set (`main.tex:658`). -/
theorem convex_wdr1PcscnnFeasibleSet {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (S : Fin P → EuclideanSpace ℝ (Fin d)) {Y : Fin N → Set ℝ}
    (hY : ∀ j : Fin N, Convex ℝ (Y j)) :
    Convex ℝ {q : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ×
        ℝ × (Fin N → ℝ) | WDR1PCSCNNFeasible X y S Y q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  rintro ⟨ν₁, ω₁, a₁, c₁⟩ ⟨hβ₁, hc₁, hpc₁⟩ ⟨ν₂, ω₂, a₂, c₂⟩ ⟨hβ₂, hc₂, hpc₂⟩ t₁ t₂ ht₁ ht₂ hsum
  change WDR1PCSCNNFeasible X y S Y (t₁ • ν₁ + t₂ • ν₂) (t₁ • ω₁ + t₂ • ω₂)
    (t₁ * a₁ + t₂ * a₂) (t₁ • c₁ + t₂ • c₂)
  have haff := scnnRegWeight_affine ν₁ ω₁ ν₂ ω₂ hsum
  refine ⟨fun k ↦ ?_, fun j ↦ ?_,
    convex_pcscnnFeasibleSet X S hY (x := (ν₁, ω₁)) hpc₁ (y := (ν₂, ω₂)) hpc₂ ht₁ ht₂ hsum⟩
  · rw [haff]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hβ₁ k).1, (hβ₂ k).1], by nlinarith [(hβ₁ k).2, (hβ₂ k).2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [haff, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact ⟨by nlinarith [(hc₁ j).1, (hc₂ j).1], by nlinarith [(hc₁ j).2, (hc₂ j).2]⟩

/-- Joint convexity of the physics-constrained `WDR2-SCNNT` feasible set (`main.tex:658`). -/
theorem convex_wdr2PcscnnFeasibleSet {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (S : Fin P → EuclideanSpace ℝ (Fin d)) {Y : Fin N → Set ℝ}
    (hY : ∀ j : Fin N, Convex ℝ (Y j)) :
    Convex ℝ {q : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ×
        ℝ × (Fin N → ℝ) | WDR2PCSCNNFeasible X y S Y q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  rintro ⟨ν₁, ω₁, a₁, c₁⟩ ⟨hn₁, ha₁, hc₁, hpc₁⟩ ⟨ν₂, ω₂, a₂, c₂⟩ ⟨hn₂, ha₂, hc₂, hpc₂⟩
    t₁ t₂ ht₁ ht₂ hsum
  change WDR2PCSCNNFeasible X y S Y (t₁ • ν₁ + t₂ • ν₂) (t₁ • ω₁ + t₂ • ω₂)
    (t₁ * a₁ + t₂ * a₂) (t₁ • c₁ + t₂ • c₂)
  have haff := scnnRegWeight_affine ν₁ ω₁ ν₂ ω₂ hsum
  have hle₁ : ‖WithLp.toLp 2 (scnnRegWeight ν₁ ω₁)‖ ≤ a₁ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (scnnRegWeight ν₁ ω₁))]
  have hle₂ : ‖WithLp.toLp 2 (scnnRegWeight ν₂ ω₂)‖ ≤ a₂ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (scnnRegWeight ν₂ ω₂))]
  have hnorm : ‖WithLp.toLp 2 (scnnRegWeight (t₁ • ν₁ + t₂ • ω₂ - t₂ • ω₂ + t₂ • ν₂)
      (t₁ • ω₁ + t₂ • ω₂))‖ ≤ t₁ * a₁ + t₂ * a₂ := by
    rw [show t₁ • ν₁ + t₂ • ω₂ - t₂ • ω₂ + t₂ • ν₂ = t₁ • ν₁ + t₂ • ν₂ by abel,
      haff, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht₁, abs_of_nonneg ht₂]
      exact add_le_add (mul_le_mul_of_nonneg_left hle₁ ht₁) (mul_le_mul_of_nonneg_left hle₂ ht₂))
  rw [show t₁ • ν₁ + t₂ • ω₂ - t₂ • ω₂ + t₂ • ν₂ = t₁ • ν₁ + t₂ • ν₂ by abel] at hnorm
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
    add_nonneg (mul_nonneg ht₁ ha₁) (mul_nonneg ht₂ ha₂), fun j ↦ ?_,
    convex_pcscnnFeasibleSet X S hY (x := (ν₁, ω₁)) hpc₁ (y := (ν₂, ω₂)) hpc₂ ht₁ ht₂ hsum⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [haff, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact ⟨by nlinarith [(hc₁ j).1, (hc₂ j).1], by nlinarith [(hc₁ j).2, (hc₂ j).2]⟩

/-- Concrete non-degenerate `N = 3, d = 2` witness jointly instantiating full arrangement coverage
`CoversActivationPatterns`, cone feasibility, `activeConeCount = 3`, all four physical constraint
families, global `PCSCNNT` optimality (`IsPCSCNNOptimal`, `IsPCSCNNTrajOptimal`), and exact
width-`3` zero-bias ReLU SNN recovery (`![2, 3, 4]`). -/
theorem exists_physicsConstrained_witness :
    ∃ (P : ℕ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (S ν ω : Fin P → EuclideanSpace ℝ (Fin 2))
      (hm : activeConeCount ν ω ≤ 3),
      CoversActivationPatterns X S ∧ scnnConeFeasible X S ν ω ∧ activeConeCount ν ω = 3 ∧
      scnnDatasetPredict X S ν ω = ![2, 3, 4] ∧
      scnnDatasetPredict X S ν ω ∈ boxPhysSet ![1, 1, 1] ![5, 5, 5] ∧
      scnnDatasetPredict X S ν ω ∈ rampPhysSet ![1, 1] ∧
      scnnDatasetPredict X S ν ω ∈
        linearHistoryPhysSet X (fun _ ↦ WithLp.toLp 2 ![1, 1]) (fun _ ↦ 1)
          ![0, 0, 0] ![20, 20, 20] ∧
      scnnDatasetPredict X S ν ω ∈ nonnegPhysSet 3 ∧
      IsPCSCNNOptimal X S (fun _ ↦ Set.Icc 1 5) (l2SqSampleLoss ![2, 3, 4]) ν ω ∧
      IsPCSNNOptimal 3 X (fun _ ↦ Set.Icc 1 5) (l2SqSampleLoss ![2, 3, 4])
        (scnnToSNNOfWidth ν ω hm) ∧
      snnDatasetPredict (scnnToSNNOfWidth ν ω hm) X = ![2, 3, 4] := by
  let X : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 2]]
  let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let s₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  obtain ⟨S, hcov, _, _⟩ := exists_full_activationArrangement X
  obtain ⟨i₀, hi₀⟩ := hcov s₀
  obtain ⟨i₁, hi₁⟩ := hcov s₁
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have h2 : actBit (X 2) s₀ = actBit (X 2) s₁ := by
      have hm := congr_fun (congr_fun (hi₀.symm.trans (h ▸ hi₁)) 2) 2
      simpa only [actDiag_apply_same] using hm
    norm_num [actBit_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, X, s₀, s₁] at h2
  let ν : Fin (activationPatternSet X).ncard → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = i₀ then s₀ else if i = i₁ then (3 : ℝ) • s₁ else 0
  let ω : Fin (activationPatternSet X).ncard → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = i₁ then s₁ else 0
  have hfeas : scnnConeFeasible X S ν ω := by
    rw [scnnConeFeasible_iff]; intro i; simp only [ν, ω]
    by_cases h0 : i = i₀
    · subst h0; simp only [↓reduceIte, hi₀₁, hi₀]
      exact ⟨self_mem_activationCone_actDiag X s₀, zero_mem_activationCone X _⟩
    · by_cases h1 : i = i₁
      · subst h1; simp only [h0, ↓reduceIte, hi₁]
        exact ⟨smul_mem_activationCone (by norm_num) (self_mem_activationCone_actDiag X s₁),
          self_mem_activationCone_actDiag X s₁⟩
      · simp [h0, h1]
  have hs₀ : s₀ ≠ 0 := fun h ↦ by
    have hc := congr_fun (congrArg WithLp.ofLp h) 0; norm_num [s₀] at hc
  have hs₁ : s₁ ≠ 0 := fun h ↦ by
    have hc := congr_fun (congrArg WithLp.ofLp h) 1; norm_num [s₁] at hc
  have hsuppν : activeSupport ν = {i₀, i₁} := by
    ext i; simp only [mem_activeSupport_iff, Finset.mem_insert, Finset.mem_singleton, ν]
    by_cases h0 : i = i₀
    · subst h0; simp [hs₀]
    · by_cases h1 : i = i₁
      · subst h1; simp [h0, hs₁]
      · simp [h0, h1]
  have hsuppω : activeSupport ω = {i₁} := by
    ext i; simp only [mem_activeSupport_iff, Finset.mem_singleton, ω]
    by_cases h1 : i = i₁ <;> simp [h1, hs₁]
  have hcnt : activeConeCount ν ω = 3 := by
    change (activeSupport ν).card + (activeSupport ω).card = 3
    rw [hsuppν, hsuppω, Finset.card_pair hi₀₁, Finset.card_singleton]
  have hm : activeConeCount ν ω ≤ 3 := hcnt.le
  have hpred : scnnDatasetPredict X S ν ω = ![2, 3, 4] := by
    ext j; rw [scnnDatasetPredict_apply, scnnPredict_def]
    rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [ν, ω, hi.1, hi.2]]
    rw [Finset.sum_pair hi₀₁]
    have hb₀ : actBit (X j) (S i₀) = actBit (X j) s₀ := by
      simpa [actDiag_apply_same] using congr_fun (congr_fun hi₀ j) j
    have hb₁ : actBit (X j) (S i₁) = actBit (X j) s₁ := by
      simpa [actDiag_apply_same] using congr_fun (congr_fun hi₁ j) j
    rw [hb₀, hb₁, show ν i₀ - ω i₀ = s₀ by simp [ν, ω, hi₀₁],
      show ν i₁ - ω i₁ = (2 : ℝ) • s₁ by simp [ν, ω, hi₀₁.symm]; module]
    fin_cases j <;>
    · simp only [actBit_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, X, s₀, s₁, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hbox : scnnDatasetPredict X S ν ω ∈ boxPhysSet ![1, 1, 1] ![5, 5, 5] := by
    rw [hpred]; intro j; fin_cases j <;> norm_num
  have hopt : IsPCSCNNOptimal X S (fun _ ↦ Set.Icc 1 5) (l2SqSampleLoss ![2, 3, 4]) ν ω := by
    refine ⟨⟨hfeas, fun j ↦ by rw [hpred]; fin_cases j <;> norm_num⟩, fun ν' ω' _ ↦ ?_⟩
    have hzero : pcscnnObj X S (l2SqSampleLoss ![2, 3, 4]) ν ω = 0 := by
      rw [pcscnnObj]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := congr_fun hpred j; rw [scnnDatasetPredict_apply] at hj
      simp [l2SqSampleLoss, hj]
    rw [hzero]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine ⟨_, X, S, ν, ω, hm, hcov, hfeas, hcnt, hpred, hbox, ?_, ?_, ?_, hopt,
    (pcsnnOptVal_eq_pcscnnOptVal_of_optimal hcov hopt hm).1,
    (snnDatasetPredict_scnnToSNNOfWidth_eq hfeas hm).trans hpred⟩
  · rw [hpred]; intro j; fin_cases j <;> norm_num
  · rw [hpred]; intro j; fin_cases j <;>
    · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, X]
      rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
      norm_num [Finset.sum_filter, Fin.le_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [hpred]; intro j; fin_cases j <;> norm_num

end Proposition4AndExtensions

end

end Papers.arxiv_2407_16800
