module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniela Lupu and Ion Necoara, "Exact representation and efficient approximations of linear model
predictive control laws via HardTanh type deep neural networks", arXiv:2401.05076 (v1),
https://arxiv.org/abs/2401.05076 (Systems and Control Letters, 2024). Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2401_05076.MinMaxLattice

/-!
# Feed-Forward HardTanh Deep Neural Networks (`HTNN`), Composition, and Parallel Connection

This module formalizes feed-forward HardTanh deep neural networks (`HardTanhLayer`,
`HardTanhNetwork`), their size parameters (depth $\zeta$, hidden neuron count $r$, maximum hidden
width $w$), Lemma 2 (every `HTNN` represents a min-max affine function), Lemma 4 (serial
composition `\label{lm:2nn}`), and Lemma 5 (parallel connection `\label{lm:l-nn}`) from Section 3
of Lupu and Necoara, *Exact representation and efficient approximations of linear model predictive
control laws via HardTanh type deep neural networks* (`arXiv:2401.05076v1`).

## Main declarations

- `Papers.arxiv_2401_05076.HardTanhLayer`, `Papers.arxiv_2401_05076.HardTanhLayer.eval`,
  `Papers.arxiv_2401_05076.HardTanhLayer.compAffine`.
- `Papers.arxiv_2401_05076.HardTanhNetwork`, `Papers.arxiv_2401_05076.HardTanhNetwork.eval`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.numLayers`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.numHiddenNeurons`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.maxWidth`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.maxWidth_le_numHiddenNeurons`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.continuous_eval`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.exists_bound_of_two_le_numLayers`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.isMinMaxAffineOn_eval`.
- `Papers.arxiv_2401_05076.HardTanhNetwork.compose`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.compose_eval`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.compose_numLayers`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.compose_numHiddenNeurons`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.compose_maxWidth`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.exists_compose`.
- `Papers.arxiv_2401_05076.HardTanhNetwork.exists_parallel`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.exists_parallel_of_isCompact`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.not_exists_parallel_eq_width_and_neurons`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.not_exists_global_parallel_unbounded`.

## Source correspondence

Corresponds to `main_rev1.tex` (`arXiv:2401.05076v1`):

- Section 3, Eq. (11) (lines 384–413):
  `Papers.arxiv_2401_05076.HardTanhLayer`, `Papers.arxiv_2401_05076.HardTanhNetwork`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.eval`.
- Section 3, Lemma 2 (unlabeled, lines 430–440):
  `Papers.arxiv_2401_05076.HardTanhNetwork.isMinMaxAffineOn_eval`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.isMinMaxAffineOn_hardTanh_eval`.
- Section 3, Lemma 4 (lines 493–495):
  `Papers.arxiv_2401_05076.HardTanhNetwork.compose`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.exists_compose`.
- Section 3, Lemma 5 (lines 496–507):
  `Papers.arxiv_2401_05076.HardTanhNetwork.exists_parallel`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.exists_parallel_of_isCompact`, with discrepancy witnesses
  `Papers.arxiv_2401_05076.HardTanhNetwork.not_exists_parallel_eq_width_and_neurons` and
  `Papers.arxiv_2401_05076.HardTanhNetwork.not_exists_global_parallel_unbounded`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2401_05076

/-! ### 1. Feed-forward HardTanh layers and networks (`HTNN`) -/

section HardTanhNetwork

/-- A single hidden HardTanh layer from `Fin inDim → ℝ` to `Fin outDim → ℝ`:
`x ↦ vecHardTanh lo hi (weight *ᵥ x + bias)` with `lo i ≤ hi i` for every neuron `i`. -/
@[ext]
structure HardTanhLayer (inDim outDim : ℕ) where
  /-- Layer weight matrix $W^{[k]} \in \mathbb{R}^{\mathrm{outDim} \times \mathrm{inDim}}$. -/
  weight : Matrix (Fin outDim) (Fin inDim) ℝ
  /-- Layer bias vector $b^{[k]} \in \mathbb{R}^{\mathrm{outDim}}$. -/
  bias : Fin outDim → ℝ
  /-- Per-neuron HardTanh lower clamping thresholds $\underline{\gamma}$. -/
  lo : Fin outDim → ℝ
  /-- Per-neuron HardTanh upper clamping thresholds $\overline{\gamma}$. -/
  hi : Fin outDim → ℝ
  /-- Well-formedness of clamping intervals: $\underline{\gamma}_i \le \overline{\gamma}_i$. -/
  lo_le_hi : ∀ i, lo i ≤ hi i

namespace HardTanhLayer

/-- Forward evaluation of a single HardTanh hidden layer. -/
def eval {inDim outDim : ℕ} (L : HardTanhLayer inDim outDim) (x : Fin inDim → ℝ) :
    Fin outDim → ℝ :=
  vecHardTanh L.lo L.hi (L.weight *ᵥ x + L.bias)

/-- Definitional formula for `HardTanhLayer.eval`. -/
theorem eval_def {inDim outDim : ℕ} (L : HardTanhLayer inDim outDim) (x : Fin inDim → ℝ) :
    L.eval x = vecHardTanh L.lo L.hi (L.weight *ᵥ x + L.bias) := rfl

/-- Coordinatewise evaluation of `HardTanhLayer.eval`. -/
@[simp, grind =]
theorem eval_apply {inDim outDim : ℕ} (L : HardTanhLayer inDim outDim)
    (x : Fin inDim → ℝ) (i : Fin outDim) :
    L.eval x i = hardTanh (L.lo i) (L.hi i) ((L.weight *ᵥ x) i + L.bias i) := rfl

/-- Continuity of a single HardTanh hidden layer. -/
theorem continuous_eval {inDim outDim : ℕ} (L : HardTanhLayer inDim outDim) :
    Continuous L.eval := by
  refine continuous_pi fun i ↦ (continuous_hardTanh (L.lo i) (L.hi i)).comp ?_
  change Continuous fun a : Fin inDim → ℝ ↦ (∑ j : Fin inDim, L.weight i j * a j) + L.bias i
  exact (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).add continuous_const

/-- Every coordinate of `L.eval` lies in `[L.lo i, L.hi i]`. -/
theorem eval_mem_Icc {inDim outDim : ℕ} (L : HardTanhLayer inDim outDim)
    (x : Fin inDim → ℝ) (i : Fin outDim) :
    L.eval x i ∈ Icc (L.lo i) (L.hi i) :=
  hardTanh_mem_Icc (L.lo_le_hi i) _

/-- Pre-composing a HardTanh layer with an affine transformation `x ↦ A *ᵥ x + v` absorbs the
affine map directly into the layer weights and bias without adding any neurons or layers. -/
def compAffine {d inDim outDim : ℕ} (L : HardTanhLayer inDim outDim)
    (A : Matrix (Fin inDim) (Fin d) ℝ) (v : Fin inDim → ℝ) : HardTanhLayer d outDim where
  weight := L.weight * A
  bias := L.weight *ᵥ v + L.bias
  lo := L.lo
  hi := L.hi
  lo_le_hi := L.lo_le_hi

/-- Exact evaluation identity for `HardTanhLayer.compAffine`. -/
@[simp, grind =]
theorem compAffine_eval {d inDim outDim : ℕ} (L : HardTanhLayer inDim outDim)
    (A : Matrix (Fin inDim) (Fin d) ℝ) (v : Fin inDim → ℝ) (x : Fin d → ℝ) :
    (L.compAffine A v).eval x = L.eval (A *ᵥ x + v) := by
  funext i
  simp only [compAffine, eval_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
  rw [add_assoc]

end HardTanhLayer

/-- A feed-forward HardTanh deep neural network (`HTNN`) from `Fin inDim → ℝ` to `Fin outDim → ℝ`
with hidden HardTanh layers and a final affine output layer. Its depth is the number of hidden
layers plus one ($\zeta = \mathrm{numHidden} + 1$), its hidden neuron count is $r = \sum_k w_k$,
and its maximum hidden width is $w = \max_k w_k$ (with $w = 0$ when there are no hidden layers). -/
inductive HardTanhNetwork : ℕ → ℕ → Type
  /-- A single-layer ($\zeta = 1$, zero hidden layers) affine network `x ↦ W *ᵥ x + b`. -/
  | affine {inDim outDim : ℕ}
      (weight : Matrix (Fin outDim) (Fin inDim) ℝ)
      (bias : Fin outDim → ℝ) :
      HardTanhNetwork inDim outDim
  /-- Prepending a hidden HardTanh layer `L : HardTanhLayer inDim midDim` before a downstream
  network `tail : HardTanhNetwork midDim outDim`. -/
  | cons {inDim midDim outDim : ℕ}
      (layer : HardTanhLayer inDim midDim)
      (tail : HardTanhNetwork midDim outDim) :
      HardTanhNetwork inDim outDim

namespace HardTanhNetwork

/-- Forward evaluation of a `HardTanhNetwork`. -/
def eval : {inDim outDim : ℕ} → HardTanhNetwork inDim outDim →
    (Fin inDim → ℝ) → (Fin outDim → ℝ)
  | _, _, .affine W b, x => W *ᵥ x + b
  | _, _, .cons L tail, x => tail.eval (L.eval x)

/-- Evaluation of a single-layer affine `HardTanhNetwork`. -/
@[simp, grind =]
theorem eval_affine {inDim outDim : ℕ} (W : Matrix (Fin outDim) (Fin inDim) ℝ)
    (b : Fin outDim → ℝ) (x : Fin inDim → ℝ) :
    (HardTanhNetwork.affine W b).eval x = W *ᵥ x + b := rfl

/-- Evaluation of a `HardTanhNetwork` constructed with a leading hidden layer. -/
@[simp, grind =]
theorem eval_cons {inDim midDim outDim : ℕ} (L : HardTanhLayer inDim midDim)
    (tail : HardTanhNetwork midDim outDim) (x : Fin inDim → ℝ) :
    (HardTanhNetwork.cons L tail).eval x = tail.eval (L.eval x) := rfl

/-- Total number of layers $\zeta \ge 1$ of a `HardTanhNetwork`. -/
def numLayers : {inDim outDim : ℕ} → HardTanhNetwork inDim outDim → ℕ
  | _, _, .affine _ _ => 1
  | _, _, .cons _ tail => tail.numLayers + 1

/-- A single-layer affine `HardTanhNetwork` has layer count `1`. -/
@[simp, grind =]
theorem numLayers_affine {inDim outDim : ℕ} (W : Matrix (Fin outDim) (Fin inDim) ℝ)
    (b : Fin outDim → ℝ) :
    (HardTanhNetwork.affine W b).numLayers = 1 := rfl

/-- Prepending a hidden layer increments `numLayers` by `1`. -/
@[simp, grind =]
theorem numLayers_cons {inDim midDim outDim : ℕ} (L : HardTanhLayer inDim midDim)
    (tail : HardTanhNetwork midDim outDim) :
    (HardTanhNetwork.cons L tail).numLayers = tail.numLayers + 1 := rfl

/-- Every `HardTanhNetwork` has at least one layer ($\zeta \ge 1$). -/
theorem one_le_numLayers {inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim) :
    1 ≤ net.numLayers := by
  cases net with
  | affine _ _ => exact le_rfl
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Number of hidden HardTanh neurons $r$ across all hidden layers of a `HardTanhNetwork`. -/
def numHiddenNeurons : {inDim outDim : ℕ} → HardTanhNetwork inDim outDim → ℕ
  | _, _, .affine _ _ => 0
  | _, _, .cons (midDim := midDim) _ tail => midDim + tail.numHiddenNeurons

/-- A single-layer affine `HardTanhNetwork` has `0` hidden neurons. -/
@[simp, grind =]
theorem numHiddenNeurons_affine {inDim outDim : ℕ} (W : Matrix (Fin outDim) (Fin inDim) ℝ)
    (b : Fin outDim → ℝ) :
    (HardTanhNetwork.affine W b).numHiddenNeurons = 0 := rfl

/-- Prepending a hidden layer of width `midDim` adds `midDim` to `numHiddenNeurons`. -/
@[simp, grind =]
theorem numHiddenNeurons_cons {inDim midDim outDim : ℕ} (L : HardTanhLayer inDim midDim)
    (tail : HardTanhNetwork midDim outDim) :
    (HardTanhNetwork.cons L tail).numHiddenNeurons = midDim + tail.numHiddenNeurons := rfl

/-- Maximum hidden layer width $w$ of a `HardTanhNetwork` ($w = 0$ if there are no hidden layers).
-/
def maxWidth : {inDim outDim : ℕ} → HardTanhNetwork inDim outDim → ℕ
  | _, _, .affine _ _ => 0
  | _, _, .cons (midDim := midDim) _ tail => max midDim tail.maxWidth

/-- A single-layer affine `HardTanhNetwork` has maximum hidden width `0`. -/
@[simp, grind =]
theorem maxWidth_affine {inDim outDim : ℕ} (W : Matrix (Fin outDim) (Fin inDim) ℝ)
    (b : Fin outDim → ℝ) :
    (HardTanhNetwork.affine W b).maxWidth = 0 := rfl

/-- Prepending a hidden layer of width `midDim` updates `maxWidth` to `max midDim tail.maxWidth`. -/
@[simp, grind =]
theorem maxWidth_cons {inDim midDim outDim : ℕ} (L : HardTanhLayer inDim midDim)
    (tail : HardTanhNetwork midDim outDim) :
    (HardTanhNetwork.maxWidth (HardTanhNetwork.cons L tail)) = max midDim tail.maxWidth := rfl

/-- The maximum hidden layer width of a `HardTanhNetwork` never exceeds its total hidden neuron
count. -/
theorem maxWidth_le_numHiddenNeurons {inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim) :
    net.maxWidth ≤ net.numHiddenNeurons := by
  induction net with
  | affine _ _ => exact le_rfl
  | cons _ _ ih =>
    simp only [maxWidth_cons, numHiddenNeurons_cons]
    omega

/-- Continuity of `HardTanhNetwork.eval`. -/
theorem continuous_eval {inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim) :
    Continuous net.eval := by
  induction net with
  | @affine d _ W b =>
    refine continuous_pi fun i ↦ ?_
    change Continuous fun a : Fin d → ℝ ↦ (∑ j : Fin d, W i j * a j) + b i
    exact (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)).add continuous_const
  | cons L _ ih => exact ih.comp L.continuous_eval

/-- Every `HardTanhNetwork` with at least two layers is globally bounded on `Fin inDim → ℝ`, since
its first hidden layer maps into a compact box and the remaining network is continuous. -/
theorem exists_bound_of_two_le_numLayers {inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim)
    (h : 2 ≤ net.numLayers) :
    ∃ B : ℝ, ∀ (x : Fin inDim → ℝ) (i : Fin outDim), |net.eval x i| ≤ B := by
  cases net with
  | affine _ _ =>
    simp only [numLayers_affine] at h
    omega
  | @cons _ midDim _ L tail =>
    let K : Set (Fin midDim → ℝ) := Set.pi Set.univ fun j ↦ Icc (L.lo j) (L.hi j)
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hKne : K.Nonempty := ⟨fun j ↦ L.lo j, fun j _ ↦ ⟨le_rfl, L.lo_le_hi j⟩⟩
    have hcoord : ∀ i : Fin outDim, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ y ∈ K, |tail.eval y i| ≤ Bi := fun i ↦ by
      have hcont : Continuous fun y : Fin midDim → ℝ ↦ |tail.eval y i| :=
        ((continuous_apply i).comp tail.continuous_eval).abs
      obtain ⟨y₀, _, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
      exact ⟨|tail.eval y₀ i|, abs_nonneg _, fun y hy ↦ hmax hy⟩
    choose Bi hBi_nn hBi_le using hcoord
    refine ⟨∑ i : Fin outDim, Bi i, fun x i ↦ ?_⟩
    have hLmem : L.eval x ∈ K := fun j _ ↦ L.eval_mem_Icc x j
    exact (hBi_le i (L.eval x) hLmem).trans
      (Finset.single_le_sum (f := Bi) (fun j _ ↦ hBi_nn j) (Finset.mem_univ i))

/-- Every HardTanh feed-forward neural network represents a coordinatewise min-max affine function
on `Set.univ ⊆ ℝ^{inDim}` (and hence on any subset of `ℝ^{inDim}`). -/
theorem isMinMaxAffineOn_eval {inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim)
    (i : Fin outDim) :
    IsMinMaxAffineOn Set.univ (fun x ↦ net.eval x i) := by
  induction net with
  | affine W b =>
    simpa [eval_affine, Matrix.mulVec] using
      isMinMaxAffineOn_affine Set.univ (W i) (b i)
  | cons L tail ih =>
    have hL : ∀ j, IsMinMaxAffineOn Set.univ (fun x ↦ L.eval x j) := fun j ↦ by
      have haff : IsMinMaxAffineOn Set.univ (fun x ↦ (L.weight *ᵥ x) j + L.bias j) := by
        simpa [Matrix.mulVec] using
          isMinMaxAffineOn_affine Set.univ (L.weight j) (L.bias j)
      exact haff.hardTanh (L.lo j) (L.hi j)
    exact (ih i).comp hL

/-- Post-composing a `HardTanhNetwork` with a final output HardTanh activation still yields a
coordinatewise min-max affine function. -/
theorem isMinMaxAffineOn_hardTanh_eval {inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim)
    (lo hi : Fin outDim → ℝ) (i : Fin outDim) :
    IsMinMaxAffineOn Set.univ (fun x ↦ vecHardTanh lo hi (net.eval x) i) :=
  (net.isMinMaxAffineOn_eval i).hardTanh (lo i) (hi i)

/-! ### 2. Serial composition of HardTanh neural networks -/

/-- Pre-composing a `HardTanhNetwork` with an affine map `x ↦ A *ᵥ x + v` absorbs the affine map
into the first layer without changing `numLayers`, `numHiddenNeurons`, or `maxWidth`. -/
def preCompAffine : {d inDim outDim : ℕ} → HardTanhNetwork inDim outDim →
    Matrix (Fin inDim) (Fin d) ℝ → (Fin inDim → ℝ) → HardTanhNetwork d outDim
  | _, _, _, .affine W b, A, v => .affine (W * A) (W *ᵥ v + b)
  | _, _, _, .cons L tail, A, v => .cons (L.compAffine A v) tail

/-- Evaluation identity for `HardTanhNetwork.preCompAffine`. -/
@[simp, grind =]
theorem preCompAffine_eval {d inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim)
    (A : Matrix (Fin inDim) (Fin d) ℝ) (v : Fin inDim → ℝ) (x : Fin d → ℝ) :
    (net.preCompAffine A v).eval x = net.eval (A *ᵥ x + v) := by
  cases net with
  | affine W b =>
    funext i
    simp only [preCompAffine, eval_affine, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
    rw [add_assoc]
  | cons L tail =>
    simp [preCompAffine]

/-- `HardTanhNetwork.preCompAffine` preserves the number of layers. -/
@[simp, grind =]
theorem preCompAffine_numLayers {d inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim)
    (A : Matrix (Fin inDim) (Fin d) ℝ) (v : Fin inDim → ℝ) :
    (net.preCompAffine A v).numLayers = net.numLayers := by
  cases net <;> rfl

/-- `HardTanhNetwork.preCompAffine` preserves the hidden neuron count. -/
@[simp, grind =]
theorem preCompAffine_numHiddenNeurons {d inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim)
    (A : Matrix (Fin inDim) (Fin d) ℝ) (v : Fin inDim → ℝ) :
    (net.preCompAffine A v).numHiddenNeurons = net.numHiddenNeurons := by
  cases net <;> rfl

/-- `HardTanhNetwork.preCompAffine` preserves the maximum hidden width. -/
@[simp, grind =]
theorem preCompAffine_maxWidth {d inDim outDim : ℕ} (net : HardTanhNetwork inDim outDim)
    (A : Matrix (Fin inDim) (Fin d) ℝ) (v : Fin inDim → ℝ) :
    (net.preCompAffine A v).maxWidth = net.maxWidth := by
  cases net <;> rfl

/-- Serial composition `f₁.compose f₂` representing `x ↦ f₁.eval (f₂.eval x)` by absorbing the
output affine layer of `f₂` into the first layer of `f₁`. -/
def compose {inDim midDim outDim : ℕ} (f₁ : HardTanhNetwork midDim outDim) :
    HardTanhNetwork inDim midDim → HardTanhNetwork inDim outDim
  | .affine W b => f₁.preCompAffine W b
  | .cons L tail => .cons L (f₁.compose tail)

/-- Exact functional composition identity `(f₁.compose f₂).eval x = f₁.eval (f₂.eval x)`. -/
@[simp, grind =]
theorem compose_eval {inDim midDim outDim : ℕ}
    (f₁ : HardTanhNetwork midDim outDim) (f₂ : HardTanhNetwork inDim midDim) (x : Fin inDim → ℝ) :
    (f₁.compose f₂).eval x = f₁.eval (f₂.eval x) := by
  induction f₂ with
  | affine W b => simp [compose]
  | cons L tail ih => simp [compose, ih]

/-- Exact layer count for serial composition: `ζ(f₁ ∘ f₂) = ζ(f₁) + ζ(f₂) - 1`. -/
theorem compose_numLayers {inDim midDim outDim : ℕ}
    (f₁ : HardTanhNetwork midDim outDim) (f₂ : HardTanhNetwork inDim midDim) :
    (f₁.compose f₂).numLayers = f₁.numLayers + f₂.numLayers - 1 := by
  induction f₂ with
  | affine W b =>
    simp only [compose, preCompAffine_numLayers, numLayers_affine]
    omega
  | cons L tail ih =>
    simp only [compose, numLayers_cons, ih]
    have h1 := f₁.one_le_numLayers
    have h2 := tail.one_le_numLayers
    omega

/-- Exact hidden neuron count for serial composition: `r(f₁ ∘ f₂) = r(f₁) + r(f₂)`. -/
theorem compose_numHiddenNeurons {inDim midDim outDim : ℕ}
    (f₁ : HardTanhNetwork midDim outDim) (f₂ : HardTanhNetwork inDim midDim) :
    (f₁.compose f₂).numHiddenNeurons = f₁.numHiddenNeurons + f₂.numHiddenNeurons := by
  induction f₂ with
  | affine W b => simp [compose]
  | cons L tail ih =>
    simp only [compose, numHiddenNeurons_cons, ih]
    omega

/-- Exact maximum hidden width for serial composition:
`w(f₁ ∘ f₂) = max (w(f₁)) (w(f₂))`. -/
theorem compose_maxWidth {inDim midDim outDim : ℕ}
    (f₁ : HardTanhNetwork midDim outDim) (f₂ : HardTanhNetwork inDim midDim) :
    (f₁.compose f₂).maxWidth = max f₁.maxWidth f₂.maxWidth := by
  induction f₂ with
  | affine W b => simp [compose]
  | cons L tail ih =>
    simp only [compose, maxWidth_cons, ih]
    omega

/-- For any two HardTanh feed-forward networks `f₁` and `f₂` of compatible dimensions, there exists
a HardTanh feed-forward network `f` computing `f₁ ∘ f₂` with layer count `ζ₁ + ζ₂ - 1`, hidden
neuron count `r₁ + r₂`, and maximum hidden width `max w₁ w₂`. -/
theorem exists_compose {inDim midDim outDim : ℕ}
    (f₁ : HardTanhNetwork midDim outDim) (f₂ : HardTanhNetwork inDim midDim) :
    ∃ f : HardTanhNetwork inDim outDim,
      (∀ x, f.eval x = f₁.eval (f₂.eval x)) ∧
      f.numLayers = f₁.numLayers + f₂.numLayers - 1 ∧
      f.numHiddenNeurons = f₁.numHiddenNeurons + f₂.numHiddenNeurons ∧
      f.maxWidth = max f₁.maxWidth f₂.maxWidth :=
  ⟨f₁.compose f₂, fun x ↦ f₁.compose_eval f₂ x, f₁.compose_numLayers f₂,
    f₁.compose_numHiddenNeurons f₂, f₁.compose_maxWidth f₂⟩

/-! ### 3. Depth padding and parallel connection of HardTanh networks -/

private def splitIdentityStep (d : ℕ) (M : ℝ) (hM : 0 ≤ M) : HardTanhNetwork d d :=
  let L : HardTanhLayer d (2 * d) :=
    { weight := Matrix.of fun idx j ↦
        if idx.val < d then (if idx.val = j.val then 1 else 0)
        else (if idx.val - d = j.val then -1 else 0)
      bias := 0
      lo := fun _ ↦ 0
      hi := fun _ ↦ M
      lo_le_hi := fun _ ↦ hM }
  let Wout : Matrix (Fin d) (Fin (2 * d)) ℝ := Matrix.of fun i idx ↦
    if idx.val = i.val then 1
    else if idx.val = d + i.val then -1
    else 0
  .cons L (.affine Wout 0)

private theorem splitIdentityStep_eval {d : ℕ} {M : ℝ} (hM : 0 ≤ M) {z : Fin d → ℝ}
    (hz : ∀ i, |z i| ≤ M) :
    (splitIdentityStep d M hM).eval z = z := by
  funext i
  simp only [splitIdentityStep, eval_cons, eval_affine, Pi.add_apply, Pi.zero_apply, add_zero]
  change (∑ idx : Fin (2 * d),
      (if idx.val = i.val then (1 : ℝ) else if idx.val = d + i.val then -1 else 0) *
        hardTanh 0 M ((∑ j : Fin d,
          (if idx.val < d then (if idx.val = j.val then (1 : ℝ) else 0)
           else (if idx.val - d = j.val then -1 else 0)) * z j) + 0)) = z i
  let idx₁ : Fin (2 * d) := ⟨i.val, by omega⟩
  let idx₂ : Fin (2 * d) := ⟨d + i.val, by omega⟩
  have h12 : idx₁ ≠ idx₂ := by
    intro h; have := congrArg Fin.val h; dsimp [idx₁, idx₂] at this; omega
  have hsum :
      (∑ idx : Fin (2 * d),
        (if idx.val = i.val then (1 : ℝ) else if idx.val = d + i.val then -1 else 0) *
          hardTanh 0 M ((∑ j : Fin d,
            (if idx.val < d then (if idx.val = j.val then (1 : ℝ) else 0)
             else (if idx.val - d = j.val then -1 else 0)) * z j) + 0)) =
        hardTanh 0 M (z i) - hardTanh 0 M (-z i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx₁)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ idx₂⟩)]
    have hrest :
        ∑ idx ∈ (Finset.univ.erase idx₁).erase idx₂,
          (if idx.val = i.val then (1 : ℝ) else if idx.val = d + i.val then -1 else 0) *
            hardTanh 0 M ((∑ j : Fin d,
              (if idx.val < d then (if idx.val = j.val then (1 : ℝ) else 0)
               else (if idx.val - d = j.val then -1 else 0)) * z j) + 0) = 0 := by
      refine Finset.sum_eq_zero fun idx hidx ↦ ?_
      have hne2 : idx ≠ idx₂ := (Finset.mem_erase.mp hidx).1
      have hne1 : idx ≠ idx₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
      have hv1 : idx.val ≠ i.val := fun h ↦ hne1 (Fin.ext h)
      have hv2 : idx.val ≠ d + i.val := fun h ↦ hne2 (Fin.ext h)
      simp [hv1, hv2]
    rw [hrest, add_zero]
    have ht1 : (∑ j : Fin d,
        (if idx₁.val < d then (if idx₁.val = j.val then (1 : ℝ) else 0)
         else (if idx₁.val - d = j.val then -1 else 0)) * z j) = z i := by
      have hlt : idx₁.val < d := i.isLt
      simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [idx₁]
      · intro j _ hji
        have : idx₁.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have ht2 : (∑ j : Fin d,
        (if idx₂.val < d then (if idx₂.val = j.val then (1 : ℝ) else 0)
         else (if idx₂.val - d = j.val then -1 else 0)) * z j) = -z i := by
      have hnotlt : ¬ idx₂.val < d := by dsimp [idx₂]; omega
      simp only [hnotlt, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · have hsub : idx₂.val - d = i.val := by dsimp [idx₂]; omega
        simp [hsub]
      · intro j _ hji
        have : idx₂.val - d ≠ j.val := by
          dsimp [idx₂]; intro h; exact hji (Fin.ext (by omega))
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1eq : idx₁.val = i.val := rfl
    have h2ne : d + i.val ≠ i.val := by omega
    have h2eq : idx₂.val = d + i.val := rfl
    rw [ht1, ht2, h1eq, h2eq]
    simp only [h2ne, ↓reduceIte, add_zero, one_mul, neg_one_mul]
    ring
  rw [hsum]
  have hzi := abs_le.mp (hz i)
  rcases le_total 0 (z i) with hpos | hneg
  · rw [hardTanh_of_mem ⟨hpos, hzi.2⟩, hardTanh_of_le hM (by linarith)]
    ring
  · rw [hardTanh_of_le hM hneg, hardTanh_of_mem ⟨by linarith, by linarith⟩]
    ring

private def padDepth {inDim outDim : ℕ} (M : ℝ) (hM : 0 ≤ M) :
    ℕ → HardTanhNetwork inDim outDim → HardTanhNetwork inDim outDim
  | 0, net => net
  | k + 1, net => (splitIdentityStep outDim M hM).compose (padDepth M hM k net)

private theorem padDepth_eval {inDim outDim : ℕ} {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (net : HardTanhNetwork inDim outDim) {x : Fin inDim → ℝ}
    (hx : ∀ i, |net.eval x i| ≤ M) :
    (padDepth M hM k net).eval x = net.eval x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [padDepth, compose_eval, ih]
    exact splitIdentityStep_eval hM hx

private theorem padDepth_numLayers {inDim outDim : ℕ} {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (net : HardTanhNetwork inDim outDim) :
    (padDepth M hM k net).numLayers = net.numLayers + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [padDepth, compose_numLayers, splitIdentityStep, numLayers_cons, numLayers_affine, ih]
    omega

private theorem padDepth_numHiddenNeurons {inDim outDim : ℕ} {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (net : HardTanhNetwork inDim outDim) :
    (padDepth M hM k net).numHiddenNeurons = net.numHiddenNeurons + 2 * outDim * k := by
  induction k with
  | zero => simp [padDepth]
  | succ k ih =>
    simp only [padDepth, compose_numHiddenNeurons, splitIdentityStep, numHiddenNeurons_cons,
      numHiddenNeurons_affine, add_zero, ih]
    ring

private theorem padDepth_maxWidth_le {inDim outDim : ℕ} {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (net : HardTanhNetwork inDim outDim) :
    (padDepth M hM k net).maxWidth ≤ max net.maxWidth (2 * outDim) := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    simp only [padDepth, compose_maxWidth, splitIdentityStep, maxWidth_cons, maxWidth_affine,
      Nat.max_eq_left (Nat.zero_le _)]
    exact max_le (le_max_right _ _) ih

private def concatVec {n₁ n₂ : ℕ} (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) : Fin (n₁ + n₂) → ℝ :=
  fun i ↦ if hi : i.val < n₁ then v₁ ⟨i.val, hi⟩ else v₂ ⟨i.val - n₁, by omega⟩

private theorem concatVec_left {n₁ n₂ : ℕ} (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) (i : Fin n₁) :
    concatVec v₁ v₂ ⟨i.val, by omega⟩ = v₁ i := by
  simp [concatVec, i.isLt]

private theorem concatVec_right {n₁ n₂ : ℕ} (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) (j : Fin n₂) :
    concatVec v₁ v₂ ⟨n₁ + j.val, by omega⟩ = v₂ j := by
  have hnot : ¬ (n₁ + j.val < n₁) := by omega
  have hsub : n₁ + j.val - n₁ = j.val := by omega
  simp [concatVec, hnot, hsub]

private def blockDiagMatrix {in₁ out₁ in₂ out₂ : ℕ}
    (W₁ : Matrix (Fin out₁) (Fin in₁) ℝ) (W₂ : Matrix (Fin out₂) (Fin in₂) ℝ) :
    Matrix (Fin (out₁ + out₂)) (Fin (in₁ + in₂)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < out₁ then
      if hj : j.val < in₁ then W₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if _ : j.val < in₁ then 0
      else W₂ ⟨i.val - out₁, by omega⟩ ⟨j.val - in₁, by omega⟩

private lemma mulVec_blockDiagMatrix_concatVec {in₁ out₁ in₂ out₂ : ℕ}
    (W₁ : Matrix (Fin out₁) (Fin in₁) ℝ) (W₂ : Matrix (Fin out₂) (Fin in₂) ℝ)
    (v₁ : Fin in₁ → ℝ) (v₂ : Fin in₂ → ℝ) :
    blockDiagMatrix W₁ W₂ *ᵥ concatVec v₁ v₂ = concatVec (W₁ *ᵥ v₁) (W₂ *ᵥ v₂) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, blockDiagMatrix, Matrix.of_apply, concatVec]
  rw [Fin.sum_univ_add]
  by_cases hi : i.val < out₁
  · simp only [hi, ↓reduceDIte]
    have h1 : ∀ j : Fin in₁,
        (if hj : (Fin.castAdd in₂ j).val < in₁ then W₁ ⟨i.val, hi⟩ ⟨(Fin.castAdd in₂ j).val, hj⟩
          else 0) *
        (if hj : (Fin.castAdd in₂ j).val < in₁ then v₁ ⟨(Fin.castAdd in₂ j).val, hj⟩
          else v₂ ⟨(Fin.castAdd in₂ j).val - in₁, by omega⟩) =
        W₁ ⟨i.val, hi⟩ j * v₁ j := fun j ↦ by simp [j.isLt]
    have h2 : ∀ j : Fin in₂,
        (if hj : (Fin.natAdd in₁ j).val < in₁ then W₁ ⟨i.val, hi⟩ ⟨(Fin.natAdd in₁ j).val, hj⟩
          else 0) *
        (if hj : (Fin.natAdd in₁ j).val < in₁ then v₁ ⟨(Fin.natAdd in₁ j).val, hj⟩
          else v₂ ⟨(Fin.natAdd in₁ j).val - in₁, by omega⟩) = 0 := fun j ↦ by
      have hn : ¬ (in₁ + j.val < in₁) := by omega
      simp [Fin.natAdd, hn]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_congr rfl fun j _ ↦ h2 j,
      Finset.sum_const_zero, add_zero]
  · simp only [hi, ↓reduceDIte]
    have h1 : ∀ j : Fin in₁,
        (if _ : (Fin.castAdd in₂ j).val < in₁ then (0 : ℝ)
          else W₂ ⟨i.val - out₁, by omega⟩ ⟨(Fin.castAdd in₂ j).val - in₁, by omega⟩) *
        (if hj : (Fin.castAdd in₂ j).val < in₁ then v₁ ⟨(Fin.castAdd in₂ j).val, hj⟩
          else v₂ ⟨(Fin.castAdd in₂ j).val - in₁, by omega⟩) = 0 := fun j ↦ by
      simp [j.isLt]
    have h2 : ∀ j : Fin in₂,
        (if _ : (Fin.natAdd in₁ j).val < in₁ then (0 : ℝ)
          else W₂ ⟨i.val - out₁, by omega⟩ ⟨(Fin.natAdd in₁ j).val - in₁, by omega⟩) *
        (if hj : (Fin.natAdd in₁ j).val < in₁ then v₁ ⟨(Fin.natAdd in₁ j).val, hj⟩
          else v₂ ⟨(Fin.natAdd in₁ j).val - in₁, by omega⟩) =
        W₂ ⟨i.val - out₁, by omega⟩ j * v₂ j := fun j ↦ by
      have hn : ¬ (in₁ + j.val < in₁) := by omega
      have hsub : in₁ + j.val - in₁ = j.val := by omega
      simp [Fin.natAdd, hn, hsub]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_congr rfl fun j _ ↦ h2 j,
      Finset.sum_const_zero, zero_add]

private def parallelLayerBlock {in₁ out₁ in₂ out₂ : ℕ}
    (L₁ : HardTanhLayer in₁ out₁) (L₂ : HardTanhLayer in₂ out₂) :
    HardTanhLayer (in₁ + in₂) (out₁ + out₂) where
  weight := blockDiagMatrix L₁.weight L₂.weight
  bias := concatVec L₁.bias L₂.bias
  lo := concatVec L₁.lo L₂.lo
  hi := concatVec L₁.hi L₂.hi
  lo_le_hi := fun i ↦ by
    dsimp only [concatVec]
    split_ifs with h
    · exact L₁.lo_le_hi ⟨i.val, h⟩
    · exact L₂.lo_le_hi ⟨i.val - out₁, by omega⟩

private theorem parallelLayerBlock_eval {in₁ out₁ in₂ out₂ : ℕ}
    (L₁ : HardTanhLayer in₁ out₁) (L₂ : HardTanhLayer in₂ out₂)
    (v₁ : Fin in₁ → ℝ) (v₂ : Fin in₂ → ℝ) :
    (parallelLayerBlock L₁ L₂).eval (concatVec v₁ v₂) = concatVec (L₁.eval v₁) (L₂.eval v₂) := by
  funext i
  rw [HardTanhLayer.eval_apply]
  change hardTanh (concatVec L₁.lo L₂.lo i) (concatVec L₁.hi L₂.hi i)
    ((blockDiagMatrix L₁.weight L₂.weight *ᵥ concatVec v₁ v₂) i + concatVec L₁.bias L₂.bias i) =
    concatVec (L₁.eval v₁) (L₂.eval v₂) i
  rw [mulVec_blockDiagMatrix_concatVec]
  by_cases hi : i.val < out₁ <;> simp [concatVec, hi]

private def parallelBlock : {in₁ out₁ in₂ out₂ : ℕ} →
    (f₁ : HardTanhNetwork in₁ out₁) → (f₂ : HardTanhNetwork in₂ out₂) →
    f₁.numLayers = f₂.numLayers → HardTanhNetwork (in₁ + in₂) (out₁ + out₂)
  | _, _, _, _, .affine W₁ b₁, .affine W₂ b₂, _ =>
    .affine (blockDiagMatrix W₁ W₂) (concatVec b₁ b₂)
  | _, _, _, _, .cons L₁ t₁, .cons L₂ t₂, h =>
    .cons (parallelLayerBlock L₁ L₂) (parallelBlock t₁ t₂ (by simp at h; omega))
  | _, _, _, _, .affine _ _, .cons _ t₂, h =>
    False.elim (by have := t₂.one_le_numLayers; simp at h; omega)
  | _, _, _, _, .cons _ t₁, .affine _ _, h =>
    False.elim (by have := t₁.one_le_numLayers; simp at h; omega)

private theorem parallelBlock_eval {in₁ out₁ in₂ out₂ : ℕ}
    (f₁ : HardTanhNetwork in₁ out₁) (f₂ : HardTanhNetwork in₂ out₂)
    (h : f₁.numLayers = f₂.numLayers) (v₁ : Fin in₁ → ℝ) (v₂ : Fin in₂ → ℝ) :
    (parallelBlock f₁ f₂ h).eval (concatVec v₁ v₂) = concatVec (f₁.eval v₁) (f₂.eval v₂) := by
  induction f₁ generalizing in₂ out₂ with
  | affine W₁ b₁ =>
    cases f₂ with
    | affine W₂ b₂ =>
      simp only [parallelBlock, eval_affine]
      rw [mulVec_blockDiagMatrix_concatVec]
      funext i
      simp only [Pi.add_apply, concatVec]
      split_ifs <;> rfl
    | cons _ t₂ =>
      exact False.elim (by have := t₂.one_le_numLayers; simp at h; omega)
  | cons L₁ t₁ ih =>
    cases f₂ with
    | affine _ _ =>
      exact False.elim (by have := t₁.one_le_numLayers; simp at h; omega)
    | cons L₂ t₂ =>
      simp only [parallelBlock, eval_cons, parallelLayerBlock_eval]
      exact ih t₂ (by simp at h; omega) (L₁.eval v₁) (L₂.eval v₂)

private theorem parallelBlock_numLayers {in₁ out₁ in₂ out₂ : ℕ}
    (f₁ : HardTanhNetwork in₁ out₁) (f₂ : HardTanhNetwork in₂ out₂)
    (h : f₁.numLayers = f₂.numLayers) :
    (parallelBlock f₁ f₂ h).numLayers = f₁.numLayers := by
  induction f₁ generalizing in₂ out₂ with
  | affine _ _ =>
    cases f₂ with
    | affine _ _ => rfl
    | cons _ t₂ => exact False.elim (by have := t₂.one_le_numLayers; simp at h; omega)
  | cons L₁ t₁ ih =>
    cases f₂ with
    | affine _ _ => exact False.elim (by have := t₁.one_le_numLayers; simp at h; omega)
    | cons L₂ t₂ =>
      simp only [parallelBlock, numLayers_cons]
      rw [ih t₂ (by simp at h; omega)]

private theorem parallelBlock_numHiddenNeurons {in₁ out₁ in₂ out₂ : ℕ}
    (f₁ : HardTanhNetwork in₁ out₁) (f₂ : HardTanhNetwork in₂ out₂)
    (h : f₁.numLayers = f₂.numLayers) :
    (parallelBlock f₁ f₂ h).numHiddenNeurons = f₁.numHiddenNeurons + f₂.numHiddenNeurons := by
  induction f₁ generalizing in₂ out₂ with
  | affine _ _ =>
    cases f₂ with
    | affine _ _ => rfl
    | cons _ t₂ => exact False.elim (by have := t₂.one_le_numLayers; simp at h; omega)
  | cons L₁ t₁ ih =>
    cases f₂ with
    | affine _ _ => exact False.elim (by have := t₁.one_le_numLayers; simp at h; omega)
    | cons L₂ t₂ =>
      simp only [parallelBlock, numHiddenNeurons_cons]
      rw [ih t₂ (by simp at h; omega)]
      omega

private theorem parallelBlock_maxWidth_le {in₁ out₁ in₂ out₂ : ℕ}
    (f₁ : HardTanhNetwork in₁ out₁) (f₂ : HardTanhNetwork in₂ out₂)
    (h : f₁.numLayers = f₂.numLayers) :
    (parallelBlock f₁ f₂ h).maxWidth ≤ f₁.maxWidth + f₂.maxWidth := by
  induction f₁ generalizing in₂ out₂ with
  | affine _ _ =>
    cases f₂ with
    | affine _ _ => exact le_rfl
    | cons _ t₂ => exact False.elim (by have := t₂.one_le_numLayers; simp at h; omega)
  | cons L₁ t₁ ih =>
    cases f₂ with
    | affine _ _ => exact False.elim (by have := t₁.one_le_numLayers; simp at h; omega)
    | cons L₂ t₂ =>
      simp only [parallelBlock, maxWidth_cons]
      have htail := ih t₂ (by simp at h; omega)
      omega

private def parallelPairSameDepth {d out₁ out₂ : ℕ}
    (f₁ : HardTanhNetwork d out₁) (f₂ : HardTanhNetwork d out₂)
    (h : f₁.numLayers = f₂.numLayers) : HardTanhNetwork d (out₁ + out₂) :=
  (parallelBlock f₁ f₂ h).preCompAffine
    (Matrix.of fun i j ↦
      if i.val < d then (if i.val = j.val then 1 else 0)
      else (if i.val - d = j.val then 1 else 0))
    0

private theorem parallelPairSameDepth_eval {d out₁ out₂ : ℕ}
    (f₁ : HardTanhNetwork d out₁) (f₂ : HardTanhNetwork d out₂)
    (h : f₁.numLayers = f₂.numLayers) (x : Fin d → ℝ) :
    (parallelPairSameDepth f₁ f₂ h).eval x = concatVec (f₁.eval x) (f₂.eval x) := by
  rw [parallelPairSameDepth, preCompAffine_eval, add_zero]
  have hdup : (Matrix.of fun (i : Fin (d + d)) (j : Fin d) ↦
      if i.val < d then (if i.val = j.val then (1 : ℝ) else 0)
      else (if i.val - d = j.val then 1 else 0)) *ᵥ x = concatVec x x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, concatVec]
    by_cases hi : i.val < d
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp
      · intro j _ hji
        have : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.val - d, by omega⟩]
      · simp
      · intro j _ hji
        have : i.val - d ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdup, parallelBlock_eval]

private theorem parallelPairSameDepth_numLayers {d out₁ out₂ : ℕ}
    (f₁ : HardTanhNetwork d out₁) (f₂ : HardTanhNetwork d out₂)
    (h : f₁.numLayers = f₂.numLayers) :
    (parallelPairSameDepth f₁ f₂ h).numLayers = f₁.numLayers := by
  rw [parallelPairSameDepth, preCompAffine_numLayers, parallelBlock_numLayers]

private theorem parallelPairSameDepth_numHiddenNeurons {d out₁ out₂ : ℕ}
    (f₁ : HardTanhNetwork d out₁) (f₂ : HardTanhNetwork d out₂)
    (h : f₁.numLayers = f₂.numLayers) :
    (parallelPairSameDepth f₁ f₂ h).numHiddenNeurons =
      f₁.numHiddenNeurons + f₂.numHiddenNeurons := by
  rw [parallelPairSameDepth, preCompAffine_numHiddenNeurons, parallelBlock_numHiddenNeurons]

private theorem parallelPairSameDepth_maxWidth_le {d out₁ out₂ : ℕ}
    (f₁ : HardTanhNetwork d out₁) (f₂ : HardTanhNetwork d out₂)
    (h : f₁.numLayers = f₂.numLayers) :
    (parallelPairSameDepth f₁ f₂ h).maxWidth ≤ f₁.maxWidth + f₂.maxWidth := by
  rw [parallelPairSameDepth, preCompAffine_maxWidth]
  exact parallelBlock_maxWidth_le f₁ f₂ h

/-- Reindexing output coordinates of a `HardTanhNetwork` along an equivalence `Fin a ≃ Fin b`. -/
def reindexOut {inDim a b : ℕ} (e : Fin a ≃ Fin b) (net : HardTanhNetwork inDim a) :
    HardTanhNetwork inDim b :=
  (HardTanhNetwork.affine (Matrix.of fun i j ↦ if e.symm i = j then 1 else 0) 0).compose net

/-- Coordinatewise evaluation identity for `HardTanhNetwork.reindexOut`. -/
theorem reindexOut_eval {inDim a b : ℕ} (e : Fin a ≃ Fin b) (net : HardTanhNetwork inDim a)
    (x : Fin inDim → ℝ) (i : Fin b) :
    (net.reindexOut e).eval x i = net.eval x (e.symm i) := by
  rw [reindexOut, compose_eval, eval_affine]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · intro j _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `HardTanhNetwork.reindexOut` preserves the number of layers. -/
theorem reindexOut_numLayers {inDim a b : ℕ} (e : Fin a ≃ Fin b)
    (net : HardTanhNetwork inDim a) :
    (net.reindexOut e).numLayers = net.numLayers := by
  rw [reindexOut, compose_numLayers, numLayers_affine]
  have := net.one_le_numLayers
  omega

/-- `HardTanhNetwork.reindexOut` preserves the hidden neuron count. -/
theorem reindexOut_numHiddenNeurons {inDim a b : ℕ} (e : Fin a ≃ Fin b)
    (net : HardTanhNetwork inDim a) :
    (net.reindexOut e).numHiddenNeurons = net.numHiddenNeurons := by
  rw [reindexOut, compose_numHiddenNeurons, numHiddenNeurons_affine, zero_add]

/-- `HardTanhNetwork.reindexOut` preserves the maximum hidden width. -/
theorem reindexOut_maxWidth {inDim a b : ℕ} (e : Fin a ≃ Fin b)
    (net : HardTanhNetwork inDim a) :
    (net.reindexOut e).maxWidth = net.maxWidth := by
  rw [reindexOut, compose_maxWidth, maxWidth_affine, Nat.max_eq_right (Nat.zero_le _)]

/-- Given `l ≥ 1` HardTanh neural networks `f i : HardTanhNetwork d (m i)` (`i : Fin l`) whose
outputs on a domain `X` are bounded in magnitude by `M ≥ 0`, there exists a single HardTanh neural
network `F : HardTanhNetwork d (∑ i, m i)` computing the stacked vector `[f 0 x; …; f (l-1) x]` on
`X` with depth `ζ = max_i ζ_i`, hidden neuron count `r = ∑ i, (r_i + 2 * m_i * (ζ - ζ_i))`, and
maximum hidden width `w ≤ ∑ i, max w_i (2 * m_i)`. -/
theorem exists_parallel {d l : ℕ} (hl : 0 < l) (m : Fin l → ℕ)
    (f : (i : Fin l) → HardTanhNetwork d (m i))
    {X : Set (Fin d → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ X, ∀ (i : Fin l) (j : Fin (m i)), |(f i).eval x j| ≤ M) :
    let ζ : ℕ := Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun i ↦ (f i).numLayers
    ∃ (e : (Σ i : Fin l, Fin (m i)) ≃ Fin (∑ i : Fin l, m i))
      (F : HardTanhNetwork d (∑ i : Fin l, m i)),
      (∀ x ∈ X, ∀ (i : Fin l) (j : Fin (m i)), F.eval x (e ⟨i, j⟩) = (f i).eval x j) ∧
      F.numLayers = ζ ∧
      F.numHiddenNeurons =
        ∑ i : Fin l, ((f i).numHiddenNeurons + 2 * m i * (ζ - (f i).numLayers)) ∧
      F.maxWidth ≤ ∑ i : Fin l, max (f i).maxWidth (2 * m i) := by
  intro ζ
  have hζ_ge : ∀ i : Fin l, (f i).numLayers ≤ ζ := fun i ↦
    Finset.le_sup' (fun k : Fin l ↦ (f k).numLayers) (Finset.mem_univ i)
  let g : (i : Fin l) → HardTanhNetwork d (m i) :=
    fun i ↦ padDepth M hM (ζ - (f i).numLayers) (f i)
  have hg_depth : ∀ i : Fin l, (g i).numLayers = ζ := fun i ↦ by
    have hle := hζ_ge i
    dsimp [g]
    rw [padDepth_numLayers]
    omega
  have hg_neurons : ∀ i : Fin l,
      (g i).numHiddenNeurons = (f i).numHiddenNeurons + 2 * m i * (ζ - (f i).numLayers) :=
    fun i ↦ padDepth_numHiddenNeurons hM _ (f i)
  have hg_width : ∀ i : Fin l, (g i).maxWidth ≤ max (f i).maxWidth (2 * m i) :=
    fun i ↦ padDepth_maxWidth_le hM _ (f i)
  have hg_eval : ∀ x ∈ X, ∀ i : Fin l, (g i).eval x = (f i).eval x := fun x hx i ↦
    padDepth_eval hM _ (f i) (hbound x hx i)
  suffices hstack : ∀ (k : ℕ) (hk0 : 0 < k) (hkl : k ≤ l),
      ∃ (e : (Σ i : Fin k, Fin (m ⟨i.val, by omega⟩)) ≃
          Fin (∑ i : Fin k, m ⟨i.val, by omega⟩))
        (F : HardTanhNetwork d (∑ i : Fin k, m ⟨i.val, by omega⟩)),
        (∀ x ∈ X, ∀ (i : Fin k) (j : Fin (m ⟨i.val, by omega⟩)),
          F.eval x (e ⟨i, j⟩) = (f ⟨i.val, by omega⟩).eval x j) ∧
        F.numLayers = ζ ∧
        F.numHiddenNeurons = ∑ i : Fin k, (g ⟨i.val, by omega⟩).numHiddenNeurons ∧
        F.maxWidth ≤ ∑ i : Fin k, (g ⟨i.val, by omega⟩).maxWidth by
    obtain ⟨e, F, heval, hdep, hneu, hwid⟩ := hstack l hl le_rfl
    refine ⟨e, F, heval, hdep, ?_, ?_⟩
    · rw [hneu]; exact Finset.sum_congr rfl fun i _ ↦ hg_neurons i
    · exact hwid.trans (Finset.sum_le_sum fun i _ ↦ hg_width i)
  intro k
  induction k with
  | zero => intro hk0; exact absurd hk0 (Nat.lt_irrefl 0)
  | succ k ih =>
    intro _ hkl
    cases k with
    | zero =>
      have heq_sum : (∑ i : Fin 1, m ⟨i.val, by omega⟩) = m ⟨0, hkl⟩ := by simp
      let e0 : (Σ i : Fin 1, Fin (m ⟨i.val, by omega⟩)) ≃ Fin (m ⟨0, hkl⟩) :=
        { toFun := fun ⟨i, j⟩ ↦
            Fin.cast (by congr 1; exact Fin.ext (show i.val = 0 by omega)) j
          invFun := fun j ↦ ⟨⟨0, Nat.zero_lt_one⟩, j⟩
          left_inv := fun ⟨i, j⟩ ↦ by
            have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (show i.val = 0 by omega)
            subst hi; rfl
          right_inv := fun _ ↦ rfl }
      let e := e0.trans (finCongr heq_sum.symm)
      let F := (g ⟨0, hkl⟩).reindexOut (finCongr heq_sum.symm)
      refine ⟨e, F, ?_, ?_, ?_, ?_⟩
      · intro x hx i j
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (show i.val = 0 by omega)
        subst hi
        change ((g ⟨0, hkl⟩).reindexOut (finCongr heq_sum.symm)).eval x
          ((finCongr heq_sum.symm) j) = (f ⟨0, hkl⟩).eval x j
        rw [reindexOut_eval]
        simp [hg_eval x hx ⟨0, hkl⟩]
      · simp [F, reindexOut_numLayers, hg_depth]
      · simp [F, reindexOut_numHiddenNeurons]
      · simp [F, reindexOut_maxWidth]
    | succ k' =>
      obtain ⟨e₁, F₁, heval₁, hdep₁, hneu₁, hwid₁⟩ := ih (Nat.succ_pos k') (by omega)
      let iLast : Fin l := ⟨k' + 1, hkl⟩
      let S₁ : ℕ := ∑ i : Fin (k' + 1), m ⟨i.val, by omega⟩
      have hsum_eq : (∑ i : Fin (k' + 2), m ⟨i.val, by omega⟩) = S₁ + m iLast := by
        rw [Fin.sum_univ_castSucc]; rfl
      let Fpair : HardTanhNetwork d (S₁ + m iLast) :=
        parallelPairSameDepth F₁ (g iLast) (hdep₁.trans (hg_depth iLast).symm)
      let eSplit : (Σ i : Fin (k' + 2), Fin (m ⟨i.val, by omega⟩)) ≃
          (Σ i : Fin (k' + 1), Fin (m ⟨i.val, by omega⟩)) ⊕ Fin (m iLast) :=
        { toFun := fun ⟨i, j⟩ ↦
            if hi : i.val < k' + 1 then Sum.inl ⟨⟨i.val, hi⟩, j⟩
            else Sum.inr (Fin.cast (congrArg m (Fin.ext (by dsimp [iLast]; omega))) j)
          invFun := fun s ↦ match s with
            | Sum.inl ⟨i, j⟩ => ⟨⟨i.val, by omega⟩, j⟩
            | Sum.inr j => ⟨Fin.last (k' + 1), j⟩
          left_inv := fun ⟨i, j⟩ ↦ by
            by_cases hi : i.val < k' + 1
            · simp [hi]
            · have hi_eq : i = Fin.last (k' + 1) := Fin.ext (by simp [Fin.last]; omega)
              subst hi_eq
              simp [Fin.last]
          right_inv := fun s ↦ by
            cases s with
            | inl p => simp [p.1.isLt]
            | inr j => simp [Fin.last] }
      let ePair : (Σ i : Fin (k' + 2), Fin (m ⟨i.val, by omega⟩)) ≃ Fin (S₁ + m iLast) :=
        (eSplit.trans (Equiv.sumCongr e₁ (Equiv.refl _))).trans finSumFinEquiv
      let e := ePair.trans (finCongr hsum_eq.symm)
      let F := Fpair.reindexOut (finCongr hsum_eq.symm)
      refine ⟨e, F, ?_, ?_, ?_, ?_⟩
      · intro x hx i j
        change (Fpair.reindexOut (finCongr hsum_eq.symm)).eval x
          ((finCongr hsum_eq.symm) (ePair ⟨i, j⟩)) = (f ⟨i.val, by omega⟩).eval x j
        rw [reindexOut_eval, Equiv.symm_apply_apply]
        rw [show Fpair.eval x (ePair ⟨i, j⟩) =
          concatVec (F₁.eval x) ((g iLast).eval x) (ePair ⟨i, j⟩) from
          congrFun (parallelPairSameDepth_eval F₁ (g iLast) _ x) _]
        by_cases hi : i.val < k' + 1
        · have heq_split : eSplit ⟨i, j⟩ = Sum.inl ⟨⟨i.val, hi⟩, j⟩ := by
            simp only [eSplit, Equiv.coe_fn_mk, hi, ↓reduceDIte]
          have heq : ePair ⟨i, j⟩ = Fin.castAdd (m iLast) (e₁ ⟨⟨i.val, hi⟩, j⟩) := by
            change finSumFinEquiv ((Equiv.sumCongr e₁ (Equiv.refl _)) (eSplit ⟨i, j⟩)) = _
            rw [heq_split]; rfl
          rw [heq]
          change concatVec (F₁.eval x) ((g iLast).eval x)
            ⟨(e₁ ⟨⟨i.val, hi⟩, j⟩).val, _⟩ = _
          rw [concatVec_left]
          exact heval₁ x hx ⟨i.val, hi⟩ j
        · have hi_eq : i = Fin.last (k' + 1) := Fin.ext (by simp [Fin.last]; omega)
          subst hi_eq
          have heq_split : eSplit ⟨Fin.last (k' + 1), j⟩ = Sum.inr j := by
            dsimp only [eSplit]
            simp [Fin.last]
          have heq : ePair ⟨Fin.last (k' + 1), j⟩ = Fin.natAdd S₁ j := by
            change finSumFinEquiv
              ((Equiv.sumCongr e₁ (Equiv.refl _)) (eSplit ⟨Fin.last (k' + 1), j⟩)) = _
            rw [heq_split]; rfl
          rw [heq]
          change concatVec (F₁.eval x) ((g iLast).eval x) ⟨S₁ + j.val, _⟩ = _
          rw [concatVec_right, hg_eval x hx iLast]
          rfl
      · rw [reindexOut_numLayers, parallelPairSameDepth_numLayers, hdep₁]
      · rw [reindexOut_numHiddenNeurons, parallelPairSameDepth_numHiddenNeurons, hneu₁]
        symm; rw [Fin.sum_univ_castSucc]; rfl
      · rw [reindexOut_maxWidth]
        have hstep : (∑ i : Fin (k' + 2), (g ⟨i.val, by omega⟩).maxWidth) =
            (∑ i : Fin (k' + 1), (g ⟨i.val, by omega⟩).maxWidth) + (g iLast).maxWidth := by
          rw [Fin.sum_univ_castSucc]; rfl
        rw [hstep]
        exact (parallelPairSameDepth_maxWidth_le F₁ (g iLast) _).trans
          (Nat.add_le_add_right hwid₁ _)

/-- Compactness corollary for parallel connection: on any compact set `X ⊆ ℝᵈ`, a uniform output
bound `M ≥ 0` exists automatically, so any `l ≥ 1` HardTanh networks can be connected in parallel
on `X` with depth `ζ = max_i ζ_i`, hidden neuron count `r = ∑ i, (r_i + 2 * m_i * (ζ - ζ_i))`, and
maximum hidden width `w ≤ ∑ i, max w_i (2 * m_i)`. -/
theorem exists_parallel_of_isCompact {d l : ℕ} (hl : 0 < l) (m : Fin l → ℕ)
    (f : (i : Fin l) → HardTanhNetwork d (m i))
    {X : Set (Fin d → ℝ)} (hX : IsCompact X) :
    let ζ : ℕ := Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun i ↦ (f i).numLayers
    ∃ (e : (Σ i : Fin l, Fin (m i)) ≃ Fin (∑ i : Fin l, m i))
      (F : HardTanhNetwork d (∑ i : Fin l, m i)),
      (∀ x ∈ X, ∀ (i : Fin l) (j : Fin (m i)), F.eval x (e ⟨i, j⟩) = (f i).eval x j) ∧
      F.numLayers = ζ ∧
      F.numHiddenNeurons =
        ∑ i : Fin l, ((f i).numHiddenNeurons + 2 * m i * (ζ - (f i).numLayers)) ∧
      F.maxWidth ≤ ∑ i : Fin l, max (f i).maxWidth (2 * m i) := by
  have hM : ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ X, ∀ (i : Fin l) (j : Fin (m i)), |(f i).eval x j| ≤ M := by
    by_cases hXne : X.Nonempty
    · have hcoord : ∀ (i : Fin l) (j : Fin (m i)),
          ∃ Mij : ℝ, 0 ≤ Mij ∧ ∀ x ∈ X, |(f i).eval x j| ≤ Mij := fun i j ↦ by
        have hcont : Continuous (fun x ↦ |(f i).eval x j|) :=
          ((continuous_apply j).comp (f i).continuous_eval).abs
        obtain ⟨x₀, hx₀, hmax⟩ := hX.exists_isMaxOn hXne hcont.continuousOn
        exact ⟨|(f i).eval x₀ j|, abs_nonneg _, fun x hx ↦ hmax hx⟩
      choose Mij hMij_nn hMij_le using hcoord
      let M : ℝ := ∑ i : Fin l, ∑ j : Fin (m i), Mij i j
      refine ⟨M, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij_nn i j,
        fun x hx i j ↦ ?_⟩
      have h1 : Mij i j ≤ ∑ j' : Fin (m i), Mij i j' :=
        Finset.single_le_sum (f := fun j' : Fin (m i) ↦ Mij i j')
          (fun j' _ ↦ hMij_nn i j') (Finset.mem_univ j)
      have h2 : (∑ j' : Fin (m i), Mij i j') ≤ M :=
        Finset.single_le_sum (f := fun i' : Fin l ↦ ∑ j' : Fin (m i'), Mij i' j')
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hMij_nn i' j') (Finset.mem_univ i)
      exact (hMij_le i j x hx).trans (h1.trans h2)
    · rw [Set.not_nonempty_iff_eq_empty] at hXne
      exact ⟨0, le_rfl, fun x hx ↦ by simp [hXne] at hx⟩
  obtain ⟨M, hM0, hbound⟩ := hM
  exact exists_parallel hl m f hM0 hbound

private def unitClampNet : HardTanhNetwork 1 1 :=
  .cons (midDim := 1)
    { weight := 1
      bias := 0
      lo := fun _ ↦ -1
      hi := fun _ ↦ 1
      lo_le_hi := fun _ ↦ by linarith }
    (.affine 1 0)

/-- Counterexample showing that the parallel-connection maximum hidden width cannot in general be
stated as an equality alongside the hidden neuron count formula: for two depth-`2`, width-`1`,
`1`-hidden-neuron scalar networks `f : Fin 2 → HardTanhNetwork 1 1`, no `F : HardTanhNetwork 1 2`
can simultaneously have hidden neuron count
`∑ i : Fin 2, ((f i).numHiddenNeurons + 2 * 1 * (2 - (f i).numLayers))` (which equals `2`) and
maximum hidden width `∑ i : Fin 2, max (f i).maxWidth (2 * 1)` (which equals `4`). -/
theorem not_exists_parallel_eq_width_and_neurons :
    ∃ f : Fin 2 → HardTanhNetwork 1 1,
      (∀ i, (f i).numLayers = 2 ∧ (f i).numHiddenNeurons = 1 ∧ (f i).maxWidth = 1) ∧
      ¬ ∃ F : HardTanhNetwork 1 2,
        F.numHiddenNeurons =
          ∑ i : Fin 2, ((f i).numHiddenNeurons + 2 * 1 * (2 - (f i).numLayers)) ∧
        F.maxWidth = ∑ i : Fin 2, max (f i).maxWidth (2 * 1) := by
  refine ⟨fun _ ↦ unitClampNet, fun _ ↦ ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨F, hneu, hwid⟩
  have hle := F.maxWidth_le_numHiddenNeurons
  have hsum_neu :
      (∑ _i : Fin 2, (unitClampNet.numHiddenNeurons + 2 * 1 * (2 - unitClampNet.numLayers))) =
        2 := by
    simp [unitClampNet]
  have hsum_wid : (∑ _i : Fin 2, max unitClampNet.maxWidth (2 * 1)) = 4 := by
    simp [unitClampNet]
  rw [hsum_neu] at hneu
  rw [hsum_wid] at hwid
  omega

/-- Counterexample showing that mixed-depth parallel connection of HardTanh networks cannot hold
globally on an unbounded domain: combining the depth-`1` identity map `f₀ : HardTanhNetwork 1 1`
with a depth-`2` clamped network `f₁ : HardTanhNetwork 1 1`, no depth-`2` network
`F : HardTanhNetwork 1 2` can represent `(f₀, f₁)` globally on `Fin 1 → ℝ`, because every
`HardTanhNetwork` with at least two layers is globally bounded. -/
theorem not_exists_global_parallel_unbounded :
    ∃ (f₀ f₁ : HardTanhNetwork 1 1),
      f₀.numLayers = 1 ∧ f₁.numLayers = 2 ∧
      ¬ ∃ F : HardTanhNetwork 1 2,
        F.numLayers = 2 ∧
        ∀ x : Fin 1 → ℝ, F.eval x 0 = f₀.eval x 0 ∧ F.eval x 1 = f₁.eval x 0 := by
  refine ⟨.affine 1 0, unitClampNet, rfl, rfl, ?_⟩
  rintro ⟨F, hdep, heval⟩
  obtain ⟨B, hB⟩ := F.exists_bound_of_two_le_numLayers (by omega)
  let x : Fin 1 → ℝ := fun _ ↦ B + 1
  have h0 : F.eval x 0 = B + 1 := by
    rw [(heval x).1, eval_affine, Matrix.one_mulVec]
    simp [x]
  have hbound : |F.eval x 0| ≤ B := hB x 0
  rw [h0] at hbound
  have habs : B + 1 ≤ |B + 1| := le_abs_self (B + 1)
  linarith

end HardTanhNetwork

end HardTanhNetwork

end Papers.arxiv_2401_05076
