module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Ureña, "Activation functions
   enabling the addition of neurons and layers without altering outcomes", arXiv:2410.12625,
   https://arxiv.org/abs/2410.12625, DOI: https://doi.org/10.1016/j.cam.2025.116730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12625.Basic

/-!
# Widening Neural Network Layers by Neuron Subdivision

This module formalizes Section 2.1 of
*Activation functions enabling the addition of neurons and layers without altering outcomes*
(`arXiv:2410.12625`):
1. Splitting a single neuron (neuron `0` of a hidden layer of width `n₁ ≥ 1`) into `A` scaled and
   shifted copies using a refinable activation function (`splitFirstWeight0`, `splitFirstBias0`,
   `splitFirstWeight1`, `layerOp_comp_splitFirst`).
2. Splitting every neuron in a hidden layer simultaneously, multiplying the layer width by `A`
   (`splitAllWeight0`, `splitAllBias0`, `splitAllWeight1`, `layerOp_comp_splitAll`).
3. Splitting an arbitrary subset `Ω : Finset (Fin n₁)` of neurons in a hidden layer into `A`
   subunits each while preserving unsplit neurons (`splitSubsetWidth`, `splitSubsetWeight0`,
   `splitSubsetBias0`, `splitSubsetWeight1`, `layerOp_comp_splitSubset`).

## Main declarations

- **Single-neuron splitting**: `Papers.arxiv_2410_12625.splitFirstWeight0`,
  `Papers.arxiv_2410_12625.splitFirstBias0`, `Papers.arxiv_2410_12625.splitFirstWeight1`,
  `Papers.arxiv_2410_12625.layerOp_comp_splitFirst`.
- **Full-layer splitting**: `Papers.arxiv_2410_12625.splitAllWeight0`,
  `Papers.arxiv_2410_12625.splitAllBias0`, `Papers.arxiv_2410_12625.splitAllWeight1`,
  `Papers.arxiv_2410_12625.mul_add_lt_mul_of_fin`,
  `Papers.arxiv_2410_12625.layerOp_comp_splitAll`.
- **Subset neuron splitting**: `Papers.arxiv_2410_12625.splitSubsetWidth`,
  `Papers.arxiv_2410_12625.splitSubsetOffset`, `Papers.arxiv_2410_12625.splitSubsetNeuronIdx`,
  `Papers.arxiv_2410_12625.splitSubsetWeight0`, `Papers.arxiv_2410_12625.splitSubsetBias0`,
  `Papers.arxiv_2410_12625.splitSubsetWeight1`,
  `Papers.arxiv_2410_12625.layerOp_comp_splitSubset`.

## Source correspondence

From `refinable_NN.tex` (`arXiv:2410.12625`):
- Section 2.1 (`\label{sec_increase_neurons}`, Remark 4, and
  Appendix A `\label{alg_grow_layer}`):
  `splitFirstWeight0`, `splitFirstBias0`, `splitFirstWeight1`, `layerOp_comp_splitFirst`,
  `splitAllWeight0`, `splitAllBias0`, `splitAllWeight1`, `layerOp_comp_splitAll`,
  `splitSubsetWidth`, `splitSubsetOffset`, `splitSubsetNeuronIdx`, `splitSubsetWeight0`,
  `splitSubsetBias0`, `splitSubsetWeight1`, `layerOp_comp_splitSubset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12625

open Matrix

/-! ### Increasing Neurons in a Layer by Subdivision -/

section SplitFirst

/-- Updated first-layer weight matrix in `ℝ^{(n₁ + A - 1) × n₀}` obtained by splitting neuron `0`
into `A` scaled copies `2 W₀_{0, :}` followed by the remaining rows `W₀_{i, :}` (`1 ≤ i < n₁`). -/
def splitFirstWeight0 {n₀ n₁ : ℕ} (hn₁ : 1 ≤ n₁) (A : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) : Matrix (Fin (n₁ + A - 1)) (Fin n₀) ℝ :=
  Matrix.of fun k j ↦
    if (k : ℕ) < A then 2 * W₀ ⟨0, hn₁⟩ j else W₀ ⟨(k : ℕ) + 1 - A, by omega⟩ j

/-- Updated first-layer bias vector in `ℝ^{n₁ + A - 1}` obtained by splitting neuron `0` into `A`
shifted copies `2 b₀_0 + τ - l` (`0 ≤ l < A`) followed by `b₀_i` (`1 ≤ i < n₁`). -/
def splitFirstBias0 {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (A : ℕ) (τ : ℝ)
    (b₀ : Fin n₁ → ℝ) : Fin (n₁ + A - 1) → ℝ :=
  fun k ↦
    if (k : ℕ) < A then 2 * b₀ ⟨0, hn₁⟩ + τ - ((k : ℕ) : ℝ) else b₀ ⟨(k : ℕ) + 1 - A, by omega⟩

/-- Updated second-layer weight matrix in `ℝ^{n₂ × (n₁ + A - 1)}` obtained by replacing column `0`
with `A` weighted copies `a_l W₁_{:, 0}` (`0 ≤ l < A`) followed by `W₁_{:, i}` (`1 ≤ i < n₁`). -/
def splitFirstWeight1 {n₁ n₂ A : ℕ} (hn₁ : 1 ≤ n₁) (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) : Matrix (Fin n₂) (Fin (n₁ + A - 1)) ℝ :=
  Matrix.of fun r k ↦
    if hk : (k : ℕ) < A then a ⟨(k : ℕ), hk⟩ * W₁ r ⟨0, hn₁⟩
    else W₁ r ⟨(k : ℕ) + 1 - A, by omega⟩

@[simp, grind =]
theorem splitFirstWeight0_apply_subd {n₀ n₁ A : ℕ} (hn₁ : 1 ≤ n₁) (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (l : Fin A) (hl : (l : ℕ) < n₁ + A - 1 := by omega) (j : Fin n₀) :
    splitFirstWeight0 hn₁ A W₀ ⟨(l : ℕ), hl⟩ j = 2 * W₀ ⟨0, hn₁⟩ j := by
  simp [splitFirstWeight0, l.isLt]

/-- Row formula for `splitFirstWeight0` on the `A` subdivided copies of neuron `0`. -/
theorem splitFirstWeight0_row_subd {n₀ n₁ A : ℕ} (hn₁ : 1 ≤ n₁) (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (l : Fin A) (hl : (l : ℕ) < n₁ + A - 1 := by omega) :
    splitFirstWeight0 hn₁ A W₀ ⟨(l : ℕ), hl⟩ = 2 • W₀ ⟨0, hn₁⟩ := by ext j; simp [two_smul, two_mul]

@[simp, grind =]
theorem splitFirstWeight0_apply_rest {n₀ n₁ A : ℕ} (hn₁ : 1 ≤ n₁) (hA : 1 ≤ A)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) {i : Fin n₁} (hi : 1 ≤ (i : ℕ))
    (hi' : (i : ℕ) + A - 1 < n₁ + A - 1 := by omega) (j : Fin n₀) :
    splitFirstWeight0 hn₁ A W₀ ⟨(i : ℕ) + A - 1, hi'⟩ j = W₀ i j := by
  have hnot : ¬ ((i : ℕ) + A - 1 < A) := by omega
  have hidx : (⟨(i : ℕ) + A - 1 + 1 - A, by omega⟩ : Fin n₁) = i := by ext; dsimp; omega
  simp [splitFirstWeight0, hnot, hidx]

/-- Row formula for `splitFirstWeight0` on the retained neurons `1 ≤ i < n₁`. -/
theorem splitFirstWeight0_row_rest {n₀ n₁ A : ℕ} (hn₁ : 1 ≤ n₁) (hA : 1 ≤ A)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) {i : Fin n₁} (hi : 1 ≤ (i : ℕ))
    (hi' : (i : ℕ) + A - 1 < n₁ + A - 1 := by omega) :
    splitFirstWeight0 hn₁ A W₀ ⟨(i : ℕ) + A - 1, hi'⟩ = W₀ i :=
  funext (splitFirstWeight0_apply_rest hn₁ hA W₀ hi hi')

@[simp, grind =]
theorem splitFirstBias0_apply_subd {n₁ A : ℕ} (hn₁ : 1 ≤ n₁) (τ : ℝ)
    (b₀ : Fin n₁ → ℝ) (l : Fin A) (hl : (l : ℕ) < n₁ + A - 1 := by omega) :
    splitFirstBias0 hn₁ A τ b₀ ⟨(l : ℕ), hl⟩ = 2 * b₀ ⟨0, hn₁⟩ + τ - (l : ℕ) := by
  simp [splitFirstBias0, l.isLt]

@[simp, grind =]
theorem splitFirstBias0_apply_rest {n₁ A : ℕ} (hn₁ : 1 ≤ n₁) (hA : 1 ≤ A) (τ : ℝ)
    (b₀ : Fin n₁ → ℝ) {i : Fin n₁} (hi : 1 ≤ (i : ℕ))
    (hi' : (i : ℕ) + A - 1 < n₁ + A - 1 := by omega) :
    splitFirstBias0 hn₁ A τ b₀ ⟨(i : ℕ) + A - 1, hi'⟩ = b₀ i := by
  have hnot : ¬ ((i : ℕ) + A - 1 < A) := by omega
  have hidx : (⟨(i : ℕ) + A - 1 + 1 - A, by omega⟩ : Fin n₁) = i := by ext; dsimp; omega
  simp [splitFirstBias0, hnot, hidx]

@[simp, grind =]
theorem splitFirstWeight1_apply_subd {n₁ n₂ A : ℕ} (hn₁ : 1 ≤ n₁) (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (r : Fin n₂) (l : Fin A)
    (hl : (l : ℕ) < n₁ + A - 1 := by omega) :
    splitFirstWeight1 hn₁ a W₁ r ⟨(l : ℕ), hl⟩ = a l * W₁ r ⟨0, hn₁⟩ := by
  simp [splitFirstWeight1, l.isLt]

/-- Column formula for `splitFirstWeight1` on the `A` subdivided copies of neuron `0`. -/
theorem splitFirstWeight1_col_subd {n₁ n₂ A : ℕ} (hn₁ : 1 ≤ n₁) (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (l : Fin A) (hl : (l : ℕ) < n₁ + A - 1 := by omega) :
    (fun r ↦ splitFirstWeight1 hn₁ a W₁ r ⟨(l : ℕ), hl⟩) = a l • fun r ↦ W₁ r ⟨0, hn₁⟩ := by
  funext r; simp

@[simp, grind =]
theorem splitFirstWeight1_apply_rest {n₁ n₂ A : ℕ} (hn₁ : 1 ≤ n₁) (hA : 1 ≤ A) (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (r : Fin n₂) {i : Fin n₁} (hi : 1 ≤ (i : ℕ))
    (hi' : (i : ℕ) + A - 1 < n₁ + A - 1 := by omega) :
    splitFirstWeight1 hn₁ a W₁ r ⟨(i : ℕ) + A - 1, hi'⟩ = W₁ r i := by
  have hnot : ¬ ((i : ℕ) + A - 1 < A) := by omega
  have hidx : (⟨(i : ℕ) + A - 1 + 1 - A, by omega⟩ : Fin n₁) = i := by ext; dsimp; omega
  simp [splitFirstWeight1, hnot, hidx]

/-- Column formula for `splitFirstWeight1` on the retained neurons `1 ≤ i < n₁`. -/
theorem splitFirstWeight1_col_rest {n₁ n₂ A : ℕ} (hn₁ : 1 ≤ n₁) (hA : 1 ≤ A) (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) {i : Fin n₁} (hi : 1 ≤ (i : ℕ))
    (hi' : (i : ℕ) + A - 1 < n₁ + A - 1 := by omega) :
    (fun r ↦ splitFirstWeight1 hn₁ a W₁ r ⟨(i : ℕ) + A - 1, hi'⟩) = fun r ↦ W₁ r i :=
  funext fun r ↦ splitFirstWeight1_apply_rest hn₁ hA a W₁ r hi hi'

private def splitFirstEquiv {n₁ A : ℕ} (hn₁ : 1 ≤ n₁) (hA : 1 ≤ A) :
    Fin A ⊕ {i : Fin n₁ // 1 ≤ (i : ℕ)} ≃ Fin (n₁ + A - 1) where
  toFun
    | Sum.inl l => ⟨(l : ℕ), by omega⟩
    | Sum.inr i => ⟨(i.1 : ℕ) + A - 1, by have := i.1.isLt; omega⟩
  invFun k := if hk : (k : ℕ) < A then Sum.inl ⟨(k : ℕ), hk⟩
    else Sum.inr ⟨⟨(k : ℕ) + 1 - A, by omega⟩, by dsimp; omega⟩
  left_inv
    | Sum.inl l => by simp [l.isLt]
    | Sum.inr ⟨i, hi⟩ => by
      have hnot : ¬ ((i : ℕ) + A - 1 < A) := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]; ext; dsimp; omega
  right_inv k := by
    by_cases hk : (k : ℕ) < A
    · simp [hk]
    · simp only [hk, ↓reduceDIte]; ext; dsimp; omega

/-- Splitting the first neuron of a hidden layer into `A` neurons via `splitFirstWeight0`,
`splitFirstBias0`, and `splitFirstWeight1` preserves the two-layer composite operator whenever the
hidden-layer activation `σ₀` satisfies `IsRefinableWith σ₀ A τ a`. -/
theorem layerOp_comp_splitFirst {n₀ n₁ n₂ A : ℕ} (hn₁ : 1 ≤ n₁)
    {σ₀ σ₁ : ℝ → ℝ} {τ : ℝ} {a : Fin A → ℝ} (hσ₀ : IsRefinableWith σ₀ A τ a)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (b₀ : Fin n₁ → ℝ) (b₁ : Fin n₂ → ℝ) :
    layerOp σ₁ W₁ b₁ ∘ layerOp σ₀ W₀ b₀ =
      layerOp σ₁ (splitFirstWeight1 hn₁ a W₁) b₁ ∘
        layerOp σ₀ (splitFirstWeight0 hn₁ A W₀) (splitFirstBias0 hn₁ A τ b₀) := by
  have hA : 1 ≤ A := hσ₀.one_le
  let i₀ : Fin n₁ := ⟨0, hn₁⟩
  funext x r; simp only [Function.comp_apply, layerOp_apply]; congr 1; congr 1
  simp only [mulVec, dotProduct]
  rw [← (splitFirstEquiv hn₁ hA).sum_comp, Fintype.sum_sum_type]
  have hS : (∑ l : Fin A, splitFirstWeight1 hn₁ a W₁ r (splitFirstEquiv hn₁ hA (Sum.inl l)) *
        layerOp σ₀ (splitFirstWeight0 hn₁ A W₀) (splitFirstBias0 hn₁ A τ b₀) x
          (splitFirstEquiv hn₁ hA (Sum.inl l))) = W₁ r i₀ * layerOp σ₀ W₀ b₀ x i₀ := by
    rw [layerOp_apply, hσ₀.eq_sum ((W₀ *ᵥ x) i₀ + b₀ i₀), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [splitFirstEquiv, i₀]
    rw [splitFirstWeight1_apply_subd, layerOp_apply, splitFirstBias0_apply_subd]
    have hmul : ((splitFirstWeight0 hn₁ A W₀ *ᵥ x) ⟨(l : ℕ), by omega⟩) =
        2 * (W₀ *ᵥ x) ⟨0, hn₁⟩ := by
      simp only [mulVec, dotProduct, splitFirstWeight0_apply_subd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have harg : 2 * (W₀ *ᵥ x) ⟨0, hn₁⟩ + (2 * b₀ ⟨0, hn₁⟩ + τ - (l : ℕ)) =
        2 * ((W₀ *ᵥ x) ⟨0, hn₁⟩ + b₀ ⟨0, hn₁⟩) + τ - (l : ℕ) := by ring
    rw [hmul, harg]; ring
  have hT : (∑ i : {i : Fin n₁ // 1 ≤ (i : ℕ)},
        splitFirstWeight1 hn₁ a W₁ r (splitFirstEquiv hn₁ hA (Sum.inr i)) *
          layerOp σ₀ (splitFirstWeight0 hn₁ A W₀) (splitFirstBias0 hn₁ A τ b₀) x
            (splitFirstEquiv hn₁ hA (Sum.inr i))) =
        ∑ i ∈ Finset.univ.erase i₀, W₁ r i * layerOp σ₀ W₀ b₀ x i := by
    symm
    refine Finset.sum_bij (fun i hi ↦ ⟨i, by
        have hv : (i : ℕ) ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0); omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_erase.mpr ⟨fun h0 ↦ by
        have hv := congrArg Fin.val h0; dsimp [i₀] at hv; omega, Finset.mem_univ _⟩, rfl⟩) ?_
    intro i hi
    have hi1 : 1 ≤ (i : ℕ) := by
      have hv : (i : ℕ) ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0); omega
    dsimp [splitFirstEquiv]
    rw [splitFirstWeight1_apply_rest hn₁ hA a W₁ r hi1]; congr 1
    simp only [layerOp_apply, splitFirstBias0_apply_rest hn₁ hA τ b₀ hi1]; congr 2
    simp only [mulVec, dotProduct, splitFirstWeight0_apply_rest hn₁ hA W₀ hi1]
  rw [hS, hT]
  exact (Finset.add_sum_erase Finset.univ
    (fun i ↦ W₁ r i * layerOp σ₀ W₀ b₀ x i) (Finset.mem_univ i₀)).symm

end SplitFirst

/-! ### Splitting Every Neuron in a Layer -/

section SplitAll

/-- Updated first-layer weight matrix in `ℝ^{(A * n₁) × n₀}` obtained by splitting every neuron
`i : Fin n₁` into `A` scaled copies `2 W₀_{i, :}` at indices `A * i + l` (`l : Fin A`). -/
def splitAllWeight0 {n₀ n₁ : ℕ} (A : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) : Matrix (Fin (A * n₁)) (Fin n₀) ℝ :=
  Matrix.of fun k j ↦ 2 * W₀ ⟨(k : ℕ) / A, Nat.div_lt_of_lt_mul k.isLt⟩ j

/-- Updated first-layer bias vector in `ℝ^{A * n₁}` obtained by splitting every neuron
`i : Fin n₁` into `A` shifted copies `2 b₀_i + τ - l` at indices `A * i + l` (`l : Fin A`). -/
def splitAllBias0 {n₁ : ℕ} (A : ℕ) (τ : ℝ) (b₀ : Fin n₁ → ℝ) : Fin (A * n₁) → ℝ :=
  fun k ↦ 2 * b₀ ⟨(k : ℕ) / A, Nat.div_lt_of_lt_mul k.isLt⟩ + τ - (((k : ℕ) % A : ℕ) : ℝ)

/-- Updated second-layer weight matrix in `ℝ^{n₂ × (A * n₁)}` replacing column `i : Fin n₁` with
`A` weighted copies `a_l W₁_{:, i}` at indices `A * i + l` (`l : Fin A`). -/
def splitAllWeight1 {n₁ n₂ A : ℕ} (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) : Matrix (Fin n₂) (Fin (A * n₁)) ℝ :=
  Matrix.of fun r k ↦
    a ⟨(k : ℕ) % A, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by
        have hk := k.isLt; simp [h] at hk)⟩ *
      W₁ r ⟨(k : ℕ) / A, Nat.div_lt_of_lt_mul k.isLt⟩

/-- Index bound `A * i + l < A * n₁` for `i : Fin n₁` and `l : Fin A`. -/
theorem mul_add_lt_mul_of_fin {n₁ A : ℕ} (i : Fin n₁) (l : Fin A) :
    A * (i : ℕ) + (l : ℕ) < A * n₁ := by
  have hi : (i : ℕ) + 1 ≤ n₁ := i.isLt; have hl : (l : ℕ) < A := l.isLt
  calc A * (i : ℕ) + (l : ℕ) < A * (i : ℕ) + A := by omega
    _ = A * ((i : ℕ) + 1) := by ring
    _ ≤ A * n₁ := Nat.mul_le_mul_left A hi

private lemma mul_add_div_eq_of_fin {n₁ A : ℕ} (i : Fin n₁) (l : Fin A) :
    (A * (i : ℕ) + (l : ℕ)) / A = (i : ℕ) := by
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt l.isLt), Nat.div_eq_of_lt l.isLt, add_zero]

private lemma mul_add_mod_eq_of_fin {n₁ A : ℕ} (i : Fin n₁) (l : Fin A) :
    (A * (i : ℕ) + (l : ℕ)) % A = (l : ℕ) := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]

@[simp, grind =]
theorem splitAllWeight0_apply {n₀ n₁ A : ℕ} (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (i : Fin n₁)
    (l : Fin A) (hk : A * (i : ℕ) + (l : ℕ) < A * n₁ := mul_add_lt_mul_of_fin i l) (j : Fin n₀) :
    splitAllWeight0 A W₀ ⟨A * (i : ℕ) + (l : ℕ), hk⟩ j = 2 * W₀ i j := by
  simp only [splitAllWeight0, of_apply]; congr 2; ext; exact mul_add_div_eq_of_fin i l

/-- Row formula for `splitAllWeight0` at index `A * i + l`. -/
theorem splitAllWeight0_row {n₀ n₁ A : ℕ} (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (i : Fin n₁)
    (l : Fin A) (hk : A * (i : ℕ) + (l : ℕ) < A * n₁ := mul_add_lt_mul_of_fin i l) :
    splitAllWeight0 A W₀ ⟨A * (i : ℕ) + (l : ℕ), hk⟩ = 2 • W₀ i := by
  ext j; simp [two_smul, two_mul]

@[simp, grind =]
theorem splitAllBias0_apply {n₁ A : ℕ} (τ : ℝ) (b₀ : Fin n₁ → ℝ) (i : Fin n₁) (l : Fin A)
    (hk : A * (i : ℕ) + (l : ℕ) < A * n₁ := mul_add_lt_mul_of_fin i l) :
    splitAllBias0 A τ b₀ ⟨A * (i : ℕ) + (l : ℕ), hk⟩ = 2 * b₀ i + τ - (l : ℕ) := by
  simp only [splitAllBias0]
  have hdiv : (⟨(A * (i : ℕ) + (l : ℕ)) / A, Nat.div_lt_of_lt_mul hk⟩ : Fin n₁) = i :=
    Fin.ext (mul_add_div_eq_of_fin i l)
  rw [hdiv, mul_add_mod_eq_of_fin i l]

@[simp, grind =]
theorem splitAllWeight1_apply {n₁ n₂ A : ℕ} (a : Fin A → ℝ) (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (r : Fin n₂) (i : Fin n₁) (l : Fin A)
    (hk : A * (i : ℕ) + (l : ℕ) < A * n₁ := mul_add_lt_mul_of_fin i l) :
    splitAllWeight1 a W₁ r ⟨A * (i : ℕ) + (l : ℕ), hk⟩ = a l * W₁ r i := by
  simp only [splitAllWeight1, of_apply]; congr 1
  · congr 1; exact Fin.ext (mul_add_mod_eq_of_fin i l)
  · congr 1; exact Fin.ext (mul_add_div_eq_of_fin i l)

/-- Column formula for `splitAllWeight1` at index `A * i + l`. -/
theorem splitAllWeight1_col {n₁ n₂ A : ℕ} (a : Fin A → ℝ) (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (i : Fin n₁) (l : Fin A) (hk : A * (i : ℕ) + (l : ℕ) < A * n₁ := mul_add_lt_mul_of_fin i l) :
    (fun r ↦ splitAllWeight1 a W₁ r ⟨A * (i : ℕ) + (l : ℕ), hk⟩) = a l • fun r ↦ W₁ r i := by
  funext r; simp

private def splitAllEquiv (n₁ A : ℕ) : Fin n₁ × Fin A ≃ Fin (A * n₁) where
  toFun p := ⟨A * (p.1 : ℕ) + (p.2 : ℕ), mul_add_lt_mul_of_fin p.1 p.2⟩
  invFun k := (⟨(k : ℕ) / A, Nat.div_lt_of_lt_mul k.isLt⟩,
    ⟨(k : ℕ) % A, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by have hk := k.isLt; simp [h] at hk)⟩)
  left_inv p := by ext; exacts [mul_add_div_eq_of_fin p.1 p.2, mul_add_mod_eq_of_fin p.1 p.2]
  right_inv k := by ext; exact Nat.div_add_mod (k : ℕ) A

/-- Splitting every neuron of a hidden layer into `A` neurons (multiplying the layer width by `A`)
via `splitAllWeight0`, `splitAllBias0`, and `splitAllWeight1` preserves the two-layer composite
operator for all dimensions `n₀, n₁, n₂ : ℕ` whenever `IsRefinableWith σ₀ A τ a`. -/
theorem layerOp_comp_splitAll {n₀ n₁ n₂ A : ℕ}
    {σ₀ σ₁ : ℝ → ℝ} {τ : ℝ} {a : Fin A → ℝ} (hσ₀ : IsRefinableWith σ₀ A τ a)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (b₀ : Fin n₁ → ℝ) (b₁ : Fin n₂ → ℝ) :
    layerOp σ₁ W₁ b₁ ∘ layerOp σ₀ W₀ b₀ =
      layerOp σ₁ (splitAllWeight1 a W₁) b₁ ∘
        layerOp σ₀ (splitAllWeight0 A W₀) (splitAllBias0 A τ b₀) := by
  funext x r; simp only [Function.comp_apply, layerOp_apply]; congr 1; congr 1
  simp only [mulVec, dotProduct]
  rw [← (splitAllEquiv n₁ A).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [layerOp_apply, hσ₀.eq_sum ((W₀ *ᵥ x) i + b₀ i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp [splitAllEquiv]
  rw [splitAllWeight1_apply, layerOp_apply, splitAllBias0_apply]
  have hmul : ((splitAllWeight0 A W₀ *ᵥ x) ⟨A * (i : ℕ) + (l : ℕ), mul_add_lt_mul_of_fin i l⟩) =
      2 * (W₀ *ᵥ x) i := by
    simp only [mulVec, dotProduct, splitAllWeight0_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have harg : 2 * (W₀ *ᵥ x) i + (2 * b₀ i + τ - (l : ℕ)) =
      2 * ((W₀ *ᵥ x) i + b₀ i) + τ - (l : ℕ) := by ring
  rw [hmul, harg]; ring

end SplitAll

/-! ### Splitting an Arbitrary Subset of Neurons in a Layer -/

section SplitSubset

/-- Layer width `n₁ + |Ω| * (A - 1)` obtained after splitting each neuron `i ∈ Ω` into `A`
subunits while retaining each neuron `i ∉ Ω`. -/
def splitSubsetWidth (n₁ A : ℕ) (Ω : Finset (Fin n₁)) : ℕ :=
  n₁ + Ω.card * (A - 1)

theorem splitSubsetWidth_def (n₁ A : ℕ) (Ω : Finset (Fin n₁)) :
    splitSubsetWidth n₁ A Ω = n₁ + Ω.card * (A - 1) := rfl

/-- Starting index in `Fin (splitSubsetWidth n₁ A Ω)` assigned to original neuron `i : Fin n₁`
when iterating through `i = 0, …, n₁ - 1` and expanding each `j ∈ Ω` into `A` subunits. -/
def splitSubsetOffset {n₁ : ℕ} (A : ℕ) (Ω : Finset (Fin n₁)) (i : Fin n₁) : ℕ :=
  (i : ℕ) + (Ω.filter (· < i)).card * (A - 1)

theorem splitSubsetOffset_def {n₁ : ℕ} (A : ℕ) (Ω : Finset (Fin n₁)) (i : Fin n₁) :
    splitSubsetOffset A Ω i = (i : ℕ) + (Ω.filter (· < i)).card * (A - 1) := rfl

private def splitSubsetBlockLen {n₁ : ℕ} (A : ℕ) (Ω : Finset (Fin n₁)) (i : Fin n₁) : ℕ :=
  1 + if i ∈ Ω then A - 1 else 0

private def splitSubsetEnd {n₁ : ℕ} (A : ℕ) (Ω : Finset (Fin n₁)) (i : Fin n₁) : ℕ :=
  splitSubsetOffset A Ω i + splitSubsetBlockLen A Ω i

/-- For every neuron `i : Fin n₁`, `splitSubsetOffset A Ω i < splitSubsetWidth n₁ A Ω`. -/
theorem splitSubsetOffset_lt_width {n₁ A : ℕ} (Ω : Finset (Fin n₁)) (i : Fin n₁) :
    splitSubsetOffset A Ω i < splitSubsetWidth n₁ A Ω := by
  have hmul := Nat.mul_le_mul_right (A - 1) (Finset.card_filter_le Ω (· < i))
  have hi := i.isLt
  simp only [splitSubsetOffset, splitSubsetWidth]; omega

/-- For every `i ∈ Ω` and `l : Fin A`, `splitSubsetOffset A Ω i + l < splitSubsetWidth n₁ A Ω`. -/
theorem splitSubsetOffset_add_lt_width {n₁ A : ℕ} {Ω : Finset (Fin n₁)} {i : Fin n₁}
    (hi : i ∈ Ω) (l : Fin A) :
    splitSubsetOffset A Ω i + (l : ℕ) < splitSubsetWidth n₁ A Ω := by
  have hnot : i ∉ Ω.filter (· < i) := by simp
  have hsub : insert i (Ω.filter (· < i)) ⊆ Ω := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'; exacts [hi, (Finset.mem_filter.mp hx').1]
  have hcard : (Ω.filter (· < i)).card + 1 ≤ Ω.card := by
    simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub
  have hmul := Nat.mul_le_mul_right (A - 1) hcard
  have heq : (Ω.filter (· < i)).card * (A - 1) + (A - 1) =
      ((Ω.filter (· < i)).card + 1) * (A - 1) := by ring
  have hl := l.isLt; have hi_lt := i.isLt
  simp only [splitSubsetOffset, splitSubsetWidth]; omega

private lemma splitSubsetEnd_le_offset_of_lt {n₁ : ℕ} (A : ℕ) (Ω : Finset (Fin n₁))
    {j₁ j₂ : Fin n₁} (hlt : j₁ < j₂) :
    splitSubsetEnd A Ω j₁ ≤ splitSubsetOffset A Ω j₂ := by
  have hj : (j₁ : ℕ) + 1 ≤ (j₂ : ℕ) := hlt
  by_cases hj₁ : j₁ ∈ Ω
  · have hnot : j₁ ∉ Ω.filter (· < j₁) := by simp
    have hsub : insert j₁ (Ω.filter (· < j₁)) ⊆ Ω.filter (· < j₂) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨hj₁, hlt⟩
      · exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx').1, (Finset.mem_filter.mp hx').2.trans hlt⟩
    have hcard : (Ω.filter (· < j₁)).card + 1 ≤ (Ω.filter (· < j₂)).card := by
      simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub
    have hmul := Nat.mul_le_mul_right (A - 1) hcard
    have heq : (Ω.filter (· < j₁)).card * (A - 1) + (A - 1) =
        ((Ω.filter (· < j₁)).card + 1) * (A - 1) := by ring
    simp only [splitSubsetEnd, splitSubsetOffset, splitSubsetBlockLen, hj₁, ↓reduceIte]; omega
  · have hsub : Ω.filter (· < j₁) ⊆ Ω.filter (· < j₂) := fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩
    have hmul := Nat.mul_le_mul_right (A - 1) (Finset.card_le_card hsub)
    simp only [splitSubsetEnd, splitSubsetOffset, splitSubsetBlockLen, hj₁, ↓reduceIte]; omega

private def splitSubsetToFin (n₁ A : ℕ) (Ω : Finset (Fin n₁))
    (p : Σ i : Fin n₁, Fin (splitSubsetBlockLen A Ω i)) : Fin (splitSubsetWidth n₁ A Ω) :=
  ⟨splitSubsetOffset A Ω p.1 + (p.2 : ℕ), by
    set m : ℕ := (p.2 : ℕ)
    have hm_lt : m < splitSubsetBlockLen A Ω p.1 := p.2.isLt
    by_cases h : p.1 ∈ Ω ∧ 1 ≤ A
    · simp only [splitSubsetBlockLen, h.1, ↓reduceIte] at hm_lt
      exact splitSubsetOffset_add_lt_width h.1 ⟨m, by omega⟩
    · have hlen : splitSubsetBlockLen A Ω p.1 = 1 := by
        by_cases hm : p.1 ∈ Ω
        · have hA0 : A = 0 := by have : ¬ 1 ≤ A := fun h1 ↦ h ⟨hm, h1⟩; omega
          simp [splitSubsetBlockLen, hm, hA0]
        · simp [splitSubsetBlockLen, hm]
      rw [hlen] at hm_lt
      have hm0 : m = 0 := by omega
      change splitSubsetOffset A Ω p.1 + m < splitSubsetWidth n₁ A Ω
      rw [hm0, add_zero]
      exact splitSubsetOffset_lt_width Ω p.1⟩

private lemma splitSubsetToFin_bijective (n₁ A : ℕ) (Ω : Finset (Fin n₁)) :
    Function.Bijective (splitSubsetToFin n₁ A Ω) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
    have hv : splitSubsetOffset A Ω i₁ + (r₁ : ℕ) = splitSubsetOffset A Ω i₂ + (r₂ : ℕ) :=
      Fin.mk.inj heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hle := splitSubsetEnd_le_offset_of_lt A Ω hlt
      have hr₁ := r₁.isLt; simp only [splitSubsetEnd] at hle; omega
    · have hr_eq : r₁ = r₂ := Fin.ext (by omega)
      subst hr_eq; rfl
    · have hle := splitSubsetEnd_le_offset_of_lt A Ω hgt
      have hr₂ := r₂.isLt; simp only [splitSubsetEnd] at hle; omega
  · simp_rw [Fintype.card_sigma, Fintype.card_fin, splitSubsetBlockLen, splitSubsetWidth]
    simp [Finset.sum_add_distrib]

/-- Count of original neurons whose subdivided block ends at or before `k` is strictly less than
`n₁` whenever `k < splitSubsetWidth n₁ A Ω`. -/
theorem splitSubsetOffset_filter_card_lt {n₁ A : ℕ} (Ω : Finset (Fin n₁))
    (k : Fin (splitSubsetWidth n₁ A Ω)) :
    (Finset.univ.filter fun j : Fin n₁ ↦
      splitSubsetOffset A Ω j + (1 + if j ∈ Ω then A - 1 else 0) ≤ (k : ℕ)).card < n₁ := by
  obtain ⟨⟨i, r⟩, hkr⟩ := (splitSubsetToFin_bijective n₁ A Ω).2 k
  have hv : splitSubsetOffset A Ω i + (r : ℕ) = (k : ℕ) := congrArg Fin.val hkr
  have hr := r.isLt; simp only [splitSubsetBlockLen] at hr
  have hss : (Finset.univ.filter fun j : Fin n₁ ↦
      splitSubsetOffset A Ω j + (1 + if j ∈ Ω then A - 1 else 0) ≤ (k : ℕ)) ⊂ Finset.univ :=
    Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, by omega⟩
  simpa using Finset.card_lt_card hss

/-- Parent neuron index in `Fin n₁` corresponding to output coordinate `k` under subset
subdivision. -/
def splitSubsetNeuronIdx {n₁ A : ℕ} (Ω : Finset (Fin n₁))
    (k : Fin (splitSubsetWidth n₁ A Ω)) : Fin n₁ :=
  ⟨(Finset.univ.filter fun j : Fin n₁ ↦
      splitSubsetOffset A Ω j + (1 + if j ∈ Ω then A - 1 else 0) ≤ (k : ℕ)).card,
    splitSubsetOffset_filter_card_lt Ω k⟩

private lemma splitSubsetNeuronIdx_eq_of_mem_range {n₁ A : ℕ} (Ω : Finset (Fin n₁))
    (k : Fin (splitSubsetWidth n₁ A Ω)) (i : Fin n₁)
    (hlo : splitSubsetOffset A Ω i ≤ (k : ℕ)) (hhi : (k : ℕ) < splitSubsetEnd A Ω i) :
    splitSubsetNeuronIdx Ω k = i := by
  ext; simp only [splitSubsetNeuronIdx]
  have hflt : (Finset.univ.filter fun j : Fin n₁ ↦
      splitSubsetOffset A Ω j + (1 + if j ∈ Ω then A - 1 else 0) ≤ (k : ℕ)) = Finset.Iio i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    refine ⟨fun hle ↦ ?_, fun hlt ↦ (splitSubsetEnd_le_offset_of_lt A Ω hlt).trans hlo⟩
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
    · simp only [splitSubsetEnd, splitSubsetBlockLen] at hhi; omega
    · have h1 := splitSubsetEnd_le_offset_of_lt A Ω hlt
      simp only [splitSubsetEnd, splitSubsetBlockLen] at h1 hhi; omega
  rw [hflt, Fin.card_Iio]

/-- Updated first-layer weight matrix in `ℝ^{(splitSubsetWidth n₁ A Ω) × n₀}` splitting each
`i ∈ Ω` into `A` copies of `2 W₀_{i, :}` and retaining `W₀_{i, :}` when `i ∉ Ω`. -/
def splitSubsetWeight0 {n₀ n₁ : ℕ} (A : ℕ) (Ω : Finset (Fin n₁))
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) : Matrix (Fin (splitSubsetWidth n₁ A Ω)) (Fin n₀) ℝ :=
  Matrix.of fun k j ↦ let i := splitSubsetNeuronIdx Ω k; if i ∈ Ω then 2 * W₀ i j else W₀ i j

/-- Updated first-layer bias vector in `ℝ^{splitSubsetWidth n₁ A Ω}` splitting each `i ∈ Ω` into
`A` copies `2 b₀_i + τ - l` and retaining `b₀_i` when `i ∉ Ω`. -/
def splitSubsetBias0 {n₁ : ℕ} (A : ℕ) (Ω : Finset (Fin n₁)) (τ : ℝ)
    (b₀ : Fin n₁ → ℝ) : Fin (splitSubsetWidth n₁ A Ω) → ℝ :=
  fun k ↦ let i := splitSubsetNeuronIdx Ω k
    if i ∈ Ω then 2 * b₀ i + τ - (((k : ℕ) - splitSubsetOffset A Ω i : ℕ) : ℝ) else b₀ i

/-- Updated second-layer weight matrix in `ℝ^{n₂ × (splitSubsetWidth n₁ A Ω)}` replacing column `i`
by `a_l W₁_{:, i}` (`l : Fin A`) when `i ∈ Ω` and retaining `W₁_{:, i}` when `i ∉ Ω`. -/
def splitSubsetWeight1 {n₁ n₂ A : ℕ} (Ω : Finset (Fin n₁)) (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) : Matrix (Fin n₂) (Fin (splitSubsetWidth n₁ A Ω)) ℝ :=
  Matrix.of fun r k ↦ let i := splitSubsetNeuronIdx Ω k
    if i ∈ Ω then
      if hl : (k : ℕ) - splitSubsetOffset A Ω i < A then
        a ⟨(k : ℕ) - splitSubsetOffset A Ω i, hl⟩ * W₁ r i else 0
    else W₁ r i

@[simp, grind =]
theorem splitSubsetNeuronIdx_subd {n₁ A : ℕ} {Ω : Finset (Fin n₁)} {i : Fin n₁} (hi : i ∈ Ω)
    (l : Fin A) (hk : splitSubsetOffset A Ω i + (l : ℕ) < splitSubsetWidth n₁ A Ω :=
      splitSubsetOffset_add_lt_width hi l) :
    splitSubsetNeuronIdx Ω ⟨splitSubsetOffset A Ω i + (l : ℕ), hk⟩ = i :=
  splitSubsetNeuronIdx_eq_of_mem_range Ω _ i (Nat.le_add_right _ _) (by
    have hl := l.isLt; simp only [splitSubsetEnd, splitSubsetBlockLen, hi, ↓reduceIte]; omega)

@[simp, grind =]
theorem splitSubsetNeuronIdx_retain {n₁ A : ℕ} {Ω : Finset (Fin n₁)} {i : Fin n₁} (hi : i ∉ Ω)
    (hk : splitSubsetOffset A Ω i < splitSubsetWidth n₁ A Ω := splitSubsetOffset_lt_width Ω i) :
    splitSubsetNeuronIdx Ω ⟨splitSubsetOffset A Ω i, hk⟩ = i :=
  splitSubsetNeuronIdx_eq_of_mem_range Ω _ i le_rfl
    (by simp [splitSubsetEnd, splitSubsetBlockLen, hi])

@[simp, grind =]
theorem splitSubsetWeight0_apply_subd {n₀ n₁ A : ℕ} {Ω : Finset (Fin n₁)}
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) {i : Fin n₁} (hi : i ∈ Ω) (l : Fin A)
    (hk : splitSubsetOffset A Ω i + (l : ℕ) < splitSubsetWidth n₁ A Ω :=
      splitSubsetOffset_add_lt_width hi l) (j : Fin n₀) :
    splitSubsetWeight0 A Ω W₀ ⟨splitSubsetOffset A Ω i + (l : ℕ), hk⟩ j = 2 * W₀ i j := by
  simp [splitSubsetWeight0, hi]

@[simp, grind =]
theorem splitSubsetWeight0_apply_retain {n₀ n₁ A : ℕ} {Ω : Finset (Fin n₁)}
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) {i : Fin n₁} (hi : i ∉ Ω)
    (hk : splitSubsetOffset A Ω i < splitSubsetWidth n₁ A Ω := splitSubsetOffset_lt_width Ω i)
    (j : Fin n₀) : splitSubsetWeight0 A Ω W₀ ⟨splitSubsetOffset A Ω i, hk⟩ j = W₀ i j := by
  simp [splitSubsetWeight0, hi]

@[simp, grind =]
theorem splitSubsetBias0_apply_subd {n₁ A : ℕ} {Ω : Finset (Fin n₁)} (τ : ℝ) (b₀ : Fin n₁ → ℝ)
    {i : Fin n₁} (hi : i ∈ Ω) (l : Fin A)
    (hk : splitSubsetOffset A Ω i + (l : ℕ) < splitSubsetWidth n₁ A Ω :=
      splitSubsetOffset_add_lt_width hi l) :
    splitSubsetBias0 A Ω τ b₀ ⟨splitSubsetOffset A Ω i + (l : ℕ), hk⟩ = 2 * b₀ i + τ - (l : ℕ) := by
  simp [splitSubsetBias0, hi]

@[simp, grind =]
theorem splitSubsetBias0_apply_retain {n₁ A : ℕ} {Ω : Finset (Fin n₁)} (τ : ℝ) (b₀ : Fin n₁ → ℝ)
    {i : Fin n₁} (hi : i ∉ Ω)
    (hk : splitSubsetOffset A Ω i < splitSubsetWidth n₁ A Ω := splitSubsetOffset_lt_width Ω i) :
    splitSubsetBias0 A Ω τ b₀ ⟨splitSubsetOffset A Ω i, hk⟩ = b₀ i := by simp [splitSubsetBias0, hi]

@[simp, grind =]
theorem splitSubsetWeight1_apply_subd {n₁ n₂ A : ℕ} {Ω : Finset (Fin n₁)} (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (r : Fin n₂) {i : Fin n₁} (hi : i ∈ Ω) (l : Fin A)
    (hk : splitSubsetOffset A Ω i + (l : ℕ) < splitSubsetWidth n₁ A Ω :=
      splitSubsetOffset_add_lt_width hi l) :
    splitSubsetWeight1 Ω a W₁ r ⟨splitSubsetOffset A Ω i + (l : ℕ), hk⟩ = a l * W₁ r i := by
  simp [splitSubsetWeight1, hi, l.isLt]

@[simp, grind =]
theorem splitSubsetWeight1_apply_retain {n₁ n₂ A : ℕ} {Ω : Finset (Fin n₁)} (a : Fin A → ℝ)
    (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (r : Fin n₂) {i : Fin n₁} (hi : i ∉ Ω)
    (hk : splitSubsetOffset A Ω i < splitSubsetWidth n₁ A Ω := splitSubsetOffset_lt_width Ω i) :
    splitSubsetWeight1 Ω a W₁ r ⟨splitSubsetOffset A Ω i, hk⟩ = W₁ r i := by
  simp [splitSubsetWeight1, hi]

private noncomputable def splitSubsetSigmaEquiv (n₁ A : ℕ) (Ω : Finset (Fin n₁)) :
    (Σ i : Fin n₁, Fin (splitSubsetBlockLen A Ω i)) ≃ Fin (splitSubsetWidth n₁ A Ω) :=
  Equiv.ofBijective (splitSubsetToFin n₁ A Ω) (splitSubsetToFin_bijective n₁ A Ω)

/-- Splitting an arbitrary subset `Ω : Finset (Fin n₁)` of neurons in a hidden layer via
`splitSubsetWeight0`, `splitSubsetBias0`, and `splitSubsetWeight1` preserves the two-layer
composite operator identically whenever `IsRefinableWith σ₀ A τ a`. -/
theorem layerOp_comp_splitSubset {n₀ n₁ n₂ A : ℕ} (Ω : Finset (Fin n₁))
    {σ₀ σ₁ : ℝ → ℝ} {τ : ℝ} {a : Fin A → ℝ} (hσ₀ : IsRefinableWith σ₀ A τ a)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (b₀ : Fin n₁ → ℝ) (b₁ : Fin n₂ → ℝ) :
    layerOp σ₁ W₁ b₁ ∘ layerOp σ₀ W₀ b₀ =
      layerOp σ₁ (splitSubsetWeight1 Ω a W₁) b₁ ∘
        layerOp σ₀ (splitSubsetWeight0 A Ω W₀) (splitSubsetBias0 A Ω τ b₀) := by
  have hA : 1 ≤ A := hσ₀.one_le
  funext x r
  simp only [Function.comp_apply, layerOp_apply]
  congr 1; congr 1
  simp only [mulVec, dotProduct]
  rw [← (splitSubsetSigmaEquiv n₁ A Ω).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ Ω
  · have hlen : splitSubsetBlockLen A Ω i = A := by
      simp only [splitSubsetBlockLen, hi, ↓reduceIte]; omega
    rw [layerOp_apply, hσ₀.eq_sum ((W₀ *ᵥ x) i + b₀ i), Finset.mul_sum]
    refine Finset.sum_bij
      (fun s _ ↦ (⟨(s : ℕ), by have := s.isLt; omega⟩ : Fin (splitSubsetBlockLen A Ω i)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
      (fun u _ ↦ ⟨⟨(u : ℕ), by have := u.isLt; omega⟩, Finset.mem_univ _, rfl⟩) ?_
    intro l _
    have hk_eq : splitSubsetSigmaEquiv n₁ A Ω ⟨i, ⟨(l : ℕ), by have := l.isLt; omega⟩⟩ =
        ⟨splitSubsetOffset A Ω i + (l : ℕ), splitSubsetOffset_add_lt_width hi l⟩ := by
      ext; simp [splitSubsetSigmaEquiv, splitSubsetToFin]
    rw [hk_eq, splitSubsetWeight1_apply_subd a W₁ r hi l, layerOp_apply,
      splitSubsetBias0_apply_subd τ b₀ hi l]
    have hmul : ((splitSubsetWeight0 A Ω W₀ *ᵥ x)
        ⟨splitSubsetOffset A Ω i + (l : ℕ), splitSubsetOffset_add_lt_width hi l⟩) =
        2 * (W₀ *ᵥ x) i := by
      simp only [mulVec, dotProduct, splitSubsetWeight0_apply_subd W₀ hi l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have harg : 2 * (W₀ *ᵥ x) i + (2 * b₀ i + τ - (l : ℕ)) =
        2 * ((W₀ *ᵥ x) i + b₀ i) + τ - (l : ℕ) := by ring
    rw [hmul, harg]; ring
  · have hlen : splitSubsetBlockLen A Ω i = 1 := by simp [splitSubsetBlockLen, hi]
    let u₀ : Fin (splitSubsetBlockLen A Ω i) := ⟨0, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (splitSubsetBlockLen A Ω i))) = {u₀} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext; have hu := u.isLt; dsimp [u₀]; omega
    rw [huniv, Finset.sum_singleton]
    have hk : splitSubsetSigmaEquiv n₁ A Ω ⟨i, u₀⟩ =
        ⟨splitSubsetOffset A Ω i, splitSubsetOffset_lt_width Ω i⟩ := by
      ext; simp [splitSubsetSigmaEquiv, splitSubsetToFin, u₀]
    rw [hk, splitSubsetWeight1_apply_retain a W₁ r hi]; congr 1
    simp only [layerOp_apply, splitSubsetBias0_apply_retain τ b₀ hi]; congr 2
    simp only [mulVec, dotProduct, splitSubsetWeight0_apply_retain W₀ hi]

end SplitSubset

end Papers.arxiv_2410_12625
