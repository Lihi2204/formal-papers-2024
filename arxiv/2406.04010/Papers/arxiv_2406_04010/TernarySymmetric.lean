module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of
   fourth order three dimensional symmetric tensors", arXiv:2406.04010,
   https://arxiv.org/abs/2406.04010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Dominance

/-!
# Positive Semidefiniteness and Positive Definiteness of Signed Ternary Quartic Tensors

Formalization of the analytic positive semidefiniteness and positive definiteness criteria for
fourth-order three-dimensional symmetric tensors with unit diagonal entries, unit magnitude
off-diagonal entries of multiplicity types `(3, 1)` and `(2, 1, 1)`, skew-opposite `(3, 1)`/`(1, 3)`
pairs, and uniform `(2, 2)` entries taking critical values `11 / 6`, `2`, `5 / 2`, and `≥ 8 / 3`.

## Main declarations

* Standing hypothesis and canonical tensor constructor: `IsSignedTernaryQuartic`,
  `mkSignedTernaryQuartic`, `isSymmetric_mkSignedTernaryQuartic`,
  `homogForm_mkSignedTernaryQuartic`, `eq_mkSignedTernaryQuartic`,
  `homogForm_eq_of_isSignedTernaryQuartic`, and coordinate sign-flip invariance under
  `allModeMatrixProd (Matrix.diagonal ε)` (`isPosDef_allModeMatrixProd_diagonal_iff`).
* Conditions and sharp coordinate-sign-invariant orbits: `IsPaperCyclicNegConfig` (condition
  `(III)`), `IsSignAlignedCyclicNeg`,
  `isSignAlignedCyclicNeg_iff_exists_signFlip_isPaperCyclicNegConfig`, `IsPaperFiveHalvesConfig`
  (condition `(IV)`), `IsFiveHalvesPosDefConfig`, and
  `isFiveHalvesPosDefConfig_iff_exists_signFlip_isPaperFiveHalvesConfig`.
* Standing-assumption-compliant counterexamples: `signFlipCounterexample`,
  `isSignedTernaryQuartic_signFlipCounterexample`,
  `isPosSemidef_signFlipCounterexample_eleven_sixths`, `isPosDef_signFlipCounterexample_two`, and
  `isPosDef_signFlipCounterexample_five_halves`.
* Main classification criteria: `isPosSemidef_eleven_sixths_iff`,
  `isPosSemidef_eleven_sixths_of_isPaperCyclicNegConfig`, `homogForm_eleven_sixths_eq_zero_iff`,
  `isPosDef_two_iff`, `isPosDef_two_of_isPaperCyclicNegConfig`, `isPosDef_five_halves_iff`,
  `isPosDef_five_halves_of_isPaperFiveHalvesConfig`, `isPosDef_of_eight_thirds_le`, and
  `exists_isSignedTernaryQuartic_isPaperCyclicNegConfig_isPosDef`.

## Source correspondence

* `main.tex`, Section 3 (Theorem 3.1):
  - Standing hypothesis (lines 240–242) -> `IsSignedTernaryQuartic`, `mkSignedTernaryQuartic`,
    `eq_mkSignedTernaryQuartic`, `homogForm_eq_of_isSignedTernaryQuartic`.
  - Condition `(III)` and parts (i)–(ii) (lines 244–248, 269–337) -> `IsPaperCyclicNegConfig`,
    `IsSignAlignedCyclicNeg`, `isSignAlignedCyclicNeg_iff_exists_signFlip_isPaperCyclicNegConfig`,
    `isPosSemidef_eleven_sixths_iff`, `homogForm_eleven_sixths_eq_zero_iff`, `isPosDef_two_iff`.
  - Condition `(IV)` and part (iii) (lines 249–254, 339–364) -> `IsPaperFiveHalvesConfig`,
    `IsFiveHalvesPosDefConfig`,
    `isFiveHalvesPosDefConfig_iff_exists_signFlip_isPaperFiveHalvesConfig`,
    `isPosDef_five_halves_iff`.
  - Part (iv) (lines 255, 366–382) -> `isPosDef_of_eight_thirds_le`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2406_04010

/-! ### Private combinatorial and sorting helpers -/

private lemma countModeIdx_vec4 (a b c d i : Fin 3) :
    CubicTensor.countModeIdx ![a, b, c, d] i =
      (if a = i then 1 else 0) + (if b = i then 1 else 0) +
      (if c = i then 1 else 0) + (if d = i then 1 else 0) := by
  rw [CubicTensor.countModeIdx_def, Fin.sum_univ_four]
  change ((if a = i then 1 else 0) + (if b = i then 1 else 0) +
    (if c = i then 1 else 0) + (if d = i then 1 else 0)) = _
  rfl

private def swapIf (i j : Fin 4) (f : Fin 4 → Fin 3) : Equiv.Perm (Fin 4) :=
  if f j < f i then Equiv.swap i j else 1

private def sort4Perm (f : Fin 4 → Fin 3) : Equiv.Perm (Fin 4) :=
  let f1 := f ∘ swapIf 0 1 f
  let p1 := swapIf 0 1 f
  let f2 := f1 ∘ swapIf 2 3 f1
  let p2 := p1 * swapIf 2 3 f1
  let f3 := f2 ∘ swapIf 0 2 f2
  let p3 := p2 * swapIf 0 2 f2
  let f4 := f3 ∘ swapIf 1 3 f3
  let p4 := p3 * swapIf 1 3 f3
  p4 * swapIf 1 2 f4

private lemma sort4Perm_mono_steps (f : Fin 4 → Fin 3) :
    let g := f ∘ sort4Perm f
    g 0 ≤ g 1 ∧ g 1 ≤ g 2 ∧ g 2 ≤ g 3 := by
  have h0123 : ∀ a b c d : Fin 3,
      let f0 := ![a, b, c, d]
      let g := f0 ∘ sort4Perm f0
      g 0 ≤ g 1 ∧ g 1 ≤ g 2 ∧ g 2 ≤ g 3 := by decide
  have hf : ![f 0, f 1, f 2, f 3] = f := funext fun k ↦ by fin_cases k <;> rfl
  have h := h0123 (f 0) (f 1) (f 2) (f 3)
  rwa [hf] at h

/-! ### Section 1: Standing hypothesis and canonical symmetric constructor -/

/-- Standing hypothesis for fourth-order three-dimensional signed symmetric tensors:
symmetry, `1` on diagonal entries `![i, i, i, i]`, unit magnitude on off-diagonal `(3, 1)` and
`(2, 1, 1)` entries, and skew-opposite `(3, 1)`/`(1, 3)` pairs. -/
def IsSignedTernaryQuartic (T : CubicTensor 4 3 ℝ) : Prop :=
  T.IsSymmetric ∧
    (∀ i : Fin 3, T ![i, i, i, i] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → |T ![i, i, j, k]| = 1) ∧
    (∀ i j : Fin 3, i ≠ j → T ![i, j, j, j] * T ![i, i, i, j] = -1)

/-- Definitional expansion of `IsSignedTernaryQuartic`. -/
theorem isSignedTernaryQuartic_def (T : CubicTensor 4 3 ℝ) :
    IsSignedTernaryQuartic T = (T.IsSymmetric ∧
      (∀ i : Fin 3, T ![i, i, i, i] = 1) ∧
      (∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1) ∧
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → |T ![i, i, j, k]| = 1) ∧
      (∀ i j : Fin 3, i ≠ j → T ![i, j, j, j] * T ![i, i, i, j] = -1)) := rfl

/-- Characterization of `IsSignedTernaryQuartic`. -/
@[simp, grind =] theorem isSignedTernaryQuartic_iff (T : CubicTensor 4 3 ℝ) :
    IsSignedTernaryQuartic T ↔ T.IsSymmetric ∧
      (∀ i : Fin 3, T ![i, i, i, i] = 1) ∧
      (∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1) ∧
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → |T ![i, i, j, k]| = 1) ∧
      (∀ i j : Fin 3, i ≠ j → T ![i, j, j, j] * T ![i, i, i, j] = -1) := Iff.rfl

/-- Canonical symmetric constructor of a signed fourth-order three-dimensional tensor parameterized
by its `(3, 1)` entries `s₁₂, s₁₃, s₂₃`, `(2, 2)` entries `c₁₂, c₁₃, c₂₃`, and `(2, 1, 1)` entries
`u₁, u₂, u₃`. -/
def mkSignedTernaryQuartic (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) : CubicTensor 4 3 ℝ :=
  fun idx ↦
    match (CubicTensor.countModeIdx idx 0, CubicTensor.countModeIdx idx 1,
      CubicTensor.countModeIdx idx 2) with
    | (4, 0, 0) | (0, 4, 0) | (0, 0, 4) => 1
    | (3, 1, 0) => s₁₂ | (1, 3, 0) => -s₁₂
    | (3, 0, 1) => s₁₃ | (1, 0, 3) => -s₁₃
    | (0, 3, 1) => s₂₃ | (0, 1, 3) => -s₂₃
    | (2, 2, 0) => c₁₂ | (2, 0, 2) => c₁₃ | (0, 2, 2) => c₂₃
    | (2, 1, 1) => u₁ | (1, 2, 1) => u₂ | (1, 1, 2) => u₃
    | _ => 0

/-- Definitional expansion of `mkSignedTernaryQuartic`. -/
theorem mkSignedTernaryQuartic_def (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ = fun idx ↦
      match (CubicTensor.countModeIdx idx 0, CubicTensor.countModeIdx idx 1,
        CubicTensor.countModeIdx idx 2) with
      | (4, 0, 0) | (0, 4, 0) | (0, 0, 4) => 1
      | (3, 1, 0) => s₁₂ | (1, 3, 0) => -s₁₂
      | (3, 0, 1) => s₁₃ | (1, 0, 3) => -s₁₃
      | (0, 3, 1) => s₂₃ | (0, 1, 3) => -s₂₃
      | (2, 2, 0) => c₁₂ | (2, 0, 2) => c₁₃ | (0, 2, 2) => c₂₃
      | (2, 1, 1) => u₁ | (1, 2, 1) => u₂ | (1, 1, 2) => u₃
      | _ => 0 := rfl

/-- Every tensor constructed via `mkSignedTernaryQuartic` is symmetric. -/
theorem isSymmetric_mkSignedTernaryQuartic (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    (mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃).IsSymmetric := fun π idx ↦ by
  simp [mkSignedTernaryQuartic]

/-- Diagonal entries `![i, i, i, i]` of `mkSignedTernaryQuartic` equal `1`. -/
@[simp] theorem mkSignedTernaryQuartic_diag (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ)
    (i : Fin 3) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![i, i, i, i] = 1 := by
  fin_cases i <;> simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 0, 0, 1]` of `mkSignedTernaryQuartic` equals `s₁₂`. -/
@[simp] theorem mkSignedTernaryQuartic_0001 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 0, 0, 1] = s₁₂ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 1, 1, 1]` of `mkSignedTernaryQuartic` equals `-s₁₂`. -/
@[simp] theorem mkSignedTernaryQuartic_0111 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 1, 1, 1] = -s₁₂ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 0, 0, 2]` of `mkSignedTernaryQuartic` equals `s₁₃`. -/
@[simp] theorem mkSignedTernaryQuartic_0002 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 0, 0, 2] = s₁₃ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 2, 2, 2]` of `mkSignedTernaryQuartic` equals `-s₁₃`. -/
@[simp] theorem mkSignedTernaryQuartic_0222 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 2, 2, 2] = -s₁₃ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![1, 1, 1, 2]` of `mkSignedTernaryQuartic` equals `s₂₃`. -/
@[simp] theorem mkSignedTernaryQuartic_1112 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![1, 1, 1, 2] = s₂₃ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![1, 2, 2, 2]` of `mkSignedTernaryQuartic` equals `-s₂₃`. -/
@[simp] theorem mkSignedTernaryQuartic_1222 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![1, 2, 2, 2] = -s₂₃ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 0, 1, 1]` of `mkSignedTernaryQuartic` equals `c₁₂`. -/
@[simp] theorem mkSignedTernaryQuartic_0011 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 0, 1, 1] = c₁₂ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 0, 2, 2]` of `mkSignedTernaryQuartic` equals `c₁₃`. -/
@[simp] theorem mkSignedTernaryQuartic_0022 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 0, 2, 2] = c₁₃ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![1, 1, 2, 2]` of `mkSignedTernaryQuartic` equals `c₂₃`. -/
@[simp] theorem mkSignedTernaryQuartic_1122 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![1, 1, 2, 2] = c₂₃ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 0, 1, 2]` of `mkSignedTernaryQuartic` equals `u₁`. -/
@[simp] theorem mkSignedTernaryQuartic_0012 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 0, 1, 2] = u₁ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 1, 1, 2]` of `mkSignedTernaryQuartic` equals `u₂`. -/
@[simp] theorem mkSignedTernaryQuartic_0112 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 1, 1, 2] = u₂ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- Entry `![0, 1, 2, 2]` of `mkSignedTernaryQuartic` equals `u₃`. -/
@[simp] theorem mkSignedTernaryQuartic_0122 (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ ![0, 1, 2, 2] = u₃ := by
  simp [mkSignedTernaryQuartic, countModeIdx_vec4]

private def canon4Tuple (p : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  let g := ![p.1, p.2.1, p.2.2.1, p.2.2.2] ∘ sort4Perm ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  (g 0, g 1, g 2, g 3)

private lemma homogForm_eq_of_isSymmetric {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (x : Fin 3 → ℝ) :
    A.homogForm x =
      A ![0, 0, 0, 0] * x 0 ^ 4 + A ![1, 1, 1, 1] * x 1 ^ 4 + A ![2, 2, 2, 2] * x 2 ^ 4 +
        4 * A ![0, 0, 0, 1] * x 0 ^ 3 * x 1 + 4 * A ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
        4 * A ![0, 0, 0, 2] * x 0 ^ 3 * x 2 + 4 * A ![0, 2, 2, 2] * x 0 * x 2 ^ 3 +
        4 * A ![1, 1, 1, 2] * x 1 ^ 3 * x 2 + 4 * A ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
        6 * (A ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + A ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
          A ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) +
        12 * (A ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + A ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
          A ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
  let e : (Fin 4 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun idx ↦ (idx 0, idx 1, idx 2, idx 3)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun _ ↦ rfl }
  let f : Fin 3 × Fin 3 × Fin 3 × Fin 3 → ℝ :=
    fun p ↦ A ![p.1, p.2.1, p.2.2.1, p.2.2.2] * x p.1 * x p.2.1 * x p.2.2.1 * x p.2.2.2
  have hf_canon : ∀ p, f p = f (canon4Tuple p) := fun p ↦ by
    let idx := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
    let π := sort4Perm idx
    have hidx : ![ (idx ∘ π) 0, (idx ∘ π) 1, (idx ∘ π) 2, (idx ∘ π) 3 ] = idx ∘ π :=
      funext fun k ↦ by fin_cases k <;> rfl
    have hA_eq : A idx = A (idx ∘ π) := (hA π idx).symm
    have hprod_eq : ∏ k : Fin 4, x (idx k) = ∏ k : Fin 4, x ((idx ∘ π) k) :=
      (Equiv.prod_comp π fun k ↦ x (idx k)).symm
    dsimp [f, canon4Tuple]
    change A idx * x (idx 0) * x (idx 1) * x (idx 2) * x (idx 3) =
      A ![(idx ∘ π) 0, (idx ∘ π) 1, (idx ∘ π) 2, (idx ∘ π) 3] *
        x ((idx ∘ π) 0) * x ((idx ∘ π) 1) * x ((idx ∘ π) 2) * x ((idx ∘ π) 3)
    rw [hidx, ← hA_eq]
    have hp1 : x (idx 0) * x (idx 1) * x (idx 2) * x (idx 3) = ∏ k : Fin 4, x (idx k) :=
      (Fin.prod_univ_four (fun k ↦ x (idx k))).symm
    have hp2 : x ((idx ∘ π) 0) * x ((idx ∘ π) 1) * x ((idx ∘ π) 2) * x ((idx ∘ π) 3) =
        ∏ k : Fin 4, x ((idx ∘ π) k) := (Fin.prod_univ_four (fun k ↦ x ((idx ∘ π) k))).symm
    calc A idx * x (idx 0) * x (idx 1) * x (idx 2) * x (idx 3)
        = A idx * (x (idx 0) * x (idx 1) * x (idx 2) * x (idx 3)) := by ring
      _ = A idx * ∏ k : Fin 4, x (idx k) := by rw [hp1]
      _ = A idx * ∏ k : Fin 4, x ((idx ∘ π) k) := by rw [hprod_eq]
      _ = A idx * (x ((idx ∘ π) 0) * x ((idx ∘ π) 1) * x ((idx ∘ π) 2) * x ((idx ∘ π) 3)) := by
        rw [hp2]
      _ = A idx * x ((idx ∘ π) 0) * x ((idx ∘ π) 1) * x ((idx ∘ π) 2) * x ((idx ∘ π) 3) := by ring
  let t : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
    {(0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2), (0, 0, 0, 1), (0, 1, 1, 1), (0, 0, 0, 2),
     (0, 2, 2, 2), (1, 1, 1, 2), (1, 2, 2, 2), (0, 0, 1, 1), (0, 0, 2, 2), (1, 1, 2, 2),
     (0, 0, 1, 2), (0, 1, 1, 2), (0, 1, 2, 2)}
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3)),
      canon4Tuple p ∈ t := by decide
  rw [CubicTensor.homogForm_def, ← Equiv.sum_comp e.symm]
  have hsum_f : (∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      A (e.symm p) * ∏ k : Fin 4, x (e.symm p k)) =
      ∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3, f (canon4Tuple p) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hf_canon p]
    change A ![p.1, p.2.1, p.2.2.1, p.2.2.2] *
        ∏ k : Fin 4, x (![p.1, p.2.1, p.2.2.1, p.2.2.2] k) = _
    rw [Fin.prod_univ_four]
    exact by dsimp [f]; ring
  rw [hsum_f, ← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ f (canon4Tuple p))]
  have hconst : ∀ q ∈ t,
      (∑ p ∈ Finset.univ.filter (fun p ↦ canon4Tuple p = q), f (canon4Tuple p)) =
      ((Finset.univ.filter (fun p ↦ canon4Tuple p = q)).card : ℝ) * f q := fun q _ ↦ by
    calc (∑ p ∈ Finset.univ.filter (fun p ↦ canon4Tuple p = q), f (canon4Tuple p))
        = ∑ _ ∈ Finset.univ.filter (fun p ↦ canon4Tuple p = q), f q :=
          Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      _ = ((Finset.univ.filter (fun p ↦ canon4Tuple p = q)).card : ℝ) * f q := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hconst]
  have hcard : ∀ q ∈ t, (Finset.univ.filter (fun p ↦ canon4Tuple p = q)).card =
      if q.1 = q.2.1 ∧ q.2.1 = q.2.2.1 ∧ q.2.2.1 = q.2.2.2 then 1
      else if (q.1 = q.2.1 ∧ q.2.1 = q.2.2.1) ∨ (q.2.1 = q.2.2.1 ∧ q.2.2.1 = q.2.2.2) then 4
      else if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then 6 else 12 := by decide
  rw [Finset.sum_congr rfl fun q hq ↦ by rw [hcard q hq]]
  dsimp [t]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  dsimp [f]
  norm_num
  ring

/-- Explicit expansion of the homogeneous quartic form of `mkSignedTernaryQuartic` into its 15
symmetric monomials. -/
theorem homogForm_mkSignedTernaryQuartic
    (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) (x : Fin 3 → ℝ) :
    (mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃).homogForm x =
      x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
        4 * s₁₂ * (x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3) +
        4 * s₁₃ * (x 0 ^ 3 * x 2 - x 0 * x 2 ^ 3) +
        4 * s₂₃ * (x 1 ^ 3 * x 2 - x 1 * x 2 ^ 3) +
        6 * (c₁₂ * x 0 ^ 2 * x 1 ^ 2 + c₁₃ * x 0 ^ 2 * x 2 ^ 2 + c₂₃ * x 1 ^ 2 * x 2 ^ 2) +
        12 * (u₁ * x 0 ^ 2 * x 1 * x 2 + u₂ * x 0 * x 1 ^ 2 * x 2 +
          u₃ * x 0 * x 1 * x 2 ^ 2) := by
  rw [homogForm_eq_of_isSymmetric (isSymmetric_mkSignedTernaryQuartic _ _ _ _ _ _ _ _ _)]
  simp only [mkSignedTernaryQuartic_diag, mkSignedTernaryQuartic_0001,
    mkSignedTernaryQuartic_0111, mkSignedTernaryQuartic_0002, mkSignedTernaryQuartic_0222,
    mkSignedTernaryQuartic_1112, mkSignedTernaryQuartic_1222, mkSignedTernaryQuartic_0011,
    mkSignedTernaryQuartic_0022, mkSignedTernaryQuartic_1122, mkSignedTernaryQuartic_0012,
    mkSignedTernaryQuartic_0112, mkSignedTernaryQuartic_0122]
  ring

private lemma neg_of_mul_eq_neg_one_abs_one {a b : ℝ} (ha : |a| = 1) (hab : b * a = -1) :
    b = -a := by
  rcases abs_eq (zero_le_one' ℝ) |>.mp ha with rfl | rfl <;> linarith

/-- Every tensor satisfying `IsSignedTernaryQuartic` is equal to `mkSignedTernaryQuartic` at its
canonical representatives, with all `(3, 1)` and `(2, 1, 1)` representatives lying in `{1, -1}`. -/
theorem eq_mkSignedTernaryQuartic {T : CubicTensor 4 3 ℝ} (hT : IsSignedTernaryQuartic T) :
    T = mkSignedTernaryQuartic (T ![0, 0, 0, 1]) (T ![0, 0, 0, 2]) (T ![1, 1, 1, 2])
      (T ![0, 0, 1, 1]) (T ![0, 0, 2, 2]) (T ![1, 1, 2, 2])
      (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2]) ∧
      T ![0, 0, 0, 1] ∈ ({1, -1} : Set ℝ) ∧
      T ![0, 0, 0, 2] ∈ ({1, -1} : Set ℝ) ∧
      T ![1, 1, 1, 2] ∈ ({1, -1} : Set ℝ) ∧
      T ![0, 0, 1, 2] ∈ ({1, -1} : Set ℝ) ∧
      T ![0, 1, 1, 2] ∈ ({1, -1} : Set ℝ) ∧
      T ![0, 1, 2, 2] ∈ ({1, -1} : Set ℝ) := by
  have hs01 : |T ![0, 0, 0, 1]| = 1 := hT.2.2.1 0 1 (by decide)
  have hs02 : |T ![0, 0, 0, 2]| = 1 := hT.2.2.1 0 2 (by decide)
  have hs12 : |T ![1, 1, 1, 2]| = 1 := hT.2.2.1 1 2 (by decide)
  have hu1 : |T ![0, 0, 1, 2]| = 1 := hT.2.2.2.1 0 1 2 (by decide) (by decide) (by decide)
  have hu2 : |T ![0, 1, 1, 2]| = 1 := by
    have hsym : T ![0, 1, 1, 2] = T ![1, 1, 0, 2] := by
      convert hT.1 (Equiv.swap (0 : Fin 4) 2) ![1, 1, 0, 2] using 2
      ext k; fin_cases k <;> rfl
    rw [hsym]
    exact hT.2.2.2.1 1 0 2 (by decide) (by decide) (by decide)
  have hu3 : |T ![0, 1, 2, 2]| = 1 := by
    have hsym : T ![0, 1, 2, 2] = T ![2, 2, 0, 1] := by
      convert hT.1 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) ![2, 2, 0, 1] using 2
      ext k; fin_cases k <;> rfl
    rw [hsym]
    exact hT.2.2.2.1 2 0 1 (by decide) (by decide) (by decide)
  refine ⟨funext fun idx ↦ ?_,
    abs_eq (zero_le_one' ℝ) |>.mp hs01, abs_eq (zero_le_one' ℝ) |>.mp hs02,
    abs_eq (zero_le_one' ℝ) |>.mp hs12, abs_eq (zero_le_one' ℝ) |>.mp hu1,
    abs_eq (zero_le_one' ℝ) |>.mp hu2, abs_eq (zero_le_one' ℝ) |>.mp hu3⟩
  let jdx := idx ∘ sort4Perm idx
  have hT_eq : T idx = T jdx := (hT.1 (sort4Perm idx) idx).symm
  have hM_eq : mkSignedTernaryQuartic (T ![0, 0, 0, 1]) (T ![0, 0, 0, 2]) (T ![1, 1, 1, 2])
      (T ![0, 0, 1, 1]) (T ![0, 0, 2, 2]) (T ![1, 1, 2, 2])
      (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2]) idx =
      mkSignedTernaryQuartic (T ![0, 0, 0, 1]) (T ![0, 0, 0, 2]) (T ![1, 1, 1, 2])
        (T ![0, 0, 1, 1]) (T ![0, 0, 2, 2]) (T ![1, 1, 2, 2])
        (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2]) jdx :=
    (isSymmetric_mkSignedTernaryQuartic _ _ _ _ _ _ _ _ _ (sort4Perm idx) idx).symm
  rw [hT_eq, hM_eq]
  have hmono := sort4Perm_mono_steps idx
  have hjdx : jdx = ![jdx 0, jdx 1, jdx 2, jdx 3] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hjdx]
  have h15 (a b c d : Fin 3) (h01 : a ≤ b) (h12 : b ≤ c) (h23 : c ≤ d) :
      (a, b, c, d) = (0, 0, 0, 0) ∨ (a, b, c, d) = (0, 0, 0, 1) ∨
      (a, b, c, d) = (0, 0, 0, 2) ∨ (a, b, c, d) = (0, 0, 1, 1) ∨
      (a, b, c, d) = (0, 0, 1, 2) ∨ (a, b, c, d) = (0, 0, 2, 2) ∨
      (a, b, c, d) = (0, 1, 1, 1) ∨ (a, b, c, d) = (0, 1, 1, 2) ∨
      (a, b, c, d) = (0, 1, 2, 2) ∨ (a, b, c, d) = (0, 2, 2, 2) ∨
      (a, b, c, d) = (1, 1, 1, 1) ∨ (a, b, c, d) = (1, 1, 1, 2) ∨
      (a, b, c, d) = (1, 1, 2, 2) ∨ (a, b, c, d) = (1, 2, 2, 2) ∨
      (a, b, c, d) = (2, 2, 2, 2) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd h01 (by decide) | exact absurd h12 (by decide) |
        exact absurd h23 (by decide) | simp
  rcases h15 (jdx 0) (jdx 1) (jdx 2) (jdx 3) hmono.1 hmono.2.1 hmono.2.2 with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  all_goals try (simp [hT.2.1]; done)
  · rw [mkSignedTernaryQuartic_0111]
    exact neg_of_mul_eq_neg_one_abs_one hs01 (hT.2.2.2.2 0 1 (by decide))
  · rw [mkSignedTernaryQuartic_0222]
    exact neg_of_mul_eq_neg_one_abs_one hs02 (hT.2.2.2.2 0 2 (by decide))
  · rw [mkSignedTernaryQuartic_1222]
    exact neg_of_mul_eq_neg_one_abs_one hs12 (hT.2.2.2.2 1 2 (by decide))

/-- Characterization of `IsSignedTernaryQuartic` for tensors built via `mkSignedTernaryQuartic`. -/
theorem isSignedTernaryQuartic_mkSignedTernaryQuartic_iff
    (s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃ : ℝ) :
    IsSignedTernaryQuartic (mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c₁₂ c₁₃ c₂₃ u₁ u₂ u₃) ↔
      |s₁₂| = 1 ∧ |s₁₃| = 1 ∧ |s₂₃| = 1 ∧ |u₁| = 1 ∧ |u₂| = 1 ∧ |u₃| = 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h.2.2.1 0 1 (by decide)
    · simpa using h.2.2.1 0 2 (by decide)
    · simpa using h.2.2.1 1 2 (by decide)
    · simpa using h.2.2.2.1 0 1 2 (by decide) (by decide) (by decide)
    · simpa [mkSignedTernaryQuartic, countModeIdx_vec4] using
        h.2.2.2.1 1 0 2 (by decide) (by decide) (by decide)
    · simpa [mkSignedTernaryQuartic, countModeIdx_vec4] using
        h.2.2.2.1 2 0 1 (by decide) (by decide) (by decide)
  · rintro ⟨hs12, hs13, hs23, hu1, hu2, hu3⟩
    have hsq (a : ℝ) (ha : |a| = 1) : (-a) * a = -1 := by
      rcases abs_eq (zero_le_one' ℝ) |>.mp ha with rfl | rfl <;> norm_num
    refine ⟨isSymmetric_mkSignedTernaryQuartic _ _ _ _ _ _ _ _ _,
      fun i ↦ mkSignedTernaryQuartic_diag _ _ _ _ _ _ _ _ _ i, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        (first | exact absurd rfl hij |
          simp [mkSignedTernaryQuartic, countModeIdx_vec4, hs12, hs13, hs23])
    · intro i j k hij hik hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        (first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
          simp [mkSignedTernaryQuartic, countModeIdx_vec4, hu1, hu2, hu3])
    · intro i j hij
      have h12' : s₁₂ * (-s₁₂) = -1 := by have := hsq s₁₂ hs12; linarith
      have h13' : s₁₃ * (-s₁₃) = -1 := by have := hsq s₁₃ hs13; linarith
      have h23' : s₂₃ * (-s₂₃) = -1 := by have := hsq s₂₃ hs23; linarith
      fin_cases i <;> fin_cases j <;>
        (first | exact absurd rfl hij |
          simp [mkSignedTernaryQuartic, countModeIdx_vec4, hsq s₁₂ hs12, hsq s₁₃ hs13,
            hsq s₂₃ hs23, h12', h13', h23'])

/-- Homogeneous quartic form expansion for any tensor satisfying `IsSignedTernaryQuartic`. -/
theorem homogForm_eq_of_isSignedTernaryQuartic {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (x : Fin 3 → ℝ) :
    T.homogForm x =
      x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
        4 * T ![0, 0, 0, 1] * (x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3) +
        4 * T ![0, 0, 0, 2] * (x 0 ^ 3 * x 2 - x 0 * x 2 ^ 3) +
        4 * T ![1, 1, 1, 2] * (x 1 ^ 3 * x 2 - x 1 * x 2 ^ 3) +
        6 * (T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
          T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
          T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
  have heq := (eq_mkSignedTernaryQuartic hT).1
  conv_lhs => rw [heq]
  exact homogForm_mkSignedTernaryQuartic _ _ _ _ _ _ _ _ _ x

/-! ### Coordinate sign-flip action -/

private lemma eps_sq_eq_one {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i : Fin 3) :
    ε i ^ 2 = 1 := by
  rcases hε i with h | h <;> rw [h] <;> norm_num

private lemma eps_det_ne_zero {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (Matrix.diagonal ε).det ≠ 0 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  have hne (i : Fin 3) : ε i ≠ 0 := by rcases hε i with h | h <;> rw [h] <;> norm_num
  exact mul_ne_zero (mul_ne_zero (hne 0) (hne 1)) (hne 2)

/-- Explicit entry formula for `T.allModeMatrixProd (Matrix.diagonal ε)`. -/
theorem allModeMatrixProd_diagonal_apply (T : CubicTensor 4 3 ℝ) (ε : Fin 3 → ℝ)
    (idx : Fin 4 → Fin 3) :
    (T.allModeMatrixProd (Matrix.diagonal ε)) idx =
      T idx * ε (idx 0) * ε (idx 1) * ε (idx 2) * ε (idx 3) := by
  rw [CubicTensor.allModeMatrixProd_apply, Finset.sum_eq_single idx]
  · simp only [Matrix.diagonal_apply_eq, Fin.prod_univ_four]
    ring
  · intro jdx _ hne
    have ⟨k, hk⟩ : ∃ k : Fin 4, idx k ≠ jdx k := by
      by_contra hall; push Not at hall; exact hne (funext fun k ↦ (hall k).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Coordinate sign flips `Matrix.diagonal ε` (`ε i ∈ {1, -1}`) preserve
`IsSignedTernaryQuartic`. -/
theorem IsSignedTernaryQuartic.allModeMatrixProd_diagonal {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsSignedTernaryQuartic (T.allModeMatrixProd (Matrix.diagonal ε)) := by
  have he2 : ∀ i, ε i ^ 2 = 1 := eps_sq_eq_one hε
  have he_abs : ∀ i, |ε i| = 1 := fun i ↦ by rcases hε i with h | h <;> rw [h] <;> norm_num
  refine ⟨hT.1.allModeMatrixProd _, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j k hij hik hjk ↦ ?_,
    fun i j hij ↦ ?_⟩
  · simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hT.2.1 i]
    have h4 : ε i ^ 4 = 1 := by linear_combination (ε i ^ 2 + 1) * he2 i
    calc 1 * ε i * ε i * ε i * ε i = ε i ^ 4 := by ring
      _ = 1 := h4
  · simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, abs_mul, hT.2.2.1 i j hij, he_abs]
    norm_num
  · simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, abs_mul, hT.2.2.2.1 i j k hij hik hjk, he_abs]
    norm_num
  · simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hmul :
        (T ![i, j, j, j] * ε i * ε j * ε j * ε j) *
          (T ![i, i, i, j] * ε i * ε i * ε i * ε j) =
        (T ![i, j, j, j] * T ![i, i, i, j]) * (ε i ^ 2) ^ 2 * (ε j ^ 2) ^ 2 := by ring
    rw [hmul, hT.2.2.2.2 i j hij, he2 i, he2 j]
    norm_num

/-- Coordinate sign flips `Matrix.diagonal ε` (`ε i ∈ {1, -1}`) preserve all `(2, 2)` entries
`T ![i, i, j, j]`. -/
theorem allModeMatrixProd_diagonal_iijj (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i j : Fin 3) :
    (T.allModeMatrixProd (Matrix.diagonal ε)) ![i, i, j, j] = T ![i, i, j, j] := by
  simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 : T ![i, i, j, j] * ε i * ε i * ε j * ε j =
      T ![i, i, j, j] * ε i ^ 2 * ε j ^ 2 := by ring
  rw [h1, eps_sq_eq_one hε i, eps_sq_eq_one hε j]
  ring

/-- Coordinate sign flips preserve and reflect `IsPosSemidef`. -/
theorem isPosSemidef_allModeMatrixProd_diagonal_iff (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (T.allModeMatrixProd (Matrix.diagonal ε)).IsPosSemidef ↔ T.IsPosSemidef := by
  constructor
  · intro h x
    have h1 := h (fun i ↦ ε i * x i)
    rw [CubicTensor.homogForm_allModeMatrixProd] at h1
    have hx : (Matrix.diagonal ε)ᵀ *ᵥ (fun i ↦ ε i * x i) = x := funext fun i ↦ by
      simp only [Matrix.diagonal_transpose, Matrix.mulVec_diagonal, ← mul_assoc,
        ← sq, eps_sq_eq_one hε i, one_mul]
    rwa [hx] at h1
  · intro h x
    rw [CubicTensor.homogForm_allModeMatrixProd]
    exact h _

/-- Coordinate sign flips preserve and reflect `IsPosDef`. -/
theorem isPosDef_allModeMatrixProd_diagonal_iff (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (T.allModeMatrixProd (Matrix.diagonal ε)).IsPosDef ↔ T.IsPosDef :=
  CubicTensor.isPosDef_allModeMatrixProd_iff (eps_det_ne_zero hε)

/-- Entry `![0, 0, 0, 1]` under coordinate sign flip `ε`. -/
theorem allModeMatrixProd_diagonal_0001 (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 0, 0, 1] =
      ε 0 * ε 1 * T ![0, 0, 0, 1] := by
  simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (ε 0 * ε 1 * T ![0, 0, 0, 1]) * eps_sq_eq_one hε 0

/-- Entry `![0, 2, 2, 2]` under coordinate sign flip `ε`. -/
theorem allModeMatrixProd_diagonal_0222 (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 2, 2, 2] =
      ε 0 * ε 2 * T ![0, 2, 2, 2] := by
  simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (ε 0 * ε 2 * T ![0, 2, 2, 2]) * eps_sq_eq_one hε 2

/-- Entry `![1, 1, 1, 2]` under coordinate sign flip `ε`. -/
theorem allModeMatrixProd_diagonal_1112 (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (T.allModeMatrixProd (Matrix.diagonal ε)) ![1, 1, 1, 2] =
      ε 1 * ε 2 * T ![1, 1, 1, 2] := by
  simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (ε 1 * ε 2 * T ![1, 1, 1, 2]) * eps_sq_eq_one hε 1

/-- Entry `![0, 0, 1, 2]` under coordinate sign flip `ε`. -/
theorem allModeMatrixProd_diagonal_0012 (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 0, 1, 2] =
      ε 1 * ε 2 * T ![0, 0, 1, 2] := by
  simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (ε 1 * ε 2 * T ![0, 0, 1, 2]) * eps_sq_eq_one hε 0

/-- Entry `![0, 1, 1, 2]` under coordinate sign flip `ε`. -/
theorem allModeMatrixProd_diagonal_0112 (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 1, 1, 2] =
      ε 0 * ε 2 * T ![0, 1, 1, 2] := by
  simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (ε 0 * ε 2 * T ![0, 1, 1, 2]) * eps_sq_eq_one hε 1

/-- Entry `![0, 1, 2, 2]` under coordinate sign flip `ε`. -/
theorem allModeMatrixProd_diagonal_0122 (T : CubicTensor 4 3 ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 1, 2, 2] =
      ε 0 * ε 1 * T ![0, 1, 2, 2] := by
  simp only [allModeMatrixProd_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (ε 0 * ε 1 * T ![0, 1, 2, 2]) * eps_sq_eq_one hε 2

/-! ### Section 2: Sign-configuration predicates and orbit characterization -/

/-- Un-flipped cyclic negative sign configuration (`t_{1222} = t_{2333} = t_{1113}`,
`t_{1112} = t_{1333} = t_{2223}`, and `t_{1123} = t_{1223} = t_{1233} = -1`). -/
def IsPaperCyclicNegConfig (T : CubicTensor 4 3 ℝ) : Prop :=
  T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧ T ![1, 2, 2, 2] = T ![0, 0, 0, 2] ∧
    T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2] ∧
    T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1

/-- Definitional expansion of `IsPaperCyclicNegConfig`. -/
theorem isPaperCyclicNegConfig_def (T : CubicTensor 4 3 ℝ) :
    IsPaperCyclicNegConfig T = (T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧
      T ![1, 2, 2, 2] = T ![0, 0, 0, 2] ∧
      T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2] ∧
      T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1) := rfl

/-- Characterization of `IsPaperCyclicNegConfig`. -/
@[simp, grind =] theorem isPaperCyclicNegConfig_iff (T : CubicTensor 4 3 ℝ) :
    IsPaperCyclicNegConfig T ↔ T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧
      T ![1, 2, 2, 2] = T ![0, 0, 0, 2] ∧
      T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2] ∧
      T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 := Iff.rfl

/-- Exact coordinate-sign-invariant cyclic negative sign configuration:
`T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = -1` and
`T ![0, 1, 2, 2] * T ![0, 0, 0, 1] = T ![0, 0, 1, 2] * T ![1, 1, 1, 2] =
T ![0, 1, 1, 2] * T ![0, 2, 2, 2]`. -/
def IsSignAlignedCyclicNeg (T : CubicTensor 4 3 ℝ) : Prop :=
  T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = -1 ∧
    T ![0, 1, 2, 2] * T ![0, 0, 0, 1] = T ![0, 0, 1, 2] * T ![1, 1, 1, 2] ∧
    T ![0, 0, 1, 2] * T ![1, 1, 1, 2] = T ![0, 1, 1, 2] * T ![0, 2, 2, 2]

/-- Definitional expansion of `IsSignAlignedCyclicNeg`. -/
theorem isSignAlignedCyclicNeg_def (T : CubicTensor 4 3 ℝ) :
    IsSignAlignedCyclicNeg T = (T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = -1 ∧
      T ![0, 1, 2, 2] * T ![0, 0, 0, 1] = T ![0, 0, 1, 2] * T ![1, 1, 1, 2] ∧
      T ![0, 0, 1, 2] * T ![1, 1, 1, 2] = T ![0, 1, 1, 2] * T ![0, 2, 2, 2]) := rfl

/-- Characterization of `IsSignAlignedCyclicNeg`. -/
@[simp, grind =] theorem isSignAlignedCyclicNeg_iff (T : CubicTensor 4 3 ℝ) :
    IsSignAlignedCyclicNeg T ↔ T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = -1 ∧
      T ![0, 1, 2, 2] * T ![0, 0, 0, 1] = T ![0, 0, 1, 2] * T ![1, 1, 1, 2] ∧
      T ![0, 0, 1, 2] * T ![1, 1, 1, 2] = T ![0, 1, 1, 2] * T ![0, 2, 2, 2] := Iff.rfl

/-- Every tensor satisfying `IsPaperCyclicNegConfig` also satisfies `IsSignAlignedCyclicNeg`. -/
theorem IsPaperCyclicNegConfig.isSignAlignedCyclicNeg {T : CubicTensor 4 3 ℝ}
    (h : IsPaperCyclicNegConfig T) : IsSignAlignedCyclicNeg T := by
  rcases h with ⟨_, _, h0001, h0222, hu1, hu2, hu3⟩
  rw [isSignAlignedCyclicNeg_iff, hu1, hu2, hu3]
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

/-- `IsSignAlignedCyclicNeg` is invariant under coordinate sign flips `Matrix.diagonal ε`
(`ε i ∈ {1, -1}`). -/
theorem isSignAlignedCyclicNeg_allModeMatrixProd_diagonal_iff (T : CubicTensor 4 3 ℝ)
    {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsSignAlignedCyclicNeg (T.allModeMatrixProd (Matrix.diagonal ε)) ↔
      IsSignAlignedCyclicNeg T := by
  rw [isSignAlignedCyclicNeg_iff, isSignAlignedCyclicNeg_iff,
    allModeMatrixProd_diagonal_0012 T hε, allModeMatrixProd_diagonal_0112 T hε,
    allModeMatrixProd_diagonal_0122 T hε, allModeMatrixProd_diagonal_0001 T hε,
    allModeMatrixProd_diagonal_1112 T hε, allModeMatrixProd_diagonal_0222 T hε]
  rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
    · rw [h0, h1, h2]; ring_nf

/-- Under `IsSignedTernaryQuartic`, `IsSignAlignedCyclicNeg T` holds if and only if some
coordinate sign flip of `T` satisfies `IsPaperCyclicNegConfig`. -/
theorem isSignAlignedCyclicNeg_iff_exists_signFlip_isPaperCyclicNegConfig
    {T : CubicTensor 4 3 ℝ} (hT : IsSignedTernaryQuartic T) :
    IsSignAlignedCyclicNeg T ↔
      ∃ ε : Fin 3 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        IsPaperCyclicNegConfig (T.allModeMatrixProd (Matrix.diagonal ε)) := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, hu1, hu2, hu3⟩ := eq_mkSignedTernaryQuartic hT
    let ε : Fin 3 → ℝ := ![T ![0, 0, 1, 2], T ![0, 1, 1, 2], T ![0, 1, 2, 2]]
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> assumption
    refine ⟨ε, hε, ?_⟩
    have hflip := (isSignAlignedCyclicNeg_allModeMatrixProd_diagonal_iff T hε).mpr h
    have hflipT := hT.allModeMatrixProd_diagonal hε
    have hp : T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = -1 := h.1
    have hu1' : (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 0, 1, 2] = -1 := by
      rw [allModeMatrixProd_diagonal_0012 T hε]; dsimp [ε]; linarith
    have hu2' : (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 1, 1, 2] = -1 := by
      rw [allModeMatrixProd_diagonal_0112 T hε]; dsimp [ε]; linarith
    have hu3' : (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 1, 2, 2] = -1 := by
      rw [allModeMatrixProd_diagonal_0122 T hε]; dsimp [ε]; linarith
    rcases hflip with ⟨_, heq1, heq2⟩
    simp only [hu1', hu2', hu3'] at heq1 heq2
    have hs1 : (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 0, 0, 1] =
        (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 2, 2, 2] := by linarith
    have hs2 : (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 2, 2, 2] =
        (T.allModeMatrixProd (Matrix.diagonal ε)) ![1, 1, 1, 2] := by linarith
    have h0111 : (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 1, 1, 1] =
        -(T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 0, 0, 1] :=
      neg_of_mul_eq_neg_one_abs_one (hflipT.2.2.1 0 1 (by decide)) (hflipT.2.2.2.2 0 1 (by decide))
    have h1222 : (T.allModeMatrixProd (Matrix.diagonal ε)) ![1, 2, 2, 2] =
        -(T.allModeMatrixProd (Matrix.diagonal ε)) ![1, 1, 1, 2] :=
      neg_of_mul_eq_neg_one_abs_one (hflipT.2.2.1 1 2 (by decide)) (hflipT.2.2.2.2 1 2 (by decide))
    have h0002 : (T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 0, 0, 2] =
        -(T.allModeMatrixProd (Matrix.diagonal ε)) ![0, 2, 2, 2] := by
      have hm := hflipT.2.2.2.2 0 2 (by decide)
      have ha := hflipT.2.2.1 0 2 (by decide)
      rcases abs_eq (zero_le_one' ℝ) |>.mp ha with ha' | ha' <;>
        · rw [ha'] at hm ⊢; linarith
    exact ⟨by linarith, by linarith, hs1, hs2, hu1', hu2', hu3'⟩
  · rintro ⟨ε, hε, hcfg⟩
    exact (isSignAlignedCyclicNeg_allModeMatrixProd_diagonal_iff T hε).mp
      hcfg.isSignAlignedCyclicNeg

/-- Un-flipped sign configuration for critical value `5 / 2` (condition `(IV)`). -/
def IsPaperFiveHalvesConfig (T : CubicTensor 4 3 ℝ) : Prop :=
  (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
    IsPaperCyclicNegConfig T ∨
    ((T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1))

/-- Definitional expansion of `IsPaperFiveHalvesConfig`. -/
theorem isPaperFiveHalvesConfig_def (T : CubicTensor 4 3 ℝ) :
    IsPaperFiveHalvesConfig T =
      ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
        IsPaperCyclicNegConfig T ∨
        ((T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1) ∨
          (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
          (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1))) := rfl

/-- Characterization of `IsPaperFiveHalvesConfig`. -/
@[simp, grind =] theorem isPaperFiveHalvesConfig_iff (T : CubicTensor 4 3 ℝ) :
    IsPaperFiveHalvesConfig T ↔
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
        IsPaperCyclicNegConfig T ∨
        ((T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1) ∨
          (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
          (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1)) := Iff.rfl

/-- Exact coordinate-sign-invariant positive definiteness condition at critical value `5 / 2`. -/
def IsFiveHalvesPosDefConfig (T : CubicTensor 4 3 ℝ) : Prop :=
  T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1 ∨
    (T ![0, 1, 2, 2] * T ![0, 0, 0, 1] = T ![0, 0, 1, 2] * T ![1, 1, 1, 2] ∧
      T ![0, 0, 1, 2] * T ![1, 1, 1, 2] = T ![0, 1, 1, 2] * T ![0, 2, 2, 2])

/-- Definitional expansion of `IsFiveHalvesPosDefConfig`. -/
theorem isFiveHalvesPosDefConfig_def (T : CubicTensor 4 3 ℝ) :
    IsFiveHalvesPosDefConfig T =
      (T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1 ∨
        (T ![0, 1, 2, 2] * T ![0, 0, 0, 1] = T ![0, 0, 1, 2] * T ![1, 1, 1, 2] ∧
          T ![0, 0, 1, 2] * T ![1, 1, 1, 2] = T ![0, 1, 1, 2] * T ![0, 2, 2, 2])) := rfl

/-- Characterization of `IsFiveHalvesPosDefConfig`. -/
@[simp, grind =] theorem isFiveHalvesPosDefConfig_iff (T : CubicTensor 4 3 ℝ) :
    IsFiveHalvesPosDefConfig T ↔
      T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1 ∨
        (T ![0, 1, 2, 2] * T ![0, 0, 0, 1] = T ![0, 0, 1, 2] * T ![1, 1, 1, 2] ∧
          T ![0, 0, 1, 2] * T ![1, 1, 1, 2] = T ![0, 1, 1, 2] * T ![0, 2, 2, 2]) := Iff.rfl

/-- Every tensor satisfying `IsPaperFiveHalvesConfig` satisfies `IsFiveHalvesPosDefConfig`. -/
theorem IsPaperFiveHalvesConfig.isFiveHalvesPosDefConfig {T : CubicTensor 4 3 ℝ}
    (h : IsPaperFiveHalvesConfig T) : IsFiveHalvesPosDefConfig T := by
  rcases h with ⟨h1, h2, h3⟩ | hcyc | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · left; rw [h1, h2, h3]; norm_num
  · right; exact hcyc.isSignAlignedCyclicNeg.2
  · left; rw [h1, h2, h3]; norm_num
  · left; rw [h1, h2, h3]; norm_num
  · left; rw [h1, h2, h3]; norm_num

/-- `IsFiveHalvesPosDefConfig` is invariant under coordinate sign flips `Matrix.diagonal ε`
(`ε i ∈ {1, -1}`). -/
theorem isFiveHalvesPosDefConfig_allModeMatrixProd_diagonal_iff (T : CubicTensor 4 3 ℝ)
    {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsFiveHalvesPosDefConfig (T.allModeMatrixProd (Matrix.diagonal ε)) ↔
      IsFiveHalvesPosDefConfig T := by
  rw [isFiveHalvesPosDefConfig_iff, isFiveHalvesPosDefConfig_iff,
    allModeMatrixProd_diagonal_0012 T hε, allModeMatrixProd_diagonal_0112 T hε,
    allModeMatrixProd_diagonal_0122 T hε, allModeMatrixProd_diagonal_0001 T hε,
    allModeMatrixProd_diagonal_1112 T hε, allModeMatrixProd_diagonal_0222 T hε]
  rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
    · rw [h0, h1, h2]; ring_nf

/-- Under `IsSignedTernaryQuartic`, `IsFiveHalvesPosDefConfig T` holds if and only if some
coordinate sign flip of `T` satisfies `IsPaperFiveHalvesConfig`. -/
theorem isFiveHalvesPosDefConfig_iff_exists_signFlip_isPaperFiveHalvesConfig
    {T : CubicTensor 4 3 ℝ} (hT : IsSignedTernaryQuartic T) :
    IsFiveHalvesPosDefConfig T ↔
      ∃ ε : Fin 3 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        IsPaperFiveHalvesConfig (T.allModeMatrixProd (Matrix.diagonal ε)) := by
  obtain ⟨_, _, _, _, hu1, hu2, hu3⟩ := eq_mkSignedTernaryQuartic hT
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2 hu3
  have hid (hp : T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1) :
      IsPaperFiveHalvesConfig (T.allModeMatrixProd (Matrix.diagonal (fun _ ↦ 1))) := by
    have hε1 : ∀ i : Fin 3, (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := fun _ ↦ Or.inl rfl
    rw [isPaperFiveHalvesConfig_iff, allModeMatrixProd_diagonal_0012 T hε1,
      allModeMatrixProd_diagonal_0112 T hε1, allModeMatrixProd_diagonal_0122 T hε1]
    rcases hu1 with hu1 | hu1 <;> rcases hu2 with hu2 | hu2 <;> rcases hu3 with hu3 | hu3 <;>
      · rw [hu1, hu2, hu3] at hp ⊢; first | (exfalso; norm_num at hp; done) | norm_num
  constructor
  · rintro (hp | hpair)
    · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, hid hp⟩
    · have hpm : T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1 ∨
          T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = -1 := by
        rcases hu1 with hu1 | hu1 <;> rcases hu2 with hu2 | hu2 <;> rcases hu3 with hu3 | hu3 <;>
          · rw [hu1, hu2, hu3]; norm_num
      rcases hpm with hp | hp
      · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, hid hp⟩
      · obtain ⟨ε, hε, hcfg⟩ :=
          (isSignAlignedCyclicNeg_iff_exists_signFlip_isPaperCyclicNegConfig hT).mp ⟨hp, hpair⟩
        exact ⟨ε, hε, Or.inr (Or.inl hcfg)⟩
  · rintro ⟨ε, hε, hcfg⟩
    exact (isFiveHalvesPosDefConfig_allModeMatrixProd_diagonal_iff T hε).mp
      hcfg.isFiveHalvesPosDefConfig

/-! ### Section 3: Sum-of-squares identities, witness points, and orbit classification -/

private def poly4 (s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
    4 * s₁₂ * (x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3) +
    4 * s₁₃ * (x 0 ^ 3 * x 2 - x 0 * x 2 ^ 3) +
    4 * s₂₃ * (x 1 ^ 3 * x 2 - x 1 * x 2 ^ 3) +
    6 * c * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) +
    12 * (u₁ * x 0 ^ 2 * x 1 * x 2 + u₂ * x 0 * x 1 ^ 2 * x 2 + u₃ * x 0 * x 1 * x 2 ^ 2)

private lemma homogForm_eq_poly4_of_uniform {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) {c : ℝ} (hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = c)
    (x : Fin 3 → ℝ) :
    T.homogForm x = poly4 (T ![0, 0, 0, 1]) (T ![0, 0, 0, 2]) (T ![1, 1, 1, 2]) c
      (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2]) x := by
  rw [homogForm_eq_of_isSignedTernaryQuartic hT,
    hc 0 1 (by decide), hc 0 2 (by decide), hc 1 2 (by decide)]
  dsimp [poly4]
  ring

private lemma poly4_mono {s₁₂ s₁₃ s₂₃ c₁ c₂ u₁ u₂ u₃ : ℝ} (hc : c₁ ≤ c₂) (x : Fin 3 → ℝ) :
    poly4 s₁₂ s₁₃ s₂₃ c₁ u₁ u₂ u₃ x ≤ poly4 s₁₂ s₁₃ s₂₃ c₂ u₁ u₂ u₃ x := by
  have hdiff : poly4 s₁₂ s₁₃ s₂₃ c₂ u₁ u₂ u₃ x - poly4 s₁₂ s₁₃ s₂₃ c₁ u₁ u₂ u₃ x =
      6 * (c₂ - c₁) * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
    dsimp [poly4]; ring
  have hnn : 0 ≤ 6 * (c₂ - c₁) * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
    have hc' : 0 ≤ c₂ - c₁ := sub_nonneg.mpr hc
    positivity
  linarith

private lemma poly4_signFlip (s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ : ℝ) {ε : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin 3 → ℝ) :
    poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x =
      poly4 (ε 0 * ε 1 * s₁₂) (ε 0 * ε 2 * s₁₃) (ε 1 * ε 2 * s₂₃) c
        (ε 1 * ε 2 * u₁) (ε 0 * ε 2 * u₂) (ε 0 * ε 1 * u₃) (fun i ↦ ε i * x i) := by
  rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
    · simp only [poly4, h0, h1, h2]; ring

private lemma poly4_swap02 (s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ : ℝ) (x : Fin 3 → ℝ) :
    poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x =
      poly4 (-s₂₃) (-s₁₃) (-s₁₂) c u₃ u₂ u₁ ![x 2, x 1, x 0] := by
  simp only [poly4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma poly4_cycle (s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ : ℝ) (x : Fin 3 → ℝ) :
    poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x =
      poly4 s₂₃ (-s₁₂) (-s₁₃) c u₂ u₃ u₁ ![x 1, x 2, x 0] := by
  simp only [poly4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma poly4_cycle_inv (s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ : ℝ) (x : Fin 3 → ℝ) :
    poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x =
      poly4 (-s₁₃) (-s₂₃) s₁₂ c u₃ u₁ u₂ ![x 2, x 0, x 1] := by
  simp only [poly4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def equivSignFlip (ε : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) where
  toFun := fun x i ↦ ε i * x i
  invFun := fun x i ↦ ε i * x i
  left_inv := fun x ↦ funext fun i ↦ by
    have h := eps_sq_eq_one hε i
    calc ε i * (ε i * x i) = ε i ^ 2 * x i := by ring
      _ = x i := by rw [h, one_mul]
  right_inv := fun x ↦ funext fun i ↦ by
    have h := eps_sq_eq_one hε i
    calc ε i * (ε i * x i) = ε i ^ 2 * x i := by ring
      _ = x i := by rw [h, one_mul]

private def equivSwap02 : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) where
  toFun := fun x ↦ ![x 2, x 1, x 0]
  invFun := fun x ↦ ![x 2, x 1, x 0]
  left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
  right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl

private def equivCycle : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) where
  toFun := fun x ↦ ![x 1, x 2, x 0]
  invFun := fun x ↦ ![x 2, x 0, x 1]
  left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
  right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl

private lemma equivSignFlip_zero (ε : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    equivSignFlip ε hε 0 = 0 := funext fun i ↦ by simp [equivSignFlip]

private lemma equivSwap02_zero : equivSwap02 0 = 0 := funext fun i ↦ by fin_cases i <;> rfl

private lemma equivCycle_zero : equivCycle 0 = 0 := funext fun i ↦ by fin_cases i <;> rfl

private lemma equivCycle_symm_zero : equivCycle.symm 0 = 0 :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma model1_eleven_sixths_eq (x : Fin 3 → ℝ) :
    poly4 (-1) 1 (-1) (11 / 6) (-1) (-1) (-1) x =
      (x 0 ^ 2 - 1 / 2 * x 1 ^ 2 - 1 / 2 * x 2 ^ 2 - 2 * x 0 * x 1 + 2 * x 0 * x 2) ^ 2 +
        3 / 4 * (x 1 ^ 2 - x 2 ^ 2 + 4 / 3 * x 0 * x 1 + 4 / 3 * x 0 * x 2 -
          8 / 3 * x 1 * x 2) ^ 2 +
        20 / 3 * (x 0 * x 1 - 1 / 2 * x 0 * x 2 - 1 / 2 * x 1 * x 2) ^ 2 +
        5 * (x 0 * x 2 - x 1 * x 2) ^ 2 := by
  dsimp [poly4]; ring

private lemma model1_eleven_sixths_nonneg (x : Fin 3 → ℝ) :
    0 ≤ poly4 (-1) 1 (-1) (11 / 6) (-1) (-1) (-1) x := by
  rw [model1_eleven_sixths_eq]; positivity

private lemma sos_step {k p r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hs : k * p ^ 2 + r = 0) :
    p = 0 := by
  have : k * p ^ 2 = 0 := by linarith [mul_nonneg hk.le (sq_nonneg p)]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hk.ne')

private lemma sos4_eq_zero (p₁ p₂ p₃ p₄ k₁ k₂ k₃ k₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hsum : k₁ * p₁ ^ 2 + k₂ * p₂ ^ 2 + k₃ * p₃ ^ 2 + k₄ * p₄ ^ 2 = 0) :
    p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 ∧ p₄ = 0 := by
  have s1 : p₁ = 0 := sos_step (r := k₂ * p₂ ^ 2 + k₃ * p₃ ^ 2 + k₄ * p₄ ^ 2) hk₁
    (by positivity) (by linarith)
  have s2 : p₂ = 0 := sos_step (r := k₃ * p₃ ^ 2 + k₄ * p₄ ^ 2) hk₂ (by positivity)
    (by simp only [s1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at hsum; linarith)
  have s3 : p₃ = 0 := sos_step (r := k₄ * p₄ ^ 2) hk₃ (by positivity)
    (by simp only [s1, s2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at hsum; linarith)
  have s4 : p₄ = 0 := sos_step (r := 0) hk₄ le_rfl
    (by simp only [s1, s2, s3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, add_zero] at hsum; linarith)
  exact ⟨s1, s2, s3, s4⟩

private lemma model1_eleven_sixths_eq_zero_iff (x : Fin 3 → ℝ) :
    poly4 (-1) 1 (-1) (11 / 6) (-1) (-1) (-1) x = 0 ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  constructor
  · intro h
    rw [model1_eleven_sixths_eq] at h
    have h1 : 1 * (x 0 ^ 2 - 1 / 2 * x 1 ^ 2 - 1 / 2 * x 2 ^ 2 - 2 * x 0 * x 1 +
          2 * x 0 * x 2) ^ 2 +
        3 / 4 * (x 1 ^ 2 - x 2 ^ 2 + 4 / 3 * x 0 * x 1 + 4 / 3 * x 0 * x 2 -
          8 / 3 * x 1 * x 2) ^ 2 +
        20 / 3 * (x 0 * x 1 - 1 / 2 * x 0 * x 2 - 1 / 2 * x 1 * x 2) ^ 2 +
        5 * (x 0 * x 2 - x 1 * x 2) ^ 2 = 0 := by linarith
    obtain ⟨ha, hb, hc, hd⟩ := sos4_eq_zero _ _ _ _ 1 (3 / 4) (20 / 3) 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
    have h4 : (x 0 - x 1) * x 2 = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h01 | hx2
    · have hx01 : x 0 = x 1 := sub_eq_zero.mp h01
      rw [hx01] at ha hb hc
      have h3 : x 1 * (x 1 - x 2) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with hx1 | h12
      · have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by rw [hx1] at hb; linarith)
        exact ⟨hx01, hx1.trans hx2.symm⟩
      · exact ⟨hx01, sub_eq_zero.mp h12⟩
    · have h3 : x 0 * x 1 = 0 := by rw [hx2] at hc; linarith
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by rw [hx2] at hb; linarith)
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by rw [hx1, hx2] at ha; linarith)
      exact ⟨hx0.trans hx1.symm, hx1.trans hx2.symm⟩
  · rintro ⟨h01, h12⟩
    dsimp [poly4]; rw [h01, h12]; ring

private lemma model1_two_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < poly4 (-1) 1 (-1) 2 (-1) (-1) (-1) x := by
  have hdec : poly4 (-1) 1 (-1) 2 (-1) (-1) (-1) x =
      poly4 (-1) 1 (-1) (11 / 6) (-1) (-1) (-1) x +
        (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
    dsimp [poly4]; ring
  have h1 := model1_eleven_sixths_nonneg x
  have h2 : 0 ≤ x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 := by positivity
  by_contra hle; push Not at hle
  have hz1 : poly4 (-1) 1 (-1) (11 / 6) (-1) (-1) (-1) x = 0 := by linarith
  have hz2 : x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 = 0 := by linarith
  obtain ⟨h01, h12⟩ := (model1_eleven_sixths_eq_zero_iff x).mp hz1
  rw [h01, h12] at hz2
  have hx2sq : x 2 ^ 2 = 0 := sq_eq_zero_iff.mp (by linarith : (x 2 ^ 2) ^ 2 = 0)
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp hx2sq
  exact hx (funext fun i ↦ by fin_cases i <;> simp [h01, h12, hx2])

private lemma sos6_pos (p₁ p₂ p₃ p₄ p₅ p₆ k₁ k₂ k₃ k₄ k₅ k₆ P : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅) (hk₆ : 0 < k₆)
    (hP : P = k₁ * p₁ ^ 2 + k₂ * p₂ ^ 2 + k₃ * p₃ ^ 2 + k₄ * p₄ ^ 2 + k₅ * p₅ ^ 2 +
      k₆ * p₆ ^ 2)
    (hzero : p₁ = 0 → p₂ = 0 → p₃ = 0 → p₄ = 0 → p₅ = 0 → p₆ = 0 → False) : 0 < P := by
  have hnn : 0 ≤ P := by rw [hP]; positivity
  by_contra hle; push Not at hle
  have hz : P = 0 := le_antisymm hle hnn
  rw [hP] at hz
  have s1 : p₁ = 0 := sos_step (r := k₂ * p₂ ^ 2 + k₃ * p₃ ^ 2 + k₄ * p₄ ^ 2 + k₅ * p₅ ^ 2 +
    k₆ * p₆ ^ 2) hk₁ (by positivity) (by linarith)
  have s2 : p₂ = 0 := sos_step (r := k₃ * p₃ ^ 2 + k₄ * p₄ ^ 2 + k₅ * p₅ ^ 2 + k₆ * p₆ ^ 2)
    hk₂ (by positivity)
    (by simp only [s1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at hz; linarith)
  have s3 : p₃ = 0 := sos_step (r := k₄ * p₄ ^ 2 + k₅ * p₅ ^ 2 + k₆ * p₆ ^ 2)
    hk₃ (by positivity)
    (by simp only [s1, s2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at hz; linarith)
  have s4 : p₄ = 0 := sos_step (r := k₅ * p₅ ^ 2 + k₆ * p₆ ^ 2) hk₄ (by positivity)
    (by simp only [s1, s2, s3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at hz; linarith)
  have s5 : p₅ = 0 := sos_step (r := k₆ * p₆ ^ 2) hk₅ (by positivity)
    (by simp only [s1, s2, s3, s4, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hz; linarith)
  have s6 : p₆ = 0 := sos_step (r := 0) hk₆ le_rfl
    (by simp only [s1, s2, s3, s4, s5, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, add_zero] at hz; linarith)
  exact hzero s1 s2 s3 s4 s5 s6

private lemma model2_five_halves_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < poly4 (-1) 1 (-1) (5 / 2) 1 1 1 x := by
  let p₁ := x 0 ^ 2 - 1 / 3 * x 1 ^ 2 - 1 / 3 * x 2 ^ 2 - 2 * x 0 * x 1 + 2 * x 0 * x 2 -
    1 / 3 * x 1 * x 2
  let p₂ := x 1 ^ 2 - 1 / 2 * x 2 ^ 2 + 3 / 2 * x 0 * x 1 + 3 / 8 * x 0 * x 2 - 19 / 8 * x 1 * x 2
  let p₃ := x 2 ^ 2 - 1 / 2 * x 0 * x 1 - 7 / 4 * x 0 * x 2 + 5 / 4 * x 1 * x 2
  let p₄ := x 0 * x 1 + 37 / 38 * x 0 * x 2 + 37 / 38 * x 1 * x 2
  let p₅ := x 0 * x 2 + 37 / 75 * x 1 * x 2
  let p₆ := x 1 * x 2
  refine sos6_pos p₁ p₂ p₃ p₄ p₅ p₆ 1 (8 / 9) (2 / 3) (19 / 2) (75 / 152) (28 / 75)
    (poly4 (-1) 1 (-1) (5 / 2) 1 1 1 x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [poly4, p₁, p₂, p₃, p₄, p₅, p₆]; ring) fun s1 s2 s3 s4 s5 s6 ↦ ?_
  dsimp [p₁, p₂, p₃, p₄, p₅, p₆] at s1 s2 s3 s4 s5 s6
  have hx02 : x 0 * x 2 = 0 := by linear_combination s5 - 37 / 75 * s6
  have hx01 : x 0 * x 1 = 0 := by linear_combination s4 - 37 / 38 * hx02 - 37 / 38 * s6
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linear_combination s3 + 1 / 2 * hx01 +
    7 / 4 * hx02 - 5 / 4 * s6)
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
    linear_combination s2 + 1 / 2 * (x 2 * hx2) - 3 / 2 * hx01 - 3 / 8 * hx02 + 19 / 8 * s6)
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
    linear_combination s1 + 1 / 3 * (x 1 * hx1) + 1 / 3 * (x 2 * hx2) +
      2 * hx01 - 2 * hx02 + 1 / 3 * s6)
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private lemma model3_five_halves_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < poly4 (-1) 1 1 (5 / 2) 1 1 1 x := by
  let p₁ := x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 0 * x 2
  let p₂ := x 1 ^ 2 + 2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 1 * x 2
  let p₃ := x 2 ^ 2 - x 0 * x 1 - 2 * x 0 * x 2 - 2 * x 1 * x 2
  let p₄ := x 0 * x 1 + 2 / 3 * x 0 * x 2 - 1 / 3 * x 1 * x 2
  let p₅ := x 0 * x 2 + x 1 * x 2
  let p₆ := x 1 * x 2
  refine sos6_pos p₁ p₂ p₃ p₄ p₅ p₆ 1 1 1 6 (1 / 3) 6 (poly4 (-1) 1 1 (5 / 2) 1 1 1 x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [poly4, p₁, p₂, p₃, p₄, p₅, p₆]; ring) fun s1 s2 s3 s4 s5 s6 ↦ ?_
  dsimp [p₁, p₂, p₃, p₄, p₅, p₆] at s1 s2 s3 s4 s5 s6
  have hx02 : x 0 * x 2 = 0 := by linear_combination s5 - s6
  have hx01 : x 0 * x 1 = 0 := by linear_combination s4 - 2 / 3 * hx02 + 1 / 3 * s6
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linear_combination s3 + hx01 + 2 * hx02 + 2 * s6)
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linear_combination s2 - 2 * hx01 - 2 * hx02 - 2 * s6)
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linear_combination s1 + 2 * hx01 - 2 * hx02)
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private lemma model4_eight_thirds_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < poly4 (-1) 1 1 (8 / 3) (-1) (-1) (-1) x := by
  let p₁ := x 0 ^ 2 - 1 / 3 * x 1 ^ 2 - 2 / 3 * x 2 ^ 2 - 2 * x 0 * x 1 + 2 * x 0 * x 2 +
    x 1 * x 2
  let p₂ := x 1 ^ 2 - 5 / 8 * x 2 ^ 2 + 3 / 2 * x 0 * x 1 - 9 / 8 * x 0 * x 2 + 21 / 8 * x 1 * x 2
  let p₃ := x 2 ^ 2 + 12 / 5 * x 0 * x 1 - 31 / 5 * x 0 * x 2 + 3 / 5 * x 1 * x 2
  let p₄ := x 0 * x 1 + 12 / 71 * x 0 * x 2 - 46 / 71 * x 1 * x 2
  let p₅ := x 0 * x 2 - 36 / 31 * x 1 * x 2
  let p₆ := x 1 * x 2
  refine sos6_pos p₁ p₂ p₃ p₄ p₅ p₆ 1 (8 / 9) (5 / 24) (142 / 15) (279 / 71) (6 / 31)
    (poly4 (-1) 1 1 (8 / 3) (-1) (-1) (-1) x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [poly4, p₁, p₂, p₃, p₄, p₅, p₆]; ring) fun s1 s2 s3 s4 s5 s6 ↦ ?_
  dsimp [p₁, p₂, p₃, p₄, p₅, p₆] at s1 s2 s3 s4 s5 s6
  have hx02 : x 0 * x 2 = 0 := by linear_combination s5 + 36 / 31 * s6
  have hx01 : x 0 * x 1 = 0 := by linear_combination s4 - 12 / 71 * hx02 + 46 / 71 * s6
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by
    linear_combination s3 - 12 / 5 * hx01 + 31 / 5 * hx02 - 3 / 5 * s6)
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
    linear_combination s2 + 5 / 8 * (x 2 * hx2) - 3 / 2 * hx01 + 9 / 8 * hx02 - 21 / 8 * s6)
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
    linear_combination s1 + 1 / 3 * (x 1 * hx1) + 2 / 3 * (x 2 * hx2) +
      2 * hx01 - 2 * hx02 - s6)
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private lemma model2_two_neg : poly4 (-1) 1 (-1) 2 1 1 1 ![1, 1 / 5, -1 / 5] < 0 := by
  dsimp [poly4]; norm_num

private lemma model3_two_neg : poly4 (-1) 1 1 2 1 1 1 ![1, 1 / 5, -1 / 5] < 0 := by
  dsimp [poly4]; norm_num

private lemma model4_five_halves_neg :
    poly4 (-1) 1 1 (5 / 2) (-1) (-1) (-1) ![-1, -1, -3] < 0 := by
  dsimp [poly4]; norm_num

private lemma orbit_classify_ppp {s₁₂ s₁₃ s₂₃ p c : ℝ}
    (hs12 : s₁₂ = 1 ∨ s₁₂ = -1) (hs13 : s₁₃ = 1 ∨ s₁₃ = -1) (hs23 : s₂₃ = 1 ∨ s₂₃ = -1) :
    ∃ e : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ), e 0 = 0 ∧
      ((s₁₂ = s₂₃ ∧ s₂₃ = -s₁₃ ∧
        ∀ x, poly4 s₁₂ s₁₃ s₂₃ c p p p x = poly4 (-1) 1 (-1) c p p p (e x)) ∨
       (¬ (s₁₂ = s₂₃ ∧ s₂₃ = -s₁₃) ∧
        ∀ x, poly4 s₁₂ s₁₃ s₂₃ c p p p x = poly4 (-1) 1 1 c p p p (e x))) := by
  rcases hs12 with rfl | rfl <;> rcases hs13 with rfl | rfl <;> rcases hs23 with rfl | rfl
  · refine ⟨equivSwap02.trans equivCycle, ?_, Or.inr ⟨by norm_num, fun x ↦ ?_⟩⟩
    · simp [equivSwap02_zero, equivCycle_zero]
    · rw [poly4_swap02]; dsimp [equivSwap02, equivCycle]
      simpa using poly4_cycle (-1) (-1) (-1) c p p p ![x 2, x 1, x 0]
  · refine ⟨equivCycle.symm, equivCycle_symm_zero, Or.inr ⟨by norm_num, fun x ↦ ?_⟩⟩
    dsimp [equivCycle]; simpa using poly4_cycle_inv 1 1 (-1) c p p p x
  · refine ⟨equivSwap02, equivSwap02_zero, Or.inl ⟨by norm_num, by norm_num, fun x ↦ ?_⟩⟩
    dsimp [equivSwap02]; simpa using poly4_swap02 1 (-1) 1 c p p p x
  · refine ⟨equivSwap02.trans equivCycle.symm, ?_, Or.inr ⟨by norm_num, fun x ↦ ?_⟩⟩
    · simp [equivSwap02_zero, equivCycle_symm_zero]
    · rw [poly4_swap02]; dsimp [equivSwap02, equivCycle]
      simpa using poly4_cycle_inv 1 1 (-1) c p p p ![x 2, x 1, x 0]
  · exact ⟨Equiv.refl _, rfl, Or.inr ⟨by norm_num, fun _ ↦ rfl⟩⟩
  · exact ⟨Equiv.refl _, rfl, Or.inl ⟨by norm_num, by norm_num, fun _ ↦ rfl⟩⟩
  · refine ⟨equivSwap02, equivSwap02_zero, Or.inr ⟨by norm_num, fun x ↦ ?_⟩⟩
    dsimp [equivSwap02]; simpa using poly4_swap02 (-1) (-1) 1 c p p p x
  · refine ⟨equivCycle, equivCycle_zero, Or.inr ⟨by norm_num, fun x ↦ ?_⟩⟩
    dsimp [equivCycle]; simpa using poly4_cycle (-1) (-1) (-1) c p p p x

private lemma orbit_classify (s₁₂ s₁₃ s₂₃ u₁ u₂ u₃ c : ℝ)
    (hs12 : s₁₂ ∈ ({1, -1} : Set ℝ)) (hs13 : s₁₃ ∈ ({1, -1} : Set ℝ))
    (hs23 : s₂₃ ∈ ({1, -1} : Set ℝ)) (hu1 : u₁ ∈ ({1, -1} : Set ℝ))
    (hu2 : u₂ ∈ ({1, -1} : Set ℝ)) (hu3 : u₃ ∈ ({1, -1} : Set ℝ)) :
    ∃ e : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ), e 0 = 0 ∧
      ((u₁ * u₂ * u₃ = -1 ∧ u₃ * s₁₂ = u₁ * s₂₃ ∧ u₁ * s₂₃ = u₂ * (-s₁₃) ∧
        ∀ x, poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x =
          poly4 (-1) 1 (-1) c (-1) (-1) (-1) (e x)) ∨
       (u₁ * u₂ * u₃ = -1 ∧ ¬ (u₃ * s₁₂ = u₁ * s₂₃ ∧ u₁ * s₂₃ = u₂ * (-s₁₃)) ∧
        ∀ x, poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x =
          poly4 (-1) 1 1 c (-1) (-1) (-1) (e x)) ∨
       (u₁ * u₂ * u₃ = 1 ∧
        ((∀ x, poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x = poly4 (-1) 1 (-1) c 1 1 1 (e x)) ∨
         (∀ x, poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x = poly4 (-1) 1 1 c 1 1 1 (e x))))) := by
  let ε : Fin 3 → ℝ := ![u₁, u₂, u₃]
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> assumption
  have hu1_sq : u₁ ^ 2 = 1 := eps_sq_eq_one hε 0
  have hu2_sq : u₂ ^ 2 = 1 := eps_sq_eq_one hε 1
  have hu3_sq : u₃ ^ 2 = 1 := eps_sq_eq_one hε 2
  set s₁₂' := u₁ * u₂ * s₁₂
  set s₁₃' := u₁ * u₃ * s₁₃
  set s₂₃' := u₂ * u₃ * s₂₃
  set p := u₁ * u₂ * u₃
  have hpm (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      a * b = 1 ∨ a * b = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hs12' : s₁₂' = 1 ∨ s₁₂' = -1 := hpm (u₁ * u₂) s₁₂ (hpm u₁ u₂ hu1 hu2) hs12
  have hs13' : s₁₃' = 1 ∨ s₁₃' = -1 := hpm (u₁ * u₃) s₁₃ (hpm u₁ u₃ hu1 hu3) hs13
  have hs23' : s₂₃' = 1 ∨ s₂₃' = -1 := hpm (u₂ * u₃) s₂₃ (hpm u₂ u₃ hu2 hu3) hs23
  have hp_pm : p = 1 ∨ p = -1 := hpm (u₁ * u₂) u₃ (hpm u₁ u₂ hu1 hu2) hu3
  have hflip (x : Fin 3 → ℝ) :
      poly4 s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ x =
        poly4 s₁₂' s₁₃' s₂₃' c p p p (equivSignFlip ε hε x) := by
    convert poly4_signFlip s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ hε x using 2 <;>
      first | rfl | (dsimp [ε, s₁₂', s₁₃', s₂₃', p]; ring)
  obtain ⟨e', he'0, he'⟩ := orbit_classify_ppp (p := p) (c := c) hs12' hs13' hs23'
  refine ⟨(equivSignFlip ε hε).trans e', ?_, ?_⟩
  · simp [equivSignFlip_zero, he'0]
  · rcases hp_pm with hp1 | hp1
    · refine Or.inr (Or.inr ⟨hp1, ?_⟩)
      have he'' := he'
      rw [hp1] at he''
      rcases he'' with ⟨_, _, hQ⟩ | ⟨_, hQ⟩
      · exact Or.inl fun x ↦ by have hx := hflip x; rw [hp1] at hx; rw [hx, hQ]; rfl
      · exact Or.inr fun x ↦ by have hx := hflip x; rw [hp1] at hx; rw [hx, hQ]; rfl
    · have halign : (u₃ * s₁₂ = u₁ * s₂₃ ∧ u₁ * s₂₃ = u₂ * (-s₁₃)) ↔
          (s₁₂' = s₂₃' ∧ s₂₃' = -s₁₃') := by
        have h1 : p * (u₃ * s₁₂) = s₁₂' := by
          dsimp [p, s₁₂']; calc (u₁ * u₂ * u₃) * (u₃ * s₁₂) = u₁ * u₂ * s₁₂ * u₃ ^ 2 := by ring
            _ = u₁ * u₂ * s₁₂ := by rw [hu3_sq, mul_one]
        have h2 : p * (u₁ * s₂₃) = s₂₃' := by
          dsimp [p, s₂₃']; calc (u₁ * u₂ * u₃) * (u₁ * s₂₃) = u₂ * u₃ * s₂₃ * u₁ ^ 2 := by ring
            _ = u₂ * u₃ * s₂₃ := by rw [hu1_sq, mul_one]
        have h3 : p * (u₂ * (-s₁₃)) = -s₁₃' := by
          dsimp [p, s₁₃']
          calc (u₁ * u₂ * u₃) * (u₂ * (-s₁₃)) = -(u₁ * u₃ * s₁₃) * u₂ ^ 2 := by ring
            _ = -(u₁ * u₃ * s₁₃) := by rw [hu2_sq, mul_one]
        rw [hp1] at h1 h2 h3
        constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
      have he'' := he'
      rw [hp1] at he''
      rcases he'' with ⟨ha, hb, hQ⟩ | ⟨hne, hQ⟩
      · exact Or.inl ⟨hp1, (halign.mpr ⟨ha, hb⟩).1, (halign.mpr ⟨ha, hb⟩).2,
          fun x ↦ by have hx := hflip x; rw [hp1] at hx; rw [hx, hQ]; rfl⟩
      · exact Or.inr (Or.inl ⟨hp1, mt halign.mp hne,
          fun x ↦ by have hx := hflip x; rw [hp1] at hx; rw [hx, hQ]; rfl⟩)

/-! ### Section 4: Standing-assumption-compliant counterexamples -/

/-- Counterexample tensor `(s₁₂, s₁₃, s₂₃) = (1, 1, 1)`, `(u₁, u₂, u₃) = (1, -1, 1)` with uniform
`(2, 2)` entries `c`, lying in the non-trivial coordinate sign-flip orbit of `(III)`. -/
def signFlipCounterexample (c : ℝ) : CubicTensor 4 3 ℝ :=
  mkSignedTernaryQuartic 1 1 1 c c c 1 (-1) 1

/-- Definitional expansion of `signFlipCounterexample`. -/
theorem signFlipCounterexample_def (c : ℝ) :
    signFlipCounterexample c = mkSignedTernaryQuartic 1 1 1 c c c 1 (-1) 1 := rfl

/-- `signFlipCounterexample c` satisfies all standing hypotheses of the main theorem. -/
theorem isSignedTernaryQuartic_signFlipCounterexample (c : ℝ) :
    IsSignedTernaryQuartic (signFlipCounterexample c) := by
  rw [signFlipCounterexample_def, isSignedTernaryQuartic_mkSignedTernaryQuartic_iff]
  norm_num

/-- Off-diagonal `(2, 2)` entries of `signFlipCounterexample c` all equal `c`. -/
theorem signFlipCounterexample_iijj (c : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    signFlipCounterexample c ![i, i, j, j] = c := by
  rw [signFlipCounterexample_def]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    simp [mkSignedTernaryQuartic, countModeIdx_vec4]

/-- `signFlipCounterexample c` does not satisfy the un-flipped cyclic negative condition. -/
theorem not_isPaperCyclicNegConfig_signFlipCounterexample (c : ℝ) :
    ¬ IsPaperCyclicNegConfig (signFlipCounterexample c) := by
  intro h
  have hu1 : signFlipCounterexample c ![0, 0, 1, 2] = -1 := h.2.2.2.2.1
  rw [signFlipCounterexample_def, mkSignedTernaryQuartic_0012] at hu1
  norm_num at hu1

/-- `signFlipCounterexample c` does not satisfy the un-flipped critical-`5/2` condition. -/
theorem not_isPaperFiveHalvesConfig_signFlipCounterexample (c : ℝ) :
    ¬ IsPaperFiveHalvesConfig (signFlipCounterexample c) := by
  intro h
  rcases h with ⟨_, h2, _⟩ | hcyc | (⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h3⟩)
  · rw [signFlipCounterexample_def, mkSignedTernaryQuartic_0112] at h2; norm_num at h2
  · exact not_isPaperCyclicNegConfig_signFlipCounterexample c hcyc
  · rw [signFlipCounterexample_def, mkSignedTernaryQuartic_0012] at h1; norm_num at h1
  · rw [signFlipCounterexample_def, mkSignedTernaryQuartic_0012] at h1; norm_num at h1
  · rw [signFlipCounterexample_def, mkSignedTernaryQuartic_0122] at h3; norm_num at h3

/-! ### Section 5: Main positive semidefiniteness and positive definiteness criteria -/

private lemma neg_0222_of_signed {T : CubicTensor 4 3 ℝ} (hT : IsSignedTernaryQuartic T) :
    T ![0, 2, 2, 2] = -T ![0, 0, 0, 2] :=
  neg_of_mul_eq_neg_one_abs_one (hT.2.2.1 0 2 (by decide)) (hT.2.2.2.2 0 2 (by decide))

private lemma not_psd_of_neg_witness {T : CubicTensor 4 3 ℝ} {Q : (Fin 3 → ℝ) → ℝ}
    {e : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)} (hform : ∀ x, T.homogForm x = Q (e x))
    {y : Fin 3 → ℝ} (hy : Q y < 0) : ¬ T.IsPosSemidef := fun hpsd ↦ by
  have hx := hpsd (e.symm y)
  rw [hform, Equiv.apply_symm_apply] at hx
  linarith

private lemma not_pd_of_neg_witness {T : CubicTensor 4 3 ℝ} {Q : (Fin 3 → ℝ) → ℝ}
    {e : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)} (he0 : e 0 = 0) (hform : ∀ x, T.homogForm x = Q (e x))
    {y : Fin 3 → ℝ} (hy0 : y ≠ 0) (hy : Q y < 0) : ¬ T.IsPosDef := fun hpd ↦ by
  have hx := hpd (e.symm y) fun h0 ↦ hy0 (by
    have := congrArg e h0; rwa [Equiv.apply_symm_apply, he0] at this)
  rw [hform, Equiv.apply_symm_apply] at hx
  linarith

/-- Necessary and sufficient condition for positive semidefiniteness at critical `(2, 2)` value
`11 / 6`: `T.IsPosSemidef ↔ IsSignAlignedCyclicNeg T`. -/
theorem isPosSemidef_eleven_sixths_iff {T : CubicTensor 4 3 ℝ} (hT : IsSignedTernaryQuartic T)
    (hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 11 / 6) :
    T.IsPosSemidef ↔ IsSignAlignedCyclicNeg T := by
  obtain ⟨_, hs12, hs13, hs23, hu1, hu2, hu3⟩ := eq_mkSignedTernaryQuartic hT
  obtain ⟨e, _, hcls⟩ := orbit_classify _ _ _ _ _ _ (11 / 6) hs12 hs13 hs23 hu1 hu2 hu3
  have h0222 := neg_0222_of_signed hT
  have hform (x : Fin 3 → ℝ) := homogForm_eq_poly4_of_uniform hT hc x
  rcases hcls with ⟨hp, ha, hb, heq⟩ | ⟨hp, hne, heq⟩ | ⟨hp, heq | heq⟩
  · refine ⟨fun _ ↦ ⟨hp, ha, by rw [h0222]; exact hb⟩, fun _ x ↦ ?_⟩
    rw [hform x, heq x]; exact model1_eleven_sixths_nonneg (e x)
  · have hneg : poly4 (-1) 1 1 (11 / 6) (-1) (-1) (-1) ![-1, -1, -3] < 0 := by
      have hm := poly4_mono (s₁₂ := -1) (s₁₃ := 1) (s₂₃ := 1)
        (c₁ := 11 / 6) (c₂ := 5 / 2) (u₁ := -1) (u₂ := -1) (u₃ := -1) (by norm_num)
        ![-1, -1, -3]
      linarith [model4_five_halves_neg]
    exact ⟨fun hpsd ↦ absurd hpsd (not_psd_of_neg_witness (fun x ↦ by rw [hform, heq]) hneg),
      fun halign ↦ absurd ⟨halign.2.1, by rw [← h0222]; exact halign.2.2⟩ hne⟩
  · have hneg : poly4 (-1) 1 (-1) (11 / 6) 1 1 1 ![1, 1 / 5, -1 / 5] < 0 := by
      have hm := poly4_mono (s₁₂ := -1) (s₁₃ := 1) (s₂₃ := -1)
        (c₁ := 11 / 6) (c₂ := 2) (u₁ := 1) (u₂ := 1) (u₃ := 1) (by norm_num) ![1, 1 / 5, -1 / 5]
      linarith [model2_two_neg]
    exact ⟨fun hpsd ↦ absurd hpsd (not_psd_of_neg_witness (fun x ↦ by rw [hform, heq]) hneg),
      fun halign ↦ by linarith [halign.1]⟩
  · have hneg : poly4 (-1) 1 1 (11 / 6) 1 1 1 ![1, 1 / 5, -1 / 5] < 0 := by
      have hm := poly4_mono (s₁₂ := -1) (s₁₃ := 1) (s₂₃ := 1)
        (c₁ := 11 / 6) (c₂ := 2) (u₁ := 1) (u₂ := 1) (u₃ := 1) (by norm_num) ![1, 1 / 5, -1 / 5]
      linarith [model3_two_neg]
    exact ⟨fun hpsd ↦ absurd hpsd (not_psd_of_neg_witness (fun x ↦ by rw [hform, heq]) hneg),
      fun halign ↦ by linarith [halign.1]⟩

/-- Sufficiency of the cyclic negative sign configuration at critical value `11 / 6`. -/
theorem isPosSemidef_eleven_sixths_of_isPaperCyclicNegConfig {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 11 / 6)
    (hcfg : IsPaperCyclicNegConfig T) : T.IsPosSemidef :=
  (isPosSemidef_eleven_sixths_iff hT hc).mpr hcfg.isSignAlignedCyclicNeg

/-- Exact zero locus characterization for the cyclic negative sign configuration at critical value
`11 / 6`: `T.homogForm x = 0 ↔ x 0 = x 1 ∧ x 1 = x 2`. -/
theorem homogForm_eleven_sixths_eq_zero_iff {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 11 / 6)
    (hcfg : IsPaperCyclicNegConfig T) (x : Fin 3 → ℝ) :
    T.homogForm x = 0 ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  have hs01 : |T ![0, 0, 0, 1]| = 1 := hT.2.2.1 0 1 (by decide)
  rcases hcfg with ⟨h0111, h1222, h0001, h0222, hu1, hu2, hu3⟩
  have hm02 := neg_0222_of_signed hT
  have hs13 : T ![0, 0, 0, 2] = -T ![0, 0, 0, 1] := by linarith
  have hs23 : T ![1, 1, 1, 2] = T ![0, 0, 0, 1] := by linarith
  rw [homogForm_eq_poly4_of_uniform hT hc x, hu1, hu2, hu3, hs13, hs23]
  rcases abs_eq (zero_le_one' ℝ) |>.mp hs01 with hs | hs
  · rw [hs]
    have hsw : poly4 1 (-1) 1 (11 / 6) (-1) (-1) (-1) x =
        poly4 (-1) 1 (-1) (11 / 6) (-1) (-1) (-1) ![x 2, x 1, x 0] := by
      simpa using poly4_swap02 1 (-1) 1 (11 / 6) (-1) (-1) (-1) x
    rw [hsw, model1_eleven_sixths_eq_zero_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨h21, h10⟩ ↦ ⟨h10.symm, h21.symm⟩, fun ⟨h01, h12⟩ ↦ ⟨h12.symm, h01.symm⟩⟩
  · rw [hs]; simpa using model1_eleven_sixths_eq_zero_iff x

/-- Necessary and sufficient condition for positive definiteness at critical `(2, 2)` value `2`:
`T.IsPosDef ↔ IsSignAlignedCyclicNeg T`. -/
theorem isPosDef_two_iff {T : CubicTensor 4 3 ℝ} (hT : IsSignedTernaryQuartic T)
    (hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 2) :
    T.IsPosDef ↔ IsSignAlignedCyclicNeg T := by
  obtain ⟨_, hs12, hs13, hs23, hu1, hu2, hu3⟩ := eq_mkSignedTernaryQuartic hT
  obtain ⟨e, he0, hcls⟩ := orbit_classify _ _ _ _ _ _ 2 hs12 hs13 hs23 hu1 hu2 hu3
  have h0222 := neg_0222_of_signed hT
  have hform (x : Fin 3 → ℝ) := homogForm_eq_poly4_of_uniform hT hc x
  have hne1 : ![1, 1 / 5, -1 / 5] ≠ (0 : Fin 3 → ℝ) := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  have hne2 : ![-1, -1, -3] ≠ (0 : Fin 3 → ℝ) := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  rcases hcls with ⟨hp, ha, hb, heq⟩ | ⟨hp, hne, heq⟩ | ⟨hp, heq | heq⟩
  · refine ⟨fun _ ↦ ⟨hp, ha, by rw [h0222]; exact hb⟩, fun _ x hx ↦ ?_⟩
    rw [hform x, heq x]; exact model1_two_pos fun h0 ↦ hx (e.injective (h0.trans he0.symm))
  · have hneg : poly4 (-1) 1 1 2 (-1) (-1) (-1) ![-1, -1, -3] < 0 := by
      have hm := poly4_mono (s₁₂ := -1) (s₁₃ := 1) (s₂₃ := 1)
        (c₁ := 2) (c₂ := 5 / 2) (u₁ := -1) (u₂ := -1) (u₃ := -1) (by norm_num) ![-1, -1, -3]
      linarith [model4_five_halves_neg]
    exact ⟨fun hpd ↦ absurd hpd (not_pd_of_neg_witness he0 (fun x ↦ by rw [hform, heq]) hne2 hneg),
      fun halign ↦ absurd ⟨halign.2.1, by rw [← h0222]; exact halign.2.2⟩ hne⟩
  · exact ⟨fun hpd ↦ absurd hpd
        (not_pd_of_neg_witness he0 (fun x ↦ by rw [hform, heq]) hne1 model2_two_neg),
      fun halign ↦ by linarith [halign.1]⟩
  · exact ⟨fun hpd ↦ absurd hpd
        (not_pd_of_neg_witness he0 (fun x ↦ by rw [hform, heq]) hne1 model3_two_neg),
      fun halign ↦ by linarith [halign.1]⟩

/-- Sufficiency of the cyclic negative sign configuration at critical value `2`. -/
theorem isPosDef_two_of_isPaperCyclicNegConfig {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 2)
    (hcfg : IsPaperCyclicNegConfig T) : T.IsPosDef :=
  (isPosDef_two_iff hT hc).mpr hcfg.isSignAlignedCyclicNeg

/-- Necessary and sufficient condition for positive definiteness at critical `(2, 2)` value `5 / 2`:
`T.IsPosDef ↔ IsFiveHalvesPosDefConfig T`. -/
theorem isPosDef_five_halves_iff {T : CubicTensor 4 3 ℝ} (hT : IsSignedTernaryQuartic T)
    (hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 5 / 2) :
    T.IsPosDef ↔ IsFiveHalvesPosDefConfig T := by
  obtain ⟨_, hs12, hs13, hs23, hu1, hu2, hu3⟩ := eq_mkSignedTernaryQuartic hT
  obtain ⟨e, he0, hcls⟩ := orbit_classify _ _ _ _ _ _ (5 / 2) hs12 hs13 hs23 hu1 hu2 hu3
  have h0222 := neg_0222_of_signed hT
  have hform (x : Fin 3 → ℝ) := homogForm_eq_poly4_of_uniform hT hc x
  have hne2 : ![-1, -1, -3] ≠ (0 : Fin 3 → ℝ) := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  rcases hcls with ⟨hp, ha, hb, heq⟩ | ⟨hp, hne, heq⟩ | ⟨hp, heq | heq⟩
  · refine ⟨fun _ ↦ Or.inr ⟨ha, by rw [h0222]; exact hb⟩, fun _ x hx ↦ ?_⟩
    rw [hform x, heq x]
    have hm := poly4_mono (s₁₂ := -1) (s₁₃ := 1) (s₂₃ := -1)
      (c₁ := 2) (c₂ := 5 / 2) (u₁ := -1) (u₂ := -1) (u₃ := -1) (by norm_num) (e x)
    linarith [model1_two_pos fun h0 ↦ hx (e.injective (h0.trans he0.symm))]
  · refine ⟨fun hpd ↦ absurd hpd
        (not_pd_of_neg_witness he0 (fun x ↦ by rw [hform, heq]) hne2 model4_five_halves_neg), ?_⟩
    rintro (hp1 | hpair)
    · linarith
    · exact absurd ⟨hpair.1, by rw [← h0222]; exact hpair.2⟩ hne
  · refine ⟨fun _ ↦ Or.inl hp, fun _ x hx ↦ ?_⟩
    rw [hform x, heq x]
    exact model2_five_halves_pos fun h0 ↦ hx (e.injective (h0.trans he0.symm))
  · refine ⟨fun _ ↦ Or.inl hp, fun _ x hx ↦ ?_⟩
    rw [hform x, heq x]
    exact model3_five_halves_pos fun h0 ↦ hx (e.injective (h0.trans he0.symm))

/-- Sufficiency of the un-flipped critical-`5/2` condition. -/
theorem isPosDef_five_halves_of_isPaperFiveHalvesConfig {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 5 / 2)
    (hcfg : IsPaperFiveHalvesConfig T) : T.IsPosDef :=
  (isPosDef_five_halves_iff hT hc).mpr hcfg.isFiveHalvesPosDefConfig

/-- Unconditional positive definiteness when all off-diagonal `(2, 2)` entries satisfy
`8 / 3 ≤ T ![i, i, j, j]`. -/
theorem isPosDef_of_eight_thirds_le {T : CubicTensor 4 3 ℝ} (hT : IsSignedTernaryQuartic T)
    (hc : ∀ i j : Fin 3, i ≠ j → 8 / 3 ≤ T ![i, i, j, j]) : T.IsPosDef := by
  obtain ⟨_, hs12, hs13, hs23, hu1, hu2, hu3⟩ := eq_mkSignedTernaryQuartic hT
  obtain ⟨e, he0, hcls⟩ := orbit_classify _ _ _ _ _ _ (8 / 3) hs12 hs13 hs23 hu1 hu2 hu3
  intro x hx
  have hge : poly4 (T ![0, 0, 0, 1]) (T ![0, 0, 0, 2]) (T ![1, 1, 1, 2]) (8 / 3)
      (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2]) x ≤ T.homogForm x := by
    have h01 : 0 ≤ T ![0, 0, 1, 1] - 8 / 3 := sub_nonneg.mpr (hc 0 1 (by decide))
    have h02 : 0 ≤ T ![0, 0, 2, 2] - 8 / 3 := sub_nonneg.mpr (hc 0 2 (by decide))
    have h12 : 0 ≤ T ![1, 1, 2, 2] - 8 / 3 := sub_nonneg.mpr (hc 1 2 (by decide))
    have hdiff : T.homogForm x - poly4 (T ![0, 0, 0, 1]) (T ![0, 0, 0, 2]) (T ![1, 1, 1, 2])
        (8 / 3) (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2]) x =
        6 * ((T ![0, 0, 1, 1] - 8 / 3) * x 0 ^ 2 * x 1 ^ 2 +
          (T ![0, 0, 2, 2] - 8 / 3) * x 0 ^ 2 * x 2 ^ 2 +
          (T ![1, 1, 2, 2] - 8 / 3) * x 1 ^ 2 * x 2 ^ 2) := by
      rw [homogForm_eq_of_isSignedTernaryQuartic hT]; dsimp [poly4]; ring
    have hnn : 0 ≤ 6 * ((T ![0, 0, 1, 1] - 8 / 3) * x 0 ^ 2 * x 1 ^ 2 +
        (T ![0, 0, 2, 2] - 8 / 3) * x 0 ^ 2 * x 2 ^ 2 +
        (T ![1, 1, 2, 2] - 8 / 3) * x 1 ^ 2 * x 2 ^ 2) := by positivity
    linarith
  have he_ne : e x ≠ 0 := fun h0 ↦ hx (e.injective (h0.trans he0.symm))
  rcases hcls with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq | heq⟩
  · have hm := poly4_mono (s₁₂ := -1) (s₁₃ := 1) (s₂₃ := -1)
      (c₁ := 2) (c₂ := 8 / 3) (u₁ := -1) (u₂ := -1) (u₃ := -1) (by norm_num) (e x)
    linarith [heq x, model1_two_pos he_ne]
  · linarith [heq x, model4_eight_thirds_pos he_ne]
  · have hm := poly4_mono (s₁₂ := -1) (s₁₃ := 1) (s₂₃ := -1)
      (c₁ := 5 / 2) (c₂ := 8 / 3) (u₁ := 1) (u₂ := 1) (u₃ := 1) (by norm_num) (e x)
    linarith [heq x, model2_five_halves_pos he_ne]
  · have hm := poly4_mono (s₁₂ := -1) (s₁₃ := 1) (s₂₃ := 1)
      (c₁ := 5 / 2) (c₂ := 8 / 3) (u₁ := 1) (u₂ := 1) (u₃ := 1) (by norm_num) (e x)
    linarith [heq x, model3_five_halves_pos he_ne]

/-- `signFlipCounterexample (11 / 6)` is positive semidefinite while violating `(III)`. -/
theorem isPosSemidef_signFlipCounterexample_eleven_sixths :
    (signFlipCounterexample (11 / 6)).IsPosSemidef := by
  refine (isPosSemidef_eleven_sixths_iff
    (isSignedTernaryQuartic_signFlipCounterexample (11 / 6))
    (fun _ _ hij ↦ signFlipCounterexample_iijj (11 / 6) hij)).mpr ?_
  simp [isSignAlignedCyclicNeg_iff, signFlipCounterexample_def]

/-- `signFlipCounterexample 2` is positive definite while violating `(III)`. -/
theorem isPosDef_signFlipCounterexample_two : (signFlipCounterexample 2).IsPosDef := by
  refine (isPosDef_two_iff (isSignedTernaryQuartic_signFlipCounterexample 2)
    (fun _ _ hij ↦ signFlipCounterexample_iijj 2 hij)).mpr ?_
  simp [isSignAlignedCyclicNeg_iff, signFlipCounterexample_def]

/-- `signFlipCounterexample (5 / 2)` is positive definite while violating `(IV)`. -/
theorem isPosDef_signFlipCounterexample_five_halves :
    (signFlipCounterexample (5 / 2)).IsPosDef := by
  refine (isPosDef_five_halves_iff (isSignedTernaryQuartic_signFlipCounterexample (5 / 2))
    (fun _ _ hij ↦ signFlipCounterexample_iijj (5 / 2) hij)).mpr ?_
  simp [isFiveHalvesPosDefConfig_iff, signFlipCounterexample_def]

/-- Joint intended-domain non-vacuity witness: there exists a tensor satisfying
`IsSignedTernaryQuartic`, uniform `(2, 2)` value `2`, `IsPaperCyclicNegConfig`, and
`CubicTensor.IsPosDef`. -/
theorem exists_isSignedTernaryQuartic_isPaperCyclicNegConfig_isPosDef :
    ∃ T : CubicTensor 4 3 ℝ,
      IsSignedTernaryQuartic T ∧
        (∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 2) ∧
        IsPaperCyclicNegConfig T ∧
        T.IsPosDef := by
  let T : CubicTensor 4 3 ℝ := mkSignedTernaryQuartic (-1) 1 (-1) 2 2 2 (-1) (-1) (-1)
  have hT : IsSignedTernaryQuartic T := by
    rw [isSignedTernaryQuartic_mkSignedTernaryQuartic_iff]; norm_num
  have hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [T, mkSignedTernaryQuartic, countModeIdx_vec4]
  have hcfg : IsPaperCyclicNegConfig T := by
    rw [isPaperCyclicNegConfig_iff]; simp [T]
  exact ⟨T, hT, hc, hcfg, isPosDef_two_of_isPaperCyclicNegConfig hT hc hcfg⟩

end Papers.arxiv_2406_04010
