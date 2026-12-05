module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakil Rafi, Joshua Lee Padgett, Ukash
   Nakarmi, "Towards an Algebraic Framework For Approximating Functions Using Neural Network
   Polynomials", arXiv:2402.01058 (v1), https://arxiv.org/abs/2402.01058. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

/-!
# Algebraic ANN Operations, Tunneling, Unequal-Depth Sums, and Trapezoidal Networks

This module formalizes the foundational artificial neural network operations and quadrature
building blocks from Sections 2.1–2.4, Section 2.9, and Appendix A.1 of Rafi, Padgett, and Nakarmi
(`arXiv:2402.01058v1`) under standard Lean axioms:

1. **Scalar evaluation and serial composition invariants**: `evalScalar`, `continuous_evalScalar`,
   `paramCount_comp_le`, `dimAt_comp_hiddenLength`, and `comp_properties`.
2. **Affine, replication, summation, and left/right scalar multiplication**: `affNet`, `cpyNet`,
   `sumNet`, `scalarLeftMul`, `scalarRightMul`, and their instantiation laws
   (`scalar_mul_instantiation`).
3. **Equal- and unequal-depth stacking, identity, tunneling, and sums**: `sameDepthStack`, `idNet`,
   `tunNet` (`Tun_n`) with continuity, depth, identity realization, exact parameter count (`2` for
   `n = 1`, `7 + 6(n - 2)` for `n ≥ 2`), layer architecture, and width-based domination, together
   with `padScalarANN`, `unequalStack`, `sameDepthSum`, and `unequalSum`.
4. **Trapezoidal quadrature networks**: single-panel `trpNet` (`Trp^h`) and composite `etrNet`
   (`Etr^{N,h}`), bridged to `intervalIntegral.compositeTrapezoidal`.

## Main declarations

- `Papers.arxiv_2402_01058.evalScalar`, `Papers.arxiv_2402_01058.continuous_evalScalar`,
  `Papers.arxiv_2402_01058.paramCount_comp_le`, `Papers.arxiv_2402_01058.comp_properties`.
- `Papers.arxiv_2402_01058.affNet`, `Papers.arxiv_2402_01058.cpyNet`,
  `Papers.arxiv_2402_01058.sumNet`, `Papers.arxiv_2402_01058.scalarLeftMul`,
  `Papers.arxiv_2402_01058.scalarRightMul`, `Papers.arxiv_2402_01058.scalar_mul_instantiation`.
- `Papers.arxiv_2402_01058.sameDepthStack`, `Papers.arxiv_2402_01058.idNet`,
  `Papers.arxiv_2402_01058.tunNet`, `Papers.arxiv_2402_01058.length_tunNet`,
  `Papers.arxiv_2402_01058.realizeAt_tunNet`, `Papers.arxiv_2402_01058.evalScalar_tunNet`,
  `Papers.arxiv_2402_01058.paramCount_tunNet_one`,
  `Papers.arxiv_2402_01058.paramCount_tunNet_of_two_le`,
  `Papers.arxiv_2402_01058.dims_tunNet_one`, `Papers.arxiv_2402_01058.dims_tunNet_of_two_le`,
  `Papers.arxiv_2402_01058.paramCount_tunNet_le_of_widths`.
- `Papers.arxiv_2402_01058.padScalarANN`, `Papers.arxiv_2402_01058.unequalStack`,
  `Papers.arxiv_2402_01058.sameDepthSum`, `Papers.arxiv_2402_01058.unequalSum`.
- `Papers.arxiv_2402_01058.trpNet`, `Papers.arxiv_2402_01058.realizeAt_trpNet`,
  `Papers.arxiv_2402_01058.etrNet`, `Papers.arxiv_2402_01058.realizeAt_etrNet`,
  `Papers.arxiv_2402_01058.eval_etrNet_eq_compositeTrapezoidal`,
  `Papers.arxiv_2402_01058.etr_dims_paramCount_discrepancy`.

## Source correspondence

From `main.tex` (`arXiv:2402.01058v1`):
- Section 2.1–2.2, Definitions `\label{paramdef,widthdef}`,
  and Lemma `\label{lem: comp_prop}`: `evalScalar`, `paramCount_comp_le`, `comp_properties`.
- Section 2.3, Definitions `\label{def:cpy}`, and Theorem at
  lines 355–364: `affNet`, `cpyNet`, `sumNet`, `scalarLeftMul`, `scalarRightMul`,
  `scalar_mul_instantiation`.
- Section 2.4 & Appendix A.1, Definitions `\label{def:stk}`, and Lemma `\label{tun_prop}`:
  `sameDepthStack`, `idNet`, `tunNet`,
  `unequalStack`, `sameDepthSum`, `unequalSum`.
- Section 2.9, Lemmas `\label{trp_prop}` and `\label{etr_prop}`: `trpNet`, `etrNet`.

## Formalization Notes

- In Section 2.9, Lemma `\label{etr_prop}` (lines 640–647), the mesh vector is
  `x = [x_0, ..., x_n] ∈ ℝ^{n+1}` and item (4) states `P(Etr^{n,h}) = n + 2`, whereas item (1)
  writes `C(ℝ^n, ℝ)` and item (5) writes `L(Etr^{n,h}) = (n, 1)`. Any single-layer network with
  architecture `[n, 1]` has `n + 1 ≠ n + 2` parameters (`etr_dims_paramCount_discrepancy`); the
  `n`-panel composite trapezoidal network `etrNet n h` on `ℝ^{n+1}` has architecture `[n + 1, 1]`
  and `n + 2` parameters (`dims_etrNet`, `paramCount_etrNet`).
-/

public section

namespace Papers.arxiv_2402_01058

open NeuralNetwork NeuralNetwork.ANN

/-! ### Scalar Evaluation and Composition Properties -/

section ScalarAndComposition

/-- Evaluate a scalar-input, scalar-output `ANN` on `x : ℝ` under activation `a : ℝ → ℝ`. -/
def evalScalar (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (x : ℝ) : ℝ :=
  Φ.realizeAt a hin hout (fun _ ↦ x) 0

lemma evalScalar_def (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    evalScalar Φ a hin hout = fun x ↦ Φ.realizeAt a hin hout (fun _ ↦ x) 0 := by rfl

lemma evalScalar_apply (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (x : ℝ) :
    evalScalar Φ a hin hout x = Φ.realizeAt a hin hout (fun _ ↦ x) 0 := by rfl

lemma evalScalar_proof_irrel (Φ : ANN) (a : ℝ → ℝ)
    (hin₁ hin₂ : Φ.inDim = 1) (hout₁ hout₂ : Φ.outDim = 1) (x : ℝ) :
    evalScalar Φ a hin₁ hout₁ x = evalScalar Φ a hin₂ hout₂ x := by rfl

/-- Continuity of `evalScalar Φ a hin hout` when `a` is continuous. -/
theorem continuous_evalScalar (Φ : ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    Continuous (evalScalar Φ a hin hout) := by
  rw [evalScalar_def]
  have h1 : Continuous (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) :=
    continuous_pi fun _ ↦ continuous_id
  exact (continuous_apply (0 : Fin 1)).comp ((Φ.continuous_realizeAt ha hin hout).comp h1)

@[simp, grind =]
theorem evalScalar_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim)
    (hin₁ : Φ₁.inDim = 1) (hout₁ : Φ₁.outDim = 1)
    (hin₂ : Φ₂.inDim = 1) (hout₂ : Φ₂.outDim = 1)
    (a : ℝ → ℝ) (x : ℝ) :
    evalScalar (Φ₁.comp Φ₂ h) a (by rw [inDim_comp, hin₂]) (by rw [outDim_comp, hout₁]) x =
      evalScalar Φ₁ a hin₁ hout₁ (evalScalar Φ₂ a hin₂ hout₂ x) := by
  simp only [evalScalar_apply]
  rw [realizeAt_comp Φ₁ Φ₂ h a hin₂ hout₂ hin₁ hout₁ (fun _ ↦ x)]
  congr 1
  ext i
  fin_cases i
  rfl

/-- Parameter count upper bound under serial composition:
`P(Φ₁ • Φ₂) ≤ P(Φ₁) + P(Φ₂) + W_1(Φ₁) * W_{H(Φ₂)}(Φ₂)`. -/
theorem paramCount_comp_le (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).paramCount ≤
      Φ₁.paramCount + Φ₂.paramCount + Φ₁.dimAt 1 * Φ₂.dimAt Φ₂.hiddenLength := by
  have hL₁ := Φ₁.one_le_length
  have hL₂ := Φ₂.one_le_length
  set C := Φ₁.comp Φ₂ h with hCdef
  have hClen : C.length = (Φ₂.length - 1) + 1 + (Φ₁.length - 1) := by
    rw [hCdef, length_comp]; omega
  rw [paramCount_eq_sum_dimAt, hClen, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_one, add_zero]
  have hsum₂ : ∑ k ∈ Finset.range (Φ₂.length - 1), C.dimAt (k + 1) * (C.dimAt k + 1) ≤
      Φ₂.paramCount := by
    rw [paramCount_eq_sum_dimAt, show Φ₂.length = (Φ₂.length - 1) + 1 by omega,
      Finset.sum_range_succ]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun k hk ↦ ?_) (Nat.zero_le _)
    rw [Finset.mem_range] at hk
    rw [hCdef, dimAt_comp_of_lt Φ₁ Φ₂ h (by omega), dimAt_comp_of_lt Φ₁ Φ₂ h (by omega)]
  have hmid : C.dimAt ((Φ₂.length - 1) + 1) * (C.dimAt (Φ₂.length - 1) + 1) =
      Φ₁.dimAt 1 * Φ₂.dimAt Φ₂.hiddenLength + Φ₁.dimAt 1 := by
    have h1 : C.dimAt ((Φ₂.length - 1) + 1) = Φ₁.dimAt 1 := by
      rw [hCdef, dimAt_comp, ite_eq_right_iff.mpr (fun hlt ↦ by omega)]
      congr 1; omega
    have h2 : C.dimAt (Φ₂.length - 1) = Φ₂.dimAt Φ₂.hiddenLength := by
      rw [hCdef, dimAt_comp_of_lt Φ₁ Φ₂ h (by omega), hiddenLength_def]
    rw [h1, h2]; ring
  have hsum₁ : Φ₁.dimAt 1 +
      ∑ k ∈ Finset.range (Φ₁.length - 1),
        C.dimAt ((Φ₂.length - 1) + 1 + k + 1) * (C.dimAt ((Φ₂.length - 1) + 1 + k) + 1) ≤
      Φ₁.paramCount := by
    rw [paramCount_eq_sum_dimAt, show Φ₁.length = 1 + (Φ₁.length - 1) by omega,
      Finset.sum_range_add, Finset.sum_range_one, zero_add, dimAt_zero, Nat.add_sub_cancel_left]
    have hfirst : Φ₁.dimAt 1 ≤ Φ₁.dimAt 1 * (Φ₁.inDim + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine add_le_add hfirst (Finset.sum_le_sum fun k _ ↦ ?_)
    have ha : C.dimAt ((Φ₂.length - 1) + 1 + k + 1) = Φ₁.dimAt (k + 2) := by
      rw [hCdef, dimAt_comp, ite_eq_right_iff.mpr (fun hlt ↦ by omega)]
      congr 1; omega
    have hb : C.dimAt ((Φ₂.length - 1) + 1 + k) = Φ₁.dimAt (k + 1) := by
      rw [hCdef, dimAt_comp, ite_eq_right_iff.mpr (fun hlt ↦ by omega)]
      congr 1; omega
    rw [ha, hb, add_comm 1 k]
  omega

/-- Penultimate layer dimension under serial composition `Φ₁ • Φ₂`. -/
theorem dimAt_comp_hiddenLength (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).dimAt (Φ₁.comp Φ₂ h).hiddenLength =
      if Φ₁.length = 1 then Φ₂.dimAt Φ₂.hiddenLength else Φ₁.dimAt Φ₁.hiddenLength := by
  have h1 := Φ₁.one_le_length
  have h2 := Φ₂.one_le_length
  rw [hiddenLength_def, length_comp, dimAt_comp]
  by_cases hlt : Φ₁.length + Φ₂.length - 1 - 1 < Φ₂.length
  · have hL1 : Φ₁.length = 1 := by omega
    rw [ite_eq_left hlt, ite_eq_left hL1, hiddenLength_def]
    congr 1; omega
  · have hL1 : Φ₁.length ≠ 1 := by omega
    rw [ite_eq_right hlt, ite_eq_right hL1, hiddenLength_def]
    congr 1; omega

/-- Summary of serial composition properties: depth, layer configuration, hidden-layer count,
parameter upper bound, continuity, and functoriality of instantiation. -/
theorem comp_properties (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).length = Φ₁.length + Φ₂.length - 1 ∧
    (Φ₁.comp Φ₂ h).dims = Φ₂.dims.dropLast ++ Φ₁.dims.tail ∧
    (Φ₁.comp Φ₂ h).hiddenLength = Φ₁.hiddenLength + Φ₂.hiddenLength ∧
    (Φ₁.comp Φ₂ h).paramCount ≤
      Φ₁.paramCount + Φ₂.paramCount + Φ₁.dimAt 1 * Φ₂.dimAt Φ₂.hiddenLength ∧
    (∀ {a : ℝ → ℝ}, Continuous a → Continuous ((Φ₁.comp Φ₂ h).realize a)) ∧
    (∀ (a : ℝ → ℝ) (x : Fin Φ₂.inDim → ℝ),
      (Φ₁.comp Φ₂ h).realize a x = Φ₁.realize a (castVec h (Φ₂.realize a x))) :=
  ⟨length_comp Φ₁ Φ₂ h, dims_comp Φ₁ Φ₂ h, hiddenLength_comp Φ₁ Φ₂ h,
    paramCount_comp_le Φ₁ Φ₂ h, fun ha ↦ continuous_realize_comp Φ₁ Φ₂ h ha,
    realize_comp Φ₁ Φ₂ h⟩

/-- Parameter count bound when precomposing a scalar-input `ANN` (`Φ.inDim = 1`) with a
single-layer linear network from `ℝ^m` to `ℝ¹` (`1 ≤ m`):
`P(Φ • Aff_{W, 0}) ≤ ((m + 1) / 2) * P(Φ)`. -/
theorem paramCount_comp_matrixANN_one_le (Φ : ANN) (hin : Φ.inDim = 1) {m : ℕ} (hm : 1 ≤ m)
    (W : Matrix (Fin 1) (Fin m) ℝ) :
    ((Φ.comp (matrixANN W) (by rw [hin, outDim_matrixANN])).paramCount : ℝ) ≤
      (((m : ℝ) + 1) / 2) * (Φ.paramCount : ℝ) := by
  have hL := Φ.one_le_length
  set C := Φ.comp (matrixANN W) (by rw [hin, outDim_matrixANN]) with hC
  have hdims : C.dims = m :: Φ.dims.tail := dims_comp_matrixANN Φ W _
  have hlen' : C.length = Φ.length := by
    rw [hC, length_comp, length_matrixANN]; omega
  have hdim0 : C.dimAt 0 = m := by
    rw [dimAt_def, hdims]; rfl
  have hdim_pos : ∀ j, 1 ≤ j → C.dimAt j = Φ.dimAt j := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [dimAt_def, dimAt_def, hdims]
    cases hΦ : Φ.dims with
    | nil => exact (Φ.dims_ne_nil hΦ).elim
    | cons d₀ tl => rfl
  rw [paramCount_eq_sum_dimAt C, paramCount_eq_sum_dimAt Φ, hlen',
    show Φ.length = 1 + (Φ.length - 1) by omega, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_one, Finset.sum_range_one, hdim0, hdim_pos 1 le_rfl, Φ.dimAt_zero, hin]
  push_cast
  have hfirst : (Φ.dimAt 1 : ℝ) * ((m : ℝ) + 1) =
      (((m : ℝ) + 1) / 2) * ((Φ.dimAt 1 : ℝ) * (1 + 1)) := by ring
  have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) / 2 := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith
  have hrest_eq : (∑ x ∈ Finset.range (Φ.length - 1),
      (C.dimAt (1 + x + 1) : ℝ) * ((C.dimAt (1 + x) : ℝ) + 1)) =
      ∑ x ∈ Finset.range (Φ.length - 1),
        (Φ.dimAt (1 + x + 1) : ℝ) * ((Φ.dimAt (1 + x) : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hdim_pos (1 + x + 1) (by omega), hdim_pos (1 + x) (by omega)]
  have hrest_nonneg : (0 : ℝ) ≤ ∑ x ∈ Finset.range (Φ.length - 1),
      (Φ.dimAt (1 + x + 1) : ℝ) * ((Φ.dimAt (1 + x) : ℝ) + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hrest_eq]
  linarith [le_mul_of_one_le_left hrest_nonneg hm1]

end ScalarAndComposition

/-! ### Affine, Copy, Sum, and Left/Right Scalar Multiplication -/

section AffineCopySumAndScalar

/-- Single-layer affine neural network `Aff_{W, b} = ((W, b))` from `ℝ^n` to `ℝ^m`. -/
@[expose] def affNet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : ANN :=
  affineANN W b

lemma affNet_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    affNet W b = affineANN W b := rfl

@[simp, grind =] lemma inDim_affNet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (affNet W b).inDim = n := rfl

@[simp, grind =] lemma outDim_affNet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (affNet W b).outDim = m := rfl

@[simp, grind =] lemma length_affNet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (affNet W b).length = 1 := rfl

@[simp, grind =] lemma dims_affNet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (affNet W b).dims = [n, m] := rfl

@[simp, grind =] lemma paramCount_affNet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    (affNet W b).paramCount = m * (n + 1) := by
  rw [affNet_def]; exact paramCount_single _

@[simp, grind =] lemma realize_affNet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (a : ℝ → ℝ) (x : Fin n → ℝ) :
    (affNet W b).realize a x = W.mulVec x + b := rfl

/-- Replication network `Cpy_{n, k}` copying a `k`-dimensional vector `n` times into `ℝ^{n k}`. -/
@[expose] def cpyNet (n k : ℕ) : ANN := extensionANN k n

lemma cpyNet_def (n k : ℕ) : cpyNet n k = extensionANN k n := rfl
@[simp, grind =] lemma inDim_cpyNet (n k : ℕ) : (cpyNet n k).inDim = k := rfl
@[simp, grind =] lemma outDim_cpyNet (n k : ℕ) : (cpyNet n k).outDim = n * k := rfl
@[simp, grind =] lemma length_cpyNet (n k : ℕ) : (cpyNet n k).length = 1 := rfl
@[simp, grind =] lemma dims_cpyNet (n k : ℕ) : (cpyNet n k).dims = [k, n * k] := rfl
@[simp, grind =] lemma realize_cpyNet (n k : ℕ) (a : ℝ → ℝ) (x : Fin k → ℝ) :
    (cpyNet n k).realize a x = concatVec (fun _ : Fin n ↦ x) :=
  realize_extensionANN k n a x

/-- Summation network `Sum_{n, k}` summing `n` blocks of dimension `k` into `ℝ^k`. -/
@[expose] def sumNet (n k : ℕ) : ANN := sumANN k n

lemma sumNet_def (n k : ℕ) : sumNet n k = sumANN k n := rfl
@[simp, grind =] lemma inDim_sumNet (n k : ℕ) : (sumNet n k).inDim = n * k := rfl
@[simp, grind =] lemma outDim_sumNet (n k : ℕ) : (sumNet n k).outDim = k := rfl
@[simp, grind =] lemma length_sumNet (n k : ℕ) : (sumNet n k).length = 1 := rfl
@[simp, grind =] lemma dims_sumNet (n k : ℕ) : (sumNet n k).dims = [n * k, k] := rfl
@[simp, grind =] lemma realize_sumNet (n k : ℕ) (a : ℝ → ℝ) (x : Fin (n * k) → ℝ) :
    (sumNet n k).realize a x = ∑ j : Fin n, blockVec x j :=
  realize_sumANN k n a x

/-- Scalar left-multiplication `r ▷ Φ := Aff_{r I, 0} • Φ` scaling the output by `r : ℝ`. -/
@[expose] def scalarLeftMul (r : ℝ) (Φ : ANN) : ANN :=
  scalarMul r Φ

lemma scalarLeftMul_def (r : ℝ) (Φ : ANN) : scalarLeftMul r Φ = scalarMul r Φ := rfl

@[simp, grind =] lemma inDim_scalarLeftMul (r : ℝ) (Φ : ANN) :
    (scalarLeftMul r Φ).inDim = Φ.inDim := rfl
@[simp, grind =] lemma outDim_scalarLeftMul (r : ℝ) (Φ : ANN) :
    (scalarLeftMul r Φ).outDim = Φ.outDim := rfl
@[simp, grind =] lemma length_scalarLeftMul (r : ℝ) (Φ : ANN) :
    (scalarLeftMul r Φ).length = Φ.length :=
  length_scalarMul r Φ
@[simp, grind =] lemma dims_scalarLeftMul (r : ℝ) (Φ : ANN) :
    (scalarLeftMul r Φ).dims = Φ.dims :=
  dims_scalarMul r Φ
@[simp, grind =] lemma dimAt_scalarLeftMul (r : ℝ) (Φ : ANN) (k : ℕ) :
    (scalarLeftMul r Φ).dimAt k = Φ.dimAt k :=
  dimAt_scalarMul r Φ k
@[simp, grind =] lemma paramCount_scalarLeftMul (r : ℝ) (Φ : ANN) :
    (scalarLeftMul r Φ).paramCount = Φ.paramCount :=
  paramCount_scalarMul r Φ

/-- Realization of `scalarLeftMul r Φ`: scales the output of `Φ` by `r`. -/
@[simp, grind =] theorem realize_scalarLeftMul (r : ℝ) (Φ : ANN) (a : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    (scalarLeftMul r Φ).realize a x = r • Φ.realize a x :=
  realize_scalarMul r Φ a x

@[simp, grind =] theorem realizeAt_scalarLeftMul (r : ℝ) (Φ : ANN) (a : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    (scalarLeftMul r Φ).realizeAt a (by rw [inDim_scalarLeftMul, hin])
        (by rw [outDim_scalarLeftMul, hout]) x =
      r • Φ.realizeAt a hin hout x :=
  realizeAt_scalarMul r Φ a hin hout x

@[simp, grind =]
theorem evalScalar_scalarLeftMul (r : ℝ) (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (a : ℝ → ℝ) (x : ℝ) :
    evalScalar (scalarLeftMul r Φ) a (by rw [inDim_scalarLeftMul, hin])
        (by rw [outDim_scalarLeftMul, hout]) x =
      r * evalScalar Φ a hin hout x := by
  have h := realizeAt_scalarLeftMul r Φ a hin hout (fun _ ↦ x)
  have h0 := congrFun h 0
  simp [evalScalar_apply]

/-- Scalar right-multiplication `Φ ◁ r := Φ • Aff_{r I, 0}` scaling the input by `r : ℝ`. -/
@[expose] def scalarRightMul (Φ : ANN) (r : ℝ) : ANN :=
  Φ.comp (matrixANN (r • (1 : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ)))
    (outDim_matrixANN _).symm

lemma scalarRightMul_def (Φ : ANN) (r : ℝ) :
    scalarRightMul Φ r =
      Φ.comp (matrixANN (r • (1 : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ)))
        (outDim_matrixANN _).symm := rfl

@[simp, grind =] lemma inDim_scalarRightMul (Φ : ANN) (r : ℝ) :
    (scalarRightMul Φ r).inDim = Φ.inDim := rfl
@[simp, grind =] lemma outDim_scalarRightMul (Φ : ANN) (r : ℝ) :
    (scalarRightMul Φ r).outDim = Φ.outDim := rfl
@[simp, grind =] lemma length_scalarRightMul (Φ : ANN) (r : ℝ) :
    (scalarRightMul Φ r).length = Φ.length := by
  rw [scalarRightMul_def, length_comp, length_matrixANN]; omega

/-- Scalar right-multiplication preserves the layer dimension tuple `Φ.dims`. -/
@[simp, grind =] theorem dims_scalarRightMul (Φ : ANN) (r : ℝ) :
    (scalarRightMul Φ r).dims = Φ.dims := by
  rw [scalarRightMul_def, dims_comp_matrixANN]
  have hhead : Φ.dims.head Φ.dims_ne_nil = Φ.inDim := Φ.chain.head_dims
  simpa [hhead] using List.cons_head_tail Φ.dims_ne_nil

@[simp, grind =] lemma dimAt_scalarRightMul (Φ : ANN) (r : ℝ) (k : ℕ) :
    (scalarRightMul Φ r).dimAt k = Φ.dimAt k :=
  dimAt_eq_of_dims_eq (dims_scalarRightMul Φ r) k

@[simp, grind =] lemma paramCount_scalarRightMul (Φ : ANN) (r : ℝ) :
    (scalarRightMul Φ r).paramCount = Φ.paramCount :=
  paramCount_eq_of_dims_eq (dims_scalarRightMul Φ r)

/-- Realization of `scalarRightMul Φ r`: evaluates `Φ` at `r • x`. -/
@[simp, grind =] theorem realize_scalarRightMul (Φ : ANN) (r : ℝ) (a : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    (scalarRightMul Φ r).realize a x = Φ.realize a (r • x) := by
  dsimp only [scalarRightMul]
  rw [realize_comp_matrixANN, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

@[simp, grind =] theorem evalScalar_scalarRightMul (Φ : ANN) (r : ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (a : ℝ → ℝ) (x : ℝ) :
    evalScalar (scalarRightMul Φ r) a (by rw [inDim_scalarRightMul, hin])
        (by rw [outDim_scalarRightMul, hout]) x =
      evalScalar Φ a hin hout (r * x) := by
  have h1 : ∀ (h₁ : (scalarRightMul Φ r).inDim = 1) (h₂ : (scalarRightMul Φ r).outDim = 1),
      evalScalar (scalarRightMul Φ r) a h₁ h₂ x = evalScalar Φ a hin hout (r * x) := by
    rcases Φ with ⟨m, n, c⟩
    dsimp only at hin hout
    subst hin hout
    intro h₁ h₂
    simp only [evalScalar_apply, realizeAt_def, castVec_rfl]
    have h2 := congrFun (realize_scalarRightMul (ANN.mk 1 1 c) r a (fun _ : Fin 1 ↦ x))
      ⟨0, Nat.zero_lt_one⟩
    refine h2.trans ?_
    congr 2
  exact h1 _ _

/-- Instantiation theorem for scalar left- and right-multiplication of an `ANN`:
`(r ▷ Φ)` scales outputs by `r`, and `(Φ ◁ r)` scales inputs by `r`. -/
theorem scalar_mul_instantiation (r : ℝ) (Φ : ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    (scalarLeftMul r Φ).realize a x = r • Φ.realize a x ∧
    (scalarRightMul Φ r).realize a x = Φ.realize a (r • x) :=
  ⟨realize_scalarLeftMul r Φ a x, realize_scalarRightMul Φ r a x⟩

end AffineCopySumAndScalar

/-! ### Stacking, Identity, Tunneling Networks, and Sums -/

section TunnelingAndUnequalSums

/-- Parallel stacking `⊟_{i=1}^n Φ_i` of `n` networks of common depth `L`. -/
@[expose] def sameDepthStack {n : ℕ} (L : ℕ) (Φ : Fin n → ANN) : ANN :=
  parallelize L Φ

lemma sameDepthStack_def {n : ℕ} (L : ℕ) (Φ : Fin n → ANN) :
    sameDepthStack L Φ = parallelize L Φ := rfl

@[simp, grind =] lemma inDim_sameDepthStack {n : ℕ} (L : ℕ) (Φ : Fin n → ANN) :
    (sameDepthStack L Φ).inDim = ∑ k : Fin n, (Φ k).inDim :=
  inDim_parallelize L Φ

@[simp, grind =] lemma outDim_sameDepthStack {n : ℕ} {L : ℕ} {Φ : Fin n → ANN}
    (hL : ∀ k, (Φ k).length = L) :
    (sameDepthStack L Φ).outDim = ∑ k : Fin n, (Φ k).outDim :=
  outDim_parallelize hL

@[simp, grind =] lemma length_sameDepthStack {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (Φ : Fin n → ANN) :
    (sameDepthStack L Φ).length = L :=
  length_parallelize hpos Φ

@[simp, grind =] lemma dimAt_sameDepthStack {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (Φ : Fin n → ANN)
    {i : ℕ} (hi : i ≤ L) :
    (sameDepthStack L Φ).dimAt i = ∑ k : Fin n, (Φ k).dimAt i :=
  dimAt_parallelize hpos Φ hi

@[simp, grind =] theorem realize_sameDepthStack {n : ℕ} {L : ℕ} {Φ : Fin n → ANN}
    (hL : ∀ k, (Φ k).length = L) (a : ℝ → ℝ) (v : (k : Fin n) → Fin (Φ k).inDim → ℝ) :
    (sameDepthStack L Φ).realize a (sigmaConcatVec v) =
      castVec (outDim_sameDepthStack hL) (sigmaConcatVec (fun k ↦ (Φ k).realize a (v k))) :=
  realize_parallelize hL a v

/-- Depth-2 ReLU identity network `Id_d` on `ℝ^d`. -/
@[expose] def idNet (d : ℕ) : ANN := idRelu d

lemma idNet_def (d : ℕ) : idNet d = idRelu d := rfl
@[simp, grind =] lemma inDim_idNet (d : ℕ) : (idNet d).inDim = d := inDim_idRelu d
@[simp, grind =] lemma outDim_idNet (d : ℕ) : (idNet d).outDim = d := outDim_idRelu d
@[simp, grind =] lemma length_idNet (d : ℕ) : (idNet d).length = 2 := length_idRelu d
@[simp, grind =] lemma dims_idNet (d : ℕ) : (idNet d).dims = [d, 2 * d, d] := dims_idRelu d
@[simp, grind =] lemma paramCount_idNet (d : ℕ) : (idNet d).paramCount = 4 * d ^ 2 + 3 * d :=
  paramCount_idRelu d
@[simp, grind =] theorem realizeAt_idNet (d : ℕ) (x : Fin d → ℝ) :
    (idNet d).realizeAt relu (inDim_idNet d) (outDim_idNet d) x = x :=
  realize_idRelu d x

/-- Iterated composition of `k + 1` copies of `idRelu₁.chain` used to construct `tunNet (k + 2)`. -/
private def tunIterChain : ℕ → ANNChain 1 1
  | 0 => idRelu₁.chain.cast inDim_idRelu₁ outDim_idRelu₁
  | k + 1 => (tunIterChain k).comp (idRelu₁.chain.cast inDim_idRelu₁ outDim_idRelu₁)

private lemma length_tunIterChain : ∀ k : ℕ, (tunIterChain k).length = k + 2
  | 0 => rfl
  | k + 1 => by
    have ih := length_tunIterChain k
    have hid : (idRelu₁.chain.cast inDim_idRelu₁ outDim_idRelu₁).length = 2 := length_idRelu₁
    rw [tunIterChain, ANNChain.length_comp, ih, hid]
    omega

private lemma dimAt_tunIterChain :
    ∀ (k i : ℕ), i ≤ k + 2 → (tunIterChain k).dimAt i = if i = 0 ∨ i = k + 2 then 1 else 2
  | 0, i, hi => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  | k + 1, i, hi => by
    have hid : (idRelu₁.chain.cast inDim_idRelu₁ outDim_idRelu₁).length = 2 := length_idRelu₁
    rw [tunIterChain, ANNChain.dimAt_comp, hid]
    by_cases hlt : i < 2
    · rw [ite_eq_left hlt]
      match i with
      | 0 => rfl
      | 1 => rfl
    · rw [ite_eq_right hlt]
      by_cases heq : i = k + 3
      · subst heq
        have ih := dimAt_tunIterChain k (k + 2) le_rfl
        rw [ite_eq_left (Or.inr rfl)] at ih
        rw [ite_eq_left (Or.inr rfl), show k + 3 + 1 - 2 = k + 2 by omega, ih]
      · have ih := dimAt_tunIterChain k (i + 1 - 2) (by omega)
        have hne₁ : ¬ (i + 1 - 2 = 0 ∨ i + 1 - 2 = k + 2) := by omega
        have hne₂ : ¬ (i = 0 ∨ i = k + 3) := by omega
        rw [ite_eq_right hne₁] at ih
        rw [ite_eq_right hne₂, ih]

private lemma realize_tunIterChain :
    ∀ (k : ℕ) (x : Fin 1 → ℝ), (tunIterChain k).realize relu x = x
  | 0, x => by
    have h1 := realize_idRelu₁ (castVec inDim_idRelu₁ x)
    rw [tunIterChain, ANNChain.realize_cast]
    ext i; fin_cases i
    exact congrFun h1 ⟨0, by decide⟩
  | k + 1, x => by
    have h1 := realize_idRelu₁ (castVec inDim_idRelu₁ x)
    have h2 : (idRelu₁.chain.cast inDim_idRelu₁ outDim_idRelu₁).realize relu x = x := by
      rw [ANNChain.realize_cast]
      ext i; fin_cases i
      exact congrFun h1 ⟨0, by decide⟩
    rw [tunIterChain, ANNChain.realize_comp, h2, realize_tunIterChain k x]

/-- Tunneling neural network `Tun_n` of depth `max 1 n`:
`Tun_1 = Aff_{1,0}`, `Tun_2 = Id_1`, and `Tun_{n+1} = Tun_n • Id_1` for `n ≥ 2`. -/
def tunNet : ℕ → ANN
  | 0 => matrixANN (1 : Matrix (Fin 1) (Fin 1) ℝ)
  | 1 => matrixANN (1 : Matrix (Fin 1) (Fin 1) ℝ)
  | k + 2 => ANN.mk 1 1 (tunIterChain k)

@[simp, grind =] lemma inDim_tunNet (n : ℕ) : (tunNet n).inDim = 1 := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =] lemma outDim_tunNet (n : ℕ) : (tunNet n).outDim = 1 := by
  rcases n with _ | _ | k <;> rfl

/-- Depth of `tunNet n` equals `n` for all `n ≥ 1`. -/
@[simp, grind =] theorem length_tunNet : ∀ {n : ℕ}, 1 ≤ n → (tunNet n).length = n
  | 0, hn => by omega
  | 1, _ => rfl
  | k + 2, _ => length_tunIterChain k

@[simp, grind =] lemma length_tunNet_zero : (tunNet 0).length = 1 := by rfl

/-- Realization of `tunNet n` under `relu` is the identity on `ℝ¹` for all `n`. -/
@[simp, grind =] theorem realizeAt_tunNet : ∀ (n : ℕ) (x : Fin 1 → ℝ),
    (tunNet n).realizeAt relu (inDim_tunNet n) (outDim_tunNet n) x = x
  | 0, x => by
    rw [realizeAt_def]
    change (matrixANN (1 : Matrix (Fin 1) (Fin 1) ℝ)).realize relu x = x
    rw [realize_matrixANN, Matrix.one_mulVec]
  | 1, x => by
    rw [realizeAt_def]
    change (matrixANN (1 : Matrix (Fin 1) (Fin 1) ℝ)).realize relu x = x
    rw [realize_matrixANN, Matrix.one_mulVec]
  | k + 2, x => by
    simpa [tunNet, realizeAt_def] using realize_tunIterChain k x

/-- Scalar realization of `tunNet n` under `relu` is `x ↦ x` for all `n`. -/
@[simp, grind =] theorem evalScalar_tunNet (n : ℕ) (x : ℝ) :
    evalScalar (tunNet n) relu (inDim_tunNet n) (outDim_tunNet n) x = x := by
  rw [evalScalar_apply, realizeAt_tunNet]

/-- Continuity of `tunNet n` under `relu`. -/
theorem continuous_evalScalar_tunNet (n : ℕ) :
    Continuous (evalScalar (tunNet n) relu (inDim_tunNet n) (outDim_tunNet n)) :=
  continuous_evalScalar (tunNet n) continuous_relu (inDim_tunNet n) (outDim_tunNet n)

/-- Layer dimensions of `tunNet 1` for `i ≤ 1`: equal to `1`. -/
theorem dimAt_tunNet_one {i : ℕ} (hi : i ≤ 1) : (tunNet 1).dimAt i = 1 := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

/-- Layer dimensions of `tunNet n` for `n ≥ 2`: `1` at endpoints and `2` on hidden layers. -/
theorem dimAt_tunNet_of_two_le {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) :
    (tunNet n).dimAt i = if i = 0 ∨ i = n then 1 else 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact dimAt_tunIterChain k i hi

/-- Layer dimension tuple of `tunNet 1`: `[1, 1]`. -/
@[simp, grind =] theorem dims_tunNet_one : (tunNet 1).dims = [1, 1] := by rfl

/-- Layer dimension tuple of `tunNet n` for `n ≥ 2`: `[1, 2, ..., 2, 1]`. -/
theorem dims_tunNet_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (tunNet n).dims = 1 :: List.replicate (n - 1) 2 ++ [1] := by
  rw [dims_eq_ofFn_dimAt, length_tunNet (by omega)]
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  rw [List.getElem_ofFn, dimAt_tunNet_of_two_le hn (by omega)]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hin : i = n
    · rcases hin.symm with rfl
      have hlen : (1 :: List.replicate (n - 1) 2).length = n := by simp; omega
      rw [ite_eq_left (Or.inr rfl), List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
    · have hlt : i < (1 :: List.replicate (n - 1) 2).length := by simp; omega
      rw [List.getElem_append_left hlt]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      rw [ite_eq_right (not_or.mpr ⟨hi0, hin⟩)]
      simp

/-- Exact parameter count of `tunNet 1`: `2`. -/
@[simp, grind =] theorem paramCount_tunNet_one : (tunNet 1).paramCount = 2 := by rfl

/-- Exact parameter count of `tunNet n` for `n ≥ 2`: `7 + 6 * (n - 2)`. -/
theorem paramCount_tunNet_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (tunNet n).paramCount = 7 + 6 * (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [paramCount_eq_sum_dimAt, length_tunNet (by omega), Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0 : (tunNet 2).dimAt 0 = 1 := by rw [dimAt_tunNet_of_two_le (by omega) (by omega)]; simp
    have h1 : (tunNet 2).dimAt 1 = 2 := by rw [dimAt_tunNet_of_two_le (by omega) (by omega)]; simp
    have h2 : (tunNet 2).dimAt 2 = 1 := by rw [dimAt_tunNet_of_two_le (by omega) (by omega)]; simp
    rw [h0, h1, h2]
  | succ k ih =>
    have ih' := ih (by omega)
    have hlen : (tunNet (k + 3)).length = k + 3 := length_tunNet (by omega)
    rw [paramCount_eq_sum_dimAt, hlen, Finset.sum_range_succ]
    have hlast : (tunNet (k + 3)).dimAt (k + 3) * ((tunNet (k + 3)).dimAt (k + 2) + 1) = 3 := by
      rw [dimAt_tunNet_of_two_le (by omega) le_rfl, dimAt_tunNet_of_two_le (by omega) (by omega)]
      simp
    have hprev : ∑ x ∈ Finset.range (k + 2),
        (tunNet (k + 3)).dimAt (x + 1) * ((tunNet (k + 3)).dimAt x + 1) =
        (tunNet (k + 2)).paramCount + 3 := by
      rw [paramCount_eq_sum_dimAt, length_tunNet (by omega),
        Finset.sum_range_succ (fun x ↦ (tunNet (k + 3)).dimAt (x + 1) *
          ((tunNet (k + 3)).dimAt x + 1)) (k + 1),
        Finset.sum_range_succ (fun x ↦ (tunNet (k + 2)).dimAt (x + 1) *
          ((tunNet (k + 2)).dimAt x + 1)) (k + 1)]
      have hsum : ∑ x ∈ Finset.range (k + 1),
          (tunNet (k + 3)).dimAt (x + 1) * ((tunNet (k + 3)).dimAt x + 1) =
          ∑ x ∈ Finset.range (k + 1),
            (tunNet (k + 2)).dimAt (x + 1) * ((tunNet (k + 2)).dimAt x + 1) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [dimAt_tunNet_of_two_le (by omega) (by omega),
          dimAt_tunNet_of_two_le (by omega) (by omega),
          dimAt_tunNet_of_two_le (by omega) (by omega),
          dimAt_tunNet_of_two_le (by omega) (by omega)]
        have h1 : ¬ (x + 1 = 0 ∨ x + 1 = k + 3) := by omega
        have h2 : ¬ (x + 1 = 0 ∨ x + 1 = k + 2) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have h3 : ¬ (x = 0 ∨ x = k + 3) := by omega
          have h4 : ¬ (x = 0 ∨ x = k + 2) := by omega
          rw [ite_eq_right h3, ite_eq_right h4]
      have hterm1 : (tunNet (k + 3)).dimAt (k + 2) * ((tunNet (k + 3)).dimAt (k + 1) + 1) = 6 := by
        rw [dimAt_tunNet_of_two_le (by omega) (by omega),
          dimAt_tunNet_of_two_le (by omega) (by omega)]
        simp
      have hterm2 : (tunNet (k + 2)).dimAt (k + 2) * ((tunNet (k + 2)).dimAt (k + 1) + 1) = 3 := by
        rw [dimAt_tunNet_of_two_le (by omega) le_rfl, dimAt_tunNet_of_two_le (by omega) (by omega)]
        simp
      rw [hsum, hterm1, hterm2]
    rw [hlast, hprev, ih']
    omega

/-- Layerwise width domination: any depth-`n` `ANN` (`n ≥ 1`) with positive endpoint dimensions and
hidden widths `≥ 2` dominates `(tunNet n).dimAt i` at every layer `i`. -/
theorem dimAt_tunNet_le_of_widths {Φ : ANN} {n : ℕ} (hn : 1 ≤ n)
    (hL : Φ.length = n) (hin : 1 ≤ Φ.inDim) (hout : 1 ≤ Φ.outDim)
    (hmid : ∀ i, 1 ≤ i → i < n → 2 ≤ Φ.dimAt i) (i : ℕ) :
    (tunNet n).dimAt i ≤ Φ.dimAt i := by
  by_cases hi : i ≤ n
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [dimAt_tunNet_one hi]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simpa [dimAt_zero] using hin
      · have hi1 : i = 1 := by omega
        subst hi1
        have hdim1 : Φ.dimAt 1 = Φ.outDim := by rw [← hL, dimAt_length]
        rw [hdim1]
        exact hout
    · rw [dimAt_tunNet_of_two_le hn2 hi]
      split_ifs with hend
      · rcases hend with rfl | rfl
        · simpa [dimAt_zero] using hin
        · rw [show i = Φ.length from hL.symm, dimAt_length]
          exact hout
      · exact hmid i (by omega) (by omega)
  · rw [dimAt_eq_zero_of_gt (tunNet n) (by rw [length_tunNet hn]; omega)]
    exact Nat.zero_le _

/-- Any depth-`n` `ANN` (`n ≥ 1`) with positive endpoint dimensions and hidden widths `≥ 2` has at
least `(tunNet n).paramCount` parameters. -/
theorem paramCount_tunNet_le_of_widths {Φ : ANN} {n : ℕ} (hn : 1 ≤ n)
    (hL : Φ.length = n) (hin : 1 ≤ Φ.inDim) (hout : 1 ≤ Φ.outDim)
    (hmid : ∀ i, 1 ≤ i → i < n → 2 ≤ Φ.dimAt i) :
    (tunNet n).paramCount ≤ Φ.paramCount := by
  rw [paramCount_eq_sum_dimAt, paramCount_eq_sum_dimAt, length_tunNet hn, hL]
  refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul
    (dimAt_tunNet_le_of_widths hn hL hin hout hmid (k + 1))
    (Nat.add_le_add_right (dimAt_tunNet_le_of_widths hn hL hin hout hmid k) 1)

/-- Pad a scalar-output `ANN` `Ψ` (`Ψ.outDim = 1`) to target depth `L` by postcomposing with
`tunNet (L + 1 - Ψ.length)`. -/
@[expose] def padScalarANN (L : ℕ) (Ψ : ANN) (hΨ : Ψ.outDim = 1) : ANN :=
  (tunNet (L + 1 - Ψ.length)).comp Ψ (by rw [inDim_tunNet, hΨ])

lemma padScalarANN_def (L : ℕ) (Ψ : ANN) (hΨ : Ψ.outDim = 1) :
    padScalarANN L Ψ hΨ = (tunNet (L + 1 - Ψ.length)).comp Ψ (by rw [inDim_tunNet, hΨ]) := rfl

@[simp, grind =] lemma inDim_padScalarANN (L : ℕ) (Ψ : ANN) (hΨ : Ψ.outDim = 1) :
    (padScalarANN L Ψ hΨ).inDim = Ψ.inDim := rfl

@[simp, grind =] lemma outDim_padScalarANN (L : ℕ) (Ψ : ANN) (hΨ : Ψ.outDim = 1) :
    (padScalarANN L Ψ hΨ).outDim = 1 :=
  outDim_tunNet _

/-- Depth of `padScalarANN L Ψ hΨ` equals `L` whenever `Ψ.length ≤ L`. -/
@[simp, grind =] theorem length_padScalarANN (L : ℕ) (Ψ : ANN) (hΨ : Ψ.outDim = 1)
    (hL : Ψ.length ≤ L) :
    (padScalarANN L Ψ hΨ).length = L := by
  have h1 : 1 ≤ L + 1 - Ψ.length := by omega
  rw [padScalarANN_def, length_comp, length_tunNet h1]
  omega

/-- Under `relu`, `padScalarANN L Ψ hΨ` realizes the same scalar output as `Ψ`. -/
theorem realizeAt_padScalarANN (L : ℕ) (Ψ : ANN) (hΨ : Ψ.outDim = 1)
    (x : Fin Ψ.inDim → ℝ) :
    (padScalarANN L Ψ hΨ).realizeAt relu (inDim_padScalarANN L Ψ hΨ)
        (outDim_padScalarANN L Ψ hΨ) x 0 =
      Ψ.realizeAt relu rfl hΨ x 0 := by
  have h1 := realizeAt_comp (tunNet (L + 1 - Ψ.length)) Ψ (by rw [inDim_tunNet, hΨ])
    relu rfl hΨ (inDim_tunNet _) (outDim_tunNet _) x
  rw [realizeAt_tunNet] at h1
  exact congrFun h1 0

@[simp, grind =] theorem evalScalar_padScalarANN (L : ℕ) (Ψ : ANN)
    (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1) (x : ℝ) :
    evalScalar (padScalarANN L Ψ hout) relu (by rw [inDim_padScalarANN, hin])
        (outDim_padScalarANN L Ψ hout) x =
      evalScalar Ψ relu hin hout x := by
  have h := evalScalar_comp (tunNet (L + 1 - Ψ.length)) Ψ (by rw [inDim_tunNet, hout])
    (inDim_tunNet _) (outDim_tunNet _) hin hout relu x
  rw [evalScalar_tunNet] at h
  exact h

/-- Stacking of `n` scalar-output `ANN`s of possibly unequal depths via `tunNet` padding to common
depth `L = max 1 (sup_k (Φ k).length)`. -/
@[expose] def unequalStack {n : ℕ} (Φ : Fin n → ANN) (hout : ∀ k, (Φ k).outDim = 1) : ANN :=
  let L := max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length))
  sameDepthStack L (fun k ↦ padScalarANN L (Φ k) (hout k))

@[simp, grind =] lemma inDim_unequalStack {n : ℕ} (Φ : Fin n → ANN)
    (hout : ∀ k, (Φ k).outDim = 1) :
    (unequalStack Φ hout).inDim = ∑ k : Fin n, (Φ k).inDim := by
  simp [unequalStack]

@[simp, grind =] lemma outDim_unequalStack {n : ℕ} (Φ : Fin n → ANN)
    (hout : ∀ k, (Φ k).outDim = 1) :
    (unequalStack Φ hout).outDim = n := by
  let L := max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length))
  have hL : ∀ k, (padScalarANN L (Φ k) (hout k)).length = L := fun k ↦
    length_padScalarANN L (Φ k) (hout k)
      (le_trans (Finset.le_sup (f := fun j : Fin n ↦ (Φ j).length) (Finset.mem_univ k))
        (le_max_right _ _))
  simpa [unequalStack] using outDim_sameDepthStack hL

/-- Depth of `unequalStack Φ hout` equals `max 1 (sup_k (Φ k).length)`. -/
theorem length_unequalStack {n : ℕ} (Φ : Fin n → ANN) (hout : ∀ k, (Φ k).outDim = 1) :
    (unequalStack Φ hout).length = max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length)) :=
  length_sameDepthStack (le_max_left _ _) _

/-- Equal-depth sum `⊕_{k=1}^n Φ_k` of `n` `ANN`s of common depth `L`, input dimension `d`, and
output dimension `m`. -/
@[expose] def sameDepthSum {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    ANN :=
  sumSameLength L m d Φ hL hin hout

lemma sameDepthSum_def {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    sameDepthSum L m d Φ hL hin hout = sumSameLength L m d Φ hL hin hout := rfl

@[simp, grind =] lemma inDim_sameDepthSum {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    (sameDepthSum L m d Φ hL hin hout).inDim = d := rfl

@[simp, grind =] lemma outDim_sameDepthSum {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    (sameDepthSum L m d Φ hL hin hout).outDim = m := rfl

@[simp, grind =] lemma length_sameDepthSum {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (m d : ℕ)
    (Φ : Fin n → ANN) (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d)
    (hout : ∀ k, (Φ k).outDim = m) :
    (sameDepthSum L m d Φ hL hin hout).length = L :=
  length_sumSameLength L m d Φ hL hin hout hpos

@[simp, grind =] lemma dimAt_sameDepthSum_of_lt {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)
    {i : ℕ} (hi0 : 1 ≤ i) (hiL : i < L) :
    (sameDepthSum L m d Φ hL hin hout).dimAt i = ∑ k : Fin n, (Φ k).dimAt i :=
  dimAt_sumSameLength_of_lt L m d Φ hL hin hout hi0 hiL

theorem dims_sameDepthSum {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    (sameDepthSum L m d Φ hL hin hout).dims =
      List.ofFn (fun k : Fin (L + 1) ↦
        if k.val = 0 then d else if k.val = L then m else ∑ j : Fin n, (Φ j).dimAt k.val) :=
  dims_sumSameLength L m d Φ hL hin hout hpos

@[simp, grind =] theorem realize_sameDepthSum {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)
    (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (sameDepthSum L m d Φ hL hin hout).realize a x =
      ∑ k : Fin n, (Φ k).realizeAt a (hin k) (hout k) x :=
  realize_sumSameLength L m d Φ hL hin hout a x

@[simp, grind =] theorem realizeAt_sameDepthSum {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)
    (a : ℝ → ℝ) (hinS : (sameDepthSum L m d Φ hL hin hout).inDim = d)
    (houtS : (sameDepthSum L m d Φ hL hin hout).outDim = m) (x : Fin d → ℝ) :
    (sameDepthSum L m d Φ hL hin hout).realizeAt a hinS houtS x =
      ∑ k : Fin n, (Φ k).realizeAt a (hin k) (hout k) x :=
  realizeAt_sumSameLength L m d Φ hL hin hout a hinS houtS x

theorem paramCount_sameDepthSum_le {n : ℕ} (hn : 1 ≤ n) (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)
    (Φ₀ : ANN) (hL₀ : Φ₀.length = L) (hin₀ : Φ₀.inDim = d) (hout₀ : Φ₀.outDim = m)
    (hdim : ∀ k j, (Φ k).dimAt j = Φ₀.dimAt j) :
    (sameDepthSum L m d Φ hL hin hout).paramCount ≤ n ^ 2 * Φ₀.paramCount :=
  paramCount_sumSameLength_le L m d Φ hL hin hout hn Φ₀ hL₀ hin₀ hout₀ hdim

/-- Unequal-depth sum of `n` scalar-output `ANN`s sharing input dimension `d`, padded with
`tunNet` to common depth `L = max 1 (sup_k (Φ k).length)`. -/
@[expose] def unequalSum {n : ℕ} (d : ℕ) (Φ : Fin n → ANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = 1) : ANN :=
  let L := max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length))
  sameDepthSum L 1 d (fun k ↦ padScalarANN L (Φ k) (hout k))
    (fun k ↦ length_padScalarANN L (Φ k) (hout k)
      (le_trans (Finset.le_sup (f := fun j : Fin n ↦ (Φ j).length) (Finset.mem_univ k))
        (le_max_right _ _)))
    (fun k ↦ by rw [inDim_padScalarANN, hin k])
    (fun k ↦ outDim_padScalarANN L (Φ k) (hout k))

@[simp, grind =] lemma inDim_unequalSum {n : ℕ} (d : ℕ) (Φ : Fin n → ANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = 1) :
    (unequalSum d Φ hin hout).inDim = d := rfl

@[simp, grind =] lemma outDim_unequalSum {n : ℕ} (d : ℕ) (Φ : Fin n → ANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = 1) :
    (unequalSum d Φ hin hout).outDim = 1 := rfl

/-- Depth of `unequalSum d Φ hin hout` equals `max 1 (sup_k (Φ k).length)`. -/
theorem length_unequalSum {n : ℕ} (d : ℕ) (Φ : Fin n → ANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = 1) :
    (unequalSum d Φ hin hout).length =
      max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length)) :=
  length_sameDepthSum (le_max_left _ _) 1 d _ _ _ _

/-- Under `relu`, `unequalSum d Φ hin hout` computes the sum of the scalar realizations
of `Φ k`. -/
theorem realizeAt_unequalSum {n : ℕ} (d : ℕ) (Φ : Fin n → ANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = 1) (x : Fin d → ℝ) :
    (unequalSum d Φ hin hout).realizeAt relu (inDim_unequalSum d Φ hin hout)
        (outDim_unequalSum d Φ hin hout) x 0 =
      ∑ k : Fin n, (Φ k).realizeAt relu (hin k) (hout k) x 0 := by
  let L := max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length))
  have h1 := realizeAt_sameDepthSum L 1 d (fun k ↦ padScalarANN L (Φ k) (hout k))
    (fun k ↦ length_padScalarANN L (Φ k) (hout k)
      (le_trans (Finset.le_sup (f := fun j : Fin n ↦ (Φ j).length) (Finset.mem_univ k))
        (le_max_right _ _)))
    (fun k ↦ by rw [inDim_padScalarANN, hin k])
    (fun k ↦ outDim_padScalarANN L (Φ k) (hout k)) relu
    (inDim_unequalSum d Φ hin hout) (outDim_unequalSum d Φ hin hout) x
  have h0 := congrFun h1 0
  rw [Finset.sum_apply] at h0
  refine h0.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hpad := realizeAt_padScalarANN L (Φ k) (hout k) (castVec (hin k) x)
  simpa [realizeAt_def] using hpad

end TunnelingAndUnequalSums

/-! ### Trapezoidal Rule Neural Networks -/

section TrapezoidalNetworks

/-- Single-panel trapezoidal quadrature `ANN` `Trp^h = Aff_{[h/2, h/2], 0}` from `ℝ²` to `ℝ¹`. -/
@[expose] noncomputable def trpNet (h : ℝ) : ANN :=
  matrixANN (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ h / 2)

lemma trpNet_def (h : ℝ) :
    trpNet h = matrixANN (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ h / 2) := rfl

@[simp, grind =] lemma inDim_trpNet (h : ℝ) : (trpNet h).inDim = 2 := rfl
@[simp, grind =] lemma outDim_trpNet (h : ℝ) : (trpNet h).outDim = 1 := rfl
@[simp, grind =] lemma length_trpNet (h : ℝ) : (trpNet h).length = 1 := rfl
@[simp, grind =] lemma dims_trpNet (h : ℝ) : (trpNet h).dims = [2, 1] := rfl
@[simp, grind =] lemma paramCount_trpNet (h : ℝ) : (trpNet h).paramCount = 3 := by
  rw [trpNet_def, paramCount_matrixANN]

/-- Continuity of `trpNet h` under any continuous activation `a`. -/
theorem continuous_trpNet (h : ℝ) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous ((trpNet h).realize a) :=
  (trpNet h).continuous_realize ha

/-- Realization of `trpNet h`: computes `(1 / 2) * h * (x 0 + x 1)`. -/
theorem realizeAt_trpNet (h : ℝ) (a : ℝ → ℝ) (x : Fin 2 → ℝ) :
    (trpNet h).realizeAt a (inDim_trpNet h) (outDim_trpNet h) x 0 =
      (1 / 2 : ℝ) * h * (x 0 + x 1) := by
  change (matrixANN (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ h / 2)).realize a x (0 : Fin 1) = _
  rw [realize_matrixANN]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
  ring

/-- Weight matrix `[h/2, h, ..., h, h/2] ∈ ℝ^{1 × (N+1)}` for the `N`-panel composite
trapezoidal rule (`N ≥ 1`). -/
noncomputable def etrWeight (N : ℕ) (h : ℝ) : Matrix (Fin 1) (Fin (N + 1)) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 ∨ j.val = N then h / 2 else h

lemma etrWeight_def (N : ℕ) (h : ℝ) :
    etrWeight N h = Matrix.of fun _ j ↦ if j.val = 0 ∨ j.val = N then h / 2 else h := by rfl

/-- Composite `N`-panel trapezoidal quadrature `ANN` `Etr^{N, h}` from `ℝ^{N+1}` to `ℝ¹`. -/
@[expose] noncomputable def etrNet (N : ℕ) (h : ℝ) : ANN :=
  matrixANN (etrWeight N h)

lemma etrNet_def (N : ℕ) (h : ℝ) : etrNet N h = matrixANN (etrWeight N h) := rfl

@[simp, grind =] lemma inDim_etrNet (N : ℕ) (h : ℝ) : (etrNet N h).inDim = N + 1 := rfl
@[simp, grind =] lemma outDim_etrNet (N : ℕ) (h : ℝ) : (etrNet N h).outDim = 1 := rfl
@[simp, grind =] lemma length_etrNet (N : ℕ) (h : ℝ) : (etrNet N h).length = 1 := rfl
@[simp, grind =] lemma dims_etrNet (N : ℕ) (h : ℝ) : (etrNet N h).dims = [N + 1, 1] := rfl
@[simp, grind =] lemma paramCount_etrNet (N : ℕ) (h : ℝ) : (etrNet N h).paramCount = N + 2 := by
  rw [etrNet_def, paramCount_matrixANN, one_mul]

/-- Any `ANN` with layer configuration `[n, 1]` has `n + 1 ≠ n + 2` parameters, witnessing that
the `n`-panel trapezoidal network on `ℝ^{n+1}` with `n + 2` parameters has layer configuration
`[n + 1, 1]` rather than `[n, 1]`. -/
theorem etr_dims_paramCount_discrepancy (n : ℕ) (Φ : ANN) (hdims : Φ.dims = [n, 1]) :
    Φ.paramCount = n + 1 ∧ Φ.paramCount ≠ n + 2 := by
  have hlen : Φ.length = 1 := by
    have h := Φ.length_dims
    rw [hdims] at h
    simpa using h
  have h0 : Φ.dimAt 0 = n := by rw [dimAt_def, hdims]; rfl
  have h1 : Φ.dimAt 1 = 1 := by rw [dimAt_def, hdims]; rfl
  have hp : Φ.paramCount = n + 1 := by
    rw [paramCount_eq_sum_dimAt, hlen, Finset.sum_range_one, h0, h1, one_mul]
  exact ⟨hp, by omega⟩

/-- Continuity of `etrNet N h` under any continuous activation `a`. -/
theorem continuous_etrNet (N : ℕ) (h : ℝ) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous ((etrNet N h).realize a) :=
  (etrNet N h).continuous_realize ha

/-- Realization of `etrNet N h` for `N ≥ 1`: computes
`(h / 2) * x 0 + (∑ j ∈ Finset.Ico 1 N, h * x (Fin.ofNat (N + 1) j)) + (h / 2) * x N`. -/
theorem realizeAt_etrNet {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (a : ℝ → ℝ) (x : Fin (N + 1) → ℝ) :
    (etrNet N h).realizeAt a (inDim_etrNet N h) (outDim_etrNet N h) x 0 =
      (h / 2) * x 0 + (∑ j ∈ Finset.Ico 1 N, h * x (Fin.ofNat (N + 1) j)) +
        (h / 2) * x ⟨N, Nat.lt_succ_self N⟩ := by
  have hbase : (etrNet N h).realizeAt a (inDim_etrNet N h) (outDim_etrNet N h) x 0 =
      ∑ j : Fin (N + 1), etrWeight N h 0 j * x j := by
    change (matrixANN (etrWeight N h)).realize a x (0 : Fin 1) = _
    rw [realize_matrixANN, Matrix.mulVec, dotProduct]
  have hfin : ∑ j : Fin (N + 1), etrWeight N h 0 j * x j =
      ∑ j ∈ Finset.range (N + 1),
        (if j = 0 ∨ j = N then h / 2 else h) *
          (if hj : j < N + 1 then x ⟨j, hj⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [etrWeight_def, j.isLt]
  have hbase' : (etrNet N h).realizeAt a (inDim_etrNet N h) (outDim_etrNet N h) x 0 =
      ∑ j ∈ Finset.range (N + 1),
        (if j = 0 ∨ j = N then h / 2 else h) *
          (if hj : j < N + 1 then x ⟨j, hj⟩ else 0) :=
    hbase.trans hfin
  rw [hbase', Finset.sum_range_succ]
  have hlast : (if N = 0 ∨ N = N then h / 2 else h) *
      (if hj : N < N + 1 then x ⟨N, hj⟩ else 0) =
      (h / 2) * x ⟨N, Nat.lt_succ_self N⟩ := by
    simp [Nat.lt_succ_self N]
  have hsub : N = (N - 1) + 1 := by omega
  have hzero : (if (0 : ℕ) = 0 ∨ (0 : ℕ) = N then h / 2 else h) *
      (if hj : 0 < N + 1 then x ⟨0, hj⟩ else 0) = (h / 2) * x 0 := by
    simp [Nat.succ_pos N]
  have hmid : ∑ k ∈ Finset.range (N - 1),
      (if k + 1 = 0 ∨ k + 1 = N then h / 2 else h) *
        (if hj : k + 1 < N + 1 then x ⟨k + 1, hj⟩ else 0) =
      ∑ j ∈ Finset.Ico 1 N, h * x (Fin.ofNat (N + 1) j) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ hk
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hne : ¬ (k + 1 = 0 ∨ k + 1 = N) := by omega
      have hlt : k + 1 < N + 1 := by omega
      rw [ite_eq_right hne, dite_eq_left hlt]
      congr 2
      apply Fin.ext
      simp [Nat.mod_eq_of_lt hlt]
  rw [hlast]
  have hhead : ∑ j ∈ Finset.range N,
      (if j = 0 ∨ j = N then h / 2 else h) *
        (if hj : j < N + 1 then x ⟨j, hj⟩ else 0) =
      (h / 2) * x 0 + ∑ j ∈ Finset.Ico 1 N, h * x (Fin.ofNat (N + 1) j) := by
    conv_lhs =>
      arg 1
      rw [hsub]
    rw [Finset.sum_range_succ', hzero, hmid]
    ring
  rw [hhead]

/-- Bridge between `etrNet N ((b - a) / N)` evaluated on uniform grid samples of `f` and
`intervalIntegral.compositeTrapezoidal f a b N`. -/
theorem eval_etrNet_eq_compositeTrapezoidal (f : ℝ → ℝ) (a b : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (act : ℝ → ℝ) :
    (etrNet N (intervalIntegral.trapezoidalStep a b N)).realizeAt act
        (inDim_etrNet N _) (outDim_etrNet N _)
        (fun j : Fin (N + 1) ↦ f (intervalIntegral.trapezoidalNode a b N j.val)) 0 =
      intervalIntegral.compositeTrapezoidal f a b N := by
  have hN0 : N ≠ 0 := by omega
  rw [realizeAt_etrNet hN, intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f a b hN0]
  have h0 : intervalIntegral.trapezoidalNode a b N 0 = a :=
    intervalIntegral.trapezoidalNode_zero a b N
  have hlast : intervalIntegral.trapezoidalNode a b N N = b :=
    intervalIntegral.trapezoidalNode_self a b hN0
  have hsum : ∑ j ∈ Finset.Ico 1 N,
      intervalIntegral.trapezoidalStep a b N *
        f (intervalIntegral.trapezoidalNode a b N (Fin.ofNat (N + 1) j).val) =
      intervalIntegral.trapezoidalStep a b N *
        ∑ j ∈ Finset.Ico 1 N, f (intervalIntegral.trapezoidalNode a b N j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hlt : j < N + 1 := by omega
    simp [Nat.mod_eq_of_lt hlt]
  dsimp only [Fin.val_zero]
  rw [h0, hlast, hsum]
  ring

end TrapezoidalNetworks

end Papers.arxiv_2402_01058
