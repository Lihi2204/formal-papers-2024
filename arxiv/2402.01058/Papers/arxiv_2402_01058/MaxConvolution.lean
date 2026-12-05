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

public import Papers.arxiv_2402_01058.AlgebraicOps
public import Papers.arxiv_2402_01058.Envelope
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# `\ell^1`-Norm, Maxima, and Maximum-Convolution Neural Networks

This module formalizes Section 2.11 and Appendix A.5 (complementing `Envelope.lean`) of Rafi,
Padgett, and Nakarmi (`arXiv:2402.01058v1`) under standard Lean axioms:

1. **Coordinate `\ell^1` norm and `\mathsf{Nrm}_1^d` networks**: `l1NormVec`, `nrm1Net`, and
   `nrmNet` with `[d, 2d, 1]` architecture, continuity, exact `\ell^1` realization bridged to
   `‖WithLp.toLp 1 x‖` on `PiLp 1 (fun _ : Fin d ↦ ℝ)`, exact parameter count `2d^2 + 4d + 1`,
   upper bound `≤ 7d^2`, and `d = 1` witness `nrmNet_paramCount_one_ne_claim` (`7 ≠ 11`).
2. **Maxima `\mathsf{Mxm}^d` networks**: `mxm2Net` and `mxmNet` via pairwise ReLU tournament with
   hidden depth `Nat.clog 2 d = ⌈Real.logb 2 d⌉₊`, depth `⌈Real.logb 2 d⌉₊ + 1`, widths
   `≤ 3⌈d / 2^i⌉`, continuity, exact coordinate maximum realization, parameter bound `≤ 5d^2`, and
   `d = 2` witness `mxmNet_paramCount_two_discrepancy` (`13 > 11`).
3. **Maximum-convolution `\mathsf{MC}_{x,y}^{N,d,L}` networks and interpolation convergence**:
   `mcNet` with architecture/depth/width/parameter bounds, Pasch–Hausdorff realization and error
   estimates (pointwise, unrestricted `ℝ≥0∞` supremum, and bounded `Real.sSup`), and uniform 1D
   mesh (`uniformMesh1D`) supremum convergence to `0` as `N → ∞`.

## Main declarations

- `Papers.arxiv_2402_01058.l1NormVec`, `Papers.arxiv_2402_01058.l1NormVec_eq_norm_toLp`,
  `Papers.arxiv_2402_01058.nrm1Net`, `Papers.arxiv_2402_01058.nrmNet`,
  `Papers.arxiv_2402_01058.dims_nrmNet`, `Papers.arxiv_2402_01058.realizeAt_nrmNet`,
  `Papers.arxiv_2402_01058.paramCount_nrmNet`, `Papers.arxiv_2402_01058.paramCount_nrmNet_le`,
  `Papers.arxiv_2402_01058.nrmNet_paramCount_one_ne_claim`.
- `Papers.arxiv_2402_01058.mxm2Net`, `Papers.arxiv_2402_01058.mxmNet`,
  `Papers.arxiv_2402_01058.hiddenLength_mxmNet_eq_ceil_logb`,
  `Papers.arxiv_2402_01058.length_mxmNet_eq_ceil_logb_add_one`,
  `Papers.arxiv_2402_01058.dimAt_mxmNet_le_ceil`, `Papers.arxiv_2402_01058.realizeAt_mxmNet`,
  `Papers.arxiv_2402_01058.paramCount_mxmNet_le`,
  `Papers.arxiv_2402_01058.mxmNet_paramCount_two_discrepancy`.
- `Papers.arxiv_2402_01058.mcNet`, `Papers.arxiv_2402_01058.hiddenLength_mcNet_eq_ceil_logb`,
  `Papers.arxiv_2402_01058.dimAt_mcNet_one`, `Papers.arxiv_2402_01058.dimAt_mcNet_le_ceil`,
  `Papers.arxiv_2402_01058.realizeAt_mcNet`, `Papers.arxiv_2402_01058.paramCount_mcNet_le`,
  `Papers.arxiv_2402_01058.paramCount_mcNet_le_ceil`.
- `Papers.arxiv_2402_01058.realizeAt_mcNet_eq_paschHausdorffUpperOn`,
  `Papers.arxiv_2402_01058.abs_realizeAt_mcNet_sub_le`,
  `Papers.arxiv_2402_01058.iSup_ennreal_realizeAt_mcNet_sub_le`,
  `Papers.arxiv_2402_01058.sSup_abs_realizeAt_mcNet_sub_le`,
  `Papers.arxiv_2402_01058.uniformMesh1D`,
  `Papers.arxiv_2402_01058.sSup_abs_evalScalar_mcNet_uniformMesh1D_le`,
  `Papers.arxiv_2402_01058.tendsto_sSup_evalScalar_mcNet_uniformMesh1D`.

## Source correspondence

From `main.tex` (`arXiv:2402.01058v1`):
- Section 2.11, Definition at lines 665–683, Lemma `\label{9.7.2}`, and
  Appendix A.5, Lemma `\label{lem:nrm_prop}`: `nrm1Net`, `nrmNet`, `dims_nrmNet`, `length_nrmNet`,
  `hiddenLength_nrmNet`, `continuous_realize_nrmNet`, `realizeAt_nrmNet`, `paramCount_nrmNet`,
  `paramCount_nrmNet_le`, `nrmNet_paramCount_one_ne_claim`.
- Section 2.11, Definition at lines 698–719, Lemma at lines 722–732, and
  Appendix A.5, Lemma `\label{9.7.4}` / `\label{lem:mxm_prop}`: `mxm2Net`, `mxmNet`,
  `hiddenLength_mxmNet`, `hiddenLength_mxmNet_eq_ceil_logb`, `length_mxmNet`,
  `length_mxmNet_eq_ceil_logb_add_one`, `dimAt_mxmNet_le`, `dimAt_mxmNet_le_ceil`,
  `continuous_realize_mxmNet`, `realizeAt_mxmNet`, `paramCount_mxmNet_le`,
  `mxmNet_paramCount_two_discrepancy`.
- Section 2.11, Definition at lines 742–751 and Appendix A.5, Lemma
  `\label{(9.7.5)}` / `\label{lem:mc_prop}`: `mcNet`, `inDim_mcNet`, `outDim_mcNet`,
  `hiddenLength_mcNet_eq_ceil_logb`, `dimAt_mcNet_one`, `dimAt_mcNet_le_ceil`, `realizeAt_mcNet`,
  `paramCount_mcNet_le`, `paramCount_mcNet_le_ceil`.
- Appendix A.5, Lemma `\label{max_conv_converges}` and Remark at lines 2911–2913:
  `realizeAt_mcNet_eq_paschHausdorffUpperOn`, `abs_realizeAt_mcNet_sub_le`,
  `abs_realizeAt_mcNet_sub_le_vec`, `iSup_ennreal_realizeAt_mcNet_sub_le`,
  `sSup_abs_realizeAt_mcNet_sub_le`, `uniformMesh1D`,
  `sSup_abs_evalScalar_mcNet_uniformMesh1D_le`, `tendsto_sSup_evalScalar_mcNet_uniformMesh1D`.

## Formalization Notes

- In Section 2.11, Lemma `\label{9.7.2}` item (5) (line 692), `P(Nrm_1^d) = 4d^2 + 6d + 1`
  conflicts with architecture `(d, 2d, 1)` (`P(Nrm_1^1) = 7 ≠ 11`,
  `nrmNet_paramCount_one_ne_claim`); the exact count is `2d^2 + 4d + 1` (`paramCount_nrmNet`),
  satisfying `≤ 7d^2` as stated in Appendix Lemma `\label{lem:nrm_prop}` item (5)
  (`paramCount_nrmNet_le`).
- In Section 2.11, Definition at line 717, `\mxm^{2d-1}` writes `d` stacked copies of `\mxm^2`
  alongside `\id_1`, whereas input/output dimensions `2d - 1 → d` and first-layer width `3d - 1`
  (eq. `\label{9.7.12}` and Figure `\label{mxm_fig}`) use `d - 1` copies of `\mxm^2` plus `\id_1`.
- In Section 2.11 (line 729) and Appendix A.5, Lemma `\label{lem:mxm_prop}` item (5) (line 2404),
  the bound `⌈(2/3 d^2 + 3d)(1 + (1/2)^{2(⌈log_2 d⌉ + 1)}) + 1⌉` omits the factor `3^2` from
  `W_i(Mxm^d) ≤ 3⌈d / 2^i⌉` at line 2488 (`P(Mxm^2) = 13 > 11`,
  `mxmNet_paramCount_two_discrepancy`); `paramCount_mxmNet_le` proves `P(Mxm^d) ≤ 5d^2` for all
  `d ≥ 1`, which also suffices for the exact stated bound of Lemma `\label{lem:mc_prop}` item (7)
  (`paramCount_mcNet_le_ceil`).
- In Appendix A.5, Lemma `\label{max_conv_converges}` (line 2897), real `sSup` over arbitrary
  `E ⊆ ℝ^d` requires `E` nonempty and bounded; formalized unconditionally in `ℝ≥0∞`
  (`iSup_ennreal_realizeAt_mcNet_sub_le`), pointwisely (`abs_realizeAt_mcNet_sub_le`), and for
  `Real.sSup` under `E.Nonempty` and `Bornology.IsBounded E` (`sSup_abs_realizeAt_mcNet_sub_le`).
-/

public section

namespace Papers.arxiv_2402_01058

open NeuralNetwork NeuralNetwork.ANN Set Metric PaperLib.Metric
open scoped ENNReal NNReal

private lemma realizeAt_of_eq_comp {Φ Φ₁ Φ₂ : ANN} (h : Φ₁.inDim = Φ₂.outDim)
    (hΦ : Φ = Φ₁.comp Φ₂ h) (a : ℝ → ℝ) {d₀ d₁ d₂ : ℕ} (hin : Φ.inDim = d₀) (hout : Φ.outDim = d₂)
    (hin₂ : Φ₂.inDim = d₀) (hout₂ : Φ₂.outDim = d₁) (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = d₂)
    (x : Fin d₀ → ℝ) :
    Φ.realizeAt a hin hout x = Φ₁.realizeAt a hin₁ hout₁ (Φ₂.realizeAt a hin₂ hout₂ x) := by
  subst hΦ; exact realizeAt_comp Φ₁ Φ₂ h a hin₂ hout₂ hin₁ hout₁ x

private lemma realizeAt_of_eq {Φ₁ Φ₂ : ANN} (h : Φ₁ = Φ₂) (a : ℝ → ℝ) {m n : ℕ}
    (hin₁ : Φ₁.inDim = m) (hout₁ : Φ₁.outDim = n) (hin₂ : Φ₂.inDim = m) (hout₂ : Φ₂.outDim = n)
    (x : Fin m → ℝ) : Φ₁.realizeAt a hin₁ hout₁ x = Φ₂.realizeAt a hin₂ hout₂ x := by
  subst h; rfl

/-! ### Coordinate `\ell^1` Norm and `PiLp 1` Bridge -/

/-- Coordinate `\ell^1` norm `∑ i : Fin d, |x i|` on `Fin d → ℝ`, bridged to canonical `PiLp 1`. -/
def l1NormVec {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, |x i|
lemma l1NormVec_def {d : ℕ} : l1NormVec (d := d) = fun x ↦ ∑ i : Fin d, |x i| := by rfl
@[simp, grind =] lemma l1NormVec_apply {d : ℕ} (x : Fin d → ℝ) :
    l1NormVec x = ∑ i : Fin d, |x i| := by rfl
private lemma norm_toLp_one {d : ℕ} (x : Fin d → ℝ) : ‖WithLp.toLp 1 x‖ = ∑ i : Fin d, |x i| := by
  rw [PiLp.norm_eq_of_L1]; simp

/-- `l1NormVec x` coincides with the canonical `\ell^1` norm `‖WithLp.toLp 1 x‖` on `PiLp 1`. -/
theorem l1NormVec_eq_norm_toLp {d : ℕ} (x : Fin d → ℝ) : l1NormVec x = ‖WithLp.toLp 1 x‖ :=
  (norm_toLp_one x).symm

/-- Metric distance on `PiLp 1 (fun _ : Fin d ↦ ℝ)` equals `l1NormVec (x - y)`. -/
theorem dist_toLp_one {d : ℕ} (x y : Fin d → ℝ) :
    dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) = l1NormVec (x - y) := by
  rw [dist_eq_norm, l1NormVec_eq_norm_toLp]; rfl

/-- Nonnegativity of `l1NormVec`. -/
theorem l1NormVec_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l1NormVec x :=
  l1NormVec_eq_norm_toLp x ▸ norm_nonneg _

/-- Symmetry `l1NormVec (x - y) = l1NormVec (y - x)`. -/
theorem l1NormVec_sub_comm {d : ℕ} (x y : Fin d → ℝ) : l1NormVec (x - y) = l1NormVec (y - x) := by
  rw [← dist_toLp_one, ← dist_toLp_one, dist_comm]

/-- Triangle inequality for `l1NormVec` differences. -/
theorem l1NormVec_sub_triangle {d : ℕ} (x y z : Fin d → ℝ) :
    l1NormVec (x - z) ≤ l1NormVec (x - y) + l1NormVec (y - z) := by
  rw [← dist_toLp_one, ← dist_toLp_one, ← dist_toLp_one]; exact dist_triangle _ _ _

/-- Definiteness `l1NormVec (x - y) = 0 ↔ x = y`. -/
theorem l1NormVec_sub_eq_zero_iff {d : ℕ} (x y : Fin d → ℝ) : l1NormVec (x - y) = 0 ↔ x = y := by
  rw [← dist_toLp_one, dist_eq_zero]; exact (WithLp.toLp_injective 1).eq_iff

/-! ### The `\ell^1`-Norm Neural Network `\nrm_1^d` -/

/-- One-dimensional absolute-value ReLU network `\nrm_1^1` with architecture `[1, 2, 1]`. -/
def nrm1Net : ANN :=
  ANN.mk 1 1 (ANNChain.cons
    ⟨Matrix.of fun i _ ↦ if i = (0 : Fin 2) then (1 : ℝ) else (-1 : ℝ), 0⟩
    (ANNChain.single ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩))
lemma nrm1Net_def : nrm1Net = ANN.mk 1 1 (ANNChain.cons
    ⟨Matrix.of fun i _ ↦ if i = (0 : Fin 2) then (1 : ℝ) else (-1 : ℝ), 0⟩
    (ANNChain.single ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩)) := by rfl
@[simp, grind =] lemma inDim_nrm1Net : nrm1Net.inDim = 1 := by rfl
@[simp, grind =] lemma outDim_nrm1Net : nrm1Net.outDim = 1 := by rfl
@[simp, grind =] lemma length_nrm1Net : nrm1Net.length = 2 := by rfl
@[simp, grind =] lemma hiddenLength_nrm1Net : nrm1Net.hiddenLength = 1 := by rfl
@[simp, grind =] lemma dims_nrm1Net : nrm1Net.dims = [1, 2, 1] := by rfl
@[simp, grind =] lemma dimAt_nrm1Net_one : nrm1Net.dimAt 1 = 2 := by rfl
@[simp, grind =] lemma paramCount_nrm1Net : nrm1Net.paramCount = 7 := by rfl

/-- Under `relu`, `nrm1Net` realizes the absolute value `x ↦ |x 0|`. -/
@[simp, grind =] theorem realizeAt_nrm1Net (x : Fin 1 → ℝ) :
    nrm1Net.realizeAt relu inDim_nrm1Net outDim_nrm1Net x = fun _ ↦ |x 0| := by
  ext i; fin_cases i
  simp only [nrm1Net, realizeAt_def, castVec_rfl, realize_mk, ANNChain.realize_cons,
    ANNChain.realize_single, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_one, Matrix.of_apply, add_zero, multidimAct_apply, Fin.isValue, ↓reduceIte,
    one_mul, Fin.one_eq_zero_iff, Nat.reduceEqDiff, neg_mul, relu_def]
  rcases le_total 0 (x 0) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]

private abbrev nrm1Par (m : ℕ) : ANN :=
  parallelizeConstInOut 2 1 1 (fun _ : Fin m ↦ nrm1Net)
    (fun _ ↦ length_nrm1Net) (fun _ ↦ inDim_nrm1Net) (fun _ ↦ outDim_nrm1Net)

/-- Family of `\ell^1`-norm neural networks `\nrm_1^d` on `Fin d → ℝ`. -/
def nrmNet : ℕ → ANN
  | 0 => matrixANN (0 : Matrix (Fin 1) (Fin 0) ℝ)
  | 1 => nrm1Net
  | d + 2 => (sumNet (d + 2) 1).comp (nrm1Par (d + 2))
      ((inDim_sumNet (d + 2) 1).trans (outDim_parallelizeConstInOut 2 1 1 _ _ _ _).symm)
lemma nrmNet_zero : nrmNet 0 = matrixANN (0 : Matrix (Fin 1) (Fin 0) ℝ) := by rfl
lemma nrmNet_one : nrmNet 1 = nrm1Net := by rfl
lemma nrmNet_add_two (d : ℕ) : nrmNet (d + 2) = (sumNet (d + 2) 1).comp
    (parallelizeConstInOut 2 1 1 (fun _ : Fin (d + 2) ↦ nrm1Net)
      (fun _ ↦ length_nrm1Net) (fun _ ↦ inDim_nrm1Net) (fun _ ↦ outDim_nrm1Net))
    ((inDim_sumNet (d + 2) 1).trans (outDim_parallelizeConstInOut 2 1 1 _ _ _ _).symm) := by rfl
@[simp, grind =] lemma inDim_nrmNet (d : ℕ) : (nrmNet d).inDim = d := by
  rcases d with _ | _ | d; exacts [rfl, rfl, Nat.mul_one (d + 2)]
@[simp, grind =] lemma outDim_nrmNet (d : ℕ) : (nrmNet d).outDim = 1 := by
  rcases d with _ | _ | d <;> rfl

/-- For `1 ≤ d`, `nrmNet d` has layer architecture `[d, 2 * d, 1]`. -/
theorem dims_nrmNet {d : ℕ} (hd : 1 ≤ d) : (nrmNet d).dims = [d, 2 * d, 1] := by
  rcases d with _ | _ | k; · omega
  · rfl
  · have hPlen : (nrm1Par (k + 2)).length = 2 :=
      length_parallelizeConstInOut (by decide : 1 ≤ 2) 1 1 _ _ _ _
    have hP1 : (nrm1Par (k + 2)).dimAt 1 = 2 * (k + 2) := by
      simpa [Nat.mul_comm] using dimAt_parallelizeConstInOut_of_eq (by decide : 1 ≤ 2) 1 1 2
        (fun _ : Fin (k + 2) ↦ nrm1Net) (fun _ ↦ length_nrm1Net) (fun _ ↦ inDim_nrm1Net)
        (fun _ ↦ outDim_nrm1Net) (i := 1) (by decide) (fun _ ↦ dimAt_nrm1Net_one)
    rw [nrmNet_add_two, dims_comp, dims_of_length_eq_two hPlen, inDim_parallelizeConstInOut,
      hP1, outDim_parallelizeConstInOut, Nat.mul_one, dims_sumNet]; rfl

/-- For `1 ≤ d`, `nrmNet d` has depth `2`. -/
@[simp, grind =] theorem length_nrmNet {d : ℕ} (hd : 1 ≤ d) : (nrmNet d).length = 2 := by
  have h := (nrmNet d).length_dims; rw [dims_nrmNet hd] at h
  change 3 = (nrmNet d).length + 1 at h; omega

/-- For `1 ≤ d`, `nrmNet d` has `1` hidden layer. -/
@[simp, grind =] theorem hiddenLength_nrmNet {d : ℕ} (hd : 1 ≤ d) :
    (nrmNet d).hiddenLength = 1 := by rw [hiddenLength_def, length_nrmNet hd]

/-- For `1 ≤ d`, the hidden-layer width of `nrmNet d` is `2 * d`. -/
@[simp, grind =] theorem dimAt_nrmNet_one {d : ℕ} (hd : 1 ≤ d) :
    (nrmNet d).dimAt 1 = 2 * d := by rw [dimAt_def, dims_nrmNet hd]; rfl

/-- Continuity of ReLU realization of `nrmNet d`. -/
theorem continuous_realize_nrmNet (d : ℕ) : Continuous ((nrmNet d).realize relu) :=
  (nrmNet d).continuous_realize continuous_relu

/-- Under `relu`, `nrmNet d` realizes the `\ell^1` norm `‖WithLp.toLp 1 x‖` on `Fin d → ℝ`. -/
theorem realizeAt_nrmNet (d : ℕ) (x : Fin d → ℝ) :
    (nrmNet d).realizeAt relu (inDim_nrmNet d) (outDim_nrmNet d) x 0 = ‖WithLp.toLp 1 x‖ := by
  rw [norm_toLp_one]; match d with
  | 0 => simp [nrmNet]
  | 1 => rw [Fin.sum_univ_one]; exact congrFun (realizeAt_nrm1Net x) 0
  | k + 2 =>
    have hcast : castVec (Nat.mul_one (k + 2)) x =
        concatVec (fun j : Fin (k + 2) ↦ fun _ : Fin 1 ↦ x j) := by
      ext idx; obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx; fin_cases i
      rw [castVec_apply, concatVec_apply]; congr 1; apply Fin.ext; simp [finProdFinEquiv_apply_val]
    have hpar := realize_parallelizeConstInOut 2 1 1 (fun _ : Fin (k + 2) ↦ nrm1Net)
      (fun _ ↦ length_nrm1Net) (fun _ ↦ inDim_nrm1Net) (fun _ ↦ outDim_nrm1Net) relu
      (fun j : Fin (k + 2) ↦ fun _ : Fin 1 ↦ x j)
    let hinP := (inDim_parallelizeConstInOut 2 1 1 (fun _ : Fin (k + 2) ↦ nrm1Net)
      (fun _ ↦ length_nrm1Net) (fun _ ↦ inDim_nrm1Net) (fun _ ↦ outDim_nrm1Net)).trans
      (Nat.mul_one (k + 2))
    let houtP := outDim_parallelizeConstInOut 2 1 1 (fun _ : Fin (k + 2) ↦ nrm1Net)
      (fun _ ↦ length_nrm1Net) (fun _ ↦ inDim_nrm1Net) (fun _ ↦ outDim_nrm1Net)
    have hp_eval : (nrm1Par (k + 2)).realizeAt relu hinP houtP x =
        concatVec (fun j : Fin (k + 2) ↦ fun _ : Fin 1 ↦ |x j|) :=
      (congrArg ((nrm1Par (k + 2)).realize relu) hcast).trans
        (hpar.trans (congrArg concatVec (funext fun j ↦ realizeAt_nrm1Net _)))
    have hsum : (sumNet (k + 2) 1).realizeAt relu (inDim_sumNet (k + 2) 1)
        (outDim_sumNet (k + 2) 1) (concatVec fun j : Fin (k + 2) ↦ fun _ : Fin 1 ↦ |x j|) =
        ∑ j : Fin (k + 2), fun _ : Fin 1 ↦ |x j| :=
      (realize_sumNet (k + 2) 1 relu _).trans
        (Finset.sum_congr rfl fun j _ ↦ blockVec_concatVec _ j)
    rw [realizeAt_of_eq_comp _ (nrmNet_add_two k) relu (inDim_nrmNet (k + 2))
      (outDim_nrmNet (k + 2)) hinP houtP (inDim_sumNet (k + 2) 1) (outDim_sumNet (k + 2) 1) x,
      hp_eval, hsum, Finset.sum_apply]

/-- Coordinate form of `realizeAt_nrmNet`: `(nrmNet d)` evaluates to `l1NormVec x`. -/
theorem realizeAt_nrmNet_eq_l1NormVec (d : ℕ) (x : Fin d → ℝ) :
    (nrmNet d).realizeAt relu (inDim_nrmNet d) (outDim_nrmNet d) x 0 = l1NormVec x := by
  rw [realizeAt_nrmNet, l1NormVec_eq_norm_toLp]

/-- Exact parameter count `(nrmNet d).paramCount = 2 * d ^ 2 + 4 * d + 1` for `1 ≤ d`. -/
@[simp, grind =] theorem paramCount_nrmNet {d : ℕ} (hd : 1 ≤ d) :
    (nrmNet d).paramCount = 2 * d ^ 2 + 4 * d + 1 := by
  have hlen := length_nrmNet hd
  have h2 : (nrmNet d).dimAt 2 = 1 := by
    have h := (nrmNet d).dimAt_length; rwa [hlen, outDim_nrmNet] at h
  rw [paramCount_eq_sum_dimAt, hlen, Finset.sum_range_succ, Finset.sum_range_one,
    dimAt_zero, inDim_nrmNet, dimAt_nrmNet_one hd, h2]; ring

/-- Quadratic parameter upper bound `(nrmNet d).paramCount ≤ 7 * d ^ 2` for `1 ≤ d`. -/
theorem paramCount_nrmNet_le {d : ℕ} (hd : 1 ≤ d) : (nrmNet d).paramCount ≤ 7 * d ^ 2 := by
  rw [paramCount_nrmNet hd]; nlinarith

/-- Concrete `d = 1` witness showing `(nrmNet 1).paramCount = 7 ≠ 4 * 1 ^ 2 + 6 * 1 + 1`. -/
theorem nrmNet_paramCount_one_ne_claim :
    (nrmNet 1).paramCount = 7 ∧ (nrmNet 1).paramCount ≠ 4 * 1 ^ 2 + 6 * 1 + 1 := by decide

/-! ### The Maxima Neural Network `\mxm^d` -/

private def mxm2Layer₁ : AffineLayer 2 3 :=
  ⟨Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
    match i.val, j.val with | 0, 0 => 1 | 0, 1 => -1 | 1, 1 => 1 | 2, 1 => -1 | _, _ => 0, 0⟩
private def mxm2Layer₂ : AffineLayer 3 1 :=
  ⟨Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ match j.val with | 0 => 1 | 1 => 1 | _ => -1, 0⟩

/-- Two-input ReLU maximum network `\mxm^2` with architecture `[2, 3, 1]`. -/
def mxm2Net : ANN := ANN.mk 2 1 (ANNChain.cons mxm2Layer₁ (ANNChain.single mxm2Layer₂))
lemma mxm2Net_def : mxm2Net = ANN.mk 2 1 (ANNChain.cons
    ⟨Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      match i.val, j.val with | 0, 0 => 1 | 0, 1 => -1 | 1, 1 => 1 | 2, 1 => -1 | _, _ => 0, 0⟩
    (ANNChain.single
      ⟨Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ match j.val with | 0 => 1 | 1 => 1 | _ => -1, 0⟩)) :=
  by rfl
@[simp, grind =] lemma inDim_mxm2Net : mxm2Net.inDim = 2 := by rfl
@[simp, grind =] lemma outDim_mxm2Net : mxm2Net.outDim = 1 := by rfl
@[simp, grind =] lemma length_mxm2Net : mxm2Net.length = 2 := by rfl
@[simp, grind =] lemma hiddenLength_mxm2Net : mxm2Net.hiddenLength = 1 := by rfl
@[simp, grind =] lemma dims_mxm2Net : mxm2Net.dims = [2, 3, 1] := by rfl
@[simp, grind =] lemma dimAt_mxm2Net_one : mxm2Net.dimAt 1 = 3 := by rfl
@[simp, grind =] lemma paramCount_mxm2Net : mxm2Net.paramCount = 13 := by rfl
/-- Under `relu`, `mxm2Net` realizes the binary maximum `(x 0, x 1) ↦ max (x 0) (x 1)`. -/
@[simp, grind =] theorem realizeAt_mxm2Net (x : Fin 2 → ℝ) :
    mxm2Net.realizeAt relu inDim_mxm2Net outDim_mxm2Net x = fun _ ↦ max (x 0) (x 1) := by
  ext i; fin_cases i
  simp only [mxm2Net, realizeAt_def, castVec_rfl, realize_mk, ANNChain.realize_cons,
    ANNChain.realize_single, mxm2Layer₁, mxm2Layer₂, AffineLayer.eval_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply, add_zero,
    multidimAct_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, one_mul,
    neg_mul, zero_mul, zero_add]
  have hid : relu (x 1) + -relu (-x 1) = x 1 := by rw [← sub_eq_add_neg, relu_sub_relu_neg]
  rw [add_assoc, hid, relu_def, ← sub_eq_add_neg]; rcases le_total (x 1) (x 0) with hle | hle
  · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_left hle, sub_add_cancel]
  · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right hle, zero_add]

private abbrev mxm2Par (n : ℕ) : ANN :=
  parallelizeConstInOut 2 2 1 (fun _ : Fin n ↦ mxm2Net)
    (fun _ ↦ length_mxm2Net) (fun _ ↦ inDim_mxm2Net) (fun _ ↦ outDim_mxm2Net)
private lemma length_mxm2Par (n : ℕ) : (mxm2Par n).length = 2 :=
  length_parallelizeConstInOut (by decide : 1 ≤ 2) 2 1 _ (fun _ ↦ length_mxm2Net)
    (fun _ ↦ inDim_mxm2Net) (fun _ ↦ outDim_mxm2Net)
private lemma dimAt_mxm2Par_one (n : ℕ) : (mxm2Par n).dimAt 1 = n * 3 :=
  dimAt_parallelizeConstInOut_of_eq (by decide : 1 ≤ 2) 2 1 3 _ (fun _ ↦ length_mxm2Net)
    (fun _ ↦ inDim_mxm2Net) (fun _ ↦ outDim_mxm2Net) (by decide) (fun _ ↦ dimAt_mxm2Net_one)
private lemma realize_mxm2Par (n : ℕ) (z : Fin (n * 2) → ℝ) :
    (mxm2Par n).realize relu z =
      concatVec (fun k : Fin n ↦ fun _ : Fin 1 ↦ max (blockVec z k 0) (blockVec z k 1)) := by
  have h := realize_parallelizeConstInOut 2 2 1 (fun _ : Fin n ↦ mxm2Net)
    (fun _ ↦ length_mxm2Net) (fun _ ↦ inDim_mxm2Net) (fun _ ↦ outDim_mxm2Net) relu (blockVec z)
  rw [concatVec_blockVec] at h
  exact h.trans (congrArg concatVec (funext fun k ↦ realizeAt_mxm2Net (blockVec z k)))

private def mxmFrontChain (d : ℕ) : ANNChain d ((d + 1) / 2) :=
  let m := (d + 1) / 2
  if hd : d % 2 = 0 then
    (mxm2Par m).chain.cast (by rw [inDim_parallelizeConstInOut]; omega)
      (by rw [outDim_parallelizeConstInOut]; exact Nat.mul_one m)
  else
    ((mxm2Par (m - 1)).parallel₂ idRelu₁
      ((length_mxm2Par (m - 1)).trans length_idRelu₁.symm)).chain.cast
      (by rw [inDim_parallel₂, inDim_parallelizeConstInOut, inDim_idRelu₁]; omega)
      (by rw [outDim_parallel₂, outDim_parallelizeConstInOut, outDim_idRelu₁]; omega)
private def mxmFrontNet (d : ℕ) : ANN := ANN.mk d ((d + 1) / 2) (mxmFrontChain d)
private lemma outDim_mxmFrontNet (d : ℕ) : (mxmFrontNet d).outDim = (d + 1) / 2 := rfl
private lemma length_mxmFrontNet (d : ℕ) : (mxmFrontNet d).length = 2 := by
  dsimp only [mxmFrontNet, mxmFrontChain]; split_ifs
  · rw [length_mk, ANNChain.length_cast]; exact length_mxm2Par _
  · rw [length_mk, ANNChain.length_cast]; change ((mxm2Par _).parallel₂ idRelu₁ _).length = 2
    rw [length_parallel₂]; exact length_mxm2Par _
private lemma dimAt_mxmFrontNet_one {d : ℕ} (hd : 1 ≤ d) :
    (mxmFrontNet d).dimAt 1 = (3 * d + 1) / 2 := by
  dsimp only [mxmFrontNet, mxmFrontChain]; split_ifs
  · rw [dimAt_mk, ANNChain.dimAt_cast]
    change (mxm2Par _).dimAt 1 = _; rw [dimAt_mxm2Par_one]; omega
  · rw [dimAt_mk, ANNChain.dimAt_cast]; change ((mxm2Par _).parallel₂ idRelu₁ _).dimAt 1 = _
    rw [dimAt_parallel₂, dimAt_idRelu₁_one, dimAt_mxm2Par_one]; omega

private lemma fin_append_eta {a b : ℕ} (z : Fin (a + b) → ℝ) :
    Fin.append (fun i : Fin a ↦ z (Fin.castAdd b i)) (fun j : Fin b ↦ z (Fin.natAdd a j)) = z := by
  ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp
private lemma sup'_castVec {m n : ℕ} (h : m = n) (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (v : Fin n → ℝ) :
    Finset.univ.sup' hm (castVec h v) = Finset.univ.sup' hn v := by subst h; rfl

private lemma sup'_concatVec_max2 {n : ℕ} (hn : 1 ≤ n) (z : Fin (n * 2) → ℝ) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (concatVec fun k : Fin n ↦ fun _ : Fin 1 ↦ max (blockVec z k 0) (blockVec z k 1)) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) z := by
  refine le_antisymm (Finset.sup'_le _ _ fun idx _ ↦ ?_) (Finset.sup'_le _ _ fun idx _ ↦ ?_)
  · obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective idx; fin_cases r
    rw [concatVec_apply, max_le_iff]
    exact ⟨Finset.le_sup' z (Finset.mem_univ (finProdFinEquiv (k, 0))),
      Finset.le_sup' z (Finset.mem_univ (finProdFinEquiv (k, 1)))⟩
  · obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hj : blockVec z k j ≤ max (blockVec z k 0) (blockVec z k 1) := by
      fin_cases j; exacts [le_max_left _ _, le_max_right _ _]
    have h0 : concatVec (fun i : Fin n ↦ fun _ : Fin 1 ↦ max (blockVec z i 0) (blockVec z i 1))
        (finProdFinEquiv (k, 0)) = max (blockVec z k 0) (blockVec z k 1) := concatVec_apply _ k 0
    exact hj.trans (h0 ▸ Finset.le_sup' _ (Finset.mem_univ (finProdFinEquiv (k, 0))))

private lemma sup'_fin_append {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u : Fin a → ℝ) (v : Fin b → ℝ) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (Fin.append u v) =
      max (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, ha⟩⟩) u)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩) v) := by
  refine le_antisymm (Finset.sup'_le _ _ fun idx _ ↦ ?_)
    (max_le (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_))
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [Fin.append_left]; exact (Finset.le_sup' u (Finset.mem_univ i)).trans (le_max_left _ _)
    · rw [Fin.append_right]; exact (Finset.le_sup' v (Finset.mem_univ j)).trans (le_max_right _ _)
  · exact (Fin.append_left u v i).symm ▸
      Finset.le_sup' (Fin.append u v) (Finset.mem_univ (Fin.castAdd b i))
  · exact (Fin.append_right u v j).symm ▸
      Finset.le_sup' (Fin.append u v) (Finset.mem_univ (Fin.natAdd a j))

private lemma sup'_realize_mxmFrontChain {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℝ) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      ((mxmFrontChain d).realize relu x) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x := by
  set m := (d + 1) / 2; dsimp only [mxmFrontChain]; split_ifs with hpar
  · have h_in : m * 2 = d := by omega
    have hchain_eq : ((mxm2Par m).chain.cast (by rw [inDim_parallelizeConstInOut]; omega)
        (by rw [outDim_parallelizeConstInOut]; exact Nat.mul_one m)).realize relu x =
        castVec (Nat.mul_one m).symm (concatVec (fun j : Fin m ↦ fun _ : Fin 1 ↦
          max (blockVec (castVec h_in x) j 0) (blockVec (castVec h_in x) j 1))) := by
      rw [ANNChain.realize_cast]; exact congrArg _ (realize_mxm2Par m (castVec h_in x))
    rw [hchain_eq, sup'_castVec _ _ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩),
      sup'_concatVec_max2 (by omega), sup'_castVec h_in _ _]
  · have h_in : (m - 1) * 2 + 1 = d := by omega
    have h_out : (m - 1) * 1 + 1 = m := by omega
    set z := castVec h_in x
    set z₁ : Fin ((m - 1) * 2) → ℝ := fun i ↦ z (Fin.castAdd 1 i)
    set z₂ : Fin 1 → ℝ := fun j ↦ z (Fin.natAdd ((m - 1) * 2) j)
    let hL := (length_mxm2Par (m - 1)).trans length_idRelu₁.symm
    have h_in2 : ((mxm2Par (m - 1)).parallel₂ idRelu₁ hL).inDim = d := by
      rw [inDim_parallel₂, inDim_parallelizeConstInOut, inDim_idRelu₁]; omega
    have h_out2 : ((mxm2Par (m - 1)).parallel₂ idRelu₁ hL).outDim = m := by
      rw [outDim_parallel₂, outDim_parallelizeConstInOut, outDim_idRelu₁]; omega
    have hchain_eq : (((mxm2Par (m - 1)).parallel₂ idRelu₁ hL).chain.cast h_in2 h_out2).realize
        relu x = castVec h_out.symm (Fin.append (concatVec (fun k : Fin (m - 1) ↦ fun _ : Fin 1 ↦
          max (blockVec z₁ k 0) (blockVec z₁ k 1))) z₂) := by
      rw [ANNChain.realize_cast]
      exact congrArg (castVec h_out.symm) ((congrArg _ (fin_append_eta z).symm).trans
        ((ANNChain.realize_parallel₂ _ _ _ relu z₁ z₂).trans
          (congrArg₂ Fin.append (realize_mxm2Par (m - 1) z₁) (realize_idRelu₁ z₂))))
    rw [hchain_eq, sup'_castVec _ _ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩),
      sup'_fin_append (by omega) le_rfl, sup'_concatVec_max2 (by omega),
      ← sup'_fin_append (by omega) le_rfl, fin_append_eta z, sup'_castVec h_in _ _]

private def mxmChain : (d : ℕ) → ANNChain d 1
  | 0 => ANNChain.single ⟨(0 : Matrix (Fin 1) (Fin 0) ℝ), 0⟩
  | 1 => ANNChain.single ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
  | 2 => ANNChain.cons mxm2Layer₁ (ANNChain.single mxm2Layer₂)
  | d + 3 => (mxmChain ((d + 3 + 1) / 2)).comp (mxmFrontChain (d + 3))
termination_by d => d
decreasing_by omega

/-- Family of maxima neural networks `\mxm^d` on `Fin d → ℝ`. -/
def mxmNet (d : ℕ) : ANN := ANN.mk d 1 (mxmChain d)
@[simp, grind =] lemma inDim_mxmNet (d : ℕ) : (mxmNet d).inDim = d := by rfl
@[simp, grind =] lemma outDim_mxmNet (d : ℕ) : (mxmNet d).outDim = 1 := by rfl
lemma mxmNet_zero : mxmNet 0 = matrixANN (0 : Matrix (Fin 1) (Fin 0) ℝ) := by
  dsimp only [mxmNet]; rw [mxmChain]; rfl
lemma mxmNet_one : mxmNet 1 = matrixANN (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  dsimp only [mxmNet]; rw [mxmChain]; rfl
lemma mxmNet_two : mxmNet 2 = mxm2Net := by dsimp only [mxmNet, mxm2Net]; rw [mxmChain]
private lemma mxmNet_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    mxmNet d = (mxmNet ((d + 1) / 2)).comp (mxmFrontNet d)
      ((inDim_mxmNet ((d + 1) / 2)).trans (outDim_mxmFrontNet d).symm) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  dsimp only [mxmNet, mxmFrontNet, comp, ANNChain.cast_rfl]; rw [mxmChain]

/-- Hidden-layer count `(mxmNet d).hiddenLength = Nat.clog 2 d`. -/
@[simp, grind =] theorem hiddenLength_mxmNet (d : ℕ) : (mxmNet d).hiddenLength = Nat.clog 2 d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases d with _ | _ | _ | k
    · rw [mxmNet_zero]; rfl
    · rw [mxmNet_one]; rfl
    · rw [mxmNet_two]; rfl
    · rw [mxmNet_of_three_le (by omega), hiddenLength_comp, hiddenLength_def (mxmFrontNet _),
        length_mxmFrontNet, ih ((k + 3 + 1) / 2) (by omega),
        Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ k + 3)]; rfl

/-- Hidden-layer count of `mxmNet d` written as `⌈Real.logb 2 (d : ℝ)⌉₊`. -/
theorem hiddenLength_mxmNet_eq_ceil_logb (d : ℕ) :
    (mxmNet d).hiddenLength = ⌈Real.logb 2 (d : ℝ)⌉₊ := by
  rw [hiddenLength_mxmNet]; simpa using (Real.natCeil_logb_natCast 2 d).symm

/-- Depth `(mxmNet d).length = Nat.clog 2 d + 1`. -/
@[simp, grind =] theorem length_mxmNet (d : ℕ) : (mxmNet d).length = Nat.clog 2 d + 1 := by
  have h1 := (mxmNet d).one_le_length
  have h2 := hiddenLength_mxmNet d; rw [hiddenLength_def] at h2; omega

/-- Depth of `mxmNet d` written as `⌈Real.logb 2 (d : ℝ)⌉₊ + 1`. -/
theorem length_mxmNet_eq_ceil_logb_add_one (d : ℕ) :
    (mxmNet d).length = ⌈Real.logb 2 (d : ℝ)⌉₊ + 1 := by
  rw [length_mxmNet, ← hiddenLength_mxmNet, hiddenLength_mxmNet_eq_ceil_logb]

private lemma natCeil_div_eq {n k : ℕ} (hk : 1 ≤ k) :
    ⌈(n : ℝ) / (k : ℝ)⌉₊ = (n + k - 1) / k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hk_pos]; have hdiv := Nat.div_add_mod (n + k - 1) k
    have hmod := Nat.mod_lt (n + k - 1) (show 0 < k by omega)
    have hcomm : k * ((n + k - 1) / k) = ((n + k - 1) / k) * k := Nat.mul_comm _ _
    exact_mod_cast (show n ≤ ((n + k - 1) / k) * k by omega)
  · have hqr : (n : ℝ) ≤ ((⌈(n : ℝ) / (k : ℝ)⌉₊ * k : ℕ) : ℝ) := by
      push_cast; exact (div_le_iff₀ hk_pos).mp (Nat.le_ceil _)
    have hqn : n ≤ ⌈(n : ℝ) / (k : ℝ)⌉₊ * k := Nat.cast_le.mp hqr
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.succ_mul]; omega))

private lemma ceil_div_two_pow_succ (d j : ℕ) :
    ((d + 1) / 2 + 2 ^ j - 1) / 2 ^ j = (d + 2 ^ (j + 1) - 1) / 2 ^ (j + 1) := by
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [show (d + 1) / 2 + 2 ^ j - 1 = (d + 2 ^ (j + 1) - 1) / 2 by omega,
    Nat.div_div_eq_div_mul, ← pow_succ']

/-- Layer-`i` width bound `(mxmNet d).dimAt i ≤ 3 * ((d + 2 ^ i - 1) / 2 ^ i)` for `1 ≤ d`. -/
theorem dimAt_mxmNet_le {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    (mxmNet d).dimAt i ≤ 3 * ((d + 2 ^ i - 1) / 2 ^ i) := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rcases i with _ | i'; · rw [dimAt_zero, inDim_mxmNet, pow_zero]; omega
    rcases d with _ | _ | _ | k; · omega
    · rw [mxmNet_one]; rcases i' with _ | _; · decide
      rw [dimAt_eq_zero_of_gt _ (by rw [length_matrixANN]; omega)]; exact Nat.zero_le _
    · rw [mxmNet_two]; rcases i' with _ | _ | _; · decide
      · decide
      · rw [dimAt_eq_zero_of_gt _ (by rw [length_mxm2Net]; omega)]; exact Nat.zero_le _
    · rw [mxmNet_of_three_le (by omega)]; rcases i' with _ | j
      · rw [dimAt_comp_of_lt _ _ _ (by rw [length_mxmFrontNet]; omega),
          dimAt_mxmFrontNet_one (by omega)]
        change (3 * (k + 3) + 1) / 2 ≤ 3 * ((k + 3 + 2 - 1) / 2); omega
      · rw [dimAt_comp_of_le _ _ _ (by rw [length_mxmFrontNet]; omega), length_mxmFrontNet,
          show j + 2 + 1 - 2 = j + 1 by omega]
        exact (ih ((k + 3 + 1) / 2) (by omega) (by omega) (j + 1)).trans_eq
          (congrArg (3 * ·) (ceil_div_two_pow_succ (k + 3) (j + 1)))

/-- Layer-`i` width bound `((mxmNet d).dimAt i : ℝ) ≤ 3 * ⌈d / 2 ^ i⌉₊` for `1 ≤ d`. -/
theorem dimAt_mxmNet_le_ceil {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    ((mxmNet d).dimAt i : ℝ) ≤ 3 * (⌈(d : ℝ) / (2 : ℝ) ^ i⌉₊ : ℝ) := by
  rw [show (2 : ℝ) ^ i = ((2 ^ i : ℕ) : ℝ) by push_cast; rfl,
    natCeil_div_eq (Nat.one_le_pow i 2 (by decide))]; exact_mod_cast dimAt_mxmNet_le hd i

/-- Continuity of ReLU realization of `mxmNet d`. -/
theorem continuous_realize_mxmNet (d : ℕ) : Continuous ((mxmNet d).realize relu) :=
  (mxmNet d).continuous_realize continuous_relu
private lemma realizeAt_mxmNet_eq_chain (d : ℕ) (x : Fin d → ℝ) :
    (mxmNet d).realizeAt relu (inDim_mxmNet d) (outDim_mxmNet d) x 0 =
      (mxmChain d).realize relu x 0 := by rw [realizeAt_apply]; rfl

/-- For `1 ≤ d`, `mxmNet d` under `relu` realizes the coordinate maximum `Finset.univ.sup' _ x`. -/
theorem realizeAt_mxmNet {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    (mxmNet d).realizeAt relu (inDim_mxmNet d) (outDim_mxmNet d) x 0 =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) x := by
  induction d using Nat.strongRecOn with
  | ind d ih => match d with
    | 0 => omega
    | 1 =>
      rw [realizeAt_mxmNet_eq_chain, mxmChain]
      have hev : (ANNChain.single ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩).realize relu x 0 = x 0 := by
        simp [ANNChain.realize_single, Matrix.one_mulVec]
      rw [hev]; exact le_antisymm (Finset.le_sup' x (Finset.mem_univ 0))
        (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j; exact le_rfl)
    | 2 =>
      rw [congrFun (realizeAt_of_eq mxmNet_two relu (inDim_mxmNet 2) (outDim_mxmNet 2)
        inDim_mxm2Net outDim_mxm2Net x) 0, realizeAt_mxm2Net]
      exact le_antisymm
        (max_le (Finset.le_sup' x (Finset.mem_univ 0)) (Finset.le_sup' x (Finset.mem_univ 1)))
        (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j; exacts [le_max_left _ _, le_max_right _ _])
    | k + 3 =>
      rw [realizeAt_mxmNet_eq_chain, mxmChain, ANNChain.realize_comp, ← realizeAt_mxmNet_eq_chain,
        ih ((k + 3 + 1) / 2) (by omega) (by omega)]; exact sup'_realize_mxmFrontChain (by omega) x

private lemma paramCount_mxmNet_rec {d : ℕ} (hd : 3 ≤ d) :
    (mxmNet d).paramCount + (mxmNet ((d + 1) / 2)).dimAt 1 * ((d + 1) / 2 + 1) =
      (mxmNet ((d + 1) / 2)).paramCount + ((3 * d + 1) / 2) * (d + 1) +
        (mxmNet ((d + 1) / 2)).dimAt 1 * ((3 * d + 1) / 2 + 1) := by
  have hLm : 2 ≤ (mxmNet ((d + 1) / 2)).length := by
    rw [length_mxmNet]; have := Nat.clog_pos (by decide : 1 < 2) (show 1 < (d + 1) / 2 by omega)
    omega
  have hLd : (mxmNet d).length = (mxmNet ((d + 1) / 2)).length + 1 := by
    rw [mxmNet_of_three_le hd, length_comp, length_mxmFrontNet]; omega
  rw [paramCount_eq_sum_dimAt (mxmNet d), paramCount_eq_sum_dimAt (mxmNet ((d + 1) / 2)), hLd,
    show (mxmNet ((d + 1) / 2)).length + 1 = 2 + ((mxmNet ((d + 1) / 2)).length - 1) by omega]
  conv_rhs =>
    rw [show (mxmNet ((d + 1) / 2)).length = 1 + ((mxmNet ((d + 1) / 2)).length - 1) by omega]
  rw [Finset.sum_range_add, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, dimAt_zero, inDim_mxmNet]
  have hd1 : (mxmNet d).dimAt 1 = (3 * d + 1) / 2 := by
    rw [mxmNet_of_three_le hd, dimAt_comp_of_lt _ _ _ (by rw [length_mxmFrontNet]; omega),
      dimAt_mxmFrontNet_one (by omega)]
  have hge (k : ℕ) (hk : 2 ≤ k) : (mxmNet d).dimAt k = (mxmNet ((d + 1) / 2)).dimAt (k - 1) := by
    rw [mxmNet_of_three_le hd, dimAt_comp_of_le _ _ _ (by rw [length_mxmFrontNet]; exact hk),
      length_mxmFrontNet]; rfl
  have htail : ∑ x ∈ Finset.range ((mxmNet ((d + 1) / 2)).length - 1),
      (mxmNet d).dimAt (2 + x + 1) * ((mxmNet d).dimAt (2 + x) + 1) =
      ∑ x ∈ Finset.range ((mxmNet ((d + 1) / 2)).length - 1),
        (mxmNet ((d + 1) / 2)).dimAt (1 + x + 1) * ((mxmNet ((d + 1) / 2)).dimAt (1 + x) + 1) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [hge (2 + x + 1) (by omega), hge (2 + x) (by omega),
        show 2 + x + 1 - 1 = 1 + x + 1 by omega, show 2 + x - 1 = 1 + x by omega]
  rw [hd1, hge 2 le_rfl, htail]; ring

private lemma mxm_quad_step {d : ℕ} (hd : 6 ≤ d) :
    5 * ((d + 1) / 2) ^ 2 + ((3 * d + 1) / 2) * (d + 1) +
      (3 * (((d + 1) / 2 + 1) / 2)) * ((3 * d + 1) / 2 - (d + 1) / 2) ≤ 5 * d ^ 2 := by
  set m := (d + 1) / 2; set W := (3 * d + 1) / 2; set h := (m + 1) / 2
  have h1 : 4 * m ^ 2 ≤ (d + 1) ^ 2 := by
    simpa [sq, Nat.mul_mul_mul_comm] using
      Nat.mul_le_mul (by omega : 2 * m ≤ d + 1) (by omega : 2 * m ≤ d + 1)
  have h2 : 2 * W * (d + 1) ≤ (3 * d + 1) * (d + 1) :=
    Nat.mul_le_mul_right (d + 1) (by omega : 2 * W ≤ 3 * d + 1)
  have h3 : 8 * (h * (W - m)) ≤ (d + 3) * (2 * d + 1) := by
    simpa [Nat.mul_mul_mul_comm] using
      Nat.mul_le_mul (by omega : 4 * h ≤ d + 3) (by omega : 2 * (W - m) ≤ 2 * d + 1)
  nlinarith

/-- Quadratic parameter count bound `(mxmNet d).paramCount ≤ 5 * d ^ 2` for all `1 ≤ d`. -/
theorem paramCount_mxmNet_le {d : ℕ} (hd : 1 ≤ d) : (mxmNet d).paramCount ≤ 5 * d ^ 2 := by
  have hp3 : (mxmNet 3).paramCount = 42 := by
    have h := paramCount_mxmNet_rec (d := 3) le_rfl
    rw [show mxmNet ((3 + 1) / 2) = mxm2Net from mxmNet_two, dimAt_mxm2Net_one,
      paramCount_mxm2Net] at h; omega
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases d with _ | _ | _ | _ | _ | _ | k; · omega
    · rw [mxmNet_one]; decide
    · rw [mxmNet_two]; decide
    · change (mxmNet 3).paramCount ≤ 45; omega
    · change (mxmNet 4).paramCount ≤ 80; have h := paramCount_mxmNet_rec (d := 4) (by omega)
      rw [show mxmNet ((4 + 1) / 2) = mxm2Net from mxmNet_two, dimAt_mxm2Net_one,
        paramCount_mxm2Net] at h; omega
    · change (mxmNet 5).paramCount ≤ 125; have h := paramCount_mxmNet_rec (d := 5) (by omega)
      have hw : (mxmNet 3).dimAt 1 ≤ 6 := by simpa using dimAt_mxmNet_le (d := 3) (by omega) 1
      change (mxmNet 5).paramCount + (mxmNet 3).dimAt 1 * 4 =
        (mxmNet 3).paramCount + 48 + (mxmNet 3).dimAt 1 * 9 at h; linarith
    · set d := k + 6; set m := (d + 1) / 2
      have hrec : (mxmNet d).paramCount + (mxmNet m).dimAt 1 * (m + 1) =
          (mxmNet m).paramCount + ((3 * d + 1) / 2) * (d + 1) +
            (mxmNet m).dimAt 1 * ((3 * d + 1) / 2 + 1) := paramCount_mxmNet_rec (by omega)
      have hw₁ : (mxmNet m).dimAt 1 ≤ 3 * ((m + 1) / 2) := by
        simpa using dimAt_mxmNet_le (d := m) (by omega) 1
      have hdiff : (mxmNet m).dimAt 1 * ((3 * d + 1) / 2 + 1) =
          (mxmNet m).dimAt 1 * (m + 1) + (mxmNet m).dimAt 1 * ((3 * d + 1) / 2 - m) := by
        rw [show (3 * d + 1) / 2 + 1 = (m + 1) + ((3 * d + 1) / 2 - m) by omega, Nat.mul_add]
      have hstep : 5 * m ^ 2 + ((3 * d + 1) / 2) * (d + 1) +
          (3 * ((m + 1) / 2)) * ((3 * d + 1) / 2 - m) ≤ 5 * d ^ 2 := mxm_quad_step (by omega)
      linarith [ih m (by omega) (by omega), Nat.mul_le_mul_right ((3 * d + 1) / 2 - m) hw₁]

/-- Concrete `d = 2` witness showing `(mxmNet 2).paramCount = 13` exceeds
`⌈((2 / 3) * 2^2 + 3 * 2) * (1 + (1 / 2)^(2 * (Nat.clog 2 2 + 1))) + 1⌉₊ = 11`. -/
theorem mxmNet_paramCount_two_discrepancy :
    (mxmNet 2).paramCount = 13 ∧
    ⌈((2 / 3 : ℝ) * (2 : ℝ) ^ 2 + 3 * (2 : ℝ)) *
      (1 + (1 / 2 : ℝ) ^ (2 * (Nat.clog 2 2 + 1))) + 1⌉₊ = 11 ∧
    ¬ ((mxmNet 2).paramCount ≤ ⌈((2 / 3 : ℝ) * (2 : ℝ) ^ 2 + 3 * (2 : ℝ)) *
        (1 + (1 / 2 : ℝ) ^ (2 * (Nat.clog 2 2 + 1))) + 1⌉₊) := by
  have hp : (mxmNet 2).paramCount = 13 := by rw [mxmNet_two, paramCount_mxm2Net]
  have hc : Nat.clog 2 2 = 1 := by decide
  have hceil : ⌈((2 / 3 : ℝ) * (2 : ℝ) ^ 2 + 3 * (2 : ℝ)) *
      (1 + (1 / 2 : ℝ) ^ (2 * (1 + 1))) + 1⌉₊ = 11 :=
    le_antisymm (by rw [Nat.ceil_le]; norm_num) (by change 10 < ⌈_⌉₊; rw [Nat.lt_ceil]; norm_num)
  rw [hp, hc, hceil]; decide

/-! ### The Maximum-Convolution Neural Network `\mathsf{MC}_{x,y}^{N,d,L}` -/

private def mcBranchNet {d : ℕ} (pt : Fin d → ℝ) : ANN :=
  (nrmNet d).comp (affNet (1 : Matrix (Fin d) (Fin d) ℝ) (-pt))
    ((inDim_nrmNet d).trans (outDim_affNet _ _).symm)
private lemma inDim_mcBranchNet {d : ℕ} (pt : Fin d → ℝ) : (mcBranchNet pt).inDim = d := rfl
private lemma outDim_mcBranchNet {d : ℕ} (pt : Fin d → ℝ) :
    (mcBranchNet pt).outDim = 1 := outDim_nrmNet d
private lemma dims_mcBranchNet {d : ℕ} (pt : Fin d → ℝ) :
    (mcBranchNet pt).dims = (nrmNet d).dims := by
  dsimp only [mcBranchNet]; rw [dims_comp, dims_affNet]
  have hhead : (nrmNet d).dims.head (nrmNet d).dims_ne_nil = d :=
    (nrmNet d).chain.head_dims.trans (inDim_nrmNet d)
  simpa [hhead] using List.cons_head_tail (nrmNet d).dims_ne_nil
private lemma length_mcBranchNet {d : ℕ} (pt : Fin d → ℝ) :
    (mcBranchNet pt).length = (nrmNet d).length := length_eq_of_dims_eq (dims_mcBranchNet pt)
private lemma dimAt_mcBranchNet {d : ℕ} (pt : Fin d → ℝ) (k : ℕ) :
    (mcBranchNet pt).dimAt k = (nrmNet d).dimAt k := dimAt_eq_of_dims_eq (dims_mcBranchNet pt) k
private lemma realizeAt_mcBranchNet {d : ℕ} (pt x : Fin d → ℝ) :
    (mcBranchNet pt).realizeAt relu (inDim_mcBranchNet pt) (outDim_mcBranchNet pt) x 0 =
      ‖WithLp.toLp 1 (x - pt)‖ := by
  have hcomp := realizeAt_of_eq_comp (Φ := mcBranchNet pt) _ rfl relu
    (inDim_mcBranchNet pt) (outDim_mcBranchNet pt)
    (inDim_affNet _ _) (outDim_affNet _ _) (inDim_nrmNet d) (outDim_nrmNet d) x
  have haff : (affNet (1 : Matrix (Fin d) (Fin d) ℝ) (-pt)).realizeAt relu
      (inDim_affNet _ _) (outDim_affNet _ _) x = x - pt := by
    change (affNet (1 : Matrix (Fin d) (Fin d) ℝ) (-pt)).realize relu x = x - pt
    rw [realize_affNet, Matrix.one_mulVec, sub_eq_add_neg]
  rw [congrFun hcomp 0, haff, realizeAt_nrmNet]

private def mcPar {N d : ℕ} (pts : Fin N → Fin d → ℝ) : ANN :=
  parallelizeConstInOut (nrmNet d).length d 1 (fun i : Fin N ↦ mcBranchNet (pts i))
    (fun i ↦ length_mcBranchNet (pts i)) (fun i ↦ inDim_mcBranchNet (pts i))
    (fun i ↦ outDim_mcBranchNet (pts i))
private def mcFrontNet {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) : ANN :=
  ((affNet (-L • (1 : Matrix (Fin N) (Fin N) ℝ)) y).comp (mcPar pts)
    ((inDim_affNet _ y).trans
      ((outDim_parallelizeConstInOut _ d 1 _ _ _ _).trans (Nat.mul_one N)).symm)).comp
    (cpyNet N d)
    (by rw [inDim_comp]; dsimp only [mcPar]; rw [inDim_parallelizeConstInOut, outDim_cpyNet])
private lemma inDim_mcFrontNet {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ)
    (y : Fin N → ℝ) : (mcFrontNet L pts y).inDim = d := by
  dsimp only [mcFrontNet]; rw [inDim_comp, inDim_cpyNet]
private lemma outDim_mcFrontNet {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ)
    (y : Fin N → ℝ) : (mcFrontNet L pts y).outDim = N := by
  dsimp only [mcFrontNet]; rw [outDim_comp, outDim_comp, outDim_affNet]
private lemma dims_mcFrontNet {N d : ℕ} (hd : 1 ≤ d) (L : ℝ) (pts : Fin N → Fin d → ℝ)
    (y : Fin N → ℝ) : (mcFrontNet L pts y).dims = [d, 2 * d * N, N] := by
  have hPlen : (mcPar pts).length = 2 :=
    (length_parallelizeConstInOut (nrmNet d).one_le_length d 1 _ _ _ _).trans (length_nrmNet hd)
  have hP1 : (mcPar pts).dimAt 1 = 2 * d * N := by
    have hp := dimAt_parallelizeConstInOut_of_eq (nrmNet d).one_le_length d 1 (2 * d) _
      (fun i ↦ length_mcBranchNet (pts i)) (fun i ↦ inDim_mcBranchNet (pts i))
      (fun i ↦ outDim_mcBranchNet (pts i)) (i := 1)
      (by rw [length_nrmNet hd]; decide) (fun i ↦ by rw [dimAt_mcBranchNet, dimAt_nrmNet_one hd])
    dsimp only [mcPar]; rw [hp, Nat.mul_comm]
  dsimp only [mcFrontNet]; rw [dims_comp, dims_cpyNet, dims_comp, dims_of_length_eq_two hPlen,
    dims_affNet]; dsimp only [mcPar]; rw [inDim_parallelizeConstInOut, outDim_parallelizeConstInOut]
  change [d, (mcPar pts).dimAt 1, N] = _; rw [hP1]
private lemma length_mcFrontNet {N d : ℕ} (hd : 1 ≤ d) (L : ℝ) (pts : Fin N → Fin d → ℝ)
    (y : Fin N → ℝ) : (mcFrontNet L pts y).length = 2 := by
  have h := (mcFrontNet L pts y).length_dims; rw [dims_mcFrontNet hd] at h
  change 3 = (mcFrontNet L pts y).length + 1 at h; omega
private lemma realizeAt_mcFrontNet {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (x : Fin d → ℝ) :
    (mcFrontNet L pts y).realizeAt relu
      (inDim_mcFrontNet L pts y) (outDim_mcFrontNet L pts y) x =
      fun i : Fin N ↦ y i - L * ‖WithLp.toLp 1 (x - pts i)‖ := by
  let hinP : (mcPar pts).inDim = N * d := inDim_parallelizeConstInOut _ d 1 _ _ _ _
  let houtP : (mcPar pts).outDim = N :=
    (outDim_parallelizeConstInOut _ d 1 _ _ _ _).trans (Nat.mul_one N)
  have hc1 := realizeAt_of_eq_comp (Φ := mcFrontNet L pts y) _ rfl relu
    (inDim_mcFrontNet L pts y) (outDim_mcFrontNet L pts y)
    (inDim_cpyNet N d) (outDim_cpyNet N d)
    (by rw [inDim_comp, hinP]) (by rw [outDim_comp, outDim_affNet]) x
  have hc2 := realizeAt_of_eq_comp
    (Φ := (affNet (-L • (1 : Matrix (Fin N) (Fin N) ℝ)) y).comp (mcPar pts)
      ((inDim_affNet _ y).trans houtP.symm)) _ rfl relu
    (by rw [inDim_comp, hinP]) (by rw [outDim_comp, outDim_affNet])
    hinP houtP (inDim_affNet _ y) (outDim_affNet _ y)
    ((cpyNet N d).realizeAt relu (inDim_cpyNet N d) (outDim_cpyNet N d) x)
  rw [hc1, hc2]
  have hcpy : (cpyNet N d).realizeAt relu (inDim_cpyNet N d) (outDim_cpyNet N d) x =
      concatVec (fun _ : Fin N ↦ x) := realize_cpyNet N d relu x
  have hpar : (mcPar pts).realizeAt relu hinP houtP (concatVec (fun _ : Fin N ↦ x)) =
      fun i : Fin N ↦ ‖WithLp.toLp 1 (x - pts i)‖ := by
    ext i; rw [realizeAt_def, castVec_apply]
    have hcin : castVec hinP (concatVec (fun _ : Fin N ↦ x)) = concatVec (fun _ : Fin N ↦ x) := rfl
    have hi : i.cast houtP.symm = finProdFinEquiv (i, (0 : Fin 1)) := by
      apply Fin.ext; simp [finProdFinEquiv_apply_val]
    rw [hcin, hi]; dsimp only [mcPar]
    rw [realize_parallelizeConstInOut (nrmNet d).length d 1 _ _ _ _ relu (fun _ ↦ x),
      concatVec_apply]; exact realizeAt_mcBranchNet (pts i) x
  have haff : (affNet (-L • (1 : Matrix (Fin N) (Fin N) ℝ)) y).realizeAt relu
      (inDim_affNet _ y) (outDim_affNet _ y) (fun i ↦ ‖WithLp.toLp 1 (x - pts i)‖) =
      (-L • (1 : Matrix (Fin N) (Fin N) ℝ)).mulVec (fun i ↦ ‖WithLp.toLp 1 (x - pts i)‖) + y :=
    realize_affNet _ y relu _
  rw [hcpy, hpar, haff, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i; simp [sub_eq_add_neg, add_comm]

/-- Maximum-convolution neural network `\mathsf{MC}_{x,y}^{N,d,L}` for sample points `pts` and
values `y` with slope parameter `L`. -/
def mcNet {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) : ANN :=
  (mxmNet N).comp (mcFrontNet L pts y)
    ((inDim_mxmNet N).trans (outDim_mcFrontNet L pts y).symm)

/-- Explicit four-stage serial composition formula for `mcNet L pts y`. -/
theorem mcNet_def {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) :
    mcNet L pts y = (mxmNet N).comp
      (((affNet (-L • (1 : Matrix (Fin N) (Fin N) ℝ)) y).comp
        (parallelizeConstInOut (nrmNet d).length d 1
          (fun i : Fin N ↦ (nrmNet d).comp (affNet (1 : Matrix (Fin d) (Fin d) ℝ) (-pts i))
            ((inDim_nrmNet d).trans (outDim_affNet _ _).symm))
          (fun _ ↦ by rw [length_comp, length_affNet]; exact Nat.add_sub_cancel _ 1)
          (fun _ ↦ by rw [inDim_comp, inDim_affNet])
          (fun _ ↦ by rw [outDim_comp, outDim_nrmNet]))
        ((inDim_affNet _ y).trans
          ((outDim_parallelizeConstInOut _ d 1 _ _ _ _).trans (Nat.mul_one N)).symm)).comp
        (cpyNet N d) (by rw [inDim_comp, inDim_parallelizeConstInOut, outDim_cpyNet]))
      (by rw [inDim_mxmNet, outDim_comp, outDim_comp, outDim_affNet]) := by rfl

@[simp, grind =] lemma inDim_mcNet {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) :
    (mcNet L pts y).inDim = d := by
  dsimp only [mcNet]; rw [inDim_comp, inDim_mcFrontNet]
@[simp, grind =] lemma outDim_mcNet {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) :
    (mcNet L pts y).outDim = 1 := by
  dsimp only [mcNet]; rw [outDim_comp, outDim_mxmNet]

/-- For `1 ≤ d`, `mcNet L pts y` has `Nat.clog 2 N + 1` hidden layers. -/
@[simp, grind =] theorem hiddenLength_mcNet {N d : ℕ} (hd : 1 ≤ d) (L : ℝ)
    (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) :
    (mcNet L pts y).hiddenLength = Nat.clog 2 N + 1 := by
  dsimp only [mcNet]; rw [hiddenLength_comp, hiddenLength_mxmNet, hiddenLength_def,
    length_mcFrontNet hd]

/-- For `1 ≤ d`, hidden-layer count of `mcNet L pts y` written as `⌈Real.logb 2 (N : ℝ)⌉₊ + 1`. -/
theorem hiddenLength_mcNet_eq_ceil_logb {N d : ℕ} (hd : 1 ≤ d) (L : ℝ)
    (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) :
    (mcNet L pts y).hiddenLength = ⌈Real.logb 2 (N : ℝ)⌉₊ + 1 := by
  rw [hiddenLength_mcNet hd, ← hiddenLength_mxmNet, hiddenLength_mxmNet_eq_ceil_logb]

/-- For `1 ≤ d`, `mcNet L pts y` has depth `Nat.clog 2 N + 2`. -/
@[simp, grind =] theorem length_mcNet {N d : ℕ} (hd : 1 ≤ d) (L : ℝ)
    (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) : (mcNet L pts y).length = Nat.clog 2 N + 2 := by
  dsimp only [mcNet]; rw [length_comp, length_mxmNet, length_mcFrontNet hd]; omega

/-- For `1 ≤ d`, the first hidden-layer width of `mcNet L pts y` is `2 * d * N`. -/
@[simp, grind =] theorem dimAt_mcNet_one {N d : ℕ} (hd : 1 ≤ d) (L : ℝ)
    (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) : (mcNet L pts y).dimAt 1 = 2 * d * N := by
  dsimp only [mcNet]; rw [dimAt_comp_of_lt _ _ _ (by rw [length_mcFrontNet hd]; omega),
    dimAt_def, dims_mcFrontNet hd]; rfl

/-- Width bound `(mcNet L pts y).dimAt i ≤ 3 * ((N + 2^(i - 1) - 1) / 2^(i - 1))` for `2 ≤ i`,
`1 ≤ N`, and `1 ≤ d`. -/
theorem dimAt_mcNet_le {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (L : ℝ)
    (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    (mcNet L pts y).dimAt i ≤ 3 * ((N + 2 ^ (i - 1) - 1) / 2 ^ (i - 1)) := by
  dsimp only [mcNet]; rw [dimAt_comp_of_le _ _ _ (by rw [length_mcFrontNet hd]; exact hi),
    length_mcFrontNet hd, show i + 1 - 2 = i - 1 by omega]; exact dimAt_mxmNet_le hN (i - 1)

/-- Ceiling-notation width bound `((mcNet L pts y).dimAt i : ℝ) ≤ 3 * ⌈N / 2^(i - 1)⌉₊` for
`2 ≤ i`, `1 ≤ N`, and `1 ≤ d`. -/
theorem dimAt_mcNet_le_ceil {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (L : ℝ)
    (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    ((mcNet L pts y).dimAt i : ℝ) ≤ 3 * (⌈(N : ℝ) / (2 : ℝ) ^ (i - 1)⌉₊ : ℝ) := by
  rw [show (2 : ℝ) ^ (i - 1) = ((2 ^ (i - 1) : ℕ) : ℝ) by push_cast; rfl,
    natCeil_div_eq (Nat.one_le_pow (i - 1) 2 (by decide))]
  exact_mod_cast dimAt_mcNet_le hN hd L pts y hi

/-- Continuity of ReLU realization of `mcNet L pts y`. -/
theorem continuous_realize_mcNet {N d : ℕ} (L : ℝ) (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) :
    Continuous ((mcNet L pts y).realize relu) := (mcNet L pts y).continuous_realize continuous_relu

/-- For `1 ≤ N`, `mcNet L pts y` under `relu` realizes `max_i (y i - L * ‖x - pts i‖_1)`. -/
theorem realizeAt_mcNet {N d : ℕ} (hN : 1 ≤ N) (L : ℝ) (pts : Fin N → Fin d → ℝ)
    (y : Fin N → ℝ) (x : Fin d → ℝ) :
    (mcNet L pts y).realizeAt relu (inDim_mcNet L pts y) (outDim_mcNet L pts y) x 0 =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun i : Fin N ↦ y i - L * ‖WithLp.toLp 1 (x - pts i)‖) := by
  have hc := realizeAt_of_eq_comp (Φ := mcNet L pts y) _ rfl relu
    (inDim_mcNet L pts y) (outDim_mcNet L pts y)
    (inDim_mcFrontNet L pts y) (outDim_mcFrontNet L pts y)
    (inDim_mxmNet N) (outDim_mxmNet N) x
  rw [congrFun hc 0, realizeAt_mcFrontNet, realizeAt_mxmNet hN]

/-- Parameter count upper bound for `mcNet L pts y` (`1 ≤ N`, `1 ≤ d`). -/
theorem paramCount_mcNet_le {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (L : ℝ)
    (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) :
    ((mcNet L pts y).paramCount : ℝ) ≤
      ((4 / 3 : ℝ) * (N : ℝ) ^ 2 + 3 * (N : ℝ)) * (1 + (1 / 2 : ℝ) ^ (Nat.clog 2 N + 1)) +
        7 * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 + 3 * (((N + 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) * (N : ℝ)) := by
  have hcomp : (mcNet L pts y).paramCount ≤
      (mxmNet N).paramCount + (mcFrontNet L pts y).paramCount +
        (mxmNet N).dimAt 1 * (mcFrontNet L pts y).dimAt (mcFrontNet L pts y).hiddenLength :=
    paramCount_comp_le (mxmNet N) (mcFrontNet L pts y) _
  have hX1 : (mcFrontNet L pts y).dimAt 1 = 2 * d * N := by rw [dimAt_def, dims_mcFrontNet hd]; rfl
  have hX_param : (mcFrontNet L pts y).paramCount =
      2 * N * d ^ 2 + 2 * N ^ 2 * d + 2 * N * d + N := by
    have h2 : (mcFrontNet L pts y).dimAt 2 = N := by rw [dimAt_def, dims_mcFrontNet hd]; rfl
    have hinX : (mcFrontNet L pts y).inDim = d := inDim_mcFrontNet L pts y
    rw [paramCount_eq_sum_dimAt, length_mcFrontNet hd, Finset.sum_range_succ,
      Finset.sum_range_one, dimAt_zero, hinX, hX1, h2]; ring
  have hcross : (mxmNet N).dimAt 1 * (mcFrontNet L pts y).dimAt (mcFrontNet L pts y).hiddenLength ≤
      3 * ((N + 1) / 2) * (2 * d * N) := by
    rw [hiddenLength_def, length_mcFrontNet hd, hX1]
    exact Nat.mul_le_mul_right (2 * d * N) (by simpa using dimAt_mxmNet_le hN 1)
  have hmain : 3 * ((mxmNet N).paramCount + (2 * N * d ^ 2 + 2 * N ^ 2 * d + 2 * N * d + N)) ≤
      4 * N ^ 2 + 9 * N + 21 * N ^ 2 * d ^ 2 := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · rw [mxmNet_one, paramCount_matrixANN]; nlinarith
    · have hmxm := paramCount_mxmNet_le hN
      rcases eq_or_lt_of_le hd with rfl | hd2; · nlinarith
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
      nlinarith [sq_nonneg (a : ℤ), sq_nonneg (b : ℤ)]
  have hnat : 3 * (mcNet L pts y).paramCount ≤ 4 * N ^ 2 + 9 * N + 21 * N ^ 2 * d ^ 2 +
      9 * ((N + 1) / 2) * (2 * d * N) := by
    rw [hX_param] at hcomp; linarith
  have hreal : (3 : ℝ) * ((mcNet L pts y).paramCount : ℝ) ≤
      4 * (N : ℝ) ^ 2 + 9 * (N : ℝ) + 21 * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 +
      9 * (((N + 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) * (N : ℝ)) := by exact_mod_cast hnat
  linarith [show (0 : ℝ) ≤ ((4 / 3 : ℝ) * (N : ℝ) ^ 2 + 3 * (N : ℝ)) *
      (1 / 2 : ℝ) ^ (Nat.clog 2 N + 1) by positivity]

/-- Ceiling-notation parameter count upper bound for `mcNet L pts y` (`1 ≤ N`, `1 ≤ d`). -/
theorem paramCount_mcNet_le_ceil {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (L : ℝ)
    (pts : Fin N → Fin d → ℝ) (y : Fin N → ℝ) :
    ((mcNet L pts y).paramCount : ℝ) ≤
      ((4 / 3 : ℝ) * (N : ℝ) ^ 2 + 3 * (N : ℝ)) *
        (1 + (1 / 2 : ℝ) ^ (⌈Real.logb 2 (N : ℝ)⌉₊ + 1)) +
        7 * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 +
        3 * (⌈(N : ℝ) / (2 : ℝ)⌉₊ : ℝ) * (2 * (d : ℝ) * (N : ℝ)) := by
  have hlog : ⌈Real.logb 2 (N : ℝ)⌉₊ = Nat.clog 2 N := by
    simpa using Real.natCeil_logb_natCast 2 N
  have hhalf : ⌈(N : ℝ) / (2 : ℝ)⌉₊ = (N + 1) / 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, natCeil_div_eq (by decide : 1 ≤ 2)]; rfl
  rw [hlog, hhalf]
  exact paramCount_mcNet_le hN hd L pts y

/-! ### Convergence of Maximum-Convolution Interpolation -/

private lemma csSup_range_eq_finset_sup' {N : ℕ} (hN : 1 ≤ N) (g : Fin N → ℝ) :
    sSup (Set.range g) = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) g :=
  le_antisymm (csSup_le ⟨g ⟨0, hN⟩, ⟨⟨0, hN⟩, rfl⟩⟩ fun _ ⟨i, h⟩ ↦ h ▸ Finset.le_sup' g (by simp))
    (Finset.sup'_le _ _ fun i _ ↦ le_csSup (Set.finite_range g).bddAbove ⟨i, rfl⟩)
private lemma csInf_range_eq_finset_inf' {N : ℕ} (hN : 1 ≤ N) (g : Fin N → ℝ) :
    sInf (Set.range g) = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) g :=
  le_antisymm (Finset.le_inf' _ _ fun i _ ↦ csInf_le (Set.finite_range g).bddBelow ⟨i, rfl⟩)
    (le_csInf ⟨g ⟨0, hN⟩, ⟨⟨0, hN⟩, rfl⟩⟩ fun _ ⟨i, h⟩ ↦ h ▸ Finset.inf'_le g (by simp))

/-- Bridge identifying the ReLU realization of `mcNet` at sample values `f (pts i)` with the
upper Pasch–Hausdorff envelope `paschHausdorffUpperOn L (Set.range pts) f` on `PiLp 1`. -/
theorem realizeAt_mcNet_eq_paschHausdorffUpperOn {N d : ℕ} (hN : 1 ≤ N) (L : ℝ)
    (pts : Fin N → PiLp 1 (fun _ : Fin d ↦ ℝ)) (f : PiLp 1 (fun _ : Fin d ↦ ℝ) → ℝ)
    (x : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    (mcNet L (fun i ↦ (pts i).ofLp) (fun i ↦ f (pts i))).realizeAt relu
      (inDim_mcNet L _ _) (outDim_mcNet L _ _) x.ofLp 0 =
      paschHausdorffUpperOn L (Set.range pts) f x := by
  rw [realizeAt_mcNet hN, paschHausdorffUpperOn_apply, ← Set.range_comp,
    csSup_range_eq_finset_sup' hN]
  refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
  have hsub : WithLp.toLp 1 (x.ofLp - (pts i).ofLp) = x - pts i := rfl
  rw [hsub, ← dist_eq_norm]; rfl

/-- Exact interpolation of an `L`-Lipschitz function `f` on `E` by `mcNet` at every sample point
`pts i`. -/
theorem realizeAt_mcNet_eq_at_sample {N d : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    {E : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))} (pts : Fin N → PiLp 1 (fun _ : Fin d ↦ ℝ))
    (hpts : ∀ i, pts i ∈ E) (f : PiLp 1 (fun _ : Fin d ↦ ℝ) → ℝ)
    (hLip : ∀ u ∈ E, ∀ v ∈ E, |f u - f v| ≤ L * dist u v) (i : Fin N) :
    (mcNet L (fun j ↦ (pts j).ofLp) (fun j ↦ f (pts j))).realizeAt relu
      (inDim_mcNet L _ _) (outDim_mcNet L _ _) (pts i).ofLp 0 = f (pts i) := by
  rw [realizeAt_mcNet_eq_paschHausdorffUpperOn hN]
  have hCE : Set.range pts ⊆ E := by rintro _ ⟨j, rfl⟩; exact hpts j
  exact paschHausdorffUpperOn_eq_of_mem hL hCE (fun u hu v hv ↦ hLip u hu v (hCE hv)) ⟨i, rfl⟩

/-- Pointwise approximation error bound for `mcNet` on `PiLp 1 (fun _ : Fin d ↦ ℝ)`:
`|(mcNet ...).realizeAt relu _ _ x.ofLp 0 - f x| ≤ 2 * L * min_i dist x (pts i)`. -/
theorem abs_realizeAt_mcNet_sub_le {N d : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    {E : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))} (pts : Fin N → PiLp 1 (fun _ : Fin d ↦ ℝ))
    (hpts : ∀ i, pts i ∈ E) (f : PiLp 1 (fun _ : Fin d ↦ ℝ) → ℝ)
    (hLip : ∀ u ∈ E, ∀ v ∈ E, |f u - f v| ≤ L * dist u v)
    {x : PiLp 1 (fun _ : Fin d ↦ ℝ)} (hx : x ∈ E) :
    |(mcNet L (fun i ↦ (pts i).ofLp) (fun i ↦ f (pts i))).realizeAt relu
        (inDim_mcNet L _ _) (outDim_mcNet L _ _) x.ofLp 0 - f x| ≤
      2 * L * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun i : Fin N ↦ dist x (pts i)) := by
  rw [realizeAt_mcNet_eq_paschHausdorffUpperOn hN]
  have hC : (Set.range pts).Nonempty := ⟨pts ⟨0, hN⟩, ⟨⟨0, hN⟩, rfl⟩⟩
  have hCE : Set.range pts ⊆ E := by rintro _ ⟨i, rfl⟩; exact hpts i
  have hbound := abs_paschHausdorffUpperOn_sub_le hL hC hCE
    (fun u hu v hv ↦ hLip u hu v (hCE hv)) hx
  rwa [← Set.range_comp, csInf_range_eq_finset_inf' hN] at hbound

/-- Coordinate-vector form of `abs_realizeAt_mcNet_sub_le` on `Fin d → ℝ` using `l1NormVec`. -/
theorem abs_realizeAt_mcNet_sub_le_vec {N d : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    {E : Set (Fin d → ℝ)} (pts : Fin N → Fin d → ℝ) (hpts : ∀ i, pts i ∈ E) (f : (Fin d → ℝ) → ℝ)
    (hLip : ∀ u ∈ E, ∀ v ∈ E, |f u - f v| ≤ L * l1NormVec (u - v)) {x : Fin d → ℝ} (hx : x ∈ E) :
    |(mcNet L pts (fun i ↦ f (pts i))).realizeAt relu
        (inDim_mcNet L _ _) (outDim_mcNet L _ _) x 0 - f x| ≤
      2 * L * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun i : Fin N ↦ l1NormVec (x - pts i)) := by
  simpa only [dist_toLp_one] using abs_realizeAt_mcNet_sub_le hN hL (E := {p | p.ofLp ∈ E})
    (fun i ↦ WithLp.toLp 1 (pts i)) hpts (fun p ↦ f p.ofLp)
    (fun u hu v hv ↦ by rw [dist_toLp_one u.ofLp v.ofLp]; exact hLip u.ofLp hu v.ofLp hv)
    (x := WithLp.toLp 1 x) hx

/-- Unrestricted `ℝ≥0∞` supremum approximation bound for `mcNet` over an arbitrary subset
`E : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))`. -/
theorem iSup_ennreal_realizeAt_mcNet_sub_le {N d : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    (E : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))) (pts : Fin N → PiLp 1 (fun _ : Fin d ↦ ℝ))
    (hpts : ∀ i, pts i ∈ E) (f : PiLp 1 (fun _ : Fin d ↦ ℝ) → ℝ)
    (hLip : ∀ u ∈ E, ∀ v ∈ E, |f u - f v| ≤ L * dist u v) :
    (⨆ x ∈ E, ENNReal.ofReal
        |(mcNet L (fun i ↦ (pts i).ofLp) (fun i ↦ f (pts i))).realizeAt relu
          (inDim_mcNet L _ _) (outDim_mcNet L _ _) x.ofLp 0 - f x|) ≤
      ENNReal.ofReal (2 * L) * (⨆ x ∈ E, ENNReal.ofReal
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
          (fun i : Fin N ↦ dist x (pts i)))) := by
  refine iSup₂_le fun x hx ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (abs_realizeAt_mcNet_sub_le hN hL pts hpts f hLip hx)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_biSup (fun y ↦ ENNReal.ofReal
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun i : Fin N ↦ dist y (pts i)))) hx) (by positivity)

/-- Real `sSup` uniform approximation error bound for `mcNet` over any nonempty bounded subset
`E : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))`. -/
theorem sSup_abs_realizeAt_mcNet_sub_le {N d : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    {E : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))} (hE : E.Nonempty) (hbdd : Bornology.IsBounded E)
    (pts : Fin N → PiLp 1 (fun _ : Fin d ↦ ℝ)) (hpts : ∀ i, pts i ∈ E)
    (f : PiLp 1 (fun _ : Fin d ↦ ℝ) → ℝ)
    (hLip : ∀ u ∈ E, ∀ v ∈ E, |f u - f v| ≤ L * dist u v) :
    sSup ((fun x : PiLp 1 (fun _ : Fin d ↦ ℝ) ↦
        |(mcNet L (fun i ↦ (pts i).ofLp) (fun i ↦ f (pts i))).realizeAt relu
          (inDim_mcNet L _ _) (outDim_mcNet L _ _) x.ofLp 0 - f x|) '' E) ≤
      2 * L * sSup ((fun x : PiLp 1 (fun _ : Fin d ↦ ℝ) ↦
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
          (fun i : Fin N ↦ dist x (pts i))) '' E) := by
  have hcoord : ∀ j : Fin d, Bornology.IsBounded (Function.eval j '' (WithLp.ofLp '' E)) :=
    Bornology.forall_isBounded_image_eval_iff.mpr (Bornology.isBounded_induced.mp hbdd)
  choose R hR using fun j : Fin d ↦ (hcoord j).subset_closedBall (0 : ℝ)
  have hg_bdd : BddAbove ((fun x : PiLp 1 (fun _ : Fin d ↦ ℝ) ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun i : Fin N ↦ dist x (pts i))) '' E) := by
    refine ⟨∑ j : Fin d, (R j + |(pts ⟨0, hN⟩).ofLp j|), ?_⟩; rintro _ ⟨x, hx, rfl⟩
    refine (Finset.inf'_le (fun i : Fin N ↦ dist x (pts i)) (Finset.mem_univ ⟨0, hN⟩)).trans ?_
    rw [PiLp.dist_eq_of_L1]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hxj : |x.ofLp j| ≤ R j := by
      simpa [Real.dist_eq] using mem_closedBall.mp (hR j ⟨x.ofLp, ⟨x, hx, rfl⟩, rfl⟩)
    rw [Real.dist_eq]; exact (abs_sub _ _).trans (add_le_add hxj le_rfl)
  refine csSup_le (hE.image _) ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only
  exact (abs_realizeAt_mcNet_sub_le hN hL pts hpts f hLip hx).trans
    (mul_le_mul_of_nonneg_left (le_csSup hg_bdd ⟨x, hx, rfl⟩) (by positivity))

/-- Uniform `N`-point 1D mesh `a + i * ((b - a) / N)` on `[a, b]` represented in `Fin 1 → ℝ`. -/
noncomputable def uniformMesh1D (a b : ℝ) (N : ℕ) (i : Fin N) : Fin 1 → ℝ :=
  fun _ ↦ a + (i.val : ℝ) * ((b - a) / (N : ℝ))
lemma uniformMesh1D_def (a b : ℝ) (N : ℕ) : uniformMesh1D a b N =
    fun (i : Fin N) (_ : Fin 1) ↦ a + (i.val : ℝ) * ((b - a) / (N : ℝ)) := by rfl
@[simp, grind =] lemma uniformMesh1D_apply (a b : ℝ) (N : ℕ) (i : Fin N) (j : Fin 1) :
    uniformMesh1D a b N i j = a + (i.val : ℝ) * ((b - a) / (N : ℝ)) := by rfl

/-- Every point of `uniformMesh1D a b N` lies in `Set.Icc a b` when `a ≤ b`. -/
theorem uniformMesh1D_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (i : Fin N) :
    uniformMesh1D a b N i 0 ∈ Set.Icc a b := by
  simp only [uniformMesh1D_apply, Set.mem_Icc]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hmul : (i.val : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le)
      (div_nonneg (sub_nonneg.mpr hab) hNpos.le)
  rw [mul_div_cancel₀ _ hNpos.ne'] at hmul
  exact ⟨by linarith [show 0 ≤ (i.val : ℝ) * ((b - a) / (N : ℝ)) by positivity], by linarith⟩

private lemma exists_uniformMesh1D_dist_le {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ i : Fin N, |x - uniformMesh1D a b N i 0| ≤ (b - a) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨⟨0, hN⟩, by rw [le_antisymm hx.2 hx.1]; simp⟩
  · set h := (b - a) / (N : ℝ); have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hNpos
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hNpos.ne'; set q := ⌊(x - a) / h⌋₊
    by_cases hq : q < N
    · refine ⟨⟨q, hq⟩, ?_⟩
      have h1 := (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le))
      have h2 := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((x - a) / h))
      rw [uniformMesh1D_apply, abs_le]; exact ⟨by linarith, by linarith⟩
    · refine ⟨⟨N - 1, by omega⟩, ?_⟩
      have hq_ge : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast (not_lt.mp hq)
      have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le)
      have hupper : (x - a) / h ≤ (N : ℝ) := (div_le_iff₀ hh_pos).mpr (by linarith [hx.2, hNh])
      have hxa : x - a = (N : ℝ) * h :=
        (div_eq_iff hh_pos.ne').mp (le_antisymm hupper (hq_ge.trans h1))
      have hcast : (((N - 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by push_cast [hN]; rfl
      rw [show x = b by linarith, uniformMesh1D_apply, hcast,
        show b - (a + ((N : ℝ) - 1) * h) = h by linarith, abs_of_pos hh_pos]

/-- Quantitative `2 * L * ((b - a) / N)` uniform error bound on `[a, b]` for 1D maximum-convolution
interpolation of an `L`-Lipschitz function on `uniformMesh1D a b N`. -/
theorem sSup_abs_evalScalar_mcNet_uniformMesh1D_le {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    {N : ℕ} (hN : 1 ≤ N) (f : ℝ → ℝ)
    (hLip : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |f u - f v| ≤ L * |u - v|) :
    sSup ((fun x : ℝ ↦
        |evalScalar (mcNet L (uniformMesh1D a b N) (fun i ↦ f (uniformMesh1D a b N i 0)))
          relu (inDim_mcNet _ _ _) (outDim_mcNet _ _ _) x - f x|) '' Set.Icc a b) ≤
      2 * L * ((b - a) / (N : ℝ)) := by
  refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [evalScalar_apply]
  have hpt := abs_realizeAt_mcNet_sub_le_vec hN hL (E := {u : Fin 1 → ℝ | u 0 ∈ Set.Icc a b})
    (uniformMesh1D a b N) (fun i ↦ uniformMesh1D_mem_Icc hab i) (fun u ↦ f (u 0))
    (fun u hu v hv ↦ by simpa [l1NormVec] using hLip (u 0) hu (v 0) hv)
    (x := fun _ : Fin 1 ↦ x) hx
  obtain ⟨i₀, hi₀⟩ := exists_uniformMesh1D_dist_le hab hN hx
  have hinf : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun i : Fin N ↦ l1NormVec ((fun _ : Fin 1 ↦ x) - uniformMesh1D a b N i)) ≤
      (b - a) / (N : ℝ) :=
    (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (by simpa [l1NormVec] using hi₀)
  exact hpt.trans (mul_le_mul_of_nonneg_left hinf (by positivity))

/-- Uniform convergence to `0` as `N → ∞` of the supremum error on `[a, b]` of 1D
maximum-convolution neural networks over `uniformMesh1D a b N`. -/
theorem tendsto_sSup_evalScalar_mcNet_uniformMesh1D {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hLip : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |f u - f v| ≤ L * |u - v|) :
    Filter.Tendsto
      (fun N : ℕ ↦ sSup ((fun x : ℝ ↦
        |evalScalar (mcNet L (uniformMesh1D a b N) (fun i ↦ f (uniformMesh1D a b N i 0)))
          relu (inDim_mcNet _ _ _) (outDim_mcNet _ _ _) x - f x|) '' Set.Icc a b))
      Filter.atTop (nhds 0) := by
  have hzero : Filter.Tendsto (fun N : ℕ ↦ 2 * L * ((b - a) / (N : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul (2 * L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Filter.Eventually.of_forall fun _ ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact sSup_abs_evalScalar_mcNet_uniformMesh1D_le hab hL hN f hLip

end Papers.arxiv_2402_01058
