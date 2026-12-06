module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Data.Finsupp.Defs
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Tanh DNN Architecture Invariants, Legendre Basis, and Multiplication Primitives

Formalizes Sections 7.2–7.4 (steps (i)–(ii)) of Ben Adcock, Simone Brugiapaglia, Nick Dexter, and
Sebastian Moraga, *Learning smooth functions in high dimensions: from sparse polynomials to deep
neural networks* (`arXiv:2404.03761v1`), providing all building blocks required by
`Papers.arxiv-2404.03761.TanhEmulation`.

## Main declarations

- **Feedforward DNN invariants and variable restriction (Section 7.2, `\label{Phi_NN_layers}`,
  `\label{T-Theta_def}`)**:
  `dnnWidth`, `dnnDepth`, `tanhLinearReadout`,
  `realizeAt_tanhLinearReadout`, `variableRestriction`,
  `variableRestrictionPrefix`, `variableRestriction_range`,
  `restrictIndex`.
- **Univariate and multivariate Legendre polynomials (`\label{psi-def}`, `\label{Psi-def}`)**:
  `legendre1D`, `legendre1D_zero`, `legendre1D_one`,
  `abs_legendre1D_le`, `legendreMulti`,
  `legendreMulti_zero`, `legendreMulti_single`,
  `abs_legendreMulti_le`.
- **Tanh elementary building blocks (Section 7.4, steps (i)–(ii))**:
  `tanhIdANN`, `exists_tanh_id`, `tanhSquareANN`,
  `exists_tanh_square`, `tanhMulANN`, `exists_tanh_mul`,
  `tanhPadANN`, `exists_tanh_pad`, `exists_tanh_prod`.

## Source correspondence

- `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`,
  Sections 5.1 and 7.2–7.4): `\label{psi-def}`, `\label{Psi-def}`, `\label{Phi_NN_layers}`,
  `\label{T-Theta_def}`, steps (i)–(ii) of `\label{thm:dnn-emulation}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03761

open NeuralNetwork
open scoped BigOperators

/-! ### 1. Feedforward DNN Width, Depth, Linear Readout, and Variable Restriction -/

section ArchitectureInvariants

/-- Maximum hidden-layer width `max {N₁, ..., N_{D+1}}` of a feedforward `ANN` (returning `0` for
purely affine single-layer networks). -/
def dnnWidth (Φ : ANN) : ℕ :=
  Φ.hiddenDim.foldr max 0

lemma dnnWidth_def (Φ : ANN) : dnnWidth Φ = Φ.hiddenDim.foldr max 0 := rfl

/-- Feedforward DNN depth `D = Φ.hiddenLength - 1` matching `Φ(z) = A_{D+1}(σ(⋯ σ(A₀(z))))`. -/
def dnnDepth (Φ : ANN) : ℕ :=
  Φ.hiddenLength - 1

lemma dnnDepth_def (Φ : ANN) : dnnDepth Φ = Φ.hiddenLength - 1 := rfl

private lemma list_foldr_max_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [List.foldr_cons, ih, max_assoc]

private lemma list_foldr_max_le_iff (l : List ℕ) (w : ℕ) :
    l.foldr max 0 ≤ w ↔ ∀ x ∈ l, x ≤ w := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.foldr_cons, max_le_iff, ih]

private lemma mem_hiddenDim_iff (Φ : ANN) (x : ℕ) :
    x ∈ Φ.hiddenDim ↔ ∃ k, 1 ≤ k ∧ k < Φ.length ∧ Φ.dimAt k = x := by
  have hget : ∀ i (hi : i < Φ.hiddenDim.length), Φ.hiddenDim[i] = Φ.dimAt (i + 1) := fun i hi ↦ by
    have hi_hl : i < Φ.length - 1 := by simpa [ANN.length_hiddenDim, ANN.hiddenLength_def] using hi
    have hi_tail : i < Φ.dims.tail.length := by rw [List.length_tail, ANN.length_dims]; omega
    have hi_dims : i + 1 < Φ.dims.length := by rw [ANN.length_dims]; omega
    calc (Φ.hiddenDim)[i] = (Φ.dims.tail.dropLast)[i]'(by
          rw [List.length_dropLast, List.length_tail, ANN.length_dims]; omega) := by
          simp only [ANN.hiddenDim_def]
      _ = (Φ.dims.tail)[i]'hi_tail := List.getElem_dropLast _
      _ = Φ.dims[i + 1]'hi_dims := List.getElem_tail _
      _ = Φ.dimAt (i + 1) := by simp_rw [ANN.dims_eq_ofFn_dimAt]; rw [List.getElem_ofFn]
  rw [List.mem_iff_getElem]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨k, hk1, hk2, heq⟩ ↦ ?_⟩
  · have hi' : i < Φ.length - 1 := by simpa [ANN.length_hiddenDim, ANN.hiddenLength_def] using hi
    exact ⟨i + 1, by omega, by omega, heq ▸ (hget i hi).symm⟩
  · have hk_hl : k - 1 < Φ.hiddenDim.length := by
      rw [ANN.length_hiddenDim, ANN.hiddenLength_def]; omega
    exact ⟨k - 1, hk_hl, by rw [hget (k - 1) hk_hl, Nat.sub_add_cancel hk1, heq]⟩

lemma dnnWidth_le_iff (Φ : ANN) {w : ℕ} :
    dnnWidth Φ ≤ w ↔ ∀ k, 1 ≤ k → k < Φ.length → Φ.dimAt k ≤ w := by
  rw [dnnWidth_def, list_foldr_max_le_iff]
  exact ⟨fun h k hk1 hk2 ↦ h _ ((mem_hiddenDim_iff Φ _).mpr ⟨k, hk1, hk2, rfl⟩),
    fun h x hx ↦ by obtain ⟨k, hk1, hk2, rfl⟩ := (mem_hiddenDim_iff Φ x).mp hx; exact h k hk1 hk2⟩

lemma dimAt_le_dnnWidth (Φ : ANN) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < Φ.length) :
    Φ.dimAt k ≤ dnnWidth Φ := (dnnWidth_le_iff Φ).mp le_rfl k hk1 hk2

@[simp, grind =] lemma dnnWidth_single {m n : ℕ} (L : AffineLayer m n) :
    dnnWidth (ANN.single L) = 0 := by simp [dnnWidth_def]
@[simp, grind =] lemma dnnWidth_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : dnnWidth (ANN.affineANN W B) = 0 := dnnWidth_single ⟨W, B⟩
@[simp, grind =] lemma dnnWidth_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    dnnWidth (ANN.matrixANN W) = 0 := dnnWidth_affineANN W 0
@[simp, grind =] lemma dnnWidth_extensionANN (m n : ℕ) :
    dnnWidth (ANN.extensionANN m n) = 0 := dnnWidth_matrixANN _
@[simp, grind =] lemma dnnWidth_cons_single {m k n : ℕ} (L₁ : AffineLayer m k)
    (L₂ : AffineLayer k n) :
    dnnWidth (ANN.mk m n (ANNChain.cons L₁ (ANNChain.single L₂))) = k := by
  simp [dnnWidth_def, ANN.hiddenDim_mk, ANNChain.hiddenDim_cons, ANNChain.dims_single]
@[simp, grind =] lemma dnnWidth_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    dnnWidth (Φ₁.comp Φ₂ h) = max (dnnWidth Φ₁) (dnnWidth Φ₂) := by
  rw [dnnWidth_def, ANN.hiddenDim_comp, list_foldr_max_append, max_comm]; rfl
@[simp, grind =] lemma dnnWidth_scalarMul (r : ℝ) (Φ : ANN) :
    dnnWidth (ANN.scalarMul r Φ) = dnnWidth Φ := by
  rw [ANN.scalarMul_def, dnnWidth_comp, dnnWidth_matrixANN, Nat.zero_max]

lemma dnnWidth_parallel₂_le (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) :
    dnnWidth (Φ₁.parallel₂ Φ₂ h) ≤ dnnWidth Φ₁ + dnnWidth Φ₂ := by
  rw [dnnWidth_le_iff]; intro k hk1 hk2
  rw [ANN.length_parallel₂] at hk2; rw [ANN.dimAt_parallel₂]
  exact Nat.add_le_add (dimAt_le_dnnWidth Φ₁ hk1 hk2) (dimAt_le_dnnWidth Φ₂ hk1 (h ▸ hk2))

lemma dnnWidth_parallelize_le {n L : ℕ} (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hpos : 1 ≤ L) :
    dnnWidth (ANN.parallelize L Φ) ≤ ∑ k : Fin n, dnnWidth (Φ k) := by
  rw [dnnWidth_le_iff]; intro i hi1 hi2
  rw [ANN.length_parallelize hpos] at hi2; rw [ANN.dimAt_parallelize hpos Φ hi2.le]
  exact Finset.sum_le_sum fun k _ ↦ dimAt_le_dnnWidth (Φ k) hi1 (by rw [hL k]; exact hi2)

lemma dnnWidth_parallelizeConstInOut_le {n L : ℕ} (m p : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = m)
    (hout : ∀ k, (Φ k).outDim = p) (hpos : 1 ≤ L) :
    dnnWidth (ANN.parallelizeConstInOut L m p Φ hL hin hout) ≤ ∑ k : Fin n, dnnWidth (Φ k) := by
  rw [dnnWidth_le_iff]; intro i hi1 hi2
  rw [ANN.length_parallelizeConstInOut hpos] at hi2
  rw [ANN.dimAt_parallelizeConstInOut hpos m p Φ hL hin hout hi2.le]
  exact Finset.sum_le_sum fun k _ ↦ dimAt_le_dnnWidth (Φ k) hi1 (by rw [hL k]; exact hi2)

@[simp, grind =] lemma dnnDepth_single {m n : ℕ} (L : AffineLayer m n) :
    dnnDepth (ANN.single L) = 0 := by simp [dnnDepth_def]
@[simp, grind =] lemma dnnDepth_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : dnnDepth (ANN.affineANN W B) = 0 := dnnDepth_single ⟨W, B⟩
@[simp, grind =] lemma dnnDepth_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    dnnDepth (ANN.matrixANN W) = 0 := dnnDepth_affineANN W 0
@[simp, grind =] lemma dnnDepth_extensionANN (m n : ℕ) :
    dnnDepth (ANN.extensionANN m n) = 0 := dnnDepth_matrixANN _
@[simp, grind =] lemma dnnDepth_scalarMul (r : ℝ) (Φ : ANN) :
    dnnDepth (ANN.scalarMul r Φ) = dnnDepth Φ := by
  rw [dnnDepth_def, ANN.hiddenLength_def, ANN.length_scalarMul]; rfl
lemma dnnDepth_comp_single_left {m n : ℕ} (L : AffineLayer m n) (Φ : ANN)
    (h : (ANN.single L).inDim = Φ.outDim) :
    dnnDepth ((ANN.single L).comp Φ h) = dnnDepth Φ := by simp [dnnDepth_def]
lemma dnnDepth_comp_single_right (Φ : ANN) {m n : ℕ} (L : AffineLayer m n)
    (h : Φ.inDim = (ANN.single L).outDim) :
    dnnDepth (Φ.comp (ANN.single L) h) = dnnDepth Φ := by simp [dnnDepth_def]
lemma dnnDepth_comp_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (Φ : ANN)
    (h : (ANN.matrixANN W).inDim = Φ.outDim) :
    dnnDepth ((ANN.matrixANN W).comp Φ h) = dnnDepth Φ := by
  rw [dnnDepth_def, ANN.hiddenLength_comp,
    show (ANN.matrixANN W).hiddenLength = 0 by simp [ANN.hiddenLength_def], zero_add]; rfl
lemma dnnDepth_comp_extensionANN (Φ : ANN) {m n : ℕ}
    (h : Φ.inDim = (ANN.extensionANN m n).outDim) :
    dnnDepth (Φ.comp (ANN.extensionANN m n) h) = dnnDepth Φ := by
  rw [dnnDepth_def, ANN.hiddenLength_comp,
    show (ANN.extensionANN m n).hiddenLength = 0 by simp [ANN.hiddenLength_def], add_zero]; rfl
lemma dnnDepth_comp_of_two_le (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim)
    (h₁ : 2 ≤ Φ₁.length) (h₂ : 2 ≤ Φ₂.length) :
    dnnDepth (Φ₁.comp Φ₂ h) = dnnDepth Φ₁ + dnnDepth Φ₂ + 1 := by
  simp only [dnnDepth_def, ANN.hiddenLength_def, ANN.length_comp]; omega
@[simp, grind =] lemma dnnDepth_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) :
    dnnDepth (Φ₁.parallel₂ Φ₂ h) = dnnDepth Φ₁ := by simp [dnnDepth_def, ANN.hiddenLength_def]
lemma dnnDepth_parallelize {n L : ℕ} (Φ : Fin n → ANN) (hpos : 1 ≤ L) :
    dnnDepth (ANN.parallelize L Φ) = L - 2 := by
  simp only [dnnDepth_def, ANN.hiddenLength_def, ANN.length_parallelize hpos]; omega
lemma dnnDepth_parallelizeConstInOut {n L : ℕ} (m p : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = m)
    (hout : ∀ k, (Φ k).outDim = p) (hpos : 1 ≤ L) :
    dnnDepth (ANN.parallelizeConstInOut L m p Φ hL hin hout) = L - 2 := by
  simp only [dnnDepth_def, ANN.hiddenLength_def, ANN.length_parallelizeConstInOut hpos]; omega

/-- Transport `realizeAt` across a definitional or propositional equality `Φ = Φ'`. -/
lemma realizeAt_of_eq {Φ Φ' : ANN} (heq : Φ = Φ') (a : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (hin' : Φ'.inDim = m) (hout' : Φ'.outDim = n) (x : Fin m → ℝ) (i : Fin n) :
    Φ.realizeAt a hin hout x i = Φ'.realizeAt a hin' hout' x i := by
  subst heq; rfl

/-- Linear output readout `Z^⊤ Φ` attaching an output weight matrix `Z ∈ ℝ^{N × K}` to a
feedforward network `Φ` with `Φ.outDim = N`, without changing `length`, `hiddenDim`, `dnnWidth`,
or `dnnDepth`. -/
def tanhLinearReadout (Φ : ANN) {N K : ℕ} (hout : Φ.outDim = N)
    (Z : Matrix (Fin N) (Fin K) ℝ) : ANN :=
  (ANN.matrixANN Z.transpose).comp Φ ((ANN.inDim_matrixANN Z.transpose).trans hout.symm)

lemma tanhLinearReadout_def (Φ : ANN) {N K : ℕ} (hout : Φ.outDim = N)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    tanhLinearReadout Φ hout Z =
      (ANN.matrixANN Z.transpose).comp Φ ((ANN.inDim_matrixANN Z.transpose).trans hout.symm) :=
  rfl
@[simp, grind =] lemma inDim_tanhLinearReadout (Φ : ANN) {N K : ℕ} (hout : Φ.outDim = N)
    (Z : Matrix (Fin N) (Fin K) ℝ) : (tanhLinearReadout Φ hout Z).inDim = Φ.inDim := rfl
@[simp, grind =] lemma outDim_tanhLinearReadout (Φ : ANN) {N K : ℕ} (hout : Φ.outDim = N)
    (Z : Matrix (Fin N) (Fin K) ℝ) : (tanhLinearReadout Φ hout Z).outDim = K := rfl
@[simp, grind =] lemma length_tanhLinearReadout (Φ : ANN) {N K : ℕ} (hout : Φ.outDim = N)
    (Z : Matrix (Fin N) (Fin K) ℝ) : (tanhLinearReadout Φ hout Z).length = Φ.length := by
  rw [tanhLinearReadout_def, ANN.length_comp, ANN.length_matrixANN]; omega
@[simp, grind =] lemma dnnWidth_tanhLinearReadout (Φ : ANN) {N K : ℕ} (hout : Φ.outDim = N)
    (Z : Matrix (Fin N) (Fin K) ℝ) : dnnWidth (tanhLinearReadout Φ hout Z) = dnnWidth Φ := by
  rw [tanhLinearReadout_def, dnnWidth_comp, dnnWidth_matrixANN, Nat.zero_max]
@[simp, grind =] lemma dnnDepth_tanhLinearReadout (Φ : ANN) {N K : ℕ} (hout : Φ.outDim = N)
    (Z : Matrix (Fin N) (Fin K) ℝ) : dnnDepth (tanhLinearReadout Φ hout Z) = dnnDepth Φ := by
  rw [tanhLinearReadout_def]; exact dnnDepth_comp_matrixANN _ _ _

/-- Realization of `tanhLinearReadout Φ hout Z` evaluates `(Z^⊤ *ᵥ Φ(x))_k = ∑ j, Z j k * Φ(x)_j`.
-/
theorem realizeAt_tanhLinearReadout (Φ : ANN) {M N K : ℕ} (hin : Φ.inDim = M)
    (hout : Φ.outDim = N) (Z : Matrix (Fin N) (Fin K) ℝ) (a : ℝ → ℝ) (x : Fin M → ℝ)
    (k : Fin K) :
    (tanhLinearReadout Φ hout Z).realizeAt a ((inDim_tanhLinearReadout Φ hout Z).trans hin)
        (outDim_tanhLinearReadout Φ hout Z) x k =
      ∑ j : Fin N, Z j k * Φ.realizeAt a hin hout x j := by
  have h1 : (tanhLinearReadout Φ hout Z).realizeAt a
        ((inDim_tanhLinearReadout Φ hout Z).trans hin) (outDim_tanhLinearReadout Φ hout Z) x k =
      (ANN.matrixANN Z.transpose).realizeAt a (ANN.inDim_matrixANN Z.transpose)
        (ANN.outDim_matrixANN Z.transpose) (Φ.realizeAt a hin hout x) k :=
    congrFun (ANN.realizeAt_comp (ANN.matrixANN Z.transpose) Φ
      ((ANN.inDim_matrixANN Z.transpose).trans hout.symm) a hin hout
      (ANN.inDim_matrixANN Z.transpose) (ANN.outDim_matrixANN Z.transpose) x) k
  have hmat : ∀ v : Fin N → ℝ,
      (ANN.matrixANN Z.transpose).realizeAt a (ANN.inDim_matrixANN Z.transpose)
        (ANN.outDim_matrixANN Z.transpose) v k = ∑ j : Fin N, Z j k * v j := fun v ↦ by
    simp [ANN.realizeAt_apply, Matrix.mulVec, dotProduct]
  rw [h1, hmat]

end ArchitectureInvariants

section VariableRestriction

/-- Variable restriction operator `T_Θ : ℝ^ℕ → ℝ^{|Θ|}` restricting an infinite sequence `y`
to the finite coordinate subset `Θ : Finset ℕ` in ascending index order. -/
def variableRestriction (Θ : Finset ℕ) (y : ℕ → ℝ) : Fin Θ.card → ℝ :=
  fun i ↦ y (Θ.orderEmbOfFin rfl i)

lemma variableRestriction_def (Θ : Finset ℕ) (y : ℕ → ℝ) :
    variableRestriction Θ y = fun i ↦ y (Θ.orderEmbOfFin rfl i) := rfl
@[simp, grind =] lemma variableRestriction_apply (Θ : Finset ℕ) (y : ℕ → ℝ) (i : Fin Θ.card) :
    variableRestriction Θ y i = y (Θ.orderEmbOfFin rfl i) := rfl

/-- Prefix variable restriction operator `T_n : ℝ^ℕ → ℝ^n` keeping the first `n` coordinates. -/
def variableRestrictionPrefix (n : ℕ) (y : ℕ → ℝ) : Fin n → ℝ := fun i ↦ y i

lemma variableRestrictionPrefix_def (n : ℕ) (y : ℕ → ℝ) :
    variableRestrictionPrefix n y = fun (i : Fin n) ↦ y i := rfl
@[simp, grind =] lemma variableRestrictionPrefix_apply (n : ℕ) (y : ℕ → ℝ) (i : Fin n) :
    variableRestrictionPrefix n y i = y i := rfl

lemma variableRestriction_range_apply (n : ℕ) (y : ℕ → ℝ) (i : Fin (Finset.range n).card) :
    variableRestriction (Finset.range n) y i = y i := by
  have hcard := Finset.card_range n
  have huniq := (Finset.orderEmbOfFin_unique hcard (fun j : Fin n ↦ Finset.mem_range.mpr j.isLt)
    (fun _ _ h ↦ h)).symm
  have hi : (Finset.range n).orderEmbOfFin rfl i =
      (Finset.range n).orderEmbOfFin hcard (i.cast hcard) := by
    simp only [Finset.orderEmbOfFin_apply, Fin.getElem_fin, Fin.val_cast]
  have hu := congrFun huniq (i.cast hcard)
  rw [variableRestriction_apply, hi, hu]; rfl

/-- Restriction to `Finset.range n` agrees with `variableRestrictionPrefix n` under `castVec`. -/
theorem variableRestriction_range (n : ℕ) (y : ℕ → ℝ) :
    variableRestriction (Finset.range n) y =
      castVec (Finset.card_range n) (variableRestrictionPrefix n y) := by
  ext i; rw [variableRestriction_range_apply, castVec_apply, variableRestrictionPrefix_apply]; rfl

/-- Inverse cast form identifying `T_{range n}` with `T_n`. -/
theorem castVec_variableRestriction_range (n : ℕ) (y : ℕ → ℝ) :
    castVec (Finset.card_range n).symm (variableRestriction (Finset.range n) y) =
      variableRestrictionPrefix n y := by
  rw [variableRestriction_range, castVec_castVec, castVec_rfl]

/-- The unique index in `Fin Θ.card` corresponding to a coordinate `k ∈ Θ`. -/
noncomputable def restrictIndex (Θ : Finset ℕ) {k : ℕ} (hk : k ∈ Θ) : Fin Θ.card :=
  (Θ.orderIsoOfFin rfl).symm ⟨k, hk⟩

@[simp] lemma orderEmbOfFin_restrictIndex (Θ : Finset ℕ) {k : ℕ} (hk : k ∈ Θ) :
    Θ.orderEmbOfFin rfl (restrictIndex Θ hk) = k := by
  change ((Θ.orderIsoOfFin rfl) ((Θ.orderIsoOfFin rfl).symm ⟨k, hk⟩) : ℕ) = k
  rw [OrderIso.apply_symm_apply]

lemma variableRestriction_restrictIndex (Θ : Finset ℕ) (y : ℕ → ℝ) {k : ℕ}
    (hk : k ∈ Θ) : variableRestriction Θ y (restrictIndex Θ hk) = y k := by
  rw [variableRestriction_apply, orderEmbOfFin_restrictIndex]

end VariableRestriction

/-! ### 2. Univariate and Multivariate Legendre Polynomials -/

section LegendreBasis

/-- Univariate `L²([-1, 1])`-orthonormal Legendre polynomial `ψ_k(x) = √(2k + 1) P_k(x)`
(normalized against the uniform probability measure `dx / 2` on `[-1, 1]`). -/
noncomputable def legendre1D (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * (k : ℝ) + 1) * Polynomial.aeval x (PaperLib.Polynomial.legendre k)

lemma legendre1D_def (k : ℕ) (x : ℝ) :
    legendre1D k x =
      Real.sqrt (2 * (k : ℝ) + 1) * Polynomial.aeval x (PaperLib.Polynomial.legendre k) :=
  rfl

lemma legendre1D_eq_sqrt_mul_eval_map (k : ℕ) (x : ℝ) :
    legendre1D k x =
      Real.sqrt (2 * (k : ℝ) + 1) *
        ((PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval x := by
  rw [legendre1D_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

@[simp, grind =] theorem legendre1D_zero (x : ℝ) : legendre1D 0 x = 1 := by
  simp [legendre1D_def]

theorem legendre1D_one (x : ℝ) : legendre1D 1 x = Real.sqrt 3 * x := by
  rw [legendre1D_def, PaperLib.Polynomial.legendre_one, Polynomial.aeval_X]; norm_num

/-- Multivariate tensor-product Legendre polynomial `Ψ_ν(y) = ∏_{i ∈ supp(ν)} ψ_{ν_i}(y_i)`. -/
noncomputable def legendreMulti (ν : ℕ →₀ ℕ) (y : ℕ → ℝ) : ℝ :=
  ∏ i ∈ ν.support, legendre1D (ν i) (y i)

lemma legendreMulti_def (ν : ℕ →₀ ℕ) (y : ℕ → ℝ) :
    legendreMulti ν y = ∏ i ∈ ν.support, legendre1D (ν i) (y i) := rfl

@[simp, grind =] theorem legendreMulti_zero (y : ℕ → ℝ) : legendreMulti 0 y = 1 := by
  simp [legendreMulti_def]

@[simp, grind =] theorem legendreMulti_single (i k : ℕ) (y : ℕ → ℝ) :
    legendreMulti (Finsupp.single i k) y = legendre1D k (y i) := by
  by_cases hk : k = 0
  · subst hk; simp [legendreMulti_def]
  · simp [legendreMulti_def, Finsupp.support_single, hk]

theorem legendreMulti_eq_prod_of_subset {ν : ℕ →₀ ℕ} {Θ : Finset ℕ} (hsub : ν.support ⊆ Θ)
    (y : ℕ → ℝ) :
    legendreMulti ν y = ∏ i ∈ Θ, legendre1D (ν i) (y i) := by
  rw [legendreMulti_def, ← Finset.prod_subset hsub (fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, legendre1D_zero])]

/-- Classical uniform bound `|P_k(x)| ≤ 1` for `x ∈ [-1, 1]`, proved via monotonicity of the
Sturm–Liouville energy `(1 - x²) P_k'(x)² + k(k + 1) P_k(x)²`. -/
theorem abs_aeval_legendre_le_one (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Polynomial.aeval x (PaperLib.Polynomial.legendre k)| ≤ 1 := by
  suffices hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |Polynomial.aeval s (PaperLib.Polynomial.legendre k)| ≤ 1 by
    rcases le_total 0 x with hx0 | hx0
    · exact hnn x ⟨hx0, hx.2⟩
    · have hneg := hnn (-x) ⟨by linarith, by linarith [hx.1]⟩
      rwa [PaperLib.Polynomial.aeval_neg_legendre, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul] at hneg
  · intro s hs
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    let P : Polynomial ℝ := (PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)
    let P' : Polynomial ℝ := Polynomial.derivative P
    let E : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * (P'.eval t) ^ 2 + (k : ℝ) * (k + 1) * (P.eval t) ^ 2
    have hode_all : (1 - Polynomial.X ^ 2) * Polynomial.derivative P' -
        Polynomial.C (2 : ℝ) * Polynomial.X * P' +
        Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * P = 0 := by
      have hq := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (PaperLib.Polynomial.legendre_ode k)
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        ← Polynomial.derivative_map, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_pow, Polynomial.map_X, ← Polynomial.derivative_map,
        Polynomial.map_zero] at hq
      simp only [map_mul, map_add, map_natCast, map_one, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_sq,
        zero_sub, neg_mul] at hq
      simpa only [P, P', Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1,
        Polynomial.C_eq_natCast] using by linear_combination hq
    have hderiv (t : ℝ) : HasDerivAt E (2 * t * (P'.eval t) ^ 2) t := by
      refine (((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv
        (show (0 : ℝ) - 2 * t ^ (2 - 1) = -2 * t by ring)).mul ((P'.hasDerivAt t).pow 2)).add
        (((P.hasDerivAt t).pow 2).const_mul ((k : ℝ) * (k + 1)))).congr_deriv ?_
      have hode := congrArg (Polynomial.eval t) hode_all
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply] at hode ⊢
      linear_combination 2 * P'.eval t * hode
    have hEs : E s ≤ E 1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hderiv t).deriv, interior_Icc] at *; have := ht.1; positivity)
      hs ⟨zero_le_one, le_rfl⟩ hs.2
    have hP1 : P.eval 1 = 1 := by
      simp only [P, Polynomial.eval_map, ← Polynomial.aeval_def,
        PaperLib.Polynomial.aeval_one_legendre]
    have hE1 : E 1 = (k : ℝ) * (k + 1) := by dsimp [E]; rw [hP1]; ring
    have hterm : 0 ≤ (1 - s ^ 2) * (P'.eval s) ^ 2 :=
      mul_nonneg (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
    have hk_pos : (0 : ℝ) < (k : ℝ) * (k + 1) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by positivity)
    have hPs : Polynomial.aeval s (PaperLib.Polynomial.legendre k) = P.eval s := by
      simp only [P, Polynomial.eval_map, ← Polynomial.aeval_def]
    rw [hPs]
    exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; nlinarith [hEs, hE1, hterm, hk_pos])

/-- Pointwise bound `|ψ_k(x)| ≤ √(2k + 1)` on `[-1, 1]`. -/
theorem abs_legendre1D_le (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |legendre1D k x| ≤ Real.sqrt (2 * (k : ℝ) + 1) := by
  rw [legendre1D_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (abs_aeval_legendre_le_one k hx)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- Pointwise bound `|Ψ_ν(y)| ≤ ∏_{i ∈ supp(ν)} √(2 ν_i + 1)` on `[-1, 1]^ℕ`. -/
theorem abs_legendreMulti_le (ν : ℕ →₀ ℕ) {y : ℕ → ℝ} (hy : ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) :
    |legendreMulti ν y| ≤ ∏ i ∈ ν.support, Real.sqrt (2 * (ν i : ℝ) + 1) := by
  calc |legendreMulti ν y| = ∏ i ∈ ν.support, |legendre1D (ν i) (y i)| := by
        rw [legendreMulti_def, Finset.abs_prod]
    _ ≤ ∏ i ∈ ν.support, Real.sqrt (2 * (ν i : ℝ) + 1) := by
        gcongr; exact abs_legendre1D_le (ν _) (hy _)

end LegendreBasis

/-! ### 3. Tanh Calculus Bounds and Emulation Primitives (Section 7.4, steps (i)–(ii)) -/

section TanhEmulationPrimitives

/-- Cubic error bound `|tanh u - u| ≤ |u| ^ 3` for every `u : ℝ`. -/
theorem abs_tanh_sub_self_le (u : ℝ) : |Real.tanh u - u| ≤ |u| ^ 3 := by
  suffices hnn : ∀ v : ℝ, 0 ≤ v → |Real.tanh v - v| ≤ v ^ 3 by
    rcases le_total 0 u with hu | hu
    · simpa [abs_of_nonneg hu] using hnn u hu
    · have hv := hnn (-u) (neg_nonneg.mpr hu)
      rw [Real.tanh_neg, show -Real.tanh u - -u = -(Real.tanh u - u) by ring, abs_neg] at hv
      rwa [abs_of_nonpos hu]
  intro v hv
  let g : ℝ → ℝ := fun t ↦ Real.tanh t - t
  have hg_deriv (t : ℝ) : HasDerivAt g (-(Real.tanh t ^ 2)) t :=
    ((Real.hasDerivAt_tanh_one_sub_sq t).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0 : ℝ) v)
    (f := g) (f' := fun t ↦ -(Real.tanh t ^ 2)) (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
      have h2 := pow_le_pow_left₀ (abs_nonneg _)
        ((Real.abs_tanh_le_abs t).trans_eq (abs_of_nonneg ht.1)) 2
      rw [sq_abs] at h2; exact h2.trans (pow_le_pow_left₀ ht.1 ht.2 2))
    (convex_Icc 0 v) ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hv] at hmv
  exact hmv.trans_eq (by ring)

/-- Chain for the 1-hidden-layer, width-1 tanh identity network `x ↦ tanh (h * x) / h`. -/
noncomputable def tanhIdChain (M ε : ℝ) : ANNChain 1 1 :=
  let h : ℝ := Real.sqrt (ε / M ^ 3)
  ANNChain.cons ⟨Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ h, 0⟩
    (ANNChain.single ⟨Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ h⁻¹, 0⟩)

/-- One-hidden-layer, width-1 tanh network approximating `x ↦ x` on `[-M, M]` to within `ε`. -/
noncomputable def tanhIdANN (M ε : ℝ) : ANN := ANN.mk 1 1 (tanhIdChain M ε)

@[simp, grind =] lemma inDim_tanhIdANN (M ε : ℝ) : (tanhIdANN M ε).inDim = 1 := rfl
@[simp, grind =] lemma outDim_tanhIdANN (M ε : ℝ) : (tanhIdANN M ε).outDim = 1 := rfl
@[simp, grind =] lemma length_tanhIdChain (M ε : ℝ) : (tanhIdChain M ε).length = 2 := rfl
@[simp, grind =] lemma length_tanhIdANN (M ε : ℝ) : (tanhIdANN M ε).length = 2 := rfl
@[simp, grind =] lemma dnnWidth_tanhIdANN (M ε : ℝ) : dnnWidth (tanhIdANN M ε) = 1 :=
  dnnWidth_cons_single _ _
@[simp, grind =] lemma dnnDepth_tanhIdANN (M ε : ℝ) : dnnDepth (tanhIdANN M ε) = 0 := by
  rw [dnnDepth_def, ANN.hiddenLength_def, length_tanhIdANN]

private lemma realize_tanhIdChain (M ε : ℝ) (x : Fin 1 → ℝ) :
    (tanhIdChain M ε).realize Real.tanh x 0 =
      (Real.sqrt (ε / M ^ 3))⁻¹ * Real.tanh (Real.sqrt (ε / M ^ 3) * x 0) := by
  simp [tanhIdChain, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def,
    Matrix.mulVec, dotProduct]

/-- Non-expansiveness of `tanhIdANN`: `|(tanhIdANN M ε).realizeAt Real.tanh _ _ x 0| ≤ |x 0|`
for ALL `x`, whenever `0 < M` and `0 < ε`. -/
theorem abs_realizeAt_tanhIdANN_le {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (x : Fin 1 → ℝ) :
    |(tanhIdANN M ε).realizeAt Real.tanh (inDim_tanhIdANN M ε) (outDim_tanhIdANN M ε) x 0| ≤
      |x 0| := by
  have hh : 0 < Real.sqrt (ε / M ^ 3) := Real.sqrt_pos.mpr (by positivity)
  change |(tanhIdChain M ε).realize Real.tanh x 0| ≤ |x 0|
  rw [realize_tanhIdChain, abs_mul, abs_of_nonneg (inv_nonneg.mpr hh.le)]
  calc (Real.sqrt (ε / M ^ 3))⁻¹ * |Real.tanh (Real.sqrt (ε / M ^ 3) * x 0)|
      ≤ (Real.sqrt (ε / M ^ 3))⁻¹ * |Real.sqrt (ε / M ^ 3) * x 0| :=
        mul_le_mul_of_nonneg_left (Real.abs_tanh_le_abs _) (inv_nonneg.mpr hh.le)
    _ = |x 0| := by rw [abs_mul, abs_of_pos hh]; field_simp [hh.ne']

/-- Uniform approximation error of `tanhIdANN M ε` on `[-M, M]`. -/
theorem abs_realizeAt_tanhIdANN_sub_le {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) {x : Fin 1 → ℝ}
    (hx : |x 0| ≤ M) :
    |(tanhIdANN M ε).realizeAt Real.tanh (inDim_tanhIdANN M ε) (outDim_tanhIdANN M ε) x 0 -
      x 0| ≤ ε := by
  set h : ℝ := Real.sqrt (ε / M ^ 3)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hh_sq : h ^ 2 = ε / M ^ 3 := Real.sq_sqrt (by positivity)
  change |(tanhIdChain M ε).realize Real.tanh x 0 - x 0| ≤ ε
  rw [realize_tanhIdChain, show h⁻¹ * Real.tanh (h * x 0) - x 0 =
      h⁻¹ * (Real.tanh (h * x 0) - h * x 0) by field_simp [hh_pos.ne'],
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hh_pos.le)]
  calc h⁻¹ * |Real.tanh (h * x 0) - h * x 0| ≤ h⁻¹ * |h * x 0| ^ 3 :=
        mul_le_mul_of_nonneg_left (abs_tanh_sub_self_le _) (inv_nonneg.mpr hh_pos.le)
    _ = h ^ 2 * |x 0| ^ 3 := by rw [abs_mul, abs_of_pos hh_pos, mul_pow]; field_simp [hh_pos.ne']
    _ ≤ h ^ 2 * M ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 3) (sq_nonneg h)
    _ = ε := by rw [hh_sq]; field_simp [hM.ne']

/-- Tanh identity emulation (`\label{thm:dnn-emulation}` ingredient): 1-hidden-layer width-1 tanh
network approximating `x ↦ x` on `[-M, M]` to within `ε`. -/
theorem exists_tanh_id {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ dnnWidth Φ = 1 ∧ dnnDepth Φ = 0 ∧
      ∀ x : Fin 1 → ℝ, |x 0| ≤ M → |Φ.realizeAt Real.tanh hin hout x 0 - x 0| ≤ ε :=
  ⟨tanhIdANN M ε, rfl, rfl, rfl, dnnWidth_tanhIdANN M ε, dnnDepth_tanhIdANN M ε,
    fun _ hx ↦ abs_realizeAt_tanhIdANN_sub_le (by linarith) hε hx⟩

private noncomputable def tanhSecondDeriv (s : ℝ) : ℝ := -2 * Real.tanh s * (1 - Real.tanh s ^ 2)

private lemma tanhSecondDeriv_one_ne_zero : tanhSecondDeriv 1 ≠ 0 := by
  have h0 : 0 < Real.tanh 1 := by simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
  have h1 : Real.tanh 1 < 1 := Real.tanh_lt_one 1
  exact (by dsimp [tanhSecondDeriv]; nlinarith : tanhSecondDeriv 1 < 0).ne

private lemma hasDerivAt_tanh_prime (s : ℝ) :
    HasDerivAt (fun t ↦ 1 - Real.tanh t ^ 2) (tanhSecondDeriv s) s :=
  ((hasDerivAt_const s (1 : ℝ)).fun_sub ((Real.hasDerivAt_tanh_one_sub_sq s).pow 2)).congr_deriv
    (by dsimp [tanhSecondDeriv]; ring)

private lemma hasDerivAt_tanhSecondDeriv (s : ℝ) :
    HasDerivAt tanhSecondDeriv (-2 * (1 - 3 * Real.tanh s ^ 2) * (1 - Real.tanh s ^ 2)) s := by
  have ht := Real.hasDerivAt_tanh_one_sub_sq s
  rw [show tanhSecondDeriv = fun t ↦ -2 * Real.tanh t + 2 * Real.tanh t ^ 3 by
    ext t; dsimp [tanhSecondDeriv]; ring]
  exact ((ht.const_mul (-2 : ℝ)).fun_add ((ht.pow 3).const_mul (2 : ℝ))).congr_deriv (by ring)

private lemma abs_le_of_mem_Icc_min_max_zero {s u : ℝ} (hs : s ∈ Set.Icc (min 0 u) (max 0 u)) :
    |s| ≤ |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (by simpa [hu] using hs.1), abs_of_nonneg hu]; simpa [hu] using hs.2
  · have hsb : s ≤ 0 := by simpa [hu] using hs.2
    rw [abs_of_nonpos hsb, abs_of_nonpos hu]; linarith [show u ≤ s by simpa [hu] using hs.1]

private lemma abs_tanhSecondDeriv_sub_le (s₀ t : ℝ) :
    |tanhSecondDeriv (s₀ + t) - tanhSecondDeriv s₀| ≤ 8 * |t| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (min s₀ (s₀ + t)) (max s₀ (s₀ + t))) (f := tanhSecondDeriv)
    (f' := fun u ↦ -2 * (1 - 3 * Real.tanh u ^ 2) * (1 - Real.tanh u ^ 2))
    (fun u _ ↦ (hasDerivAt_tanhSecondDeriv u).hasDerivWithinAt)
    (fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : Real.tanh u ^ 2 ≤ 1 := by
        have hlo := Real.neg_one_lt_tanh u; have hhi := Real.tanh_lt_one u
        nlinarith [sq_nonneg (Real.tanh u)]
      have h0 : 0 ≤ Real.tanh u ^ 2 := sq_nonneg _
      calc |-2| * |1 - 3 * Real.tanh u ^ 2| * |1 - Real.tanh u ^ 2| ≤ 2 * 4 * 1 := by
            gcongr
            · norm_num
            · exact abs_le.mpr ⟨by linarith, by linarith⟩
            · exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = 8 := by norm_num)
    (convex_Icc _ _) (⟨min_le_left _ _, le_max_left _ _⟩) (⟨min_le_right _ _, le_max_right _ _⟩)
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hmv

private lemma abs_finiteDiff_sq_sub_le (t : ℝ) :
    |Real.tanh (1 + t) + Real.tanh (1 - t) - 2 * Real.tanh 1 - tanhSecondDeriv 1 * t ^ 2| ≤
      16 * |t| ^ 3 := by
  let f : ℝ → ℝ := fun u ↦
    Real.tanh (1 + u) + Real.tanh (1 - u) - 2 * Real.tanh 1 - tanhSecondDeriv 1 * u ^ 2
  let f' : ℝ → ℝ := fun u ↦
    (1 - Real.tanh (1 + u) ^ 2) - (1 - Real.tanh (1 - u) ^ 2) - 2 * tanhSecondDeriv 1 * u
  let f'' : ℝ → ℝ := fun u ↦
    tanhSecondDeriv (1 + u) + tanhSecondDeriv (1 - u) - 2 * tanhSecondDeriv 1
  have hadd_d (u : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
  have hsub_d (u : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have hf_deriv (u : ℝ) : HasDerivAt f (f' u) u := by
    have h1 : HasDerivAt (fun s ↦ Real.tanh (1 + s)) (1 - Real.tanh (1 + u) ^ 2) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_tanh_one_sub_sq (1 + u)).comp u (hadd_d u)
    have h2 : HasDerivAt (fun s ↦ Real.tanh (1 - s)) (-(1 - Real.tanh (1 - u) ^ 2)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_tanh_one_sub_sq (1 - u)).comp u (hsub_d u)
    exact (((h1.fun_add h2).fun_sub (hasDerivAt_const u _)).fun_sub
      ((hasDerivAt_pow 2 u).const_mul (tanhSecondDeriv 1))).congr_deriv (by dsimp [f']; ring)
  have hf'_deriv (u : ℝ) : HasDerivAt f' (f'' u) u := by
    have h1 : HasDerivAt (fun s ↦ 1 - Real.tanh (1 + s) ^ 2) (tanhSecondDeriv (1 + u)) u := by
      simpa [Function.comp_def] using (hasDerivAt_tanh_prime (1 + u)).comp u (hadd_d u)
    have h2 : HasDerivAt (fun s ↦ 1 - Real.tanh (1 - s) ^ 2) (-tanhSecondDeriv (1 - u)) u := by
      simpa [Function.comp_def] using (hasDerivAt_tanh_prime (1 - u)).comp u (hsub_d u)
    have h3 := (hasDerivAt_id u).const_mul (2 * tanhSecondDeriv 1)
    exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by dsimp [f'']; ring)
  have hf''_bd (u : ℝ) : |f'' u| ≤ 16 * |u| := by
    rw [show f'' u = (tanhSecondDeriv (1 + u) - tanhSecondDeriv 1) +
        (tanhSecondDeriv (1 + (-u)) - tanhSecondDeriv 1) by dsimp [f'']; ring_nf]
    calc |(tanhSecondDeriv (1 + u) - tanhSecondDeriv 1) +
            (tanhSecondDeriv (1 + (-u)) - tanhSecondDeriv 1)|
        ≤ 8 * |u| + 8 * |-u| := (abs_add_le _ _).trans
            (add_le_add (abs_tanhSecondDeriv_sub_le 1 u) (abs_tanhSecondDeriv_sub_le 1 (-u)))
      _ = 16 * |u| := by rw [abs_neg]; ring
  have hf'_bd (u : ℝ) : |f' u| ≤ 16 * |u| ^ 2 := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc (min 0 u) (max 0 u)) (f := f') (f' := f'')
      (fun s _ ↦ (hf'_deriv s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hf''_bd s).trans (mul_le_mul_of_nonneg_left
          (abs_le_of_mem_Icc_min_max_zero hs) (by norm_num)))
      (convex_Icc _ _) (⟨min_le_left _ _, le_max_left _ _⟩) (⟨min_le_right _ _, le_max_right _ _⟩)
    rw [show f' 0 = 0 by simp [f'], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    exact hmv.trans_eq (by ring)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (min 0 t) (max 0 t)) (f := f) (f' := f')
    (fun s _ ↦ (hf_deriv s).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact (hf'_bd s).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_mem_Icc_min_max_zero hs) 2) (by norm_num)))
    (convex_Icc _ _) (⟨min_le_left _ _, le_max_left _ _⟩) (⟨min_le_right _ _, le_max_right _ _⟩)
  rw [show f 0 = 0 by simp [f]; ring, sub_zero, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs] at hmv
  exact hmv.trans_eq (by ring)

/-- Chain for the 1-hidden-layer, width-2 tanh squaring network. -/
noncomputable def tanhSquareChain (M ε : ℝ) : ANNChain 1 1 :=
  let c₂ : ℝ := -2 * Real.tanh 1 * (1 - Real.tanh 1 ^ 2)
  let h : ℝ := ε * |c₂| / (16 * M ^ 3)
  let w : ℝ := (c₂ * h ^ 2)⁻¹
  ANNChain.cons ⟨Matrix.of fun i (_ : Fin 1) ↦ if i = (0 : Fin 2) then h else -h, fun _ ↦ 1⟩
    (ANNChain.single ⟨Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ w, fun _ ↦ -2 * Real.tanh 1 * w⟩)

/-- One-hidden-layer, width-2 tanh network approximating `x ↦ x^2` on `[-M, M]` to within `ε`. -/
noncomputable def tanhSquareANN (M ε : ℝ) : ANN := ANN.mk 1 1 (tanhSquareChain M ε)

@[simp, grind =] lemma inDim_tanhSquareANN (M ε : ℝ) : (tanhSquareANN M ε).inDim = 1 := rfl
@[simp, grind =] lemma outDim_tanhSquareANN (M ε : ℝ) : (tanhSquareANN M ε).outDim = 1 := rfl
@[simp, grind =] lemma length_tanhSquareANN (M ε : ℝ) : (tanhSquareANN M ε).length = 2 := rfl
@[simp, grind =] lemma dnnWidth_tanhSquareANN (M ε : ℝ) : dnnWidth (tanhSquareANN M ε) = 2 :=
  dnnWidth_cons_single _ _
@[simp, grind =] lemma dnnDepth_tanhSquareANN (M ε : ℝ) : dnnDepth (tanhSquareANN M ε) = 0 := by
  rw [dnnDepth_def, ANN.hiddenLength_def, length_tanhSquareANN]

private lemma realize_tanhSquareChain (M ε : ℝ) (x : Fin 1 → ℝ) :
    let c₂ : ℝ := tanhSecondDeriv 1
    let h : ℝ := ε * |c₂| / (16 * M ^ 3)
    (tanhSquareChain M ε).realize Real.tanh x 0 =
      (Real.tanh (1 + h * x 0) + Real.tanh (1 - h * x 0) - 2 * Real.tanh 1) / (c₂ * h ^ 2) := by
  dsimp [tanhSecondDeriv]
  simp only [tanhSquareChain, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Matrix.of_apply, Pi.add_apply, multidimAct_apply, Fin.isValue, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff, neg_mul]
  rw [add_comm (_ * x 0) 1, add_comm (-(_ * x 0)) 1, ← sub_eq_add_neg 1]
  ring

/-- Uniform approximation error of `tanhSquareANN M ε` on `[-M, M]`. -/
theorem abs_realizeAt_tanhSquareANN_sub_le {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) {x : Fin 1 → ℝ}
    (hx : |x 0| ≤ M) :
    |(tanhSquareANN M ε).realizeAt Real.tanh (inDim_tanhSquareANN M ε) (outDim_tanhSquareANN M ε)
      x 0 - (x 0) ^ 2| ≤ ε := by
  set c₂ : ℝ := tanhSecondDeriv 1
  have hc₂ : c₂ ≠ 0 := tanhSecondDeriv_one_ne_zero
  have hc₂_pos : 0 < |c₂| := abs_pos.mpr hc₂
  set h : ℝ := ε * |c₂| / (16 * M ^ 3)
  have hh_pos : 0 < h := by positivity
  change |(tanhSquareChain M ε).realize Real.tanh x 0 - (x 0) ^ 2| ≤ ε
  rw [realize_tanhSquareChain]
  have hden : c₂ * h ^ 2 ≠ 0 := mul_ne_zero hc₂ (pow_ne_zero 2 hh_pos.ne')
  have hdiff : (Real.tanh (1 + h * x 0) + Real.tanh (1 - h * x 0) - 2 * Real.tanh 1) /
        (c₂ * h ^ 2) - (x 0) ^ 2 =
      (Real.tanh (1 + h * x 0) + Real.tanh (1 - h * x 0) - 2 * Real.tanh 1 -
        c₂ * (h * x 0) ^ 2) / (c₂ * h ^ 2) := by field_simp [hden]
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h)]
  have hnum := abs_finiteDiff_sq_sub_le (h * x 0)
  rw [abs_mul, abs_of_pos hh_pos, mul_pow] at hnum
  have hnum' : |Real.tanh (1 + h * x 0) + Real.tanh (1 - h * x 0) - 2 * Real.tanh 1 -
      c₂ * (h * x 0) ^ 2| ≤ 16 * (h ^ 3 * |x 0| ^ 3) := by simpa [c₂, mul_pow] using hnum
  calc _ ≤ (16 * (h ^ 3 * |x 0| ^ 3)) / (|c₂| * h ^ 2) :=
        div_le_div_of_nonneg_right hnum' (by positivity)
    _ = 16 * |x 0| ^ 3 * h / |c₂| := by field_simp [hh_pos.ne', hc₂_pos.ne']
    _ ≤ 16 * M ^ 3 * h / |c₂| := by gcongr
    _ = ε := by dsimp [h]; field_simp [hM.ne', hc₂_pos.ne']

/-- Tanh squaring emulation (`\label{thm:dnn-emulation}` ingredient): 1-hidden-layer width-2 tanh
network approximating `x ↦ x^2` on `[-M, M]` to within `ε`. -/
theorem exists_tanh_square {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ dnnWidth Φ = 2 ∧ dnnDepth Φ = 0 ∧
      ∀ x : Fin 1 → ℝ, |x 0| ≤ M → |Φ.realizeAt Real.tanh hin hout x 0 - (x 0) ^ 2| ≤ ε :=
  ⟨tanhSquareANN M ε, rfl, rfl, rfl, dnnWidth_tanhSquareANN M ε, dnnDepth_tanhSquareANN M ε,
    fun _ hx ↦ abs_realizeAt_tanhSquareANN_sub_le (by linarith) hε hx⟩

private lemma dnnWidth_mk_single {m n : ℕ} (L : AffineLayer m n) :
    dnnWidth (ANN.mk m n (ANNChain.single L)) = 0 := dnnWidth_single L

private lemma dnnWidth_mk_comp {m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k) :
    dnnWidth (ANN.mk m n (c₁.comp c₂)) =
      max (dnnWidth (ANN.mk k n c₁)) (dnnWidth (ANN.mk m k c₂)) :=
  dnnWidth_comp (ANN.mk k n c₁) (ANN.mk m k c₂) rfl

/-- Chain for the 1-hidden-layer, width-4 tanh multiplication network. -/
noncomputable def tanhMulChain (M ε : ℝ) : ANNChain 2 1 :=
  let sq := tanhSquareChain (2 * M) (2 * ε)
  let par := sq.parallel₂ sq rfl
  let pre := ANNChain.single ⟨Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
    if i = 0 then (1 : ℝ) else if j = 0 then 1 else -1, 0⟩
  let post := ANNChain.single ⟨Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
    if j = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ), 0⟩
  (post.comp par).comp pre

/-- One-hidden-layer, width-4 tanh multiplication network approximating `(x, y) ↦ x * y` on
`[-M, M]^2` to within `ε` via polarization `x * y = ((x + y)^2 - (x - y)^2) / 4`. -/
noncomputable def tanhMulANN (M ε : ℝ) : ANN := ANN.mk 2 1 (tanhMulChain M ε)

@[simp, grind =] lemma inDim_tanhMulANN (M ε : ℝ) : (tanhMulANN M ε).inDim = 2 := rfl
@[simp, grind =] lemma outDim_tanhMulANN (M ε : ℝ) : (tanhMulANN M ε).outDim = 1 := rfl
@[simp, grind =] lemma length_tanhMulANN (M ε : ℝ) : (tanhMulANN M ε).length = 2 := by
  rw [tanhMulANN, ANN.length_mk, tanhMulChain, ANNChain.length_comp, ANNChain.length_comp,
    ANNChain.length_single, ANNChain.length_single, ANNChain.length_parallel₂]; rfl
@[simp, grind =] lemma dnnWidth_tanhMulANN (M ε : ℝ) : dnnWidth (tanhMulANN M ε) = 4 := by
  rw [tanhMulANN, tanhMulChain, dnnWidth_mk_comp, dnnWidth_mk_comp, dnnWidth_mk_single,
    dnnWidth_mk_single]
  let sq := tanhSquareANN (2 * M) (2 * ε)
  let par := sq.parallel₂ sq rfl
  have hpar_def : ANN.mk 2 2 ((tanhSquareChain (2 * M) (2 * ε)).parallel₂
      (tanhSquareChain (2 * M) (2 * ε)) rfl) = par := rfl
  have hpar_w : dnnWidth par = 4 := by
    apply le_antisymm
    · exact (dnnWidth_parallel₂_le sq sq rfl).trans (by simp [sq])
    · have hdim : par.dimAt 1 = 4 := by
        rw [ANN.dimAt_parallel₂]; change 2 + 2 = 4; rfl
      exact hdim ▸ dimAt_le_dnnWidth par (k := 1) le_rfl (by simp [par, sq])
  rw [hpar_def, hpar_w]; simp
@[simp, grind =] lemma dnnDepth_tanhMulANN (M ε : ℝ) : dnnDepth (tanhMulANN M ε) = 0 := by
  rw [dnnDepth_def, ANN.hiddenLength_def, length_tanhMulANN]

/-- Uniform approximation error of `tanhMulANN M ε` on `[-M, M]^2`. -/
theorem abs_realize_tanhMulANN_sub_le {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) {x : Fin 2 → ℝ}
    (hx0 : |x 0| ≤ M) (hx1 : |x 1| ≤ M) :
    |(tanhMulANN M ε).realizeAt Real.tanh (inDim_tanhMulANN M ε) (outDim_tanhMulANN M ε) x 0 -
      x 0 * x 1| ≤ ε := by
  set sq := tanhSquareChain (2 * M) (2 * ε)
  have hpre : (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 then (1 : ℝ) else if j = 0 then 1 else -1).mulVec x =
      Fin.append ![x 0 + x 1] ![x 0 - x 1] := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; rfl
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf; rfl
  have hpar : (tanhMulANN M ε).realizeAt Real.tanh
        (inDim_tanhMulANN M ε) (outDim_tanhMulANN M ε) x 0 =
      (sq.realize Real.tanh ![x 0 + x 1] 0 - sq.realize Real.tanh ![x 0 - x 1] 0) / 4 := by
    change (tanhMulChain M ε).realize Real.tanh x 0 = _
    rw [tanhMulChain, ANNChain.realize_comp, ANNChain.realize_comp]
    simp only [ANNChain.realize_single, AffineLayer.eval_def, Pi.add_apply, Pi.zero_apply, add_zero]
    rw [hpre, ANNChain.realize_parallel₂]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]
    dsimp only [sq]; ring
  rw [hpar, show x 0 * x 1 = ((x 0 + x 1) ^ 2 - (x 0 - x 1) ^ 2) / 4 by ring,
    show (sq.realize Real.tanh ![x 0 + x 1] 0 - sq.realize Real.tanh ![x 0 - x 1] 0) / 4 -
        ((x 0 + x 1) ^ 2 - (x 0 - x 1) ^ 2) / 4 =
      ((sq.realize Real.tanh ![x 0 + x 1] 0 - (x 0 + x 1) ^ 2) -
        (sq.realize Real.tanh ![x 0 - x 1] 0 - (x 0 - x 1) ^ 2)) / 4 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have he1 : |sq.realize Real.tanh ![x 0 + x 1] 0 - (x 0 + x 1) ^ 2| ≤ 2 * ε :=
    abs_realizeAt_tanhSquareANN_sub_le (by linarith : 0 < 2 * M) (by linarith : 0 < 2 * ε)
      (x := ![x 0 + x 1])
      (by change |x 0 + x 1| ≤ 2 * M; exact (abs_add_le _ _).trans (by linarith))
  have he2 : |sq.realize Real.tanh ![x 0 - x 1] 0 - (x 0 - x 1) ^ 2| ≤ 2 * ε :=
    abs_realizeAt_tanhSquareANN_sub_le (by linarith : 0 < 2 * M) (by linarith : 0 < 2 * ε)
      (x := ![x 0 - x 1]) (by change |x 0 - x 1| ≤ 2 * M; exact (abs_sub _ _).trans (by linarith))
  linarith [abs_sub (sq.realize Real.tanh ![x 0 + x 1] 0 - (x 0 + x 1) ^ 2)
    (sq.realize Real.tanh ![x 0 - x 1] 0 - (x 0 - x 1) ^ 2)]

/-- Tanh multiplication emulation (`\label{thm:dnn-emulation}` step (i)): 1-hidden-layer width-4
tanh network approximating `(x, y) ↦ x * y` on `[-M, M]^2` to within `ε`. -/
theorem exists_tanh_mul {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ dnnWidth Φ = 4 ∧ dnnDepth Φ = 0 ∧
      ∀ x : Fin 2 → ℝ, (∀ i, |x i| ≤ M) → |Φ.realizeAt Real.tanh hin hout x 0 - x 0 * x 1| ≤ ε :=
  ⟨tanhMulANN M ε, inDim_tanhMulANN M ε, outDim_tanhMulANN M ε, length_tanhMulANN M ε,
    dnnWidth_tanhMulANN M ε, dnnDepth_tanhMulANN M ε,
    fun x hx ↦ abs_realize_tanhMulANN_sub_le (by linarith) hε (hx 0) (hx 1)⟩

/-- Chain for the iterated `k`-step tanh identity network on `ℝ¹`. -/
noncomputable def tanhIdIterChain (M δ : ℝ) : ℕ → ANNChain 1 1
  | 0 => ANNChain.single ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
  | k + 1 => (tanhIdChain M δ).comp (tanhIdIterChain M δ k)

/-- Iterated `k`-step tanh identity network of length `k + 1` and width `≤ 1` on `ℝ¹`. -/
noncomputable def tanhIdIter (M δ : ℝ) (k : ℕ) : ANN := ANN.mk 1 1 (tanhIdIterChain M δ k)

@[simp, grind =] lemma inDim_tanhIdIter (M δ : ℝ) (k : ℕ) : (tanhIdIter M δ k).inDim = 1 := rfl
@[simp, grind =] lemma outDim_tanhIdIter (M δ : ℝ) (k : ℕ) : (tanhIdIter M δ k).outDim = 1 := rfl

@[simp, grind =] lemma length_tanhIdIter (M δ : ℝ) : ∀ k, (tanhIdIter M δ k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    have ih : (tanhIdIterChain M δ k).length = k + 1 := length_tanhIdIter M δ k
    change ((tanhIdChain M δ).comp (tanhIdIterChain M δ k)).length = k + 2
    rw [ANNChain.length_comp, ih, length_tanhIdChain]; omega

lemma dnnWidth_tanhIdIter_le (M δ : ℝ) : ∀ k, dnnWidth (tanhIdIter M δ k) ≤ 1
  | 0 => by change dnnWidth (ANN.single _) ≤ 1; simp
  | k + 1 => by
    have ih := dnnWidth_tanhIdIter_le M δ k
    rw [tanhIdIter, tanhIdIterChain, dnnWidth_mk_comp]
    have hw1 : dnnWidth (ANN.mk 1 1 (tanhIdChain M δ)) = 1 := dnnWidth_tanhIdANN M δ
    rw [hw1]; exact max_le le_rfl ih

private lemma realize_tanhIdIterChain_spec {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∀ (k : ℕ) (z : Fin 1 → ℝ), |z 0| ≤ M →
      |(tanhIdIterChain M δ k).realize Real.tanh z 0| ≤ |z 0| ∧
      |(tanhIdIterChain M δ k).realize Real.tanh z 0 - z 0| ≤ (k : ℝ) * δ
  | 0, z, _ => by simp [tanhIdIterChain]
  | k + 1, z, hz => by
    obtain ⟨ihB, ihE⟩ := realize_tanhIdIterChain_spec hM hδ k z hz
    set w := (tanhIdIterChain M δ k).realize Real.tanh z
    have hstepB : |(tanhIdChain M δ).realize Real.tanh w 0| ≤ |w 0| :=
      abs_realizeAt_tanhIdANN_le hM hδ w
    have hstepE : |(tanhIdChain M δ).realize Real.tanh w 0 - w 0| ≤ δ :=
      abs_realizeAt_tanhIdANN_sub_le hM hδ (ihB.trans hz)
    rw [tanhIdIterChain, ANNChain.realize_comp]
    refine ⟨hstepB.trans ihB, ?_⟩
    have htri := abs_sub_le ((tanhIdChain M δ).realize Real.tanh w 0) (w 0) (z 0)
    calc |(tanhIdChain M δ).realize Real.tanh w 0 - z 0| ≤ δ + (k : ℝ) * δ :=
          htri.trans (add_le_add hstepE ihE)
      _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- Pad a scalar-output network `Φ` (`Φ.outDim = 1`) by `k` additional layers while changing its
realization by at most `ε` on points where `|Φ(x)₀| ≤ M`. -/
noncomputable def tanhPadANN (Φ : ANN) (hout : Φ.outDim = 1) (k : ℕ) (M ε : ℝ) : ANN :=
  let δ := if k = 0 then 1 else ε / (k : ℝ)
  (tanhIdIter M δ k).comp Φ ((inDim_tanhIdIter M δ k).trans hout.symm)

@[simp, grind =] lemma inDim_tanhPadANN (Φ : ANN) (hout : Φ.outDim = 1) (k : ℕ) (M ε : ℝ) :
    (tanhPadANN Φ hout k M ε).inDim = Φ.inDim := rfl
@[simp, grind =] lemma outDim_tanhPadANN (Φ : ANN) (hout : Φ.outDim = 1) (k : ℕ) (M ε : ℝ) :
    (tanhPadANN Φ hout k M ε).outDim = 1 := rfl
@[simp, grind =] lemma length_tanhPadANN (Φ : ANN) (hout : Φ.outDim = 1) (k : ℕ) (M ε : ℝ) :
    (tanhPadANN Φ hout k M ε).length = Φ.length + k := by
  have h1 := Φ.one_le_length
  rw [tanhPadANN, ANN.length_comp, length_tanhIdIter]; omega

lemma dnnWidth_tanhPadANN_le (Φ : ANN) (hout : Φ.outDim = 1) (k : ℕ) (M ε : ℝ) :
    dnnWidth (tanhPadANN Φ hout k M ε) ≤ max (dnnWidth Φ) 1 := by
  rw [tanhPadANN, dnnWidth_comp, max_comm]
  exact max_le_max_left _ (dnnWidth_tanhIdIter_le M _ k)

lemma abs_realizeAt_tanhPadANN_sub_le {Φ : ANN} (hout : Φ.outDim = 1) (k : ℕ) {M ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε) {x : Fin Φ.inDim → ℝ}
    (hx : |Φ.realize Real.tanh x ((0 : Fin 1).cast hout.symm)| ≤ M) :
    |(tanhPadANN Φ hout k M ε).realizeAt Real.tanh
        (inDim_tanhPadANN Φ hout k M ε) (outDim_tanhPadANN Φ hout k M ε) x 0 -
      Φ.realize Real.tanh x ((0 : Fin 1).cast hout.symm)| ≤ ε := by
  set δ := if k = 0 then (1 : ℝ) else ε / (k : ℝ)
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with hk
    · exact one_pos
    · exact div_pos hε (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
  have hcomp : (tanhPadANN Φ hout k M ε).realizeAt Real.tanh
        (inDim_tanhPadANN Φ hout k M ε) (outDim_tanhPadANN Φ hout k M ε) x 0 =
      (tanhIdIterChain M δ k).realize Real.tanh (castVec hout.symm (Φ.realize Real.tanh x)) 0 := by
    have h1 : (tanhPadANN Φ hout k M ε).realizeAt Real.tanh
          (inDim_tanhPadANN Φ hout k M ε) (outDim_tanhPadANN Φ hout k M ε) x 0 =
        (tanhIdIter M δ k).realizeAt Real.tanh (inDim_tanhIdIter M δ k) (outDim_tanhIdIter M δ k)
          (Φ.realizeAt Real.tanh rfl hout x) 0 :=
      congrFun (ANN.realizeAt_comp (tanhIdIter M δ k) Φ
        ((inDim_tanhIdIter M δ k).trans hout.symm) Real.tanh rfl hout
        (inDim_tanhIdIter M δ k) (outDim_tanhIdIter M δ k) x) 0
    have hcast : castVec (inDim_tanhIdIter M δ k) (Φ.realizeAt Real.tanh rfl hout x) =
        castVec hout.symm (Φ.realize Real.tanh x) := by
      ext i; simp [ANN.realizeAt_def]
    rw [h1, ANN.realizeAt_apply, hcast]; rfl
  rw [hcomp]
  have hz : |castVec hout.symm (Φ.realize Real.tanh x) 0| ≤ M := by simpa [castVec_apply] using hx
  have hspec := (realize_tanhIdIterChain_spec hM hδ k _ hz).2
  have hmul : (k : ℝ) * δ ≤ ε := by
    dsimp [δ]; split_ifs with hk
    · subst hk; simpa using hε.le
    · have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      rw [mul_div_cancel₀ _ hkne]
  exact hspec.trans hmul

/-- Depth padding theorem: extend any `Φ` with `Φ.outDim = 1` by `k` layers on any input set where
`|Φ(x)₀| ≤ M` with output perturbation `≤ ε`. -/
theorem exists_tanh_pad (Φ : ANN) (hout : Φ.outDim = 1) (k : ℕ) {M ε : ℝ} (hM : 0 < M)
    (hε : 0 < ε) :
    ∃ (Φ' : ANN) (hin' : Φ'.inDim = Φ.inDim) (hout' : Φ'.outDim = 1),
      Φ'.length = Φ.length + k ∧ dnnWidth Φ' ≤ max (dnnWidth Φ) 1 ∧
      ∀ x : Fin Φ.inDim → ℝ,
        |Φ.realize Real.tanh x ((0 : Fin 1).cast hout.symm)| ≤ M →
          |Φ'.realizeAt Real.tanh hin' hout' x 0 -
            Φ.realize Real.tanh x ((0 : Fin 1).cast hout.symm)| ≤ ε :=
  ⟨tanhPadANN Φ hout k M ε, inDim_tanhPadANN Φ hout k M ε, outDim_tanhPadANN Φ hout k M ε,
    length_tanhPadANN Φ hout k M ε, dnnWidth_tanhPadANN_le Φ hout k M ε,
    fun _ hx ↦ abs_realizeAt_tanhPadANN_sub_le hout k hM hε hx⟩

private lemma abs_finProd_le_pow {d : ℕ} (x : Fin d → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hx : ∀ i, |x i| ≤ M) : |∏ i : Fin d, x i| ≤ M ^ d := by
  calc |∏ i : Fin d, x i| = ∏ i : Fin d, |x i| := Finset.abs_prod _ _
    _ ≤ ∏ _i : Fin d, M := by gcongr; exact hx _
    _ = M ^ d := by simp

private lemma length_mk_cast (Φ : ANN) {m n : ℕ} (hm : Φ.inDim = m) (hn : Φ.outDim = n) :
    (ANN.mk m n (Φ.chain.cast hm hn)).length = Φ.length := by
  rcases Φ with ⟨_, _, c⟩; cases hm; cases hn; rfl

private lemma dnnWidth_mk_cast (Φ : ANN) {m n : ℕ} (hm : Φ.inDim = m) (hn : Φ.outDim = n) :
    dnnWidth (ANN.mk m n (Φ.chain.cast hm hn)) = dnnWidth Φ := by
  rcases Φ with ⟨_, _, c⟩; cases hm; cases hn; rfl

private lemma realize_mk_cast (Φ : ANN) {m n : ℕ} (hm : Φ.inDim = m) (hn : Φ.outDim = n)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (ANN.mk m n (Φ.chain.cast hm hn)).realize a x = Φ.realizeAt a hm hn x := by
  rcases Φ with ⟨_, _, c⟩; cases hm; cases hn; rfl

/-- Binary-tree `d`-fold product emulation (`\label{thm:dnn-emulation}` step (ii)): for `k ≥ 1`,
`1 ≤ d ≤ 2^k`, `M ≥ 1`, and `ε > 0`, construct a tanh `ANN` of exact `length = k + 1` (hence
`dnnDepth = k - 1`) and `dnnWidth ≤ 4 * d` approximating `∏ i : Fin d, x i` on `[-M, M]^d` to
within `ε`. -/
theorem exists_tanh_prod :
    ∀ (k : ℕ), 1 ≤ k → ∀ (d : ℕ), 1 ≤ d → d ≤ 2 ^ k → ∀ {M ε : ℝ}, 1 ≤ M → 0 < ε →
      ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
        Φ.length = k + 1 ∧ dnnWidth Φ ≤ 4 * d ∧
        ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ M) →
          |Φ.realizeAt Real.tanh hin hout x 0 - ∏ i : Fin d, x i| ≤ ε
  | 0, hk, _, _, _, _, _, _, _ => by omega
  | 1, _, d, hd1, hd2, M, ε, hM, hε => by
    have h21 : 2 ^ 1 = 2 := by norm_num
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · refine ⟨tanhIdANN M ε, inDim_tanhIdANN M ε, outDim_tanhIdANN M ε,
        length_tanhIdANN M ε, by simp, fun x hx ↦ ?_⟩
      simpa [Fin.prod_univ_one] using abs_realizeAt_tanhIdANN_sub_le (by linarith) hε (hx 0)
    · refine ⟨tanhMulANN M ε, inDim_tanhMulANN M ε, outDim_tanhMulANN M ε,
        length_tanhMulANN M ε, by simp, fun x hx ↦ ?_⟩
      simpa [Fin.prod_univ_two] using
        abs_realize_tanhMulANN_sub_le (by linarith) hε (hx 0) (hx 1)
  | k + 2, _, d, hd1, hd2, M, ε, hM, hε => by
    by_cases hle : d ≤ 2 ^ (k + 1)
    · obtain ⟨Φ₀, hin₀, hout₀, hlen₀, hw₀, herr₀⟩ :=
        exists_tanh_prod (k + 1) (by omega) d hd1 hle hM (half_pos hε)
      set M' : ℝ := M ^ d + ε / 2
      have hM' : 0 < M' := add_pos (pow_pos (by linarith) d) (half_pos hε)
      let Φ := tanhPadANN Φ₀ hout₀ 1 M' (ε / 2)
      refine ⟨Φ, (inDim_tanhPadANN _ _ _ _ _).trans hin₀, outDim_tanhPadANN _ _ _ _ _,
        by simp [Φ, hlen₀], (dnnWidth_tanhPadANN_le _ _ _ _ _).trans (max_le hw₀ (by omega)),
        fun x hx ↦ ?_⟩
      have hprod_le : |∏ i : Fin d, x i| ≤ M ^ d := abs_finProd_le_pow x (by linarith) hx
      have hΦ₀_err := herr₀ x hx
      rw [ANN.realizeAt_apply] at hΦ₀_err
      have hΦ₀_bd : |Φ₀.realize Real.tanh (castVec hin₀ x) ((0 : Fin 1).cast hout₀.symm)| ≤ M' := by
        have hsub := abs_sub_abs_le_abs_sub
          (Φ₀.realize Real.tanh (castVec hin₀ x) ((0 : Fin 1).cast hout₀.symm))
          (∏ i : Fin d, x i)
        dsimp only [M']; linarith
      have hpad := abs_realizeAt_tanhPadANN_sub_le hout₀ 1 hM' (half_pos hε) hΦ₀_bd
      have hpad' : |Φ.realizeAt Real.tanh ((inDim_tanhPadANN _ _ _ _ _).trans hin₀)
          (outDim_tanhPadANN _ _ _ _ _) x 0 -
          Φ₀.realize Real.tanh (castVec hin₀ x) ((0 : Fin 1).cast hout₀.symm)| ≤ ε / 2 := by
        simpa [Φ, ANN.realizeAt_def] using hpad
      have htri := abs_sub_le (Φ.realizeAt Real.tanh ((inDim_tanhPadANN _ _ _ _ _).trans hin₀)
        (outDim_tanhPadANN _ _ _ _ _) x 0)
        (Φ₀.realize Real.tanh (castVec hin₀ x) ((0 : Fin 1).cast hout₀.symm)) (∏ i : Fin d, x i)
      linarith
    · push Not at hle
      set d₁ : ℕ := d / 2
      set d₂ : ℕ := d - d / 2
      have hsum : d₁ + d₂ = d := Nat.add_sub_of_le (Nat.div_le_self d 2)
      have hpow_ge : 2 ≤ 2 ^ (k + 1) :=
        (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega)
      have hd₁_pos : 1 ≤ d₁ := by dsimp [d₁]; omega
      have hd₂_pos : 1 ≤ d₂ := by dsimp [d₂, d₁]; omega
      have hpow_twice : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have hd₁_le : d₁ ≤ 2 ^ (k + 1) := by dsimp [d₁]; omega
      have hd₂_le : d₂ ≤ 2 ^ (k + 1) := by dsimp [d₂, d₁]; omega
      set ε₁ : ℝ := min 1 (ε / (4 * (M ^ d₂ + 1)))
      set ε₂ : ℝ := min 1 (ε / (4 * (M ^ d₁ + 1)))
      have hM_d1 : 0 < M ^ d₁ + 1 := add_pos (pow_pos (by linarith) d₁) one_pos
      have hM_d2 : 0 < M ^ d₂ + 1 := add_pos (pow_pos (by linarith) d₂) one_pos
      have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
      have hε₂ : 0 < ε₂ := lt_min one_pos (by positivity)
      obtain ⟨Φ₁, hin₁, hout₁, hlen₁, hw₁, herr₁⟩ :=
        exists_tanh_prod (k + 1) (by omega) d₁ hd₁_pos hd₁_le hM hε₁
      obtain ⟨Φ₂, hin₂, hout₂, hlen₂, hw₂, herr₂⟩ :=
        exists_tanh_prod (k + 1) (by omega) d₂ hd₂_pos hd₂_le hM hε₂
      set B : ℝ := max (M ^ d₁ + 1) (M ^ d₂ + 1)
      have hB_pos : 0 < B := lt_of_lt_of_le hM_d1 (le_max_left _ _)
      let Φ₁c : ANN := ⟨d₁, 1, Φ₁.chain.cast hin₁ hout₁⟩
      let Φ₂c : ANN := ⟨d₂, 1, Φ₂.chain.cast hin₂ hout₂⟩
      have hlen₁c : Φ₁c.length = k + 2 := (length_mk_cast Φ₁ hin₁ hout₁).trans hlen₁
      have hlen₂c : Φ₂c.length = k + 2 := (length_mk_cast Φ₂ hin₂ hout₂).trans hlen₂
      have hw₁c : dnnWidth Φ₁c ≤ 4 * d₁ := (dnnWidth_mk_cast Φ₁ hin₁ hout₁).le.trans hw₁
      have hw₂c : dnnWidth Φ₂c ≤ 4 * d₂ := (dnnWidth_mk_cast Φ₂ hin₂ hout₂).le.trans hw₂
      let Φpar := Φ₁c.parallel₂ Φ₂c (hlen₁c.trans hlen₂c.symm)
      let castMat : Matrix (Fin (d₁ + d₂)) (Fin d) ℝ :=
        Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
      let Φmul := tanhMulANN B (ε / 2)
      have hcompat1 : Φmul.inDim = Φpar.outDim := by
        rw [inDim_tanhMulANN, ANN.outDim_parallel₂]; rfl
      have hcompat2 : (Φmul.comp Φpar hcompat1).inDim = (ANN.matrixANN castMat).outDim := by
        rw [ANN.inDim_comp, ANN.inDim_parallel₂, ANN.outDim_matrixANN]
      let Φ := (Φmul.comp Φpar hcompat1).comp (ANN.matrixANN castMat) hcompat2
      have hinΦ : Φ.inDim = d := ANN.inDim_matrixANN castMat
      have houtΦ : Φ.outDim = 1 := outDim_tanhMulANN B (ε / 2)
      refine ⟨Φ, hinΦ, houtΦ, ?_, ?_, fun x hx ↦ ?_⟩
      · dsimp only [Φ]
        rw [ANN.length_comp, ANN.length_matrixANN, ANN.length_comp, length_tanhMulANN,
          ANN.length_parallel₂, hlen₁c]; omega
      · dsimp only [Φ]
        rw [dnnWidth_comp, dnnWidth_matrixANN, Nat.max_zero, dnnWidth_comp, dnnWidth_tanhMulANN]
        exact max_le (by omega)
          ((dnnWidth_parallel₂_le Φ₁c Φ₂c (hlen₁c.trans hlen₂c.symm)).trans (by omega))
      · let x₁ : Fin d₁ → ℝ := fun i ↦ x ⟨i.val, by omega⟩
        let x₂ : Fin d₂ → ℝ := fun j ↦ x ⟨d₁ + j.val, by omega⟩
        have hcast_mul : castMat.mulVec x = Fin.append x₁ x₂ := by
          ext i; rw [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single ⟨i.val, by omega⟩
            (fun j _ hne ↦ by
              by_cases hij : i.val = j.val
              · exact absurd (Fin.ext hij.symm) hne
              · simp [castMat, hij])
            (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
          simp only [castMat, Matrix.of_apply, ↓reduceIte, one_mul]
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
            simp [Fin.append_left, Fin.append_right, x₁, x₂]
        set p₁ : ℝ := Φ₁.realizeAt Real.tanh hin₁ hout₁ x₁ 0
        set p₂ : ℝ := Φ₂.realizeAt Real.tanh hin₂ hout₂ x₂ 0
        set P₁ : ℝ := ∏ i : Fin d₁, x₁ i
        set P₂ : ℝ := ∏ j : Fin d₂, x₂ j
        have herr_p1 : |p₁ - P₁| ≤ ε₁ := herr₁ x₁ (fun _ ↦ hx _)
        have herr_p2 : |p₂ - P₂| ≤ ε₂ := herr₂ x₂ (fun _ ↦ hx _)
        have hP₁_bd : |P₁| ≤ M ^ d₁ := abs_finProd_le_pow x₁ (by linarith) (fun _ ↦ hx _)
        have hP₂_bd : |P₂| ≤ M ^ d₂ := abs_finProd_le_pow x₂ (by linarith) (fun _ ↦ hx _)
        have hp₁_bd : |p₁| ≤ B :=
          (by linarith [abs_sub_abs_le_abs_sub p₁ P₁, herr_p1] : |p₁| ≤ |P₁| + ε₁).trans
            (le_trans (add_le_add hP₁_bd (min_le_left _ _)) (le_max_left _ _))
        have hp₂_bd2 : |p₂| ≤ M ^ d₂ + 1 :=
          (by linarith [abs_sub_abs_le_abs_sub p₂ P₂, herr_p2] : |p₂| ≤ |P₂| + ε₂).trans
            (add_le_add hP₂_bd (min_le_left _ _))
        have hp₂_bd : |p₂| ≤ B := hp₂_bd2.trans (le_max_right _ _)
        have hΦ_eval : Φ.realizeAt Real.tanh hinΦ houtΦ x 0 =
            Φmul.realizeAt Real.tanh (inDim_tanhMulANN B (ε / 2)) (outDim_tanhMulANN B (ε / 2))
              ![p₁, p₂] 0 := by
          have hcomp1 : (Φmul.comp Φpar hcompat1).inDim = d₁ + d₂ := by
            rw [ANN.inDim_comp, ANN.inDim_parallel₂]
          have h1 : Φ.realizeAt Real.tanh hinΦ houtΦ x 0 =
              (Φmul.comp Φpar hcompat1).realizeAt Real.tanh hcomp1 houtΦ
                ((ANN.matrixANN castMat).realizeAt Real.tanh (ANN.inDim_matrixANN castMat)
                  (ANN.outDim_matrixANN castMat) x) 0 :=
            congrFun (ANN.realizeAt_comp (Φmul.comp Φpar hcompat1) (ANN.matrixANN castMat) hcompat2
              Real.tanh (ANN.inDim_matrixANN castMat) (ANN.outDim_matrixANN castMat) hcomp1
              houtΦ x) 0
          have hm : (ANN.matrixANN castMat).realizeAt Real.tanh (ANN.inDim_matrixANN castMat)
              (ANN.outDim_matrixANN castMat) x = Fin.append x₁ x₂ := by
            simpa [ANN.realizeAt_def, castVec_rfl] using hcast_mul
          have hin_par : Φpar.inDim = d₁ + d₂ := rfl
          have hout_par : Φpar.outDim = 2 := rfl
          have h2 : (Φmul.comp Φpar hcompat1).realizeAt Real.tanh hcomp1 houtΦ
                (Fin.append x₁ x₂) 0 =
              Φmul.realizeAt Real.tanh (inDim_tanhMulANN B (ε / 2))
                (outDim_tanhMulANN B (ε / 2))
                (Φpar.realizeAt Real.tanh hin_par hout_par (Fin.append x₁ x₂)) 0 :=
            congrFun (ANN.realizeAt_comp Φmul Φpar hcompat1 Real.tanh hin_par hout_par
              (inDim_tanhMulANN B (ε / 2)) (outDim_tanhMulANN B (ε / 2)) (Fin.append x₁ x₂)) 0
          have hpar_eq : Φpar.realizeAt Real.tanh hin_par hout_par (Fin.append x₁ x₂) =
              ![p₁, p₂] := by
            ext i
            rw [ANN.realizeAt_apply]
            have hcast_in : castVec hin_par (Fin.append x₁ x₂) = Fin.append x₁ x₂ :=
              funext fun t ↦ congrArg (Fin.append x₁ x₂) (Fin.ext rfl)
            dsimp only [Φpar] at hcast_in ⊢
            rw [hcast_in, ANN.realize_parallel₂]
            fin_cases i
            · exact congrFun (realize_mk_cast Φ₁ hin₁ hout₁ Real.tanh x₁) 0
            · exact congrFun (realize_mk_cast Φ₂ hin₂ hout₂ Real.tanh x₂) 0
          rw [h1, hm, h2, hpar_eq]
        have hprod_split : ∏ i : Fin d, x i = P₁ * P₂ := by
          have heq : ∏ i : Fin d, x i = ∏ i : Fin (d₁ + d₂), Fin.append x₁ x₂ i := by
            refine (Fintype.prod_equiv (finCongr hsum) (Fin.append x₁ x₂) x fun i ↦ ?_).symm
            refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
            · rw [Fin.append_left]; exact congrArg x (Fin.ext rfl)
            · rw [Fin.append_right]; exact congrArg x (Fin.ext rfl)
          rw [heq, Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]; rfl
        rw [hΦ_eval, hprod_split]
        have hmul_err := abs_realize_tanhMulANN_sub_le hB_pos (half_pos hε)
          (x := ![p₁, p₂]) hp₁_bd hp₂_bd
        change |Φmul.realizeAt Real.tanh (inDim_tanhMulANN B (ε / 2))
          (outDim_tanhMulANN B (ε / 2)) ![p₁, p₂] 0 - p₁ * p₂| ≤ ε / 2 at hmul_err
        have hterm1 : |p₁ - P₁| * |p₂| ≤ ε / 4 := by
          calc |p₁ - P₁| * |p₂| ≤ ε₁ * (M ^ d₂ + 1) :=
                mul_le_mul herr_p1 hp₂_bd2 (abs_nonneg _) hε₁.le
            _ ≤ (ε / (4 * (M ^ d₂ + 1))) * (M ^ d₂ + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hM_d2.le
            _ = ε / 4 := by field_simp [hM_d2.ne']
        have hterm2 : |P₁| * |p₂ - P₂| ≤ ε / 4 := by
          calc |P₁| * |p₂ - P₂| ≤ (M ^ d₁ + 1) * ε₂ :=
                mul_le_mul (hP₁_bd.trans (le_add_of_nonneg_right zero_le_one)) herr_p2
                  (abs_nonneg _) hM_d1.le
            _ ≤ (M ^ d₁ + 1) * (ε / (4 * (M ^ d₁ + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hM_d1.le
            _ = ε / 4 := by field_simp [hM_d1.ne']
        have htri1 := abs_sub_le (Φmul.realizeAt Real.tanh
          (inDim_tanhMulANN B (ε / 2)) (outDim_tanhMulANN B (ε / 2)) ![p₁, p₂] 0) (p₁ * p₂)
          (P₁ * P₂)
        have htri2 : |p₁ * p₂ - P₁ * P₂| ≤ |p₁ - P₁| * |p₂| + |P₁| * |p₂ - P₂| := by
          rw [show p₁ * p₂ - P₁ * P₂ = (p₁ - P₁) * p₂ + P₁ * (p₂ - P₂) by ring]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        linarith

end TanhEmulationPrimitives

end Papers.arxiv_2404_03761
