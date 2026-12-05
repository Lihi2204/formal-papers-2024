module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v1), https://arxiv.org/abs/2405.15415v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Shared Core Definitions and Structures for Cross-Prediction-Powered Inference

This module centralizes the core loss functionals, equal-sized cross-validation fold partition
definitions, and multipath channel data structures used across `Papers.arxiv_2405_15415`,
formalized from Sifaou and Simeone, *Semi-Supervised Learning via Cross-Prediction-Powered
Inference for Wireless Systems* (`arXiv:2405.15415v1`), under standard Lean axioms.

## Main declarations

* `IsEqualSizeFold`, `finProdFold`: equal-sized $K$-fold partition predicate and contiguous
  block partition witness.
* `populationLoss`, `ermLoss`, `ssLoss`: population risk, empirical risk minimization (ERM), and
  conventional semi-supervised learning objectives (`\eqref{estimand}`, `\eqref{classic_loss}`,
  `\eqref{SS_loss}`).
* `ppRectifier`, `ppiLoss`, `tunedPpiLoss`: prediction-powered rectifier, PPI objective, and
  tuned PPI objective (`\eqref{loss_ppi_intro}`, `\eqref{ppi_loss}`, `\eqref{tunedppi_loss}`).
* `cpRectifier`, `cppiLoss`, `tunedCppiLoss`: cross-prediction rectifier, CPPI objective, and
  tuned CPPI objective (`\eqref{cppi_loss_intro}`, `\eqref{cp_loss}`, `\eqref{tcploss}`).
* `MultipathComponent`, `MultipathInfo`: single-path parameters and multipath channel path
  representation $Z = \{L, \{\alpha^l, \theta_{\mathrm{AoD}}^l, \phi_{\mathrm{AoD}}^l,
  \theta_{\mathrm{AoA}}^l, \phi_{\mathrm{AoA}}^l\}_{l=1}^L\}$ (`\eqref{Z_expression}`).
-/

@[expose] public section

namespace Papers.arxiv_2405_15415

open MeasureTheory

/-! ### Fold Partitions -/

section Folds

variable {n K : ℕ}

/-- Fold assignment `fold : Fin n → Fin K` has equal-sized folds (`card * K = n`). -/
def IsEqualSizeFold (fold : Fin n → Fin K) : Prop :=
  ∀ k : Fin K, (Finset.univ.filter fun i ↦ fold i = k).card * K = n

/-- Definitional characterization of `IsEqualSizeFold`. -/
lemma isEqualSizeFold_def (fold : Fin n → Fin K) : IsEqualSizeFold fold =
    ∀ k : Fin K, (Finset.univ.filter fun i ↦ fold i = k).card * K = n := rfl

/-- Equivalence characterization of `IsEqualSizeFold`. -/
lemma isEqualSizeFold_iff (fold : Fin n → Fin K) : IsEqualSizeFold fold ↔
    ∀ k : Fin K, (Finset.univ.filter fun i ↦ fold i = k).card * K = n := Iff.rfl

/-- Concrete contiguous $K$-fold partition on `Fin (K * m)` via `finProdFinEquiv.symm`. -/
def finProdFold (K m : ℕ) : Fin (K * m) → Fin K := fun i ↦ (finProdFinEquiv.symm i).1

/-- Function-level expansion of `finProdFold`. -/
lemma finProdFold_def (K m : ℕ) : finProdFold K m = fun i ↦ (finProdFinEquiv.symm i).1 := rfl

/-- Pointwise evaluation formula for `finProdFold`. -/
@[simp, grind =] lemma finProdFold_apply (K m : ℕ) (i : Fin (K * m)) :
    finProdFold K m i = i.divNat := by simp [finProdFold]

end Folds

/-! ### Population, ERM, Semi-Supervised, PPI, and CPPI Loss Functionals -/

section LossDefinitions

variable {Θ 𝒳 𝒴 : Type*} {n N K : ℕ}

/-- Population loss $L(\theta) = \mathbb{E}[\ell_\theta(X, Y)]$ over `P_XY` on `𝒳 × 𝒴`. -/
noncomputable def populationLoss [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (loss : Θ → 𝒳 → 𝒴 → ℝ) (P_XY : Measure (𝒳 × 𝒴)) (θ : Θ) : ℝ :=
  ∫ z : 𝒳 × 𝒴, loss θ z.1 z.2 ∂P_XY

/-- Function-level expansion of `populationLoss`. -/
lemma populationLoss_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (loss : Θ → 𝒳 → 𝒴 → ℝ) (P_XY : Measure (𝒳 × 𝒴)) :
    populationLoss loss P_XY = fun θ ↦ ∫ z : 𝒳 × 𝒴, loss θ z.1 z.2 ∂P_XY := rfl

/-- Pointwise evaluation formula for `populationLoss`. -/
@[simp, grind =] lemma populationLoss_apply [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (loss : Θ → 𝒳 → 𝒴 → ℝ) (P_XY : Measure (𝒳 × 𝒴)) (θ : Θ) :
    populationLoss loss P_XY θ = ∫ z : 𝒳 × 𝒴, loss θ z.1 z.2 ∂P_XY := rfl

variable (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)

/-- Classical labeled ERM loss $n^{-1} \sum_{i=1}^n \ell_\theta(X_i, Y_i)$. -/
noncomputable def ermLoss (θ : Θ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (Y i)

/-- Function-level expansion of `ermLoss`. -/
lemma ermLoss_def : ermLoss loss X Y = fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (Y i) := rfl

/-- Pointwise evaluation formula for `ermLoss`. -/
@[simp, grind =] lemma ermLoss_apply (θ : Θ) :
    ermLoss loss X Y θ = (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (Y i) := rfl

/-- Conventional semi-supervised loss combining ERM with `γ`-weighted pseudo-labeled data. -/
noncomputable def ssLoss (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (γ : ℝ) (θ : Θ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * ermLoss loss X Y θ +
    (γ / ((n : ℝ) + (N : ℝ))) * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j))

/-- Function-level expansion of `ssLoss`. -/
lemma ssLoss_def (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (γ : ℝ) : ssLoss loss X Y Xtilde f γ =
    fun θ ↦ ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * ermLoss loss X Y θ +
      (γ / ((n : ℝ) + (N : ℝ))) * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) := rfl

/-- Pointwise expression for `ssLoss` in terms of `ermLoss`. -/
lemma ssLoss_eq_ermLoss (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (γ : ℝ) (θ : Θ) :
    ssLoss loss X Y Xtilde f γ θ = ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * ermLoss loss X Y θ +
      (γ / ((n : ℝ) + (N : ℝ))) * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) := rfl

/-- Pointwise evaluation formula for `ssLoss` in `simp`-normal form. -/
@[simp, grind =] lemma ssLoss_apply (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (γ : ℝ) (θ : Θ) :
    ssLoss loss X Y Xtilde f γ θ =
      ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * ((n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (Y i)) +
        (γ / ((n : ℝ) + (N : ℝ))) * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) := rfl

/-- Prediction-powered rectifier estimating prediction loss bias on labeled samples. -/
noncomputable def ppRectifier (f : 𝒳 → 𝒴) (θ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (loss θ (X i) (f (X i)) - loss θ (X i) (Y i))

/-- Function-level expansion of `ppRectifier`. -/
lemma ppRectifier_def (f : 𝒳 → 𝒴) : ppRectifier loss X Y f = fun θ ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, (loss θ (X i) (f (X i)) - loss θ (X i) (Y i)) := rfl

/-- Pointwise evaluation formula for `ppRectifier`. -/
@[simp, grind =] lemma ppRectifier_apply (f : 𝒳 → 𝒴) (θ : Θ) : ppRectifier loss X Y f θ =
    (n : ℝ)⁻¹ * ∑ i : Fin n, (loss θ (X i) (f (X i)) - loss θ (X i) (Y i)) := rfl

/-- Prediction-powered inference (PPI) loss subtracting `ppRectifier` from unlabeled loss. -/
noncomputable def ppiLoss (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) - ppRectifier loss X Y f θ

/-- Function-level expansion of `ppiLoss`. -/
lemma ppiLoss_def (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) : ppiLoss loss X Y Xtilde f = fun θ ↦
    (N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) - ppRectifier loss X Y f θ := rfl

/-- Pointwise expression for `ppiLoss` in terms of `ppRectifier`. -/
lemma ppiLoss_eq_sub_ppRectifier (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) :
    ppiLoss loss X Y Xtilde f θ =
      (N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) - ppRectifier loss X Y f θ := rfl

/-- Pointwise evaluation formula for `ppiLoss` in `simp`-normal form. -/
@[simp, grind =] lemma ppiLoss_apply (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) :
    ppiLoss loss X Y Xtilde f θ = (N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, (loss θ (X i) (f (X i)) - loss θ (X i) (Y i)) := rfl

/-- Tuned PPI loss interpolating between ERM (`lam = 0`) and PPI (`lam = 1`). -/
noncomputable def tunedPpiLoss (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) : ℝ :=
  ermLoss loss X Y θ + lam * ((N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) -
    (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (f (X i)))

/-- Function-level expansion of `tunedPpiLoss`. -/
lemma tunedPpiLoss_def (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (lam : ℝ) :
    tunedPpiLoss loss X Y Xtilde f lam = fun θ ↦ ermLoss loss X Y θ +
      lam * ((N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (f (X i))) := rfl

/-- Pointwise expression for `tunedPpiLoss` in terms of `ermLoss`. -/
lemma tunedPpiLoss_eq_ermLoss_add (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) :
    tunedPpiLoss loss X Y Xtilde f lam θ = ermLoss loss X Y θ +
      lam * ((N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (f (X i))) := rfl

/-- Pointwise evaluation formula for `tunedPpiLoss` in `simp`-normal form. -/
@[simp, grind =] lemma tunedPpiLoss_apply (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) :
    tunedPpiLoss loss X Y Xtilde f lam θ = (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (Y i) +
      lam * ((N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (f (Xtilde j)) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (f (X i))) := rfl

/-- Cross-prediction rectifier summing fold-wise prediction residuals over held-out folds. -/
noncomputable def cpRectifier (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) (θ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
    (loss θ (X i) (f k (X i)) - loss θ (X i) (Y i))

/-- Function-level expansion of `cpRectifier`. -/
lemma cpRectifier_def (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) :
    cpRectifier loss X Y fold f = fun θ ↦ (n : ℝ)⁻¹ * ∑ k : Fin K,
      ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
        (loss θ (X i) (f k (X i)) - loss θ (X i) (Y i)) := rfl

/-- Pointwise evaluation formula for `cpRectifier`. -/
@[simp, grind =] lemma cpRectifier_apply (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (θ : Θ) : cpRectifier loss X Y fold f θ = (n : ℝ)⁻¹ * ∑ k : Fin K,
      ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
        (loss θ (X i) (f k (X i)) - loss θ (X i) (Y i)) := rfl

/-- CPPI loss subtracting `cpRectifier` from the average unlabeled loss over all `K` models. -/
noncomputable def cppiLoss (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) (θ : Θ) : ℝ :=
  ((K * N : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (f k (Xtilde j)) -
    cpRectifier loss X Y fold f θ

/-- Function-level expansion of `cppiLoss`. -/
lemma cppiLoss_def (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) :
    cppiLoss loss X Y Xtilde fold f = fun θ ↦ ((K * N : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (f k (Xtilde j)) -
        cpRectifier loss X Y fold f θ := rfl

/-- Pointwise expression for `cppiLoss` in terms of `cpRectifier`. -/
lemma cppiLoss_eq_sub_cpRectifier (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) (θ : Θ) : cppiLoss loss X Y Xtilde fold f θ = ((K * N : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (f k (Xtilde j)) -
        cpRectifier loss X Y fold f θ := rfl

/-- Pointwise evaluation formula for `cppiLoss` in `simp`-normal form. -/
@[simp, grind =] lemma cppiLoss_apply (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) (θ : Θ) : cppiLoss loss X Y Xtilde fold f θ = (N : ℝ)⁻¹ * (K : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (f k (Xtilde j)) -
      (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
        (loss θ (X i) (f k (X i)) - loss θ (X i) (Y i)) := by simp [cppiLoss]

/-- Tuned CPPI loss interpolating between ERM (`lam = 0`) and CPPI (`lam = 1`). -/
noncomputable def tunedCppiLoss (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) : ℝ :=
  ermLoss loss X Y θ + lam * (((K * N : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (f k (Xtilde j)) -
    (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
      loss θ (X i) (f k (X i)))

/-- Function-level expansion of `tunedCppiLoss`. -/
lemma tunedCppiLoss_def (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) (lam : ℝ) : tunedCppiLoss loss X Y Xtilde fold f lam = fun θ ↦
      ermLoss loss X Y θ + lam * (((K * N : ℕ) : ℝ)⁻¹ *
          ∑ k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (f k (Xtilde j)) -
        (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
          loss θ (X i) (f k (X i))) := rfl

/-- Pointwise expression for `tunedCppiLoss` in terms of `ermLoss`. -/
lemma tunedCppiLoss_eq_ermLoss_add (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) : tunedCppiLoss loss X Y Xtilde fold f lam θ =
      ermLoss loss X Y θ + lam * (((K * N : ℕ) : ℝ)⁻¹ *
          ∑ k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (f k (Xtilde j)) -
        (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
          loss θ (X i) (f k (X i))) := rfl

/-- Pointwise evaluation formula for `tunedCppiLoss` in `simp`-normal form. -/
@[simp, grind =] lemma tunedCppiLoss_apply (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) : tunedCppiLoss loss X Y Xtilde fold f lam θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (Y i) + lam * ((N : ℝ)⁻¹ * (K : ℝ)⁻¹ *
          ∑ k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (f k (Xtilde j)) -
        (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
          loss θ (X i) (f k (X i))) := by simp [tunedCppiLoss]

end LossDefinitions

/-! ### Multipath Channel Structures -/

section Multipath

/-- Single propagation path parameters $(\alpha^l, \theta_{\mathrm{AoD}}^l, \phi_{\mathrm{AoD}}^l,
\theta_{\mathrm{AoA}}^l, \phi_{\mathrm{AoA}}^l)$ in the multipath channel representation. -/
@[ext]
structure MultipathComponent where
  /-- Complex path gain $\alpha^l$. -/
  gain : ℂ
  /-- Zenith angle of departure $\theta_{\mathrm{AoD}}^l$. -/
  thetaAoD : ℝ
  /-- Azimuth angle of departure $\phi_{\mathrm{AoD}}^l$. -/
  phiAoD : ℝ
  /-- Zenith angle of arrival $\theta_{\mathrm{AoA}}^l$. -/
  thetaAoA : ℝ
  /-- Azimuth angle of arrival $\phi_{\mathrm{AoA}}^l$. -/
  phiAoA : ℝ

/-- Multipath channel path information $Z = \{L, \{\alpha^l, \theta_{\mathrm{AoD}}^l,
\phi_{\mathrm{AoD}}^l, \theta_{\mathrm{AoA}}^l, \phi_{\mathrm{AoA}}^l\}_{l=1}^L\}$. -/
@[ext]
structure MultipathInfo where
  /-- Number of significant propagation paths $L$. -/
  L : ℕ
  /-- Indexed family of propagation path parameters. -/
  paths : Fin L → MultipathComponent

end Multipath

end Papers.arxiv_2405_15415
