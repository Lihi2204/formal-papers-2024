module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v2),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Papers.arxiv_2405_15992.FourierModes
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Fourier Neural Operator Architecture and Layer Bounds for `arXiv:2405.15992v2`

This module constructs the complex Hermitian-symmetric Fourier Neural Operator (FNO) architecture
over $L^2((0, 1)^d; \mathbb{R}^{d_c})$ and proves all hidden-layer, recursion, input-Lipschitz,
and parameter-Lipschitz estimates of Section 3.0.1 and Appendix E.4 (`paper.tex`, lines 455–537
and 2207–2502):

* **Architecture & realified Hermitian parameter space**: `FNOArch`, `FNOLayerParams` (with
  complex Fourier multipliers $\hat{P}_k \in \mathbb{C}^{d_c \times d_c}$ and biases
  $\hat{b}_k \in \mathbb{C}^{d_c}$ satisfying $\hat{P}_{-k} = \overline{\hat{P}_k}$ and
  $\hat{b}_{-k} = \overline{\hat{b}_k}$), `FNOParams`, real parameter dimension `paramDim` with
  `paramDim_le` ($d_\theta \le 5 (2\kappa)^d L d_c^2$), and normed vector space structure.
* **Layer operators**: `pointwiseMat` ($W v$), `spectralConv`
  ($\sum_{|k|_\infty < \kappa} \hat{P}_k \hat{v}(k) e^{2\pi i k \cdot x}$), `spectralBias`
  ($\sum_{|k|_\infty < \kappa} \hat{b}_k e^{2\pi i k \cdot x}$), `pointwiseAct` ($\sigma \circ v$,
  without requiring $\sigma(0) = 0$), single hidden layer `evalLayer`, prefix `evalPrefix`, and
  full FNO evaluation `evalFNO` / `evalFNOContinuousMap`.
* **Appendix E.4 bounds**: Lemma E.11 (`norm_pointwiseMat_sub_le`, `norm_spectralConv_le`,
  `norm_spectralConv_sub_le`, `norm_pointwiseAct_sub_le`, `norm_spectralBias_le`), Lemma E.12
  (`norm_evalLayer_sub_le`), Lemma E.13 (`norm_evalLayer_param_sub_le`), Lemma E.14
  (`norm_evalPrefix_le`, `norm_evalFNO_le`), Proposition E.15 (`norm_evalFNO_param_sub_le`),
  and Lemma E.6 (`lipschitzOnWith_evalFNOContinuousMap`).

## Main declarations

* `Papers.«arxiv-2405.15992».FNOArch`, `Papers.«arxiv-2405.15992».FNOLayerParams`,
  `Papers.«arxiv-2405.15992».FNOParams`, `Papers.«arxiv-2405.15992».evalFNO`,
  `Papers.«arxiv-2405.15992».paramDim_le`
* `Papers.«arxiv-2405.15992».norm_pointwiseMat_sub_le`,
  `Papers.«arxiv-2405.15992».norm_spectralConv_sub_le`,
  `Papers.«arxiv-2405.15992».norm_pointwiseAct_sub_le`,
  `Papers.«arxiv-2405.15992».norm_spectralBias_le`
* `Papers.«arxiv-2405.15992».norm_evalLayer_sub_le`,
  `Papers.«arxiv-2405.15992».norm_evalLayer_param_sub_le`,
  `Papers.«arxiv-2405.15992».norm_evalPrefix_le`, `Papers.«arxiv-2405.15992».norm_evalFNO_le`,
  `Papers.«arxiv-2405.15992».norm_evalFNO_input_sub_le`,
  `Papers.«arxiv-2405.15992».norm_evalFNO_param_sub_le`,
  `Papers.«arxiv-2405.15992».evalFNOContinuousMap`,
  `Papers.«arxiv-2405.15992».lipschitzOnWith_evalFNOContinuousMap`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v2`):
  - Section 3.0.1 (lines 455–537): FNO architecture (`eq:FNO`) and parameter bound (`eq:dtheta`).
  - Appendix E.2 (lines 1732–1746): `lem:fno-Lip`.
  - Appendix E.4 (lines 2207–2502): `lem:fno-hidden` (eqs. `eq:estW`, `eq:estK`, `eq:estSigma`,
    `eq:estb`), `lem:fno-hidden-lip` (`eq:fno-hidden-lip`), `lem:fno-layer-lip`,
    `lem:fno-layer-bd` (`eq:Lless`), and `prop:fno-Lip`.

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace BigOperators

/-! ### 1. FNO Architecture and Hermitian-Symmetric Parameter Space -/

/-- Hyperparameters of a Fourier Neural Operator architecture. -/
structure FNOArch where
  /-- Spatial dimension $d$. -/ d : ℕ
  /-- Input channel dimension $d_{\mathrm{in}}$. -/ din : ℕ
  /-- Output channel dimension $d_{\mathrm{out}}$. -/ dout : ℕ
  /-- Hidden channel width $d_c$. -/ dc : ℕ
  /-- Fourier mode cut-off $\kappa$. -/ κ : ℕ
  /-- Number of hidden layers $L$. -/ L : ℕ
  deriving DecidableEq

/-- Parameters of a single hidden FNO layer $\mathcal{L}_\ell$ with real pointwise matrix
$W \in \mathbb{R}^{d_c \times d_c}$ and Hermitian-symmetric complex Fourier multiplier
$\hat{P}_k \in \mathbb{C}^{d_c \times d_c}$ and bias $\hat{b}_k \in \mathbb{C}^{d_c}$
satisfying $\hat{P}_{-k} = \overline{\hat{P}_k}$ and $\hat{b}_{-k} = \overline{\hat{b}_k}$. -/
structure FNOLayerParams (d dc κ : ℕ) where
  /-- Pointwise linear matrix $W \in \mathbb{R}^{d_c \times d_c}$. -/
  W : Fin dc → Fin dc → ℝ
  /-- Fourier multiplier tensor $\hat{P}_k \in \mathbb{C}^{d_c \times d_c}$. -/
  Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ
  /-- Fourier bias coefficients $\hat{b}_k \in \mathbb{C}^{d_c}$. -/
  bhat : FourierModeIdx d κ → Fin dc → ℂ
  /-- Conjugate-symmetry constraint $\hat{P}_{-k} = \overline{\hat{P}_k}$ ensuring real outputs. -/
  Phat_neg : ∀ k i j, Phat (-k) i j = star (Phat k i j)
  /-- Conjugate-symmetry constraint $\hat{b}_{-k} = \overline{\hat{b}_k}$ ensuring real biases. -/
  bhat_neg : ∀ k i, bhat (-k) i = star (bhat k i)

@[ext]
theorem FNOLayerParams.ext {d dc κ : ℕ} {p q : FNOLayerParams d dc κ}
    (hW : p.W = q.W) (hP : p.Phat = q.Phat) (hb : p.bhat = q.bhat) : p = q := by
  cases p; cases q; simp only at hW hP hb; subst hW hP hb; rfl

/-- Complete tunable parameter tuple $\theta = (Q, \theta_1, \dots, \theta_L, P)$ of an FNO
architecture. -/
@[ext]
structure FNOParams (arch : FNOArch) where
  /-- Lifting matrix $P \in \mathbb{R}^{d_c \times d_{\mathrm{in}}}$. -/
  lift : Fin arch.dc → Fin arch.din → ℝ
  /-- Hidden-layer parameter tuples $(\theta_1, \dots, \theta_L)$. -/
  layers : Fin arch.L → FNOLayerParams arch.d arch.dc arch.κ
  /-- Projection matrix $Q \in \mathbb{R}^{d_{\mathrm{out}} \times d_c}$. -/
  proj : Fin arch.dout → Fin arch.dc → ℝ

/-- Number of real parameters in a single hidden FNO layer (counting realified Hermitian pairs
for $\hat{P}_k$ and $\hat{b}_k$). -/
def layerParamDim (d dc κ : ℕ) : ℕ :=
  dc * dc + Fintype.card (FourierModeIdx d κ) * (dc * dc) + Fintype.card (FourierModeIdx d κ) * dc

theorem layerParamDim_def (d dc κ : ℕ) :
    layerParamDim d dc κ = dc * dc + Fintype.card (FourierModeIdx d κ) * (dc * dc) +
      Fintype.card (FourierModeIdx d κ) * dc := by rfl

/-- Total number of real parameters $d_\theta$ of an FNO architecture. -/
def paramDim (arch : FNOArch) : ℕ :=
  arch.dc * arch.din + arch.L * layerParamDim arch.d arch.dc arch.κ + arch.dout * arch.dc

theorem paramDim_def (arch : FNOArch) :
    paramDim arch = arch.dc * arch.din + arch.L * layerParamDim arch.d arch.dc arch.κ +
      arch.dout * arch.dc := by rfl

/-- Total parameter dimension bound $d_\theta \le 5 (2\kappa)^d L d_c^2$. -/
theorem paramDim_le (arch : FNOArch) (hκ : 1 ≤ arch.κ) (hL : 1 ≤ arch.L) (hdc : 1 ≤ arch.dc)
    (hdin : arch.din ≤ arch.dc) (hdout : arch.dout ≤ arch.dc) :
    paramDim arch ≤ 5 * (2 * arch.κ) ^ arch.d * arch.L * arch.dc ^ 2 := by
  have hmodes : Fintype.card (FourierModeIdx arch.d arch.κ) ≤ (2 * arch.κ) ^ arch.d :=
    card_fourierModeIdx_le arch.d arch.κ
  have hpow1 : 1 ≤ (2 * arch.κ) ^ arch.d := Nat.one_le_pow _ _ (by omega)
  have hlayer : layerParamDim arch.d arch.dc arch.κ ≤ 3 * (2 * arch.κ) ^ arch.d * arch.dc ^ 2 := by
    calc layerParamDim arch.d arch.dc arch.κ
        = arch.dc ^ 2 + Fintype.card (FourierModeIdx arch.d arch.κ) * arch.dc ^ 2 +
            Fintype.card (FourierModeIdx arch.d arch.κ) * arch.dc := by simp [layerParamDim, sq]
      _ ≤ (2 * arch.κ) ^ arch.d * arch.dc ^ 2 + (2 * arch.κ) ^ arch.d * arch.dc ^ 2 +
            (2 * arch.κ) ^ arch.d * arch.dc ^ 2 := by
          refine add_le_add (add_le_add (Nat.le_mul_of_pos_left _ hpow1)
            (Nat.mul_le_mul_right _ hmodes)) ?_
          calc Fintype.card (FourierModeIdx arch.d arch.κ) * arch.dc
              ≤ (2 * arch.κ) ^ arch.d * arch.dc := Nat.mul_le_mul_right _ hmodes
            _ ≤ (2 * arch.κ) ^ arch.d * (arch.dc * arch.dc) :=
                Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hdc)
            _ = (2 * arch.κ) ^ arch.d * arch.dc ^ 2 := by ring
      _ = 3 * (2 * arch.κ) ^ arch.d * arch.dc ^ 2 := by ring
  have hlift : arch.dc * arch.din ≤ (2 * arch.κ) ^ arch.d * arch.L * arch.dc ^ 2 :=
    (Nat.mul_le_mul_left _ hdin).trans (by
      rw [← sq]
      calc arch.dc ^ 2 = 1 * 1 * arch.dc ^ 2 := by ring
        _ ≤ (2 * arch.κ) ^ arch.d * arch.L * arch.dc ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow1 hL))
  have hproj : arch.dout * arch.dc ≤ (2 * arch.κ) ^ arch.d * arch.L * arch.dc ^ 2 :=
    (Nat.mul_le_mul_right _ hdout).trans (by
      rw [← sq]
      calc arch.dc ^ 2 = 1 * 1 * arch.dc ^ 2 := by ring
        _ ≤ (2 * arch.κ) ^ arch.d * arch.L * arch.dc ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow1 hL))
  calc paramDim arch
      = arch.dc * arch.din + arch.L * layerParamDim arch.d arch.dc arch.κ +
          arch.dout * arch.dc := rfl
    _ ≤ (2 * arch.κ) ^ arch.d * arch.L * arch.dc ^ 2 +
          arch.L * (3 * (2 * arch.κ) ^ arch.d * arch.dc ^ 2) +
          (2 * arch.κ) ^ arch.d * arch.L * arch.dc ^ 2 :=
        add_le_add (add_le_add hlift (Nat.mul_le_mul_left _ hlayer)) hproj
    _ = 5 * (2 * arch.κ) ^ arch.d * arch.L * arch.dc ^ 2 := by ring

/-- Product space underlying the sup-norm on `FNOLayerParams`. -/
abbrev FNOLayerProd (d dc κ : ℕ) : Type :=
  (Fin dc → Fin dc → ℝ) × (FourierModeIdx d κ → Fin dc → Fin dc → ℂ) ×
    (FourierModeIdx d κ → Fin dc → ℂ)

/-- Underlying tuple embedding of `FNOLayerParams`. -/
@[expose] def layerToProd (d dc κ : ℕ) (p : FNOLayerParams d dc κ) : FNOLayerProd d dc κ :=
  (p.W, p.Phat, p.bhat)

lemma injective_layerToProd (d dc κ : ℕ) : Function.Injective (layerToProd d dc κ) := by
  intro p q h
  have hW : p.W = q.W := congrArg Prod.fst h
  have hP : p.Phat = q.Phat := congrArg (fun t ↦ t.2.1) h
  have hb : p.bhat = q.bhat := congrArg (fun t ↦ t.2.2) h
  exact FNOLayerParams.ext hW hP hb

instance instAddFNOLayerParams (d dc κ : ℕ) : Add (FNOLayerParams d dc κ) where
  add p q :=
    { W := p.W + q.W
      Phat := p.Phat + q.Phat
      bhat := p.bhat + q.bhat
      Phat_neg := fun k i j ↦ by simp [p.Phat_neg k i j, q.Phat_neg k i j]
      bhat_neg := fun k i ↦ by simp [p.bhat_neg k i, q.bhat_neg k i] }

instance instZeroFNOLayerParams (d dc κ : ℕ) : Zero (FNOLayerParams d dc κ) where
  zero :=
    { W := 0
      Phat := 0
      bhat := 0
      Phat_neg := fun _ _ _ ↦ by simp
      bhat_neg := fun _ _ ↦ by simp }

instance instNegFNOLayerParams (d dc κ : ℕ) : Neg (FNOLayerParams d dc κ) where
  neg p :=
    { W := -p.W
      Phat := -p.Phat
      bhat := -p.bhat
      Phat_neg := fun k i j ↦ by simp [p.Phat_neg k i j]
      bhat_neg := fun k i ↦ by simp [p.bhat_neg k i] }

instance instSubFNOLayerParams (d dc κ : ℕ) : Sub (FNOLayerParams d dc κ) where
  sub p q :=
    { W := p.W - q.W
      Phat := p.Phat - q.Phat
      bhat := p.bhat - q.bhat
      Phat_neg := fun k i j ↦ by simp [p.Phat_neg k i j, q.Phat_neg k i j]
      bhat_neg := fun k i ↦ by simp [p.bhat_neg k i, q.bhat_neg k i] }

instance instSMulNatFNOLayerParams (d dc κ : ℕ) : SMul ℕ (FNOLayerParams d dc κ) where
  smul n p :=
    { W := n • p.W
      Phat := n • p.Phat
      bhat := n • p.bhat
      Phat_neg := fun k i j ↦ by
        simp only [Pi.smul_apply, nsmul_eq_mul, p.Phat_neg k i j, star_mul, mul_comm]
        simp
      bhat_neg := fun k i ↦ by
        simp only [Pi.smul_apply, nsmul_eq_mul, p.bhat_neg k i, star_mul, mul_comm]
        simp }

instance instSMulIntFNOLayerParams (d dc κ : ℕ) : SMul ℤ (FNOLayerParams d dc κ) where
  smul n p :=
    { W := n • p.W
      Phat := n • p.Phat
      bhat := n • p.bhat
      Phat_neg := fun k i j ↦ by
        simp only [Pi.smul_apply, zsmul_eq_mul, p.Phat_neg k i j, star_mul, mul_comm]
        simp
      bhat_neg := fun k i ↦ by
        simp only [Pi.smul_apply, zsmul_eq_mul, p.bhat_neg k i, star_mul, mul_comm]
        simp }

instance instSMulRealFNOLayerParams (d dc κ : ℕ) : SMul ℝ (FNOLayerParams d dc κ) where
  smul c p :=
    { W := c • p.W
      Phat := fun k i j ↦ (c : ℂ) * p.Phat k i j
      bhat := fun k i ↦ (c : ℂ) * p.bhat k i
      Phat_neg := fun k i j ↦ by
        simp [star_mul, RCLike.star_def, Complex.conj_ofReal, p.Phat_neg k i j, mul_comm]
      bhat_neg := fun k i ↦ by
        simp [star_mul, RCLike.star_def, Complex.conj_ofReal, p.bhat_neg k i, mul_comm] }

lemma layerToProd_smul (d dc κ : ℕ) (c : ℝ) (p : FNOLayerParams d dc κ) :
    layerToProd d dc κ (c • p) = c • layerToProd d dc κ p := by
  ext <;> rfl

instance instAddCommGroupFNOLayerParams (d dc κ : ℕ) : AddCommGroup (FNOLayerParams d dc κ) :=
  (injective_layerToProd d dc κ).addCommGroup (layerToProd d dc κ)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group embedding of `FNOLayerParams` into `FNOLayerProd`. -/
@[expose] def layerProdAddEquiv (d dc κ : ℕ) : FNOLayerParams d dc κ →+ FNOLayerProd d dc κ where
  toFun := layerToProd d dc κ; map_zero' := rfl; map_add' _ _ := rfl

instance instModuleFNOLayerParams (d dc κ : ℕ) : Module ℝ (FNOLayerParams d dc κ) :=
  (injective_layerToProd d dc κ).module ℝ (layerProdAddEquiv d dc κ) (layerToProd_smul d dc κ)

instance instNormedAddCommGroupFNOLayerParams (d dc κ : ℕ) :
    NormedAddCommGroup (FNOLayerParams d dc κ) :=
  NormedAddCommGroup.induced (FNOLayerParams d dc κ) (FNOLayerProd d dc κ)
    (layerProdAddEquiv d dc κ) (injective_layerToProd d dc κ)

instance instNormedSpaceFNOLayerParams (d dc κ : ℕ) : NormedSpace ℝ (FNOLayerParams d dc κ) where
  norm_smul_le c p := by
    change ‖layerToProd d dc κ (c • p)‖ ≤ ‖c‖ * ‖layerToProd d dc κ p‖
    rw [layerToProd_smul]
    exact norm_smul_le c (layerToProd d dc κ p)

/-- Product space underlying the sup-norm on `FNOParams`. -/
abbrev FNOParamsProd (arch : FNOArch) : Type :=
  (Fin arch.dc → Fin arch.din → ℝ) × (Fin arch.L → FNOLayerParams arch.d arch.dc arch.κ) ×
    (Fin arch.dout → Fin arch.dc → ℝ)

/-- Underlying tuple embedding of `FNOParams`. -/
@[expose] def paramsToProd (arch : FNOArch) (p : FNOParams arch) : FNOParamsProd arch :=
  (p.lift, p.layers, p.proj)

lemma injective_paramsToProd (arch : FNOArch) : Function.Injective (paramsToProd arch) := by
  rintro ⟨l₁, ys₁, r₁⟩ ⟨l₂, ys₂, r₂⟩ h; cases h; rfl

instance instAddFNOParams (arch : FNOArch) : Add (FNOParams arch) :=
  ⟨fun p q ↦ ⟨p.lift + q.lift, p.layers + q.layers, p.proj + q.proj⟩⟩
instance instZeroFNOParams (arch : FNOArch) : Zero (FNOParams arch) := ⟨⟨0, 0, 0⟩⟩
instance instNegFNOParams (arch : FNOArch) : Neg (FNOParams arch) :=
  ⟨fun p ↦ ⟨-p.lift, -p.layers, -p.proj⟩⟩
instance instSubFNOParams (arch : FNOArch) : Sub (FNOParams arch) :=
  ⟨fun p q ↦ ⟨p.lift - q.lift, p.layers - q.layers, p.proj - q.proj⟩⟩
instance instSMulNatFNOParams (arch : FNOArch) : SMul ℕ (FNOParams arch) :=
  ⟨fun n p ↦ ⟨n • p.lift, n • p.layers, n • p.proj⟩⟩
instance instSMulIntFNOParams (arch : FNOArch) : SMul ℤ (FNOParams arch) :=
  ⟨fun n p ↦ ⟨n • p.lift, n • p.layers, n • p.proj⟩⟩
instance instSMulRealFNOParams (arch : FNOArch) : SMul ℝ (FNOParams arch) :=
  ⟨fun c p ↦ ⟨c • p.lift, c • p.layers, c • p.proj⟩⟩
instance instAddCommGroupFNOParams (arch : FNOArch) : AddCommGroup (FNOParams arch) :=
  (injective_paramsToProd arch).addCommGroup (paramsToProd arch)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group embedding of `FNOParams` into `FNOParamsProd`. -/
@[expose] def paramsProdAddEquiv (arch : FNOArch) : FNOParams arch →+ FNOParamsProd arch where
  toFun := paramsToProd arch; map_zero' := rfl; map_add' _ _ := rfl

instance instModuleFNOParams (arch : FNOArch) : Module ℝ (FNOParams arch) :=
  (injective_paramsToProd arch).module ℝ (paramsProdAddEquiv arch) (fun _ _ ↦ rfl)
instance instNormedAddCommGroupFNOParams (arch : FNOArch) : NormedAddCommGroup (FNOParams arch) :=
  NormedAddCommGroup.induced (FNOParams arch) (FNOParamsProd arch)
    (paramsProdAddEquiv arch) (injective_paramsToProd arch)
instance instNormedSpaceFNOParams (arch : FNOArch) : NormedSpace ℝ (FNOParams arch) where
  norm_smul_le c p := norm_smul_le c (paramsToProd arch p)

@[simp] theorem zero_W {d dc κ : ℕ} : (0 : FNOLayerParams d dc κ).W = 0 := rfl
@[simp] theorem zero_Phat {d dc κ : ℕ} : (0 : FNOLayerParams d dc κ).Phat = 0 := rfl
@[simp] theorem zero_bhat {d dc κ : ℕ} : (0 : FNOLayerParams d dc κ).bhat = 0 := rfl
@[simp] theorem sub_W {d dc κ : ℕ} (p q : FNOLayerParams d dc κ) : (p - q).W = p.W - q.W := rfl
@[simp] theorem sub_Phat {d dc κ : ℕ} (p q : FNOLayerParams d dc κ) :
    (p - q).Phat = p.Phat - q.Phat := rfl
@[simp] theorem sub_bhat {d dc κ : ℕ} (p q : FNOLayerParams d dc κ) :
    (p - q).bhat = p.bhat - q.bhat := rfl
@[simp] theorem zero_lift {arch : FNOArch} : (0 : FNOParams arch).lift = 0 := rfl
@[simp] theorem zero_layers {a : FNOArch} (ℓ : Fin a.L) : (0 : FNOParams a).layers ℓ = 0 := rfl
@[simp] theorem zero_proj {arch : FNOArch} : (0 : FNOParams arch).proj = 0 := rfl
@[simp] theorem sub_lift {a : FNOArch} (p q : FNOParams a) : (p - q).lift = p.lift - q.lift := rfl
@[simp] theorem sub_layers {arch : FNOArch} (p q : FNOParams arch) (ℓ : Fin arch.L) :
    (p - q).layers ℓ = p.layers ℓ - q.layers ℓ := rfl
@[simp] theorem sub_proj {a : FNOArch} (p q : FNOParams a) : (p - q).proj = p.proj - q.proj := rfl

theorem norm_layerParams_eq {d dc κ : ℕ} (θ : FNOLayerParams d dc κ) :
    ‖θ‖ = max ‖θ.W‖ (max ‖θ.Phat‖ ‖θ.bhat‖) := rfl

theorem norm_fnoParams_eq {arch : FNOArch} (θ : FNOParams arch) :
    ‖θ‖ = max ‖θ.lift‖ (max ‖θ.layers‖ ‖θ.proj‖) := rfl

theorem norm_W_le_layer {d dc κ : ℕ} (θ : FNOLayerParams d dc κ) : ‖θ.W‖ ≤ ‖θ‖ := by
  rw [norm_layerParams_eq]; exact le_max_left _ _

theorem norm_Phat_le_layer {d dc κ : ℕ} (θ : FNOLayerParams d dc κ) : ‖θ.Phat‖ ≤ ‖θ‖ := by
  rw [norm_layerParams_eq]; exact (le_max_left _ _).trans (le_max_right _ _)

theorem norm_bhat_le_layer {d dc κ : ℕ} (θ : FNOLayerParams d dc κ) : ‖θ.bhat‖ ≤ ‖θ‖ := by
  rw [norm_layerParams_eq]; exact (le_max_right _ _).trans (le_max_right _ _)

theorem norm_lift_le {arch : FNOArch} (θ : FNOParams arch) : ‖θ.lift‖ ≤ ‖θ‖ := by
  rw [norm_fnoParams_eq]; exact le_max_left _ _

theorem norm_layers_le {arch : FNOArch} (θ : FNOParams arch) (ℓ : Fin arch.L) :
    ‖θ.layers ℓ‖ ≤ ‖θ‖ := by
  rw [norm_fnoParams_eq]
  exact (norm_le_pi_norm θ.layers ℓ).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem norm_proj_le {arch : FNOArch} (θ : FNOParams arch) : ‖θ.proj‖ ≤ ‖θ‖ := by
  rw [norm_fnoParams_eq]; exact (le_max_right _ _).trans (le_max_right _ _)

/-! ### 2. Pointwise Matrix, Spectral Convolution, Bias, Activation, and Layer Bounds -/

private lemma abs_entry_le_norm {α β : Type*} [Fintype α] [Fintype β]
    (W : α → β → ℝ) (i : α) (j : β) : |W i j| ≤ ‖W‖ :=
  (norm_le_pi_norm (W i) j).trans (norm_le_pi_norm W i)

private lemma norm_matrixLinearMap_apply_le {m n : ℕ} (W : Fin m → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, W i j * v j)‖ ≤
      ((m * n : ℕ) : ℝ).sqrt * ‖W‖ * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, W i j * v j)‖ ^ 2 ≤
      ((m : ℝ) * (n : ℝ) * ‖W‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin m, (∑ j : Fin n, W i j * v j) ^ 2
        ≤ ∑ i : Fin m, (∑ j : Fin n, (W i j) ^ 2) * (∑ j : Fin n, (v j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W i) (fun j ↦ v j)
      _ ≤ ∑ _i : Fin m, ((n : ℝ) * ‖W‖ ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          calc ∑ j : Fin n, (W i j) ^ 2 ≤ ∑ _j : Fin n, ‖W‖ ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ by
                  rw [← sq_abs (W i j)]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_norm W i j) 2
            _ = (n : ℝ) * ‖W‖ ^ 2 := by simp
      _ = ((m : ℝ) * (n : ℝ) * ‖W‖ ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by simp; ring
  have hsq' : ‖WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, W i j * v j)‖ ^ 2 ≤
      ((((m * n : ℕ) : ℝ).sqrt * ‖W‖) * ‖v‖) ^ 2 :=
    hsq.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring)
  exact abs_le_of_sq_le_sq' hsq' (by positivity) |>.2

/-- Bounded linear matrix multiplication operator on finite-dimensional `EuclideanSpace`. -/
def matrixCLM {m n : ℕ} (W : Fin m → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, W i j * v j)
     map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
     map_smul' := fun c v ↦ by ext i; simp [mul_left_comm, Finset.mul_sum] } :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).mkContinuous
    (((m * n : ℕ) : ℝ).sqrt * ‖W‖) (norm_matrixLinearMap_apply_le W)

/-- Pointwise matrix multiplication layer $v \mapsto (x \mapsto W v(x))$ on $L^2((0, 1)^d)$. -/
def pointwiseMat {d m n : ℕ} (W : Fin m → Fin n → ℝ) (v : SpatialL2 d n) : SpatialL2 d m :=
  (matrixCLM W).compLp v

theorem pointwiseMat_coeFn {d m n : ℕ} (W : Fin m → Fin n → ℝ) (v : SpatialL2 d n) :
    ∀ᵐ x ∂(cubeMeasure d), (pointwiseMat W v) x =
      WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, W i j * v x j) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp (matrixCLM W) v] with x hx
  rw [pointwiseMat, hx]
  ext i
  simp [matrixCLM]

theorem pointwiseMat_zero_mat {d m n : ℕ} (v : SpatialL2 d n) :
    pointwiseMat (0 : Fin m → Fin n → ℝ) v = 0 := by
  rw [pointwiseMat]; ext1
  filter_upwards [ContinuousLinearMap.coeFn_compLp (matrixCLM (0 : Fin m → Fin n → ℝ)) v,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (cubeMeasure d)] with x hx hzx
  rw [hx, hzx]; ext i; simp [matrixCLM]

theorem pointwiseMat_zero_arg {d m n : ℕ} (W : Fin m → Fin n → ℝ) :
    pointwiseMat W (0 : SpatialL2 d n) = 0 :=
  ((matrixCLM W).compLpL 2 (cubeMeasure d)).map_zero

theorem pointwiseMat_sub_mat {d m n : ℕ} (W W' : Fin m → Fin n → ℝ) (v : SpatialL2 d n) :
    pointwiseMat W v - pointwiseMat W' v = pointwiseMat (W - W') v := by
  rw [pointwiseMat, pointwiseMat, pointwiseMat]; ext1
  filter_upwards [Lp.coeFn_sub ((matrixCLM W).compLp v) ((matrixCLM W').compLp v),
    ContinuousLinearMap.coeFn_compLp (matrixCLM W) v,
    ContinuousLinearMap.coeFn_compLp (matrixCLM W') v,
    ContinuousLinearMap.coeFn_compLp (matrixCLM (W - W')) v] with x hsub h1 h2 h3
  rw [hsub, Pi.sub_apply, h1, h2, h3]; ext i; simp [matrixCLM, sub_mul, Finset.sum_sub_distrib]

theorem pointwiseMat_sub_arg {d m n : ℕ} (W : Fin m → Fin n → ℝ) (v w : SpatialL2 d n) :
    pointwiseMat W v - pointwiseMat W w = pointwiseMat W (v - w) :=
  ((matrixCLM W).compLpL 2 (cubeMeasure d)).map_sub v w |>.symm

/-- Pointwise matrix Lipschitz bound
$\|W v - W w\|_{L^2} \le \sqrt{m n} \|W\|_\infty \|v - w\|_{L^2}$. -/
theorem norm_pointwiseMat_le_sqrt {d m n : ℕ} (W : Fin m → Fin n → ℝ) (v : SpatialL2 d n) :
    ‖pointwiseMat W v‖ ≤ ((m * n : ℕ) : ℝ).sqrt * ‖W‖ * ‖v‖ := by
  have hclm : ‖matrixCLM W‖ ≤ ((m * n : ℕ) : ℝ).sqrt * ‖W‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) (norm_matrixLinearMap_apply_le W)
  exact (ContinuousLinearMap.norm_compLp_le (matrixCLM W) v).trans
    (mul_le_mul_of_nonneg_right hclm (norm_nonneg v))

/-- Pointwise matrix Lipschitz bound
$\|W v - W w\|_{L^2} \le \max(m, n) \|W\|_\infty \|v - w\|_{L^2}$. -/
theorem norm_pointwiseMat_sub_le {d m n : ℕ} (W : Fin m → Fin n → ℝ) (v w : SpatialL2 d n) :
    ‖pointwiseMat W v - pointwiseMat W w‖ ≤ (max m n : ℝ) * ‖W‖ * ‖v - w‖ := by
  rw [pointwiseMat_sub_arg]
  refine (norm_pointwiseMat_le_sqrt W (v - w)).trans ?_
  have hsq : ((m * n : ℕ) : ℝ).sqrt ≤ (max (m : ℝ) (n : ℝ)) := by
    have hmax0 : (0 : ℝ) ≤ max (m : ℝ) (n : ℝ) := by positivity
    refine Real.sqrt_le_iff.mpr ⟨hmax0, ?_⟩
    calc ((m * n : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) := by push_cast; ring
      _ ≤ max (m : ℝ) (n : ℝ) * max (m : ℝ) (n : ℝ) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hmax0
      _ = (max (m : ℝ) (n : ℝ)) ^ 2 := by ring
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (norm_nonneg W))
    (norm_nonneg (v - w))

/-- Complex Fourier coefficient vector $\hat{P}_k \hat{v}(k)$ for a Fourier multiplier `Phat`. -/
def spectralConvCoeff {d dc κ : ℕ} (Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ)
    (v : SpatialL2 d dc) (k : FourierModeIdx d κ) (i : Fin dc) : ℂ :=
  ∑ j : Fin dc, Phat k i j * complexFourierCoeff v k.val j

theorem spectralConvCoeff_def {d dc κ : ℕ} (Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ)
    (v : SpatialL2 d dc) (k : FourierModeIdx d κ) (i : Fin dc) :
    spectralConvCoeff Phat v k i = ∑ j : Fin dc, Phat k i j * complexFourierCoeff v k.val j := by
  rfl

theorem spectralConvCoeff_hermitian {d dc κ : ℕ}
    {Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ}
    (hP : ∀ k i j, Phat (-k) i j = star (Phat k i j)) (v : SpatialL2 d dc)
    (k : FourierModeIdx d κ) (i : Fin dc) :
    spectralConvCoeff Phat v (-k) i = star (spectralConvCoeff Phat v k i) := by
  simp only [spectralConvCoeff, val_neg_fourierModeIdx, complexFourierCoeff_neg, hP, star_sum,
    star_mul, mul_comm (star (complexFourierCoeff v k.val _))]

/-- Spectral convolution layer $(K v)(x)_i = \sum_{|k|_\infty < \kappa} \sum_{j=1}^{d_c}
\hat{P}_{k,ij} \hat{v}(k)_j e^{2\pi i k \cdot x}$ taking real part into `SpatialL2 d dc`
(real-valued whenever $\hat{P}_{-k} = \overline{\hat{P}_k}$). -/
def spectralConv {d dc κ : ℕ} (Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ)
    (v : SpatialL2 d dc) : SpatialL2 d dc :=
  complexExpandReal (spectralConvCoeff Phat v)

theorem spectralConv_def {d dc κ : ℕ} (Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ)
    (v : SpatialL2 d dc) :
    spectralConv Phat v = complexExpandReal (spectralConvCoeff Phat v) := by rfl

theorem spectralConv_zero_arg {d dc κ : ℕ} (Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ) :
    spectralConv Phat 0 = 0 := by
  have hc : spectralConvCoeff Phat (0 : SpatialL2 d dc) = 0 := by
    ext k i; simp [spectralConvCoeff, complexFourierCoeff_zero]
  rw [spectralConv_def, hc, complexExpandReal_zero]

theorem spectralConv_zero_param {d dc κ : ℕ} (v : SpatialL2 d dc) :
    spectralConv (0 : FourierModeIdx d κ → Fin dc → Fin dc → ℂ) v = 0 := by
  have hc : spectralConvCoeff (0 : FourierModeIdx d κ → Fin dc → Fin dc → ℂ) v = 0 := by
    ext k i; simp [spectralConvCoeff]
  rw [spectralConv_def, hc, complexExpandReal_zero]

theorem spectralConv_sub_arg {d dc κ : ℕ} (Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ)
    (v w : SpatialL2 d dc) :
    spectralConv Phat v - spectralConv Phat w = spectralConv Phat (v - w) := by
  have heq : spectralConvCoeff Phat v - spectralConvCoeff Phat w =
      spectralConvCoeff Phat (v - w) := by
    ext k i
    simp [spectralConvCoeff, ← Finset.sum_sub_distrib, ← mul_sub, complexFourierCoeff_sub]
  rw [spectralConv_def, spectralConv_def, spectralConv_def, complexExpandReal_sub, heq]

theorem spectralConv_sub_param {d dc κ : ℕ}
    (Phat Phat' : FourierModeIdx d κ → Fin dc → Fin dc → ℂ) (v : SpatialL2 d dc) :
    spectralConv Phat v - spectralConv Phat' v = spectralConv (Phat - Phat') v := by
  have heq : spectralConvCoeff Phat v - spectralConvCoeff Phat' v =
      spectralConvCoeff (Phat - Phat') v := by
    ext k i
    simp [spectralConvCoeff, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [spectralConv_def, spectralConv_def, spectralConv_def, complexExpandReal_sub, heq]

private lemma norm_entry_le_norm {α β γ : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup γ]
    (W : α → β → γ) (i : α) (j : β) : ‖W i j‖ ≤ ‖W‖ :=
  (norm_le_pi_norm (W i) j).trans (norm_le_pi_norm W i)

/-- Spectral convolution $L^2$ operator bound $\|K v\|_{L^2} \le d_c \|\hat{P}\|_\infty \|v\|_{L^2}$
for Hermitian-symmetric Fourier multipliers $\hat{P}$. -/
theorem norm_spectralConv_le {d dc κ : ℕ}
    {Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ}
    (hP : ∀ k i j, Phat (-k) i j = star (Phat k i j)) (v : SpatialL2 d dc) :
    ‖spectralConv Phat v‖ ≤ (dc : ℝ) * ‖Phat‖ * ‖v‖ := by
  have hsq : ‖spectralConv Phat v‖ ^ 2 ≤ ((dc : ℝ) * ‖Phat‖ * ‖v‖) ^ 2 := by
    rw [spectralConv, norm_sq_complexExpandReal (spectralConvCoeff_hermitian hP v)]
    calc ∑ k : FourierModeIdx d κ, ∑ i : Fin dc, ‖spectralConvCoeff Phat v k i‖ ^ 2
        ≤ ∑ k : FourierModeIdx d κ, ∑ i : Fin dc,
            (∑ j : Fin dc, ‖Phat k i j‖ * ‖complexFourierCoeff v k.val j‖) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖∑ j : Fin dc, Phat k i j * complexFourierCoeff v k.val j‖
              ≤ ∑ j : Fin dc, ‖Phat k i j * complexFourierCoeff v k.val j‖ :=
                norm_sum_le _ _
            _ = ∑ j : Fin dc, ‖Phat k i j‖ * ‖complexFourierCoeff v k.val j‖ := by
                simp only [norm_mul]
      _ ≤ ∑ k : FourierModeIdx d κ, ∑ i : Fin dc,
            (∑ j : Fin dc, ‖Phat k i j‖ ^ 2) *
              (∑ j : Fin dc, ‖complexFourierCoeff v k.val j‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖Phat k i j‖)
              (fun j ↦ ‖complexFourierCoeff v k.val j‖)
      _ ≤ ∑ k : FourierModeIdx d κ, ∑ _i : Fin dc,
            ((dc : ℝ) * ‖Phat‖ ^ 2) * (∑ j : Fin dc, ‖complexFourierCoeff v k.val j‖ ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          calc ∑ j : Fin dc, ‖Phat k i j‖ ^ 2 ≤ ∑ _j : Fin dc, ‖Phat‖ ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_entry_le_norm (Phat k) i j).trans (norm_le_pi_norm Phat k)) 2
            _ = (dc : ℝ) * ‖Phat‖ ^ 2 := by simp
      _ = (dc : ℝ) ^ 2 * ‖Phat‖ ^ 2 * ∑ k : FourierModeIdx d κ, ∑ j : Fin dc,
            ‖complexFourierCoeff v k.val j‖ ^ 2 := by
          simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ (dc : ℝ) ^ 2 * ‖Phat‖ ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_complexFourierCoeff_sq_le v) (by positivity)
      _ = ((dc : ℝ) * ‖Phat‖ * ‖v‖) ^ 2 := by ring
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

/-- Spectral convolution Lipschitz bound
$\|K v - K w\|_{L^2} \le d_c \|\hat{P}\|_\infty \|v - w\|_{L^2}$
for Hermitian-symmetric Fourier multipliers $\hat{P}$. -/
theorem norm_spectralConv_sub_le {d dc κ : ℕ}
    {Phat : FourierModeIdx d κ → Fin dc → Fin dc → ℂ}
    (hP : ∀ k i j, Phat (-k) i j = star (Phat k i j)) (v w : SpatialL2 d dc) :
    ‖spectralConv Phat v - spectralConv Phat w‖ ≤ (dc : ℝ) * ‖Phat‖ * ‖v - w‖ := by
  rw [spectralConv_sub_arg]; exact norm_spectralConv_le hP (v - w)

/-- Fourier bias vector $b(x) = \sum_{|k|_\infty < \kappa} \hat{b}_k e^{2\pi i k \cdot x}$ in
`SpatialL2 d dc`. -/
def spectralBias {d dc κ : ℕ} (bhat : FourierModeIdx d κ → Fin dc → ℂ) : SpatialL2 d dc :=
  complexExpandReal bhat

theorem spectralBias_def {d dc κ : ℕ} (bhat : FourierModeIdx d κ → Fin dc → ℂ) :
    spectralBias bhat = complexExpandReal bhat := by rfl

theorem spectralBias_zero {d dc κ : ℕ} :
    spectralBias (0 : FourierModeIdx d κ → Fin dc → ℂ) = 0 := by
  rw [spectralBias_def, complexExpandReal_zero]

theorem spectralBias_sub {d dc κ : ℕ} (bhat bhat' : FourierModeIdx d κ → Fin dc → ℂ) :
    spectralBias bhat - spectralBias bhat' = spectralBias (bhat - bhat') := by
  rw [spectralBias_def, spectralBias_def, spectralBias_def, complexExpandReal_sub]

/-- Fourier bias norm bound $\|b\|_{L^2} \le \sqrt{d_c} (2\kappa)^{d/2} \|\hat{b}\|_\infty$ for
Hermitian-symmetric coefficients $\hat{b}$. -/
theorem norm_spectralBias_le {d dc κ : ℕ} {bhat : FourierModeIdx d κ → Fin dc → ℂ}
    (hb : ∀ k i, bhat (-k) i = star (bhat k i)) :
    ‖spectralBias bhat‖ ≤ Real.sqrt dc * ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) * ‖bhat‖ := by
  have hsq : ‖spectralBias bhat‖ ^ 2 ≤
      (Real.sqrt dc * ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) * ‖bhat‖) ^ 2 := by
    rw [spectralBias, norm_sq_complexExpandReal hb]
    calc ∑ k : FourierModeIdx d κ, ∑ i : Fin dc, ‖bhat k i‖ ^ 2
        ≤ ∑ _k : FourierModeIdx d κ, ∑ _i : Fin dc, ‖bhat‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _)
              ((norm_le_pi_norm (bhat k) i).trans (norm_le_pi_norm bhat k)) 2
      _ = (Fintype.card (FourierModeIdx d κ) : ℝ) * (dc : ℝ) * ‖bhat‖ ^ 2 := by simp [mul_assoc]
      _ ≤ ((2 * κ : ℝ) ^ d) * (dc : ℝ) * ‖bhat‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
            (sq_nonneg _)
          exact_mod_cast card_fourierModeIdx_le d κ
      _ = (Real.sqrt dc * ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) * ‖bhat‖) ^ 2 := by
          have hrpow : ((2 * (κ : ℝ)) ^ ((d : ℝ) / 2)) ^ 2 = (2 * (κ : ℝ)) ^ d := by
            rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
              show ((d : ℝ) / 2) * 2 = (d : ℝ) by ring, Real.rpow_natCast]
          rw [mul_pow (Real.sqrt _ * _), mul_pow (Real.sqrt _),
            Real.sq_sqrt (Nat.cast_nonneg _), hrpow]; ring
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

/-- Coordinatewise application of $\sigma : \mathbb{R} \to \mathbb{R}$ on $\mathbb{R}^{d_c}$. -/
@[expose] def coordAct {dc : ℕ} (σ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin dc)) :
    EuclideanSpace ℝ (Fin dc) :=
  WithLp.toLp 2 (fun i : Fin dc ↦ σ (y i))

private lemma continuous_coordAct {dc : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (coordAct (dc := dc) σ) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ hσ.comp (PiLp.continuous_apply 2 _ i))

private lemma norm_coordAct_sub_le {dc : ℕ} {σ : ℝ → ℝ} {Lσ : ℝ≥0}
    (hσ : LipschitzWith Lσ σ) (u v : EuclideanSpace ℝ (Fin dc)) :
    ‖coordAct σ u - coordAct σ v‖ ≤ (Lσ : ℝ) * ‖u - v‖ := by
  have hsq : ‖coordAct σ u - coordAct σ v‖ ^ 2 ≤ ((Lσ : ℝ) * ‖u - v‖) ^ 2 := by
    rw [← dist_eq_norm (coordAct σ u) (coordAct σ v), ← dist_eq_norm u v,
      EuclideanSpace.dist_sq_eq, mul_pow, EuclideanSpace.dist_sq_eq]
    calc ∑ i : Fin dc, dist (coordAct σ u i) (coordAct σ v i) ^ 2
        = ∑ i : Fin dc, dist (σ (u i)) (σ (v i)) ^ 2 := rfl
      _ ≤ ∑ i : Fin dc, ((Lσ : ℝ) * dist (u i) (v i)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (hσ.dist_le_mul (u i) (v i)) 2
      _ = (Lσ : ℝ) ^ 2 * ∑ i : Fin dc, dist (u i) (v i) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

lemma coordAct_memLp {d dc : ℕ} {σ : ℝ → ℝ} {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (v : SpatialL2 d dc) : MemLp (fun x ↦ coordAct σ (v x)) 2 (cubeMeasure d) := by
  have haesm : AEStronglyMeasurable (fun x ↦ coordAct σ (v x)) (cubeMeasure d) :=
    (continuous_coordAct hσ.continuous).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  have hbd : ∀ᵐ x ∂(cubeMeasure d), ‖coordAct σ (v x)‖ ≤
      (Lσ : ℝ) * ‖v x‖ + ‖coordAct (dc := dc) σ 0‖ :=
    Filter.Eventually.of_forall fun x ↦ by
      have hsub := norm_coordAct_sub_le hσ (v x) 0
      rw [sub_zero] at hsub
      calc ‖coordAct σ (v x)‖
          = ‖(coordAct σ (v x) - coordAct σ 0) + coordAct σ 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖coordAct σ (v x) - coordAct σ 0‖ + ‖coordAct σ 0‖ := norm_add_le _ _
        _ ≤ (Lσ : ℝ) * ‖v x‖ + ‖coordAct σ 0‖ := add_le_add_left hsub _
  have hmaj : MemLp (fun x ↦ (Lσ : ℝ) * ‖v x‖ + ‖coordAct (dc := dc) σ 0‖) 2 (cubeMeasure d) :=
    ((Lp.memLp v).norm.const_smul (Lσ : ℝ)).add (memLp_const _)
  exact MemLp.mono' hmaj haesm hbd

/-- Componentwise Nemytskii activation operator
$(x \mapsto (\sigma(v(x)_1), \dots, \sigma(v(x)_{d_c})))$ on `SpatialL2 d dc` for any globally
Lipschitz activation $\sigma : \mathbb{R} \to \mathbb{R}$ (without requiring $\sigma(0) = 0$). -/
def pointwiseAct {d dc : ℕ} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (v : SpatialL2 d dc) : SpatialL2 d dc :=
  (coordAct_memLp hσ v).toLp (fun x ↦ coordAct σ (v x))

theorem pointwiseAct_coeFn {d dc : ℕ} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (v : SpatialL2 d dc) :
    ∀ᵐ x ∂(cubeMeasure d), (pointwiseAct σ hσ v) x = coordAct σ (v x) :=
  (coordAct_memLp hσ v).coeFn_toLp

theorem pointwiseAct_zero {d dc : ℕ} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (hσ0 : σ 0 = 0) : pointwiseAct σ hσ (0 : SpatialL2 d dc) = 0 := by
  ext1
  filter_upwards [pointwiseAct_coeFn σ hσ (0 : SpatialL2 d dc),
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin dc)) 2 (cubeMeasure d)] with x hx hz
  rw [hx, hz]; ext i; simp [coordAct, hσ0]

theorem pointwiseAct_id {d dc : ℕ} (v : SpatialL2 d dc) :
    pointwiseAct id LipschitzWith.id v = v := by
  ext1
  filter_upwards [pointwiseAct_coeFn id LipschitzWith.id v] with x hx
  rw [hx]; ext i; simp [coordAct]

/-- Componentwise activation $L^2$-Lipschitz bound
$\|\sigma \circ v - \sigma \circ w\|_{L^2} \le L_\sigma \|v - w\|_{L^2}$. -/
theorem norm_pointwiseAct_sub_le {d dc : ℕ} {σ : ℝ → ℝ} {Lσ : ℝ≥0}
    (hσ : LipschitzWith Lσ σ) (v w : SpatialL2 d dc) :
    ‖pointwiseAct σ hσ v - pointwiseAct σ hσ w‖ ≤ (Lσ : ℝ) * ‖v - w‖ := by
  have hae : ∀ᵐ x ∂(cubeMeasure d),
      ‖(pointwiseAct σ hσ v - pointwiseAct σ hσ w) x‖ ≤ (Lσ : ℝ) * ‖(v - w) x‖ := by
    filter_upwards [Lp.coeFn_sub (pointwiseAct σ hσ v) (pointwiseAct σ hσ w),
      pointwiseAct_coeFn σ hσ v, pointwiseAct_coeFn σ hσ w, Lp.coeFn_sub v w]
      with x hsub1 h1 h2 hsub2
    rw [hsub1, Pi.sub_apply, h1, h2, hsub2, Pi.sub_apply]
    exact norm_coordAct_sub_le hσ (v x) (w x)
  have he : eLpNorm (pointwiseAct σ hσ v - pointwiseAct σ hσ w) 2 (cubeMeasure d) ≤
      ENNReal.ofReal (Lσ : ℝ) * eLpNorm (v - w) 2 (cubeMeasure d) := by
    have hae2 : ∀ᵐ x ∂(cubeMeasure d),
        ‖(pointwiseAct σ hσ v - pointwiseAct σ hσ w) x‖ ≤ ‖(Lσ : ℝ) • ((v - w) x)‖ := by
      filter_upwards [hae] with x hx
      refine hx.trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg Lσ.coe_nonneg]
    have hmono : eLpNorm (⇑(pointwiseAct σ hσ v - pointwiseAct σ hσ w)) 2 (cubeMeasure d) ≤
        eLpNorm (fun x ↦ (Lσ : ℝ) • ((v - w) x)) 2 (cubeMeasure d) :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae2
    refine hmono.trans_eq ?_
    have hsm : eLpNorm (fun x ↦ (Lσ : ℝ) • ((v - w) x)) 2 (cubeMeasure d) =
        ‖(Lσ : ℝ)‖ₑ * eLpNorm (fun x ↦ (v - w) x) 2 (cubeMeasure d) :=
      eLpNorm_const_smul (Lσ : ℝ) (fun x ↦ (v - w) x) 2 (cubeMeasure d)
    rw [hsm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg Lσ.coe_nonneg]
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (pointwiseAct σ hσ v - pointwiseAct σ hσ w) 2 (cubeMeasure d)).toReal
      ≤ (ENNReal.ofReal (Lσ : ℝ) * eLpNorm (v - w) 2 (cubeMeasure d)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Lp.eLpNorm_ne_top (v - w))) he
    _ = (Lσ : ℝ) * (eLpNorm (v - w) 2 (cubeMeasure d)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Lσ.coe_nonneg]

/-- Standard canonical activation instances: `Real.tanh` and ReLU `fun t ↦ max 0 t` are
$1$-Lipschitz. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hd : Differentiable ℝ Real.tanh := fun t ↦ (Real.hasDerivAt_tanh t).differentiableAt
  have hbd : ∀ t : ℝ, ‖deriv Real.tanh t‖₊ ≤ 1 := fun t ↦ by
    rw [Real.deriv_tanh]; have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)
  simpa using (lipschitzWith_of_nnNorm_deriv_le hd hbd).dist_le_mul x y

theorem lipschitzWith_relu : LipschitzWith 1 (fun t : ℝ ↦ max 0 t) :=
  LipschitzWith.id.const_max 0

/-- Single hidden FNO layer $\mathcal{L}_\ell(v; \theta_\ell) = \sigma(W v + K v + b)$. -/
def evalLayer {d dc κ : ℕ} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (θ : FNOLayerParams d dc κ) (v : SpatialL2 d dc) : SpatialL2 d dc :=
  pointwiseAct σ hσ (pointwiseMat θ.W v + spectralConv θ.Phat v + spectralBias θ.bhat)

theorem evalLayer_def {d dc κ : ℕ} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (θ : FNOLayerParams d dc κ) (v : SpatialL2 d dc) :
    evalLayer σ hσ θ v =
      pointwiseAct σ hσ (pointwiseMat θ.W v + spectralConv θ.Phat v + spectralBias θ.bhat) := by
  rfl

theorem evalLayer_zero {d dc κ : ℕ} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (hσ0 : σ 0 = 0) : evalLayer σ hσ (0 : FNOLayerParams d dc κ) 0 = 0 := by
  rw [evalLayer, zero_W, zero_Phat, zero_bhat, pointwiseMat_zero_mat, spectralConv_zero_arg,
    spectralBias_zero, zero_add, zero_add, pointwiseAct_zero σ hσ hσ0]

/-- Prefix composition $\mathcal{L}_{\le \ell}(u) = \mathcal{L}_\ell \circ \dots \circ
\mathcal{L}_1 \circ P(u)$. -/
def evalPrefix {arch : FNOArch} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (θ : FNOParams arch) : ℕ → SpatialL2 arch.d arch.din → SpatialL2 arch.d arch.dc
  | 0, u => pointwiseMat θ.lift u
  | ℓ + 1, u =>
    if hℓ : ℓ < arch.L then
      evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) (evalPrefix σ hσ θ ℓ u)
    else
      evalPrefix σ hσ θ ℓ u

theorem evalPrefix_one_of_pos {arch : FNOArch} (hL : 0 < arch.L) (σ : ℝ → ℝ) {Lσ : ℝ≥0}
    (hσ : LipschitzWith Lσ σ) (θ : FNOParams arch) (u : SpatialL2 arch.d arch.din) :
    evalPrefix σ hσ θ 1 u = evalLayer σ hσ (θ.layers ⟨0, hL⟩) (pointwiseMat θ.lift u) := by
  simp [evalPrefix, hL]

/-- Full Fourier Neural Operator evaluation $\Psi(u; \theta) = Q \circ \mathcal{L}_L \circ \dots
\circ \mathcal{L}_1 \circ P(u)$. -/
def evalFNO {arch : FNOArch} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (θ : FNOParams arch) (u : SpatialL2 arch.d arch.din) : SpatialL2 arch.d arch.dout :=
  pointwiseMat θ.proj (evalPrefix σ hσ θ arch.L u)

theorem evalFNO_def {arch : FNOArch} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (θ : FNOParams arch) (u : SpatialL2 arch.d arch.din) :
    evalFNO σ hσ θ u = pointwiseMat θ.proj (evalPrefix σ hσ θ arch.L u) := by rfl

theorem evalFNO_zero {arch : FNOArch} (σ : ℝ → ℝ) {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    (hσ0 : σ 0 = 0) (u : SpatialL2 arch.d arch.din) :
    evalFNO σ hσ (0 : FNOParams arch) u = 0 := by
  have hpre : ∀ ℓ : ℕ, evalPrefix σ hσ (0 : FNOParams arch) ℓ u = 0 := by
    intro ℓ; induction ℓ with
    | zero => exact pointwiseMat_zero_mat u
    | succ ℓ ih =>
      simp only [evalPrefix, ih]; split_ifs
      · rw [zero_layers]; exact evalLayer_zero σ hσ hσ0
      · rfl
  rw [evalFNO, hpre arch.L, zero_proj]; exact pointwiseMat_zero_mat 0

/-- Hidden-layer state-Lipschitz bound
$\|\mathcal{L}_\ell(v; \theta_\ell) - \mathcal{L}_\ell(w; \theta_\ell)\|_{L^2} \le
2 d_c B \|v - w\|_{L^2}$ when $\|\theta_\ell\|_\infty \le B$ and $\mathrm{Lip}(\sigma) \le 1$. -/
theorem norm_evalLayer_sub_le {d dc κ : ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    {θ : FNOLayerParams d dc κ} {B : ℝ} (hθ : ‖θ‖ ≤ B) (v w : SpatialL2 d dc) :
    ‖evalLayer σ hσ θ v - evalLayer σ hσ θ w‖ ≤ 2 * (dc : ℝ) * B * ‖v - w‖ := by
  rw [evalLayer, evalLayer]
  have h1 := norm_pointwiseAct_sub_le hσ
    (pointwiseMat θ.W v + spectralConv θ.Phat v + spectralBias θ.bhat)
    (pointwiseMat θ.W w + spectralConv θ.Phat w + spectralBias θ.bhat)
  simp only [NNReal.coe_one, one_mul] at h1
  rw [show (pointwiseMat θ.W v + spectralConv θ.Phat v + spectralBias θ.bhat) -
      (pointwiseMat θ.W w + spectralConv θ.Phat w + spectralBias θ.bhat) =
      (pointwiseMat θ.W v - pointwiseMat θ.W w) +
        (spectralConv θ.Phat v - spectralConv θ.Phat w) by abel] at h1
  have hW : ‖pointwiseMat θ.W v - pointwiseMat θ.W w‖ ≤ (dc : ℝ) * B * ‖v - w‖ := by
    refine (norm_pointwiseMat_sub_le θ.W v w).trans ?_; simp only [max_self]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_W_le_layer θ).trans hθ) (Nat.cast_nonneg _))
      (norm_nonneg _)
  have hP : ‖spectralConv θ.Phat v - spectralConv θ.Phat w‖ ≤ (dc : ℝ) * B * ‖v - w‖ :=
    (norm_spectralConv_sub_le θ.Phat_neg v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_Phat_le_layer θ).trans hθ) (Nat.cast_nonneg _))
      (norm_nonneg _))
  calc ‖pointwiseAct σ hσ _ - pointwiseAct σ hσ _‖
      ≤ ‖pointwiseMat θ.W v - pointwiseMat θ.W w‖ +
          ‖spectralConv θ.Phat v - spectralConv θ.Phat w‖ := h1.trans (norm_add_le _ _)
    _ ≤ 2 * (dc : ℝ) * B * ‖v - w‖ := by linarith

private lemma norm_evalLayer_param_sub_sharp {d dc κ : ℕ} {σ : ℝ → ℝ}
    (hσ : LipschitzWith 1 σ) (θ θ' : FNOLayerParams d dc κ) (v : SpatialL2 d dc) :
    ‖evalLayer σ hσ θ v - evalLayer σ hσ θ' v‖ ≤
      (2 * (dc : ℝ) * ‖v‖ + Real.sqrt dc * ((2 * κ : ℝ) ^ ((d : ℝ) / 2))) * ‖θ - θ'‖ := by
  rw [evalLayer, evalLayer]
  have h1 := norm_pointwiseAct_sub_le hσ
    (pointwiseMat θ.W v + spectralConv θ.Phat v + spectralBias θ.bhat)
    (pointwiseMat θ'.W v + spectralConv θ'.Phat v + spectralBias θ'.bhat)
  simp only [NNReal.coe_one, one_mul] at h1
  rw [show (pointwiseMat θ.W v + spectralConv θ.Phat v + spectralBias θ.bhat) -
      (pointwiseMat θ'.W v + spectralConv θ'.Phat v + spectralBias θ'.bhat) =
      pointwiseMat (θ.W - θ'.W) v + spectralConv (θ.Phat - θ'.Phat) v +
        spectralBias (θ.bhat - θ'.bhat) by
    rw [← pointwiseMat_sub_mat, ← spectralConv_sub_param, ← spectralBias_sub]; abel] at h1
  have hW : ‖pointwiseMat (θ.W - θ'.W) v‖ ≤ (dc : ℝ) * ‖θ - θ'‖ * ‖v‖ := by
    have h0 := norm_pointwiseMat_sub_le (θ.W - θ'.W) v 0
    rw [pointwiseMat_zero_arg, sub_zero, sub_zero, max_self] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_W_le_layer (θ - θ')) (Nat.cast_nonneg _)) (norm_nonneg _))
  have hP : ‖spectralConv (θ.Phat - θ'.Phat) v‖ ≤ (dc : ℝ) * ‖θ - θ'‖ * ‖v‖ :=
    (norm_spectralConv_le (θ - θ').Phat_neg v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_Phat_le_layer (θ - θ')) (Nat.cast_nonneg _))
      (norm_nonneg _))
  have hb : ‖spectralBias (θ.bhat - θ'.bhat)‖ ≤
      Real.sqrt dc * ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) * ‖θ - θ'‖ :=
    (norm_spectralBias_le (θ - θ').bhat_neg).trans (mul_le_mul_of_nonneg_left
      (norm_bhat_le_layer (θ - θ')) (by positivity))
  calc ‖pointwiseAct σ hσ _ - pointwiseAct σ hσ _‖
      ≤ (‖pointwiseMat (θ.W - θ'.W) v‖ + ‖spectralConv (θ.Phat - θ'.Phat) v‖) +
          ‖spectralBias (θ.bhat - θ'.bhat)‖ :=
        h1.trans ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    _ ≤ (2 * (dc : ℝ) * ‖v‖ + Real.sqrt dc * ((2 * κ : ℝ) ^ ((d : ℝ) / 2))) * ‖θ - θ'‖ := by
        linarith

/-- Hidden-layer parameter-Lipschitz bound
$\|\mathcal{L}_\ell(v; \theta_\ell) - \mathcal{L}_\ell(v; \theta_\ell')\|_{L^2} \le
3 d_c (2\kappa)^{d/2} \max(1, \|v\|_{L^2}) \|\theta_\ell - \theta_\ell'\|_\infty$
for $\kappa \ge 1$ and $1$-Lipschitz $\sigma$. -/
theorem norm_evalLayer_param_sub_le {d dc κ : ℕ} (hκ : 1 ≤ κ) {σ : ℝ → ℝ}
    (hσ : LipschitzWith 1 σ) (θ θ' : FNOLayerParams d dc κ) (v : SpatialL2 d dc) :
    ‖evalLayer σ hσ θ v - evalLayer σ hσ θ' v‖ ≤
      3 * (dc : ℝ) * ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) * max 1 ‖v‖ * ‖θ - θ'‖ := by
  have hk1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hk_ge : (1 : ℝ) ≤ (2 * κ : ℝ) ^ ((d : ℝ) / 2) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hsqrt_le : Real.sqrt dc ≤ (dc : ℝ) := by
    by_cases hdc : dc = 0
    · subst hdc; simp
    · have hdc1 : (1 : ℝ) ≤ dc := by exact_mod_cast Nat.pos_of_ne_zero hdc
      exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith⟩
  have hA : (dc : ℝ) * ‖v‖ ≤ (dc : ℝ) * ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) * max 1 ‖v‖ := by
    have hm : ‖v‖ ≤ ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) * max 1 ‖v‖ := by
      calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
        _ ≤ _ := mul_le_mul hk_ge (le_max_right 1 ‖v‖) (norm_nonneg _) (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg dc)
  have hB : Real.sqrt dc * ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) ≤
      (dc : ℝ) * ((2 * κ : ℝ) ^ ((d : ℝ) / 2)) * max 1 ‖v‖ :=
    (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (le_max_left 1 ‖v‖))
  exact (norm_evalLayer_param_sub_sharp hσ θ θ' v).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma norm_evalPrefix_sharp {arch : FNOArch} (hdc : 1 ≤ arch.dc) (hdin : arch.din ≤ arch.dc)
    {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {θ : FNOParams arch} {B : ℝ} (hB : 1 ≤ B) (hθ : ‖θ‖ ≤ B) (u : SpatialL2 arch.d arch.din) :
    ∀ ℓ : ℕ, ‖evalPrefix σ hσ θ ℓ u‖ ≤
      (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) * ‖u‖ +
        (1 / 2 : ℝ) * ((2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) - 2 * (arch.dc : ℝ) * B) *
          (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)
  | 0 => by
    change ‖pointwiseMat θ.lift u‖ ≤ _
    have hW := norm_pointwiseMat_sub_le θ.lift u 0
    rw [pointwiseMat_zero_arg, sub_zero, sub_zero,
      max_eq_left (by exact_mod_cast hdin : (arch.din : ℝ) ≤ arch.dc)] at hW
    have h1 : ‖pointwiseMat θ.lift u‖ ≤ (arch.dc : ℝ) * B * ‖u‖ :=
      hW.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((norm_lift_le θ).trans hθ) (Nat.cast_nonneg _)) (norm_nonneg _))
    exact h1.trans_eq (by simp only [zero_add, pow_one, sub_self, mul_zero]; ring)
  | ℓ + 1 => by
    have ih := norm_evalPrefix_sharp hdc hdin hσ hσ0 hB hθ u ℓ
    have hdc1 : (1 : ℝ) ≤ arch.dc := by exact_mod_cast hdc
    have hC0 : (2 : ℝ) ≤ 2 * (arch.dc : ℝ) * B := by nlinarith
    have hpow : (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) ≤ (2 * (arch.dc : ℝ) * B) ^ (ℓ + 2) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    by_cases hℓ : ℓ < arch.L
    · rw [show evalPrefix σ hσ θ (ℓ + 1) u =
          evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) (evalPrefix σ hσ θ ℓ u) by
        simp [evalPrefix, hℓ]]
      set v := evalPrefix σ hσ θ ℓ u; set C0 : ℝ := 2 * (arch.dc : ℝ) * B
      have h0norm : ‖evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) 0‖ ≤
          Real.sqrt arch.dc * ((2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * B := by
        rw [show evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) 0 =
            pointwiseAct σ hσ (spectralBias (θ.layers ⟨ℓ, hℓ⟩).bhat) by
          rw [evalLayer, pointwiseMat_zero_arg, spectralConv_zero_arg, zero_add, zero_add]]
        have hact := norm_pointwiseAct_sub_le hσ (spectralBias (θ.layers ⟨ℓ, hℓ⟩).bhat) 0
        rw [pointwiseAct_zero σ hσ hσ0, sub_zero, sub_zero, NNReal.coe_one, one_mul] at hact
        exact hact.trans ((norm_spectralBias_le (θ.layers ⟨ℓ, hℓ⟩).bhat_neg).trans
          (mul_le_mul_of_nonneg_left
            ((norm_bhat_le_layer _).trans ((norm_layers_le θ ⟨ℓ, hℓ⟩).trans hθ)) (by positivity)))
      have hlip := norm_evalLayer_sub_le hσ ((norm_layers_le θ ⟨ℓ, hℓ⟩).trans hθ) v 0
      rw [sub_zero] at hlip
      have hsqrt_le : Real.sqrt arch.dc ≤ (arch.dc : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith⟩
      have hb_le : Real.sqrt arch.dc * ((2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * B ≤
          (1 / 2 : ℝ) * C0 * (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) := by
        have h1 : Real.sqrt arch.dc * B ≤ (arch.dc : ℝ) * B :=
          mul_le_mul_of_nonneg_right hsqrt_le (by linarith)
        rw [mul_right_comm]
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by simp only [C0]; ring)
      have htri : ‖evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) v‖ ≤
          C0 * ‖v‖ + (1 / 2 : ℝ) * C0 * (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) := by
        calc ‖evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) v‖
            = ‖(evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) v -
                evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) 0) +
                evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) v -
                evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) 0‖ +
                ‖evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) 0‖ := norm_add_le _ _
          _ ≤ C0 * ‖v‖ + (1 / 2 : ℝ) * C0 * (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) :=
              add_le_add hlip (h0norm.trans hb_le)
      have hC0_sq : C0 ≤ C0 ^ 2 - C0 := by nlinarith
      have hpow_succ : C0 ^ (ℓ + 2) = C0 * C0 ^ (ℓ + 1) := by rw [pow_succ']
      calc ‖evalLayer σ hσ (θ.layers ⟨ℓ, hℓ⟩) v‖
          ≤ C0 * ((1 / 2 : ℝ) * C0 ^ (ℓ + 1) * ‖u‖ +
              (1 / 2 : ℝ) * (C0 ^ (ℓ + 1) - C0) * (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) +
              (1 / 2 : ℝ) * C0 * (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) :=
            htri.trans (add_le_add_left (mul_le_mul_of_nonneg_left ih (by linarith)) _)
        _ = (1 / 2 : ℝ) * (C0 * C0 ^ (ℓ + 1)) * ‖u‖ +
              (1 / 2 : ℝ) * (C0 * C0 ^ (ℓ + 1) - (C0 ^ 2 - C0)) *
                (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) := by ring
        _ ≤ (1 / 2 : ℝ) * C0 ^ (ℓ + 2) * ‖u‖ +
              (1 / 2 : ℝ) * (C0 ^ (ℓ + 2) - C0) * (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) := by
            rw [← hpow_succ]
            have hkp : 0 ≤ (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) := by positivity
            nlinarith
    · rw [show evalPrefix σ hσ θ (ℓ + 1) u = evalPrefix σ hσ θ ℓ u by simp [evalPrefix, hℓ]]
      exact ih.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hpow _) (by norm_num)) (by positivity)))

/-- Sharpened intermediate prefix bound:
$\|\mathcal{L}_{\le \ell}(u)\|_{L^2} \le \frac{1}{2} (2 d_c B)^{\ell + 1}
(\|u\|_{L^2} + (2\kappa)^{d/2})$. -/
theorem norm_evalPrefix_le {arch : FNOArch} (hdc : 1 ≤ arch.dc) (hdin : arch.din ≤ arch.dc)
    {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {θ : FNOParams arch} {B : ℝ} (hB : 1 ≤ B) (hθ : ‖θ‖ ≤ B) (u : SpatialL2 arch.d arch.din)
    (ℓ : ℕ) :
    ‖evalPrefix σ hσ θ ℓ u‖ ≤
      (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) := by
  have hsh := norm_evalPrefix_sharp hdc hdin hσ hσ0 hB hθ u ℓ
  have hsub : (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) - 2 * (arch.dc : ℝ) * B ≤
      (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) := by
    linarith [show (0 : ℝ) ≤ 2 * (arch.dc : ℝ) * B by positivity]
  refine hsh.trans ?_
  calc (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) * ‖u‖ +
        (1 / 2 : ℝ) * ((2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) - 2 * (arch.dc : ℝ) * B) *
          (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)
      ≤ (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) * ‖u‖ +
          (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) *
            (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) := by gcongr
    _ = _ := by ring

/-- Output norm bound $\|\Psi(u; \theta)\|_{L^2} \le (2 d_c B)^{L + 2} (\|u\|_{L^2} +
(2\kappa)^{d/2})$ for $B \ge 1$, $\|\theta\|_\infty \le B$, $d_{\mathrm{in}}, d_{\mathrm{out}}
\le d_c$, $1 \le d_c$, and $1$-Lipschitz $\sigma$ with $\sigma(0) = 0$. -/
theorem norm_evalFNO_le {arch : FNOArch} (hdc : 1 ≤ arch.dc) (hdin : arch.din ≤ arch.dc)
    (hdout : arch.dout ≤ arch.dc) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {θ : FNOParams arch} {B : ℝ} (hB : 1 ≤ B) (hθ : ‖θ‖ ≤ B) (u : SpatialL2 arch.d arch.din) :
    ‖evalFNO σ hσ θ u‖ ≤
      (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) := by
  rw [evalFNO]
  have hQ := norm_pointwiseMat_sub_le θ.proj (evalPrefix σ hσ θ arch.L u) 0
  rw [pointwiseMat_zero_arg, sub_zero, sub_zero,
    max_eq_right (by exact_mod_cast hdout : (arch.dout : ℝ) ≤ arch.dc)] at hQ
  have h1 := (hQ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_proj_le θ).trans hθ) (Nat.cast_nonneg _)) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (norm_evalPrefix_le hdc hdin hσ hσ0 hB hθ u arch.L) (by positivity))
  rw [show (arch.dc : ℝ) * B * ((1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 1) *
      (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2))) =
      (1 / 4 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) by
    rw [show arch.L + 2 = (arch.L + 1) + 1 by ring, pow_succ]; ring] at h1
  linarith [show 0 ≤ (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
    (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) by positivity]

private lemma evalPrefix_input_sub_of_le {arch : FNOArch} (hdc : 1 ≤ arch.dc)
    (hdin : arch.din ≤ arch.dc) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    {θ : FNOParams arch} {B : ℝ} (hB : 1 ≤ B) (hθ : ‖θ‖ ≤ B) (u u' : SpatialL2 arch.d arch.din) :
    ∀ ℓ : ℕ, ℓ ≤ arch.L →
      ‖evalPrefix σ hσ θ ℓ u - evalPrefix σ hσ θ ℓ u'‖ ≤
        ((arch.dc : ℝ) * B) * (2 * (arch.dc : ℝ) * B) ^ ℓ * ‖u - u'‖
  | 0, _ => by
    change ‖pointwiseMat θ.lift u - pointwiseMat θ.lift u'‖ ≤ _
    have hW := norm_pointwiseMat_sub_le θ.lift u u'
    rw [max_eq_left (by exact_mod_cast hdin : (arch.din : ℝ) ≤ arch.dc)] at hW
    rw [pow_zero, mul_one]
    exact hW.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_lift_le θ).trans hθ) (Nat.cast_nonneg _)) (norm_nonneg _))
  | ℓ + 1, hℓ => by
    have hℓ_lt : ℓ < arch.L := hℓ
    have ih := evalPrefix_input_sub_of_le hdc hdin hσ hB hθ u u' ℓ hℓ_lt.le
    rw [show evalPrefix σ hσ θ (ℓ + 1) u =
        evalLayer σ hσ (θ.layers ⟨ℓ, hℓ_lt⟩) (evalPrefix σ hσ θ ℓ u) by
      simp [evalPrefix, hℓ_lt],
      show evalPrefix σ hσ θ (ℓ + 1) u' =
        evalLayer σ hσ (θ.layers ⟨ℓ, hℓ_lt⟩) (evalPrefix σ hσ θ ℓ u') by
      simp [evalPrefix, hℓ_lt]]
    exact ((norm_evalLayer_sub_le hσ ((norm_layers_le θ ⟨ℓ, hℓ_lt⟩).trans hθ) _ _).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq (by rw [pow_succ']; ring)

/-- Input-Lipschitz bound for fixed parameters $\theta$ with $\|\theta\|_\infty \le B$:
$\|\Psi(u; \theta) - \Psi(u'; \theta)\|_{L^2} \le (2 d_c B)^{L + 2} \|u - u'\|_{L^2}$
(independent of whether $\sigma(0) = 0$). -/
theorem norm_evalFNO_input_sub_le {arch : FNOArch} (hdc : 1 ≤ arch.dc) (hdin : arch.din ≤ arch.dc)
    (hdout : arch.dout ≤ arch.dc) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    {θ : FNOParams arch} {B : ℝ} (hB : 1 ≤ B) (hθ : ‖θ‖ ≤ B) (u u' : SpatialL2 arch.d arch.din) :
    ‖evalFNO σ hσ θ u - evalFNO σ hσ θ u'‖ ≤
      (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) * ‖u - u'‖ := by
  rw [evalFNO, evalFNO]
  have hQ := norm_pointwiseMat_sub_le θ.proj
    (evalPrefix σ hσ θ arch.L u) (evalPrefix σ hσ θ arch.L u')
  rw [max_eq_right (by exact_mod_cast hdout : (arch.dout : ℝ) ≤ arch.dc)] at hQ
  have hdcB : 0 ≤ (arch.dc : ℝ) * B := by positivity
  have h1 : ‖pointwiseMat θ.proj (evalPrefix σ hσ θ arch.L u) -
      pointwiseMat θ.proj (evalPrefix σ hσ θ arch.L u')‖ ≤
      ((arch.dc : ℝ) * B) ^ 2 * (2 * (arch.dc : ℝ) * B) ^ arch.L * ‖u - u'‖ :=
    ((hQ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((norm_proj_le θ).trans hθ)
      (Nat.cast_nonneg _)) (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
      (evalPrefix_input_sub_of_le hdc hdin hσ hB hθ u u' arch.L le_rfl) hdcB)).trans_eq
      (by ring)
  have hmul : ((arch.dc : ℝ) * B) ^ 2 * (2 * (arch.dc : ℝ) * B) ^ arch.L ≤
      (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) := by
    rw [pow_add, mul_comm ((2 * (arch.dc : ℝ) * B) ^ arch.L) _]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdcB (by linarith) 2)
      (pow_nonneg (by linarith) _)
  exact h1.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))

private lemma evalPrefix_sub_of_le {arch : FNOArch} (hdc : 1 ≤ arch.dc) (hdin : arch.din ≤ arch.dc)
    {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0) {θ θ' : FNOParams arch} {B : ℝ}
    (hB : 1 ≤ B) (hθ : ‖θ‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) (u : SpatialL2 arch.d arch.din) :
    ∀ ℓ : ℕ, ℓ ≤ arch.L →
      ‖evalPrefix σ hσ θ ℓ u - evalPrefix σ hσ θ' ℓ u‖ ≤
        ((ℓ : ℝ) + 1) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) *
          (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖
  | 0, _ => by
    change ‖pointwiseMat θ.lift u - pointwiseMat θ'.lift u‖ ≤ _
    rw [pointwiseMat_sub_mat]
    have hW := norm_pointwiseMat_sub_le (θ.lift - θ'.lift) u 0
    rw [pointwiseMat_zero_arg, sub_zero, sub_zero,
      max_eq_left (by exact_mod_cast hdin : (arch.din : ℝ) ≤ arch.dc)] at hW
    have h1 : ‖pointwiseMat (θ.lift - θ'.lift) u‖ ≤ (arch.dc : ℝ) * ‖u‖ * ‖θ - θ'‖ :=
      (hW.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_lift_le (θ - θ')) (Nat.cast_nonneg _))
        (norm_nonneg _))).trans_eq (by ring)
    have hdu : (arch.dc : ℝ) * ‖u‖ ≤ 2 * (arch.dc : ℝ) * B *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) :=
      (mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ arch.dc by positivity])
        (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    exact h1.trans ((mul_le_mul_of_nonneg_right hdu (norm_nonneg _)).trans_eq
      (by simp only [zero_add, pow_one]; ring))
  | ℓ + 1, hℓ => by
    have hℓ_lt : ℓ < arch.L := hℓ
    have ih := evalPrefix_sub_of_le hdc hdin hσ hσ0 hB hθ hθ' u ℓ hℓ_lt.le
    rw [show evalPrefix σ hσ θ (ℓ + 1) u =
        evalLayer σ hσ (θ.layers ⟨ℓ, hℓ_lt⟩) (evalPrefix σ hσ θ ℓ u) by
      simp [evalPrefix, hℓ_lt],
      show evalPrefix σ hσ θ' (ℓ + 1) u =
        evalLayer σ hσ (θ'.layers ⟨ℓ, hℓ_lt⟩) (evalPrefix σ hσ θ' ℓ u) by
      simp [evalPrefix, hℓ_lt]]
    set v := evalPrefix σ hσ θ ℓ u; set v' := evalPrefix σ hσ θ' ℓ u
    have hlip := norm_evalLayer_sub_le hσ ((norm_layers_le θ ⟨ℓ, hℓ_lt⟩).trans hθ) v v'
    have hpar := norm_evalLayer_param_sub_sharp hσ (θ.layers ⟨ℓ, hℓ_lt⟩) (θ'.layers ⟨ℓ, hℓ_lt⟩) v'
    have hv'_bd := norm_evalPrefix_le hdc hdin hσ hσ0 hB hθ' u ℓ
    have hdc1 : (1 : ℝ) ≤ arch.dc := by exact_mod_cast hdc
    have hsqrt_le : Real.sqrt arch.dc ≤ (arch.dc : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith⟩
    have hterm1 : ‖evalLayer σ hσ (θ.layers ⟨ℓ, hℓ_lt⟩) v -
          evalLayer σ hσ (θ.layers ⟨ℓ, hℓ_lt⟩) v'‖ ≤
        ((ℓ : ℝ) + 1) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 2) *
          (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ :=
      (hlip.trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq
        (by rw [show ℓ + 2 = (ℓ + 1) + 1 by ring, pow_succ']; ring)
    have hterm2 : ‖evalLayer σ hσ (θ.layers ⟨ℓ, hℓ_lt⟩) v' -
          evalLayer σ hσ (θ'.layers ⟨ℓ, hℓ_lt⟩) v'‖ ≤
        (2 * (arch.dc : ℝ) * B) ^ (ℓ + 2) *
          (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ := by
      refine hpar.trans ?_
      have hdcB : (arch.dc : ℝ) ≤ (arch.dc : ℝ) * B := le_mul_of_one_le_right (by positivity) hB
      have hpow1 : (1 : ℝ) ≤ (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) := one_le_pow₀ (by nlinarith)
      have h1 : 2 * (arch.dc : ℝ) * ‖v'‖ ≤ (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 2) *
          (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) := by
        calc 2 * (arch.dc : ℝ) * ‖v'‖
            ≤ (arch.dc : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) *
                (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) := by
              nlinarith [mul_le_mul_of_nonneg_left hv'_bd (by positivity : 0 ≤ 2 * (arch.dc : ℝ))]
          _ ≤ ((arch.dc : ℝ) * B) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) *
                (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) := by gcongr
          _ = _ := by rw [show ℓ + 2 = (ℓ + 1) + 1 by ring, pow_succ]; ring
      have h2 : Real.sqrt arch.dc * ((2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) ≤
          (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 2) *
            (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) := by
        have hdb1 : Real.sqrt arch.dc ≤ (arch.dc : ℝ) * B := hsqrt_le.trans hdcB
        have hκ_le : (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) ≤
            ‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) := le_add_of_nonneg_left (norm_nonneg _)
        calc Real.sqrt arch.dc * ((2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2))
            ≤ ((arch.dc : ℝ) * B) * (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hdb1 (by positivity)
          _ ≤ ((arch.dc : ℝ) * B) * (2 * (arch.dc : ℝ) * B) ^ (ℓ + 1) *
                (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) :=
              (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hpow1)
                (by positivity)).trans (mul_le_mul_of_nonneg_left hκ_le (by positivity))
          _ = _ := by rw [show ℓ + 2 = (ℓ + 1) + 1 by ring, pow_succ]; ring
      exact mul_le_mul ((add_le_add h1 h2).trans_eq (by ring))
        (norm_layers_le (θ - θ') ⟨ℓ, hℓ_lt⟩) (norm_nonneg _) (by positivity)
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hterm1 hterm2)).trans_eq
      (by push_cast; ring)

/-- Local parameter-Lipschitz bound for $\theta, \theta' \in \overline{B}_B(0)$ ($B \ge 1$):
$\|\Psi(u; \theta) - \Psi(u; \theta')\|_{L^2} \le (L + 2) (2 d_c B)^{L + 2}
(\|u\|_{L^2} + (2\kappa)^{d/2}) \|\theta - \theta'\|_\infty$. -/
theorem norm_evalFNO_param_sub_le {arch : FNOArch} (hdc : 1 ≤ arch.dc)
    (hdin : arch.din ≤ arch.dc) (hdout : arch.dout ≤ arch.dc)
    {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {θ θ' : FNOParams arch} {B : ℝ} (hB : 1 ≤ B) (hθ : ‖θ‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (u : SpatialL2 arch.d arch.din) :
    ‖evalFNO σ hσ θ u - evalFNO σ hσ θ' u‖ ≤
      ((arch.L : ℝ) + 2) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ := by
  rw [evalFNO, evalFNO]
  set v := evalPrefix σ hσ θ arch.L u; set v' := evalPrefix σ hσ θ' arch.L u
  have hmax : max (arch.dout : ℝ) (arch.dc : ℝ) = (arch.dc : ℝ) :=
    max_eq_right (by exact_mod_cast hdout)
  have hQ1 : ‖pointwiseMat θ.proj v - pointwiseMat θ.proj v'‖ ≤ (arch.dc : ℝ) * B * ‖v - v'‖ := by
    have hW := norm_pointwiseMat_sub_le θ.proj v v'; rw [hmax] at hW
    exact hW.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_proj_le θ).trans hθ) (Nat.cast_nonneg _)) (norm_nonneg _))
  have hterm1 : ‖pointwiseMat θ.proj v - pointwiseMat θ.proj v'‖ ≤
      (1 / 2 : ℝ) * ((arch.L : ℝ) + 1) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ :=
    (hQ1.trans (mul_le_mul_of_nonneg_left
      (evalPrefix_sub_of_le hdc hdin hσ hσ0 hB hθ hθ' u arch.L le_rfl) (by positivity))).trans_eq
      (by rw [show arch.L + 2 = (arch.L + 1) + 1 by ring, pow_succ]; ring)
  have hQ2 : ‖pointwiseMat θ.proj v' - pointwiseMat θ'.proj v'‖ ≤
      (arch.dc : ℝ) * ‖θ - θ'‖ * ‖v'‖ := by
    rw [pointwiseMat_sub_mat]
    have hW := norm_pointwiseMat_sub_le (θ.proj - θ'.proj) v' 0
    rw [pointwiseMat_zero_arg, sub_zero, sub_zero, hmax] at hW
    exact hW.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_proj_le (θ - θ')) (Nat.cast_nonneg _)) (norm_nonneg _))
  have hv'_bd := norm_evalPrefix_le hdc hdin hσ hσ0 hB hθ' u arch.L
  have hterm2 : ‖pointwiseMat θ.proj v' - pointwiseMat θ'.proj v'‖ ≤
      (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ := by
    refine hQ2.trans ?_
    have hdb : (arch.dc : ℝ) ≤ (arch.dc : ℝ) * B := le_mul_of_one_le_right (by positivity) hB
    calc (arch.dc : ℝ) * ‖θ - θ'‖ * ‖v'‖
        ≤ ((arch.dc : ℝ) * B) * ‖θ - θ'‖ * ((1 / 2 : ℝ) *
            (2 * (arch.dc : ℝ) * B) ^ (arch.L + 1) *
            (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2))) := by gcongr
      _ = (1 / 4 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
            (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ := by
          rw [show arch.L + 2 = (arch.L + 1) + 1 by ring, pow_succ]; ring
      _ ≤ _ := by linarith [show 0 ≤ (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
          (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ by positivity]
  have hsum := ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hterm1 hterm2)).trans_eq
    (by ring : (1 / 2 : ℝ) * ((arch.L : ℝ) + 1) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ +
      (1 / 2 : ℝ) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ =
      ((1 / 2 : ℝ) * ((arch.L : ℝ) + 2)) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖)
  exact hsum.trans (by
    have hhalf : (1 / 2 : ℝ) * ((arch.L : ℝ) + 2) ≤ (arch.L : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ (arch.L : ℝ) + 2 by positivity]
    have hnonneg : 0 ≤ (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (‖u‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ := by positivity
    gcongr)

/-- Restriction of $\Psi(\cdot; \theta)$ to `𝒦` as a continuous map `C(𝒦, SpatialL2 d dout)`
(for $d_{\mathrm{in}}, d_{\mathrm{out}} \le d_c$ and $1 \le d_c$). -/
@[expose] def evalFNOContinuousMap {arch : FNOArch} (hdc : 1 ≤ arch.dc)
    (hdin : arch.din ≤ arch.dc) (hdout : arch.dout ≤ arch.dc) (σ : ℝ → ℝ)
    (hσ : LipschitzWith 1 σ) (𝒦 : Set (SpatialL2 arch.d arch.din)) (θ : FNOParams arch) :
    C(𝒦, SpatialL2 arch.d arch.dout) where
  toFun u := evalFNO σ hσ θ u.1
  continuous_toFun := by
    set B := max 1 ‖θ‖
    exact (LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact norm_evalFNO_input_sub_le hdc hdin hdout hσ (le_max_left 1 ‖θ‖)
        (le_max_right 1 ‖θ‖) u.1 v.1 :
      LipschitzWith (Real.toNNReal ((2 * (arch.dc : ℝ) * B) ^ (arch.L + 2)))
        (fun u : 𝒦 ↦ evalFNO σ hσ θ u.1)).continuous

@[simp]
theorem evalFNOContinuousMap_apply {arch : FNOArch} (hdc : 1 ≤ arch.dc)
    (hdin : arch.din ≤ arch.dc) (hdout : arch.dout ≤ arch.dc) (σ : ℝ → ℝ)
    (hσ : LipschitzWith 1 σ) (𝒦 : Set (SpatialL2 arch.d arch.din))
    (θ : FNOParams arch) (u : 𝒦) :
    evalFNOContinuousMap hdc hdin hdout σ hσ 𝒦 θ u = evalFNO σ hσ θ u.1 := rfl

theorem evalFNOContinuousMap_zero {arch : FNOArch} (hdc : 1 ≤ arch.dc)
    (hdin : arch.din ≤ arch.dc) (hdout : arch.dout ≤ arch.dc) (σ : ℝ → ℝ)
    (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0) (𝒦 : Set (SpatialL2 arch.d arch.din)) :
    evalFNOContinuousMap hdc hdin hdout σ hσ 𝒦 0 = 0 := by
  ext1 u; exact evalFNO_zero σ hσ hσ0 u.1

/-- Parameter-space Lipschitz constant $(L + 2) (2 d_c B)^{L + 2} (M + (2\kappa)^{d/2})$. -/
def fnoParamLipConst (arch : FNOArch) (B M : ℝ) : ℝ :=
  ((arch.L : ℝ) + 2) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
    (M + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2))

theorem fnoParamLipConst_def (arch : FNOArch) (B M : ℝ) :
    fnoParamLipConst arch B M =
      ((arch.L : ℝ) + 2) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
        (M + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) := by rfl

theorem fnoParamLipConst_nonneg (arch : FNOArch) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    0 ≤ fnoParamLipConst arch B M := by unfold fnoParamLipConst; positivity

/-- On `{θ : FNOParams arch | ‖θ‖ ≤ B}`, $\theta \mapsto \Psi(\cdot; \theta) \in
C(\mathcal{K}; L^2)$ is Lipschitz with constant $(L + 2)(2 d_c B)^{L + 2}(M + (2\kappa)^{d/2})$
whenever $\|u\|_{L^2} \le M$ for all $u \in \mathcal{K}$, $B \ge 1$, and $\sigma(0) = 0$. -/
theorem lipschitzOnWith_evalFNOContinuousMap {arch : FNOArch} (hdc : 1 ≤ arch.dc)
    (hdin : arch.din ≤ arch.dc) (hdout : arch.dout ≤ arch.dc) (σ : ℝ → ℝ)
    (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 arch.d arch.din)} [CompactSpace 𝒦]
    {B M : ℝ} (hB : 1 ≤ B) (hM : 0 ≤ M) (h𝒦 : ∀ u ∈ 𝒦, ‖u‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal (fnoParamLipConst arch B M))
      (evalFNOContinuousMap hdc hdin hdout σ hσ 𝒦)
      (Metric.closedBall (0 : FNOParams arch) B) := by
  have hLipNN : 0 ≤ fnoParamLipConst arch B M := fnoParamLipConst_nonneg arch (by linarith) hM
  refine LipschitzOnWith.of_dist_le_mul fun θ hθ θ' hθ' ↦ ?_
  have hθ_norm : ‖θ‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
  have hθ'_norm : ‖θ'‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ'
  rw [Real.coe_toNNReal _ hLipNN, ContinuousMap.dist_le (mul_nonneg hLipNN dist_nonneg)]
  intro u
  rw [dist_eq_norm, evalFNOContinuousMap_apply, evalFNOContinuousMap_apply]
  have hbd := norm_evalFNO_param_sub_le hdc hdin hdout hσ hσ0 hB hθ_norm hθ'_norm u.1
  have huM : ‖u.1‖ ≤ M := h𝒦 u.1 u.2
  have hmono : ((arch.L : ℝ) + 2) * (2 * (arch.dc : ℝ) * B) ^ (arch.L + 2) *
      (‖u.1‖ + (2 * (arch.κ : ℝ)) ^ ((arch.d : ℝ) / 2)) * ‖θ - θ'‖ ≤
      fnoParamLipConst arch B M * dist θ θ' := by
    rw [fnoParamLipConst, ← dist_eq_norm θ θ']; gcongr
  exact hbd.trans hmono

end Papers.arxiv_2405_15992
end
