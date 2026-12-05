module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuma Furuta, "On the classification of
   duality defects in $c=2$ compact boson CFTs with a discrete group orbifold", arXiv:2412.01319
   (v1), https://arxiv.org/abs/2412.01319, DOI: https://doi.org/10.1007/JHEP06(2025)219.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.TambaraYamagamiZ.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ

/-!
# Core Carriers for Compact Boson Shift Orbifolds and Torus T-Duality

This module re-exports and specializes the canonical mathematical carriers, torus moduli, orbifold
transformations, T-duality operations, $\mathrm{O}(2,2;\mathbb{Z})$ charge generators, and
generalized metric from `PaperLib.Analysis.Complex.TambaraYamagamiZ.Basic` for Yuma Furuta,
*On the classification of duality defects in $c=2$ compact boson CFTs with a discrete group
orbifold* (`arXiv:2412.01319v1`, Section 2 and Section 3.1).

## Main declarations

* `Papers.arxiv_2412_01319.circleMomentum`, `Papers.arxiv_2412_01319.circleOrbifoldRadius`,
  `Papers.arxiv_2412_01319.IsCircleSelfDual`, `Papers.arxiv_2412_01319.circleDefectMatrix`,
  `Papers.arxiv_2412_01319.TambaraYamagamiZ`: $c=1$ compact boson momentum spectrum, shift
  orbifold radius, self-duality predicate, defect charge matrix, and $\mathrm{TY}(\mathbb{Z}_k)$
  fusion algebra carrier.
* `Papers.arxiv_2412_01319.TorusBackground`: $c=2$ target-torus background
  $(\Lambda, B) \in \mathrm{GL}_2(\mathbb{R}) \times \mathfrak{so}(2, \mathbb{R})$ with Gram
  matrix `gramMatrix`, flux `bFlux`, moduli `complexModulus`, `kahlerModulus : ℍ`, and
  `shiftOrbifold`.
* `Papers.arxiv_2412_01319.orbifoldModuli`, `Papers.arxiv_2412_01319.mirrorModuli`,
  `Papers.arxiv_2412_01319.invertModuli`, `Papers.arxiv_2412_01319.applyZ2Moduli`,
  `Papers.arxiv_2412_01319.tDualityModuli`, `Papers.arxiv_2412_01319.IsSelfDualModuli`:
  orbifold and T-duality actions of type $(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$ on
  $\mathbb{H} \times \mathbb{H}$.
* `Papers.arxiv_2412_01319.narainEta`, `Papers.arxiv_2412_01319.orbifoldChargeSigma1`,
  `Papers.arxiv_2412_01319.orbifoldChargeSigma2`, `Papers.arxiv_2412_01319.tDualityChargeSLTau`,
  `Papers.arxiv_2412_01319.tDualityChargeSLRho`,
  `Papers.arxiv_2412_01319.tDualityChargeMirror`,
  `Papers.arxiv_2412_01319.tDualityChargeInvert`,
  `Papers.arxiv_2412_01319.TorusBackground.generalizedMetric`: $\mathrm{O}(2,2)$ charge
  matrices and $4 \times 4$ generalized metric $\mathcal{G}$.

## Source correspondence

* `Furuta2411.tex:154-255` (Section 2): $c=1$ compact boson spectrum, shift orbifold, and
  $\mathrm{TY}(\mathbb{Z}_k)$ carrier.
* `Furuta2411.tex:262-442` (Section 3.1): $c=2$ torus moduli $(\tau, \rho)$, shift orbifold,
  $\mathrm{O}(2,2;\mathbb{Z})$ generators, and generalized metric.
-/

public section

namespace Papers.arxiv_2412_01319

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups Matrix.SpecialLinearGroup UpperHalfPlane

/-! ### Section 2 Carriers and Definitions ($c=1$) -/

/-- Chiral momentum pair $(p_L, p_R) = (n/R + wR, n/R - wR)$ of a $c=1$ compact boson primary
operator at compactification radius $R$. -/
noncomputable abbrev circleMomentum := Complex.circleMomentum

/-- Unfolding identity for `circleMomentum`. -/
theorem circleMomentum_def (R : ℝ) (n w : ℤ) :
    circleMomentum R n w = ((n : ℝ) / R + (w : ℝ) * R, (n : ℝ) / R - (w : ℝ) * R) :=
  Complex.circleMomentum_def R n w

/-- First component $p_L$ of `circleMomentum`. -/
theorem circleMomentum_fst (R : ℝ) (n w : ℤ) :
    (circleMomentum R n w).1 = (n : ℝ) / R + (w : ℝ) * R :=
  Complex.circleMomentum_fst R n w

/-- Second component $p_R$ of `circleMomentum`. -/
theorem circleMomentum_snd (R : ℝ) (n w : ℤ) :
    (circleMomentum R n w).2 = (n : ℝ) / R - (w : ℝ) * R :=
  Complex.circleMomentum_snd R n w

/-- Compactification radius $(W / N) R$ of the $c=1$ compact boson orbifolded by the diagonal
shift subgroup $\mathbb{Z}_N \times \mathbb{Z}_W$. -/
noncomputable abbrev circleOrbifoldRadius := Complex.circleOrbifoldRadius

/-- Unfolding identity for `circleOrbifoldRadius`. -/
theorem circleOrbifoldRadius_apply (N W : ℕ) (R : ℝ) :
    circleOrbifoldRadius N W R = ((W : ℝ) / (N : ℝ)) * R :=
  Complex.circleOrbifoldRadius_apply N W R

/-- Self-duality condition $(W / N) R = 1 / R$ for a $c=1$ compact boson at radius $R > 0$
under the $\mathbb{Z}_N \times \mathbb{Z}_W$ shift orbifold and T-duality $R \mapsto 1/R$. -/
abbrev IsCircleSelfDual := Complex.IsCircleSelfDual

/-- Unfolding equivalence for `IsCircleSelfDual`. -/
theorem isCircleSelfDual_def (N W : ℕ) (R : ℝ) :
    IsCircleSelfDual N W R ↔ 0 < R ∧ 0 < N ∧ 0 < W ∧ circleOrbifoldRadius N W R = 1 / R :=
  Complex.isCircleSelfDual_def N W R

/-- The $2 \times 2$ charge transformation matrix $\begin{pmatrix} 0 & k \\ 1/k & 0 \end{pmatrix}$
representing the action $(n, w) \mapsto (kw, n/k)$ of the $\mathbb{Z}_k$ duality defect. -/
noncomputable abbrev circleDefectMatrix := Complex.circleDefectMatrix

/-- Entry formula for `circleDefectMatrix`. -/
theorem circleDefectMatrix_apply (k : ℝ) (i j : Fin 2) :
    circleDefectMatrix k i j =
      if i = 0 ∧ j = 1 then k else if i = 1 ∧ j = 0 then 1 / k else 0 :=
  Complex.circleDefectMatrix_apply k i j

/-- Integral fusion algebra carrier $\mathbb{Z}[\mathbb{Z}_k] \oplus \mathbb{Z}\mathcal{D}$ for
the Tambara–Yamagami fusion rules of a $c=1$ $\mathbb{Z}_k$ duality defect. -/
abbrev TambaraYamagamiZ := Complex.TambaraYamagamiZ

/-- Invertible symmetry generator $\eta_a$ ($a \in \mathbb{Z}/k\mathbb{Z}$) in
`TambaraYamagamiZ k`. -/
abbrev tyEta {k : ℕ} (a : ZMod k) : TambaraYamagamiZ k := Complex.tyEta a

/-- Duality defect generator $\mathcal{D}$ in `TambaraYamagamiZ k`. -/
abbrev tyDefect := Complex.tyDefect

/-- Coefficient of $\eta_b$ in $\eta_a$. -/
theorem tyEta_etaCoeff {k : ℕ} (a b : ZMod k) :
    (tyEta a).etaCoeff b = if b = a then 1 else 0 :=
  Complex.tyEta_etaCoeff a b

/-- Coefficient of $\mathcal{D}$ in $\eta_a$. -/
theorem tyEta_defectCoeff {k : ℕ} (a : ZMod k) :
    (tyEta a).defectCoeff = 0 :=
  Complex.tyEta_defectCoeff a

/-- Coefficient of $\eta_a$ in $\mathcal{D}$. -/
theorem tyDefect_etaCoeff (k : ℕ) (a : ZMod k) : (tyDefect k).etaCoeff a = 0 :=
  Complex.tyDefect_etaCoeff k a

/-- Coefficient of $\mathcal{D}$ in $\mathcal{D}$. -/
theorem tyDefect_defectCoeff (k : ℕ) : (tyDefect k).defectCoeff = 1 :=
  Complex.tyDefect_defectCoeff k

/-! ### Section 3.1 Carriers and Definitions ($c=2$ Torus Moduli and T-Duality) -/

/-- Target-space data $(\Lambda, B)$ of a $c=2$ compact boson CFT on the toroidal branch:
a basis matrix $\Lambda \in \mathrm{GL}_2(\mathbb{R})$ of the compactification torus together with
an antisymmetric $2 \times 2$ Kalb–Ramond matrix $B$. -/
abbrev TorusBackground := Complex.TorusBackground

/-- Torus metric (Gram matrix) $G = \Lambda^{\top} \Lambda$ associated to a `TorusBackground`. -/
abbrev TorusBackground.gramMatrix (T : TorusBackground) : Matrix (Fin 2) (Fin 2) ℝ :=
  Complex.TorusBackground.gramMatrix T

/-- Unfolding identity for `TorusBackground.gramMatrix`. -/
theorem TorusBackground.gramMatrix_def (T : TorusBackground) :
    T.gramMatrix = T.lattice.val.transpose * T.lattice.val :=
  Complex.TorusBackground.gramMatrix_def T

/-- Pullback antisymmetric matrix $\Lambda^{\top} B \Lambda$ in lattice coordinates. -/
abbrev TorusBackground.pullbackBField (T : TorusBackground) : Matrix (Fin 2) (Fin 2) ℝ :=
  Complex.TorusBackground.pullbackBField T

/-- Unfolding identity for `TorusBackground.pullbackBField`. -/
theorem TorusBackground.pullbackBField_def (T : TorusBackground) :
    T.pullbackBField = T.lattice.val.transpose * T.bField * T.lattice.val :=
  Complex.TorusBackground.pullbackBField_def T

/-- Off-diagonal antisymmetric flux parameter $b = (\Lambda^{\top} B \Lambda)_{01}$. -/
abbrev TorusBackground.bFlux (T : TorusBackground) : ℝ :=
  Complex.TorusBackground.bFlux T

/-- Unfolding identity for `TorusBackground.bFlux`. -/
theorem TorusBackground.bFlux_apply (T : TorusBackground) :
    T.bFlux = T.pullbackBField 0 1 :=
  Complex.TorusBackground.bFlux_apply T

/-- The Gram determinant equals $(\det \Lambda)^2$. -/
theorem TorusBackground.det_gramMatrix (T : TorusBackground) :
    T.gramMatrix.det = T.lattice.val.det ^ 2 :=
  Complex.TorusBackground.det_gramMatrix T

/-- Positive-definiteness of $\det G$ for any `TorusBackground`. -/
theorem TorusBackground.det_gramMatrix_pos (T : TorusBackground) :
    0 < T.gramMatrix.det :=
  Complex.TorusBackground.det_gramMatrix_pos T

/-- Strict positivity of the top-left Gram entry $G_{00} > 0$. -/
theorem TorusBackground.gramMatrix_zero_zero_pos (T : TorusBackground) :
    0 < T.gramMatrix 0 0 :=
  Complex.TorusBackground.gramMatrix_zero_zero_pos T

/-- Complex structure modulus $\tau = \frac{G_{01}}{G_{00}} + i \frac{\sqrt{\det G}}{G_{00}} \in
\mathbb{H}$ of a $c=2$ torus background. -/
noncomputable abbrev TorusBackground.complexModulus (T : TorusBackground) : ℍ :=
  Complex.TorusBackground.complexModulus T

/-- Kähler modulus $\rho = b + i \sqrt{\det G} \in \mathbb{H}$ of a $c=2$ torus background. -/
noncomputable abbrev TorusBackground.kahlerModulus (T : TorusBackground) : ℍ :=
  Complex.TorusBackground.kahlerModulus T

/-- Real part of `TorusBackground.complexModulus`. -/
theorem TorusBackground.complexModulus_re (T : TorusBackground) :
    T.complexModulus.re = T.gramMatrix 0 1 / T.gramMatrix 0 0 :=
  Complex.TorusBackground.complexModulus_re T

/-- Imaginary part of `TorusBackground.complexModulus`. -/
theorem TorusBackground.complexModulus_im (T : TorusBackground) :
    T.complexModulus.im = Real.sqrt T.gramMatrix.det / T.gramMatrix 0 0 :=
  Complex.TorusBackground.complexModulus_im T

/-- Real part of `TorusBackground.kahlerModulus`. -/
theorem TorusBackground.kahlerModulus_re (T : TorusBackground) :
    T.kahlerModulus.re = T.bFlux :=
  Complex.TorusBackground.kahlerModulus_re T

/-- Imaginary part of `TorusBackground.kahlerModulus`. -/
theorem TorusBackground.kahlerModulus_im (T : TorusBackground) :
    T.kahlerModulus.im = Real.sqrt T.gramMatrix.det :=
  Complex.TorusBackground.kahlerModulus_im T

/-- Complex coercion of `TorusBackground.complexModulus`. -/
theorem TorusBackground.coe_complexModulus (T : TorusBackground) :
    (T.complexModulus : ℂ) =
      ((T.gramMatrix 0 1 / T.gramMatrix 0 0 : ℝ) : ℂ) +
        ((Real.sqrt T.gramMatrix.det / T.gramMatrix 0 0 : ℝ) : ℂ) * Complex.I :=
  Complex.TorusBackground.coe_complexModulus T

/-- Complex coercion of `TorusBackground.kahlerModulus`. -/
theorem TorusBackground.coe_kahlerModulus (T : TorusBackground) :
    (T.kahlerModulus : ℂ) =
      (T.bFlux : ℂ) + (Real.sqrt T.gramMatrix.det : ℂ) * Complex.I :=
  Complex.TorusBackground.coe_kahlerModulus T

/-- Diagonal $2 \times 2$ lattice column-scaling matrix
$\mathrm{diag}(W_1/N_1, W_2/N_2) \in \mathrm{GL}_2(\mathbb{R})$ induced by the shift orbifold
$\mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2} \times \mathbb{Z}_{W_1} \times \mathbb{Z}_{W_2}$. -/
noncomputable abbrev orbifoldColumnScale := Complex.orbifoldColumnScale

/-- Matrix value of `orbifoldColumnScale`. -/
theorem orbifoldColumnScale_val (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).val =
      Matrix.diagonal ![(W₁ : ℝ) / (N₁ : ℝ), (W₂ : ℝ) / (N₂ : ℝ)] :=
  Complex.orbifoldColumnScale_val N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂

/-- Inverse matrix of `orbifoldColumnScale`. -/
theorem orbifoldColumnScale_inv (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).inv =
      Matrix.diagonal ![(N₁ : ℝ) / (W₁ : ℝ), (N₂ : ℝ) / (W₂ : ℝ)] :=
  Complex.orbifoldColumnScale_inv N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂

/-- Orbifolded torus background $\mathcal{T}'$ obtained from $\mathcal{T}$ by scaling the two
basis columns of $\Lambda$ by $W_1/N_1$ and $W_2/N_2$ while keeping the target-space field $B$
fixed. -/
noncomputable abbrev TorusBackground.shiftOrbifold (T : TorusBackground) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) : TorusBackground :=
  Complex.TorusBackground.shiftOrbifold T N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂

/-- Lattice of `TorusBackground.shiftOrbifold`. -/
theorem TorusBackground.shiftOrbifold_lattice (T : TorusBackground) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).lattice =
      T.lattice * orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ :=
  Complex.TorusBackground.shiftOrbifold_lattice T N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂

/-- Kalb–Ramond field of `TorusBackground.shiftOrbifold`. -/
theorem TorusBackground.shiftOrbifold_bField (T : TorusBackground) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).bField = T.bField :=
  Complex.TorusBackground.shiftOrbifold_bField T N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂

/-- Moduli-space orbifold action $(\tau, \rho) \mapsto \left(\frac{N_1 W_2}{N_2 W_1}\tau,
\frac{W_1 W_2}{N_1 N_2}\rho\right)$ on $\mathbb{H} \times \mathbb{H}$. -/
noncomputable abbrev orbifoldModuli := Complex.orbifoldModuli

/-- Complex coercion of the first component of `orbifoldModuli`. -/
theorem coe_orbifoldModuli_fst (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) :
    (((orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ).1 : ℍ) : ℂ) =
      ((((N₁ : ℝ) * (W₂ : ℝ)) / ((N₂ : ℝ) * (W₁ : ℝ)) : ℝ) : ℂ) * (τρ.1 : ℂ) :=
  Complex.coe_orbifoldModuli_fst N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ

/-- Complex coercion of the second component of `orbifoldModuli`. -/
theorem coe_orbifoldModuli_snd (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) :
    (((orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ).2 : ℍ) : ℂ) =
      ((((W₁ : ℝ) * (W₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) * (τρ.2 : ℂ) :=
  Complex.coe_orbifoldModuli_snd N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ

/-- Mirror symmetry involution $\mathbb{Z}_2^M : (\tau, \rho) \mapsto (\rho, \tau)$ on
$\mathbb{H} \times \mathbb{H}$. -/
abbrev mirrorModuli := Complex.mirrorModuli

/-- Unfolding identity for `mirrorModuli`. -/
theorem mirrorModuli_def (τρ : ℍ × ℍ) : mirrorModuli τρ = (τρ.2, τρ.1) :=
  Complex.mirrorModuli_def τρ

/-- Spacetime inversion involution $\mathbb{Z}_2^I : (\tau, \rho) \mapsto
(-\bar{\tau}, -\bar{\rho})$ on $\mathbb{H} \times \mathbb{H}$ via `UpperHalfPlane.J`. -/
noncomputable abbrev invertModuli := Complex.invertModuli

/-- Unfolding identity for `invertModuli`. -/
theorem invertModuli_def (τρ : ℍ × ℍ) :
    invertModuli τρ = (UpperHalfPlane.J • τρ.1, UpperHalfPlane.J • τρ.2) :=
  Complex.invertModuli_def τρ

/-- First component of `mirrorModuli`. -/
theorem mirrorModuli_fst (τρ : ℍ × ℍ) : (mirrorModuli τρ).1 = τρ.2 :=
  Complex.mirrorModuli_fst τρ

/-- Second component of `mirrorModuli`. -/
theorem mirrorModuli_snd (τρ : ℍ × ℍ) : (mirrorModuli τρ).2 = τρ.1 :=
  Complex.mirrorModuli_snd τρ

/-- First component of `invertModuli`. -/
theorem invertModuli_fst (τρ : ℍ × ℍ) : (invertModuli τρ).1 = UpperHalfPlane.J • τρ.1 :=
  Complex.invertModuli_fst τρ

/-- Second component of `invertModuli`. -/
theorem invertModuli_snd (τρ : ℍ × ℍ) : (invertModuli τρ).2 = UpperHalfPlane.J • τρ.2 :=
  Complex.invertModuli_snd τρ

/-- Complex coercion of the first component of `invertModuli`. -/
theorem coe_invertModuli_fst (τρ : ℍ × ℍ) :
    (((invertModuli τρ).1 : ℍ) : ℂ) = -starRingEnd ℂ (τρ.1 : ℂ) :=
  Complex.coe_invertModuli_fst τρ

/-- Complex coercion of the second component of `invertModuli`. -/
theorem coe_invertModuli_snd (τρ : ℍ × ℍ) :
    (((invertModuli τρ).2 : ℍ) : ℂ) = -starRingEnd ℂ (τρ.2 : ℂ) :=
  Complex.coe_invertModuli_snd τρ

/-- Action of $(m, i) \in \mathbb{Z}_2^M \times \mathbb{Z}_2^I$ (indexed by `Fin 2 × Fin 2`) on
$(\tau, \rho) \in \mathbb{H} \times \mathbb{H}$. -/
noncomputable abbrev applyZ2Moduli := Complex.applyZ2Moduli

/-- Identity action $(0, 0)$ of `applyZ2Moduli`. -/
theorem applyZ2Moduli_zero_zero (τρ : ℍ × ℍ) : applyZ2Moduli 0 0 τρ = τρ :=
  Complex.applyZ2Moduli_zero_zero τρ

/-- Mirror action $(1, 0)$ of `applyZ2Moduli`. -/
theorem applyZ2Moduli_one_zero (τρ : ℍ × ℍ) : applyZ2Moduli 1 0 τρ = mirrorModuli τρ :=
  Complex.applyZ2Moduli_one_zero τρ

/-- Inversion action $(0, 1)$ of `applyZ2Moduli`. -/
theorem applyZ2Moduli_zero_one (τρ : ℍ × ℍ) : applyZ2Moduli 0 1 τρ = invertModuli τρ :=
  Complex.applyZ2Moduli_zero_one τρ

/-- Combined mirror-inversion action $(1, 1)$ of `applyZ2Moduli`. -/
theorem applyZ2Moduli_one_one (τρ : ℍ × ℍ) :
    applyZ2Moduli 1 1 τρ = invertModuli (mirrorModuli τρ) :=
  Complex.applyZ2Moduli_one_one τρ

/-- Combined T-duality transformation of type $(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$ applying
$(g_1, g_2) \in \mathrm{SL}(2, \mathbb{Z})^2$ after `applyZ2Moduli m i` on $(\tau, \rho)$. -/
noncomputable abbrev tDualityModuli := Complex.tDualityModuli

/-- Unfolding identity for `tDualityModuli`. -/
theorem tDualityModuli_apply (m i : Fin 2) (g₁ g₂ : SL(2, ℤ)) (τρ : ℍ × ℍ) :
    tDualityModuli m i g₁ g₂ τρ =
      (g₁ • (applyZ2Moduli m i τρ).1, g₂ • (applyZ2Moduli m i τρ).2) :=
  Complex.tDualityModuli_apply m i g₁ g₂ τρ

/-- Self-duality of moduli $(\tau, \rho) \in \mathbb{H}^2$ under the diagonal shift orbifold
$\mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2} \times \mathbb{Z}_{W_1} \times \mathbb{Z}_{W_2}$ and a
T-duality of type $(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$. -/
abbrev IsSelfDualModuli := Complex.IsSelfDualModuli

/-- Unfolding equivalence for `IsSelfDualModuli`. -/
theorem isSelfDualModuli_iff (m i : Fin 2) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) :
    IsSelfDualModuli m i N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ ↔
      ∃ g₁ g₂ : SL(2, ℤ),
        orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ = tDualityModuli m i g₁ g₂ τρ :=
  Complex.isSelfDualModuli_iff m i N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ

/-- Split-signature $(2, 2)$ Narain pairing matrix $\eta = \begin{pmatrix} 0 & I_2 \\ I_2 & 0
\end{pmatrix}$ on $(n_1, n_2, w_1, w_2) \in \mathbb{Z}^4$. -/
abbrev narainEta := Complex.narainEta

/-- Entry formula for `narainEta`. -/
theorem narainEta_apply (i j : Fin 4) :
    narainEta i j =
      match i, j with
      | 0, 2 => 1
      | 1, 3 => 1
      | 2, 0 => 1
      | 3, 1 => 1
      | _, _ => 0 :=
  Complex.narainEta_apply i j

/-- Diagonal charge-scaling matrix $\sigma_{N_1, W_1} = \mathrm{diag}(N_1/W_1, 1, W_1/N_1, 1)$. -/
noncomputable abbrev orbifoldChargeSigma1 := Complex.orbifoldChargeSigma1

/-- Unfolding identity for `orbifoldChargeSigma1`. -/
theorem orbifoldChargeSigma1_apply (N₁ W₁ : ℕ) :
    orbifoldChargeSigma1 N₁ W₁ =
      Matrix.diagonal ![(N₁ : ℝ) / (W₁ : ℝ), 1, (W₁ : ℝ) / (N₁ : ℝ), 1] :=
  Complex.orbifoldChargeSigma1_apply N₁ W₁

/-- Diagonal charge-scaling matrix
$\tilde{\sigma}_{N_2, W_2} = \mathrm{diag}(1, N_2/W_2, 1, W_2/N_2)$. -/
noncomputable abbrev orbifoldChargeSigma2 := Complex.orbifoldChargeSigma2

/-- Unfolding identity for `orbifoldChargeSigma2`. -/
theorem orbifoldChargeSigma2_apply (N₂ W₂ : ℕ) :
    orbifoldChargeSigma2 N₂ W₂ =
      Matrix.diagonal ![1, (N₂ : ℝ) / (W₂ : ℝ), 1, (W₂ : ℝ) / (N₂ : ℝ)] :=
  Complex.orbifoldChargeSigma2_apply N₂ W₂

/-- $4 \times 4$ $\mathrm{O}(2,2;\mathbb{Z})$ charge representation of
$\mathrm{SL}(2,\mathbb{Z})_\tau$. -/
abbrev tDualityChargeSLTau := Complex.tDualityChargeSLTau

/-- Entry formula for `tDualityChargeSLTau`. -/
theorem tDualityChargeSLTau_apply (g : SL(2, ℤ)) (i j : Fin 4) :
    tDualityChargeSLTau g i j =
      match i, j with
      | 0, 0 => g 0 0
      | 0, 1 => -g 0 1
      | 1, 0 => -g 1 0
      | 1, 1 => g 1 1
      | 2, 2 => g 1 1
      | 2, 3 => g 1 0
      | 3, 2 => g 0 1
      | 3, 3 => g 0 0
      | _, _ => 0 :=
  Complex.tDualityChargeSLTau_apply g i j

/-- $4 \times 4$ $\mathrm{O}(2,2;\mathbb{Z})$ charge representation of
$\mathrm{SL}(2,\mathbb{Z})_\rho$. -/
abbrev tDualityChargeSLRho := Complex.tDualityChargeSLRho

/-- Entry formula for `tDualityChargeSLRho`. -/
theorem tDualityChargeSLRho_apply (g' : SL(2, ℤ)) (i j : Fin 4) :
    tDualityChargeSLRho g' i j =
      match i, j with
      | 0, 0 => g' 1 1
      | 0, 3 => g' 1 0
      | 1, 1 => g' 1 1
      | 1, 2 => -g' 1 0
      | 2, 1 => -g' 0 1
      | 2, 2 => g' 0 0
      | 3, 0 => g' 0 1
      | 3, 3 => g' 0 0
      | _, _ => 0 :=
  Complex.tDualityChargeSLRho_apply g' i j

/-- $4 \times 4$ mirror symmetry matrix $M \in \mathrm{O}(2,2;\mathbb{Z})$ swapping $n_1$ and
$w_1$. -/
abbrev tDualityChargeMirror := Complex.tDualityChargeMirror

/-- Entry formula for `tDualityChargeMirror`. -/
theorem tDualityChargeMirror_apply (i j : Fin 4) :
    tDualityChargeMirror i j =
      match i, j with
      | 0, 2 => 1
      | 1, 1 => 1
      | 2, 0 => 1
      | 3, 3 => 1
      | _, _ => 0 :=
  Complex.tDualityChargeMirror_apply i j

/-- $4 \times 4$ spacetime inversion matrix $I = \mathrm{diag}(-1, 1, -1, 1) \in
\mathrm{O}(2,2;\mathbb{Z})$. -/
abbrev tDualityChargeInvert := Complex.tDualityChargeInvert

/-- Unfolding identity for `tDualityChargeInvert`. -/
theorem tDualityChargeInvert_def :
    tDualityChargeInvert = Matrix.diagonal ![-1, 1, -1, 1] :=
  Complex.tDualityChargeInvert_def

/-- Generalized $4 \times 4$ Narain metric
$\mathcal{G} = \frac{1}{\sqrt{2}} \begin{pmatrix} G^{-1} & B G^{-1} \\ -G^{-1} B & G - B G^{-1} B
\end{pmatrix}$ indexed on `Fin 4`. -/
noncomputable abbrev TorusBackground.generalizedMetric (T : TorusBackground) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Complex.TorusBackground.generalizedMetric T

/-- Unfolding identity for `TorusBackground.generalizedMetric`. -/
theorem TorusBackground.generalizedMetric_def (T : TorusBackground) :
    T.generalizedMetric =
      ((1 / Real.sqrt 2) •
        Matrix.fromBlocks T.gramMatrix⁻¹ (T.pullbackBField * T.gramMatrix⁻¹)
          (-T.gramMatrix⁻¹ * T.pullbackBField)
          (T.gramMatrix - T.pullbackBField * T.gramMatrix⁻¹ * T.pullbackBField)).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm :=
  Complex.TorusBackground.generalizedMetric_def T

/-- Matrix self-duality condition $\mathcal{G} = M^{-1} \mathcal{G} M$ for invertible
$M \in \mathrm{GL}_4(\mathbb{R})$. -/
abbrev TorusBackground.IsGeneralizedMetricInvariant (T : TorusBackground)
    (M : GL (Fin 4) ℝ) : Prop :=
  Complex.TorusBackground.IsGeneralizedMetricInvariant T M

/-- Unfolding equivalence for `TorusBackground.IsGeneralizedMetricInvariant`. -/
theorem TorusBackground.isGeneralizedMetricInvariant_iff (T : TorusBackground)
    (M : GL (Fin 4) ℝ) :
    T.IsGeneralizedMetricInvariant M ↔
      T.generalizedMetric = M.inv * T.generalizedMetric * M.val :=
  Complex.TorusBackground.isGeneralizedMetricInvariant_iff T M

end Papers.arxiv_2412_01319

end
