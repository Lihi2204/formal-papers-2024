module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Linear Degeneracy in
   a Class of Nonlinear Second-Order Hyperbolic Systems", arXiv:2406.00719 (v1),
   https://arxiv.org/abs/2406.00719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00719.Quasisemilinear

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Divergence-Form First-Order Dissipative Fluid Systems and Corollary 1

Formalizes Corollary 1 (`main.tex:441-444`) of Heinrich Freistühler,
*Linear Degeneracy in a Class of Nonlinear Second-Order Hyperbolic Systems*
(`arXiv:2406.00719v1`), for divergence-form first-order dissipative constitutive balance laws,
together with a concrete nonlinear $3 \times 3$ intended-domain model in $d = 2$ spatial
dimensions exhibiting both repeated ($\nu = 2$) and simple ($\nu = 1$) non-constant characteristic
speeds.

## Mathematical scope of Corollary 1

In `main.tex:441-444`, Corollary 1 states that the first-order versions of the dissipative
relativistic fluid dynamics models in Freistühler–Temple (`[FT14, FT17, FT18]`),
Bemfica–Disconzi–Noronha (`[BDN18, BDN19]`), and Freistühler–Sroczinski (`[FS24]`) have
exclusively linearly degenerate modes. Every such model is a divergence-form balance system
$$
  \partial_t \bigl(F^0(U) + B^{00}(U) U_t + D^{0j}(U) U_{x^j}\bigr)
  + \partial_{x^k} \bigl(F^k(U) + D^{k0}(U) U_t + B^{jk}(U) U_{x^j}\bigr) = G(U),
$$
whose product-rule expansion produces a quasisemilinear second-order system `\eqref{sosn}` with
principal coefficients $B^{00}(U)$, $C^j(U) = D^{0j}(U) + D^{j0}(U)$, and $B^{jk}(U)$, and lower
order right-hand side collecting $G(U)$ and all quadratic-in-first-derivatives constitutive-flux
gradient terms. This module formalizes the divergence-form constitutive balance class, proves its
$C^2$ PDE reduction to `QuasisemilinearSecondOrderSystem` and first-order system `\eqref{fosn}`,
derives `corollary_1` unconditionally from `proposition_1_linearly_degenerate` for every smooth
mode of any system in this class whose induced principal operator is pointwise semi-strictly
definitely hyperbolic (along with the weak-mode companion `corollary_1_of_hasContinuousCoeffs`),
and instantiates all hypotheses simultaneously on a genuinely nonlinear $n = 3, d = 2$ dissipative
model `fluidSample3D` with multiplicity $\nu = 2$, $\nu = 1$, and zero modes.

## Main declarations

- `FirstOrderDissipativeSystem`: divergence-form first-order dissipative constitutive balance law.
- `FirstOrderDissipativeSystem.timeFlux`, `FirstOrderDissipativeSystem.spaceFlux`,
  `FirstOrderDissipativeSystem.SatisfiesDissipativeBalance`.
- `FirstOrderDissipativeSystem.toQuasisemilinear`: canonical reduction to
  `QuasisemilinearSecondOrderSystem` with $C^j(U) = D^{0j}(U) + D^{j0}(U)$.
- `FirstOrderDissipativeSystem.dissipativeBalance_implies_secondOrderQuasi` and
  `FirstOrderDissipativeSystem.dissipativeBalance_implies_firstOrderQuasi`: $C^2$ divergence-form
  balance solutions satisfy `\eqref{sosn}` and lift to $C^1$ solutions of `\eqref{fosn}`.
- `FirstOrderDissipativeSystem.corollary_1` and
  `FirstOrderDissipativeSystem.corollary_1_of_hasContinuousCoeffs`: linear degeneracy of smooth
  modes (unconditionally) and weak modes (under continuous principal coefficients) of the
  first-order formulation of a pointwise semi-strictly definitely hyperbolic
  `FirstOrderDissipativeSystem`.
- `fluidSample3D`, `isPointwiseSSDH_fluidSample3D`, `hasContinuousCoeffs_fluidSample3D`,
  `fluidSample3DModeLam`, `contDiffOn_fluidSample3DModeLam`, `fluidSample3DModeSpace`,
  `fluidSample3DModeFrame`, `isSmoothQuasiModeOn_fluidSample3D`, `isWeakQuasiModeOn_fluidSample3D`,
  `isLinearlyDegenerateModeOn_fluidSample3D`, `fluidSample3DZeroFrame`,
  `isSmoothQuasiModeOn_zero_fluidSample3D`, `isLinearlyDegenerateModeOn_zero_fluidSample3D`:
  concrete $n = 3, d = 2$ nonlinear dissipative witness with smooth subbundle frames and verified
  linear degeneracy for both non-constant $\nu = 2$ and zero modes.

## Source correspondence

- `main.tex` (`arXiv:2406.00719v1`):
  - Introduction (`main.tex:157-164`) & Corollary 1 (`main.tex:441-444`):
    `FirstOrderDissipativeSystem`, `FirstOrderDissipativeSystem.toQuasisemilinear`,
    `FirstOrderDissipativeSystem.dissipativeBalance_implies_secondOrderQuasi`,
    `FirstOrderDissipativeSystem.corollary_1`.
-/

public section

namespace Papers.arxiv_2406_00719

open Matrix Polynomial

/-! ### Section 4.1: Divergence-Form First-Order Dissipative Constitutive Systems -/

/-- Divergence-form first-order dissipative constitutive system on an open state domain
$\mathcal{U} \subseteq \mathbb{R}^n$:
$$
  \partial_t \bigl(F^0(U) + B^{00}(U) U_t + D^{0j}(U) U_{x^j}\bigr)
  + \partial_{x^k} \bigl(F^k(U) + D^{k0}(U) U_t + B^{jk}(U) U_{x^j}\bigr) = G(U).
$$ -/
@[ext]
structure FirstOrderDissipativeSystem (d n : ℕ) where
  /-- Open state domain $\mathcal{U} \subseteq \mathbb{R}^n$. -/
  Udom : Set (Fin n → ℝ)
  /-- Equilibrium temporal density $F^0(U)$. -/
  F0 : (Fin n → ℝ) → Fin n → ℝ
  /-- Equilibrium spatial fluxes $F^k(U)$ ($k = 1, \dots, d$). -/
  Fk : (Fin n → ℝ) → Fin d → Fin n → ℝ
  /-- Dissipative temporal-gradient coefficient matrix $B^{00}(U)$. -/
  B00 : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Dissipative spatial-gradient contribution $D^{0j}(U)$ to the temporal flux. -/
  D0j : (Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ
  /-- Dissipative temporal-gradient contribution $D^{k0}(U)$ to the $k$-th spatial flux. -/
  Dk0 : (Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ
  /-- Dissipative spatial-gradient contribution $B^{jk}(U)$ ($U_{x^j}$ in $k$-th flux). -/
  B : (Fin n → ℝ) → Fin d → Fin d → Matrix (Fin n) (Fin n) ℝ
  /-- Zero-order production/source vector $G(U)$. -/
  G : (Fin n → ℝ) → Fin n → ℝ

section DissipativeSystemAPI

variable {d n : ℕ} (M : FirstOrderDissipativeSystem d n)

/-- Total temporal flux $F^0(U) + B^{00}(U) P + \sum_{j=1}^d D^{0j}(U) Q_j$. -/
def FirstOrderDissipativeSystem.timeFlux (U P : Fin n → ℝ) (Q : Fin d → Fin n → ℝ) :
    Fin n → ℝ :=
  M.F0 U + (M.B00 U).mulVec P + ∑ j : Fin d, (M.D0j U j).mulVec (Q j)

@[simp]
lemma FirstOrderDissipativeSystem.timeFlux_apply (U P : Fin n → ℝ) (Q : Fin d → Fin n → ℝ) :
    M.timeFlux U P Q = M.F0 U + (M.B00 U).mulVec P + ∑ j : Fin d, (M.D0j U j).mulVec (Q j) := by
  rfl

/-- Total $k$-th spatial flux $F^k(U) + D^{k0}(U) P + \sum_{j=1}^d B^{jk}(U) Q_j$. -/
def FirstOrderDissipativeSystem.spaceFlux (k : Fin d) (U P : Fin n → ℝ)
    (Q : Fin d → Fin n → ℝ) : Fin n → ℝ :=
  M.Fk U k + (M.Dk0 U k).mulVec P + ∑ j : Fin d, (M.B U j k).mulVec (Q j)

@[simp]
lemma FirstOrderDissipativeSystem.spaceFlux_apply (k : Fin d) (U P : Fin n → ℝ)
    (Q : Fin d → Fin n → ℝ) :
    M.spaceFlux k U P Q =
      M.Fk U k + (M.Dk0 U k).mulVec P + ∑ j : Fin d, (M.B U j k).mulVec (Q j) := by
  rfl

/-- Smoothness of the constitutive fluxes and gradient tensors on $\mathcal{U}$ sufficient to
expand the divergence-form balance law into quasisemilinear form. -/
def FirstOrderDissipativeSystem.HasDifferentiableFluxes : Prop :=
  ∀ U ∈ M.Udom,
    DifferentiableAt ℝ M.F0 U ∧
    (∀ k : Fin d, DifferentiableAt ℝ (fun W ↦ M.Fk W k) U) ∧
    (∀ i l : Fin n, DifferentiableAt ℝ (fun W ↦ M.B00 W i l) U) ∧
    (∀ (j : Fin d) (i l : Fin n), DifferentiableAt ℝ (fun W ↦ M.D0j W j i l) U) ∧
    (∀ (k : Fin d) (i l : Fin n), DifferentiableAt ℝ (fun W ↦ M.Dk0 W k i l) U) ∧
    ∀ (j k : Fin d) (i l : Fin n), DifferentiableAt ℝ (fun W ↦ M.B W j k i l) U

/-- Lower-order source term $H(U, P, Q)$ obtained by moving equilibrium-flux derivatives and
dissipative-coefficient derivatives to the right-hand side of the expanded balance law. -/
noncomputable def FirstOrderDissipativeSystem.inducedH
    (U P : Fin n → ℝ) (Q : Fin d → Fin n → ℝ) : Fin n → ℝ :=
  M.G U -
    (fderiv ℝ M.F0 U P +
      (Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.B00 W i l) U P).mulVec P +
      ∑ j : Fin d,
        (Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.D0j W j i l) U P).mulVec (Q j) +
      ∑ k : Fin d,
        (fderiv ℝ (fun W ↦ M.Fk W k) U (Q k) +
          (Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.Dk0 W k i l) U (Q k)).mulVec P +
          ∑ j : Fin d,
            (Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.B W j k i l) U (Q k)).mulVec (Q j)))

/-- Quasisemilinear second-order system canonically induced by expanding a divergence-form
first-order dissipative system: $C^j(U) = D^{0j}(U) + D^{j0}(U)$ and $H = \text{`inducedH`}$. -/
noncomputable def FirstOrderDissipativeSystem.toQuasisemilinear :
    QuasisemilinearSecondOrderSystem d n where
  Udom := M.Udom
  B00 := M.B00
  C U j := M.D0j U j + M.Dk0 U j
  B := M.B
  H := M.inducedH

@[simp]
lemma FirstOrderDissipativeSystem.toQuasisemilinear_Udom :
    M.toQuasisemilinear.Udom = M.Udom := by rfl

@[simp]
lemma FirstOrderDissipativeSystem.toQuasisemilinear_B00 :
    M.toQuasisemilinear.B00 = M.B00 := by rfl

@[simp]
lemma FirstOrderDissipativeSystem.toQuasisemilinear_C (U : Fin n → ℝ) (j : Fin d) :
    M.toQuasisemilinear.C U j = M.D0j U j + M.Dk0 U j := by rfl

@[simp]
lemma FirstOrderDissipativeSystem.toQuasisemilinear_B :
    M.toQuasisemilinear.B = M.B := by rfl

@[simp]
lemma FirstOrderDissipativeSystem.toQuasisemilinear_H :
    M.toQuasisemilinear.H = M.inducedH := by rfl

/-- Classical $C^2$ solution predicate for the divergence-form dissipative balance law on an open
spacetime domain $D \subseteq \mathbb{R} \times \mathbb{R}^d$. -/
def FirstOrderDissipativeSystem.SatisfiesDissipativeBalance
    (D : Set (ℝ × (Fin d → ℝ))) (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ) : Prop :=
  let P := fun q ↦ fderiv ℝ U q (1, 0)
  let Q := fun q (j : Fin d) ↦ fderiv ℝ U q (0, Pi.single j 1)
  IsOpen D ∧ ∀ p ∈ D, U p ∈ M.Udom ∧ ContDiffAt ℝ 2 U p ∧
    fderiv ℝ (fun q ↦ M.timeFlux (U q) (P q) (Q q)) p (1, 0) +
      ∑ k : Fin d, fderiv ℝ (fun q ↦ M.spaceFlux k (U q) (P q) (Q q)) p (0, Pi.single k 1) =
      M.G (U p)

private lemma fderiv_matrix_mulVec_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Fin n → ℝ} {V : E → Fin n → ℝ} {p v : E}
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hU : DifferentiableAt ℝ U p)
    (hV : DifferentiableAt ℝ V p)
    (hA : ∀ i l : Fin n, DifferentiableAt ℝ (fun W ↦ A W i l) (U p)) :
    DifferentiableAt ℝ (fun q ↦ (A (U q)).mulVec (V q)) p ∧
      fderiv ℝ (fun q ↦ (A (U q)).mulVec (V q)) p v =
        (Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ A W i l) (U p) (fderiv ℝ U p v)).mulVec (V p) +
          (A (U p)).mulVec (fderiv ℝ V p v) := by
  have hcoord : ∀ i : Fin n,
      DifferentiableAt ℝ (fun q ↦ (A (U q)).mulVec (V q) i) p ∧
        fderiv ℝ (fun q ↦ (A (U q)).mulVec (V q) i) p v =
          ∑ l : Fin n,
            (fderiv ℝ (fun W ↦ A W i l) (U p) (fderiv ℝ U p v) * V p l +
              A (U p) i l * fderiv ℝ V p v l) := by
    intro i
    have hsum : (fun q ↦ (A (U q)).mulVec (V q) i) =
        fun q ↦ ∑ l : Fin n, A (U q) i l * V q l := by
      ext q
      simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    have hAl : ∀ l : Fin n, DifferentiableAt ℝ (fun q ↦ A (U q) i l) p := fun l ↦
      (hA i l).comp p hU
    have hVl : ∀ l : Fin n, DifferentiableAt ℝ (fun q ↦ V q l) p := fun l ↦ by
      change DifferentiableAt ℝ (fun q ↦ ContinuousLinearMap.proj (R := ℝ) l (V q)) p
      exact (ContinuousLinearMap.proj (R := ℝ) l).differentiableAt.comp p hV
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun q ↦ A (U q) i l * V q l) p := fun l _ ↦
      (hAl l).mul (hVl l)
    refine ⟨DifferentiableAt.fun_sum hterm, ?_⟩
    rw [fderiv_fun_sum hterm, sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : HasFDerivAt (fun q ↦ A (U q) i l * V q l)
        ((A (U p) i l) • fderiv ℝ (fun q ↦ V q l) p +
          (V p l) • fderiv ℝ (fun q ↦ A (U q) i l) p) p :=
      (hAl l).hasFDerivAt.mul (hVl l).hasFDerivAt
    rw [hmul.fderiv]
    have hdA : fderiv ℝ (fun q ↦ A (U q) i l) p v =
        fderiv ℝ (fun W ↦ A W i l) (U p) (fderiv ℝ U p v) := by
      change fderiv ℝ ((fun W ↦ A W i l) ∘ U) p v = _
      rw [fderiv_comp p (hA i l) hU]
      rfl
    have hdV : fderiv ℝ (fun q ↦ V q l) p v = fderiv ℝ V p v l := by
      have h1 : fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) l) ∘ V) p =
          (ContinuousLinearMap.proj (R := ℝ) l).comp (fderiv ℝ V p) :=
        ((ContinuousLinearMap.proj (R := ℝ) l).hasFDerivAt.comp p hV.hasFDerivAt).fderiv
      exact congrArg (· v) h1
    simp only [add_apply, smul_apply, smul_eq_mul, hdA, hdV]
    ring
  have hdiff : DifferentiableAt ℝ (fun q ↦ (A (U q)).mulVec (V q)) p :=
    differentiableAt_pi.mpr fun i ↦ (hcoord i).1
  refine ⟨hdiff, ?_⟩
  ext i
  have hi_clm :
      fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) i) ∘ fun q ↦ (A (U q)).mulVec (V q)) p =
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          (fderiv ℝ (fun q ↦ (A (U q)).mulVec (V q)) p) :=
    ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
  have hi : fderiv ℝ (fun q ↦ (A (U q)).mulVec (V q)) p v i =
      fderiv ℝ (fun q ↦ (A (U q)).mulVec (V q) i) p v :=
    (congrArg (· v) hi_clm).symm
  rw [hi, (hcoord i).2]
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Product-rule reduction: every classical $C^2$ solution of the divergence-form dissipative
balance law satisfies the induced quasisemilinear second-order PDE. -/
theorem FirstOrderDissipativeSystem.dissipativeBalance_implies_secondOrderQuasi
    (hflux : M.HasDifferentiableFluxes)
    {D : Set (ℝ × (Fin d → ℝ))} {U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ}
    (hsol : M.SatisfiesDissipativeBalance D U) :
    M.toQuasisemilinear.SatisfiesSecondOrderQuasi D U := by
  rcases hsol with ⟨hD, hp⟩
  rw [QuasisemilinearSecondOrderSystem.satisfiesSecondOrderQuasi_iff]
  refine ⟨hD, ?_⟩
  intro p hpD
  rcases hp p hpD with ⟨hUdom, hfU, hbal⟩
  refine ⟨hUdom, hfU, ?_⟩
  rcases hflux (U p) hUdom with ⟨hdF0, hdFk, hdB00, hdD0j, hdDk0, hdB⟩
  let P : (ℝ × (Fin d → ℝ)) → Fin n → ℝ := fun q ↦ fderiv ℝ U q (1, 0)
  let Q : (ℝ × (Fin d → ℝ)) → Fin d → Fin n → ℝ := fun q j ↦ fderiv ℝ U q (0, Pi.single j 1)
  have hdiffU : DifferentiableAt ℝ U p := hfU.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ U) p :=
    hfU.fderiv_right_succ.differentiableAt one_ne_zero
  have hdiffP : DifferentiableAt ℝ P p := hdf.clm_apply (differentiableAt_const (1, 0))
  have hdiffQ : ∀ j : Fin d, DifferentiableAt ℝ (fun q ↦ Q q j) p := fun j ↦
    hdf.clm_apply (differentiableAt_const (0, Pi.single j 1))
  have hsymm : IsSymmSndFDerivAt ℝ U p := hfU.isSymmSndFDerivAt (by simp)
  have hPQ_symm : ∀ k : Fin d,
      fderiv ℝ P p (0, Pi.single k 1) = fderiv ℝ (fun q ↦ Q q k) p (1, 0) := by
    intro k
    have h1 := fderiv_clm_apply hdf (differentiableAt_const (1, 0))
    have h2 := fderiv_clm_apply hdf (differentiableAt_const (0, Pi.single k 1))
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h1 h2
    change fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (0, Pi.single k 1) =
      fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single k 1)) p (1, 0)
    rw [h1, h2]
    exact hsymm.eq (0, Pi.single k 1) (1, 0)
  have hF0 : DifferentiableAt ℝ (fun q ↦ M.F0 (U q)) p ∧
      fderiv ℝ (fun q ↦ M.F0 (U q)) p (1, 0) = fderiv ℝ M.F0 (U p) (P p) := by
    refine ⟨hdF0.comp p hdiffU, ?_⟩
    change fderiv ℝ (M.F0 ∘ U) p (1, 0) = _
    rw [fderiv_comp p hdF0 hdiffU]
    rfl
  have hB00 := fderiv_matrix_mulVec_comp M.B00 hdiffU hdiffP hdB00 (v := (1, 0))
  have hD0j : ∀ j : Fin d,
      DifferentiableAt ℝ (fun q ↦ (M.D0j (U q) j).mulVec (Q q j)) p ∧
        fderiv ℝ (fun q ↦ (M.D0j (U q) j).mulVec (Q q j)) p (1, 0) =
          (Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.D0j W j i l) (U p) (P p)).mulVec (Q p j) +
            (M.D0j (U p) j).mulVec (fderiv ℝ (fun q ↦ Q q j) p (1, 0)) := fun j ↦
    fderiv_matrix_mulVec_comp (fun W ↦ M.D0j W j) hdiffU (hdiffQ j) (hdD0j j) (v := (1, 0))
  have htime :
      fderiv ℝ (fun q ↦ M.timeFlux (U q) (P q) (Q q)) p (1, 0) =
        fderiv ℝ M.F0 (U p) (P p) +
          ((Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.B00 W i l) (U p) (P p)).mulVec (P p) +
            (M.B00 (U p)).mulVec (fderiv ℝ P p (1, 0))) +
          ∑ j : Fin d,
            ((Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.D0j W j i l) (U p) (P p)).mulVec (Q p j) +
              (M.D0j (U p) j).mulVec (fderiv ℝ (fun q ↦ Q q j) p (1, 0))) := by
    have hd12 : DifferentiableAt ℝ (fun q ↦ M.F0 (U q) + (M.B00 (U q)).mulVec (P q)) p :=
      hF0.1.add hB00.1
    have hd3 : DifferentiableAt ℝ (fun q ↦ ∑ j : Fin d, (M.D0j (U q) j).mulVec (Q q j)) p :=
      DifferentiableAt.fun_sum fun j _ ↦ (hD0j j).1
    change fderiv ℝ (fun q ↦ (M.F0 (U q) + (M.B00 (U q)).mulVec (P q)) +
      ∑ j : Fin d, (M.D0j (U q) j).mulVec (Q q j)) p (1, 0) = _
    rw [fderiv_fun_add hd12 hd3, add_apply,
      fderiv_fun_add hF0.1 hB00.1, add_apply,
      fderiv_fun_sum fun j _ ↦ (hD0j j).1, sum_apply, hF0.2, hB00.2]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (hD0j j).2
  have hspace : ∀ k : Fin d,
      fderiv ℝ (fun q ↦ M.spaceFlux k (U q) (P q) (Q q)) p (0, Pi.single k 1) =
        fderiv ℝ (fun W ↦ M.Fk W k) (U p) (Q p k) +
          ((Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.Dk0 W k i l) (U p) (Q p k)).mulVec (P p) +
            (M.Dk0 (U p) k).mulVec (fderiv ℝ (fun q ↦ Q q k) p (1, 0))) +
          ∑ j : Fin d,
            ((Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.B W j k i l) (U p) (Q p k)).mulVec (Q p j) +
              (M.B (U p) j k).mulVec (fderiv ℝ (fun q ↦ Q q j) p (0, Pi.single k 1))) := by
    intro k
    have hFk : DifferentiableAt ℝ (fun q ↦ M.Fk (U q) k) p ∧
        fderiv ℝ (fun q ↦ M.Fk (U q) k) p (0, Pi.single k 1) =
          fderiv ℝ (fun W ↦ M.Fk W k) (U p) (Q p k) := by
      refine ⟨(hdFk k).comp p hdiffU, ?_⟩
      change fderiv ℝ ((fun W ↦ M.Fk W k) ∘ U) p (0, Pi.single k 1) = _
      rw [fderiv_comp p (hdFk k) hdiffU]
      rfl
    have hDk0 := fderiv_matrix_mulVec_comp (fun W ↦ M.Dk0 W k) hdiffU hdiffP (hdDk0 k)
      (v := (0, Pi.single k 1))
    have hBjk : ∀ j : Fin d,
        DifferentiableAt ℝ (fun q ↦ (M.B (U q) j k).mulVec (Q q j)) p ∧
          fderiv ℝ (fun q ↦ (M.B (U q) j k).mulVec (Q q j)) p (0, Pi.single k 1) =
            (Matrix.of fun i l ↦ fderiv ℝ (fun W ↦ M.B W j k i l) (U p) (Q p k)).mulVec (Q p j) +
              (M.B (U p) j k).mulVec (fderiv ℝ (fun q ↦ Q q j) p (0, Pi.single k 1)) := fun j ↦
      fderiv_matrix_mulVec_comp (fun W ↦ M.B W j k) hdiffU (hdiffQ j) (hdB j k)
        (v := (0, Pi.single k 1))
    have hd12 : DifferentiableAt ℝ (fun q ↦ M.Fk (U q) k + (M.Dk0 (U q) k).mulVec (P q)) p :=
      hFk.1.add hDk0.1
    have hd3 : DifferentiableAt ℝ (fun q ↦ ∑ j : Fin d, (M.B (U q) j k).mulVec (Q q j)) p :=
      DifferentiableAt.fun_sum fun j _ ↦ (hBjk j).1
    change fderiv ℝ (fun q ↦ (M.Fk (U q) k + (M.Dk0 (U q) k).mulVec (P q)) +
      ∑ j : Fin d, (M.B (U q) j k).mulVec (Q q j)) p (0, Pi.single k 1) = _
    rw [fderiv_fun_add hd12 hd3, add_apply,
      fderiv_fun_add hFk.1 hDk0.1, add_apply,
      fderiv_fun_sum fun j _ ↦ (hBjk j).1, sum_apply, hFk.2, hDk0.2,
      hPQ_symm k]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (hBjk j).2
  change (M.B00 (U p)).mulVec (fderiv ℝ P p (1, 0)) +
      ∑ j : Fin d, ((M.D0j (U p) j + M.Dk0 (U p) j).mulVec (fderiv ℝ (fun q ↦ Q q j) p (1, 0))) +
      ∑ j : Fin d, ∑ k : Fin d,
        (M.B (U p) j k).mulVec (fderiv ℝ (fun q ↦ Q q j) p (0, Pi.single k 1)) =
    M.inducedH (U p) (P p) (Q p)
  change fderiv ℝ (fun q ↦ M.timeFlux (U q) (P q) (Q q)) p (1, 0) +
      ∑ k : Fin d, fderiv ℝ (fun q ↦ M.spaceFlux k (U q) (P q) (Q q)) p (0, Pi.single k 1) =
    M.G (U p) at hbal
  rw [htime, Finset.sum_congr rfl fun k _ ↦ hspace k] at hbal
  ext i
  have hbali := congrFun hbal i
  simp only [FirstOrderDissipativeSystem.inducedH, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    Matrix.add_mulVec] at hbali ⊢
  have hcomm_sum :
      (∑ x : Fin d, ∑ j : Fin d,
          (M.B (U p) j x).mulVec (fderiv ℝ (fun q ↦ Q q j) p (0, Pi.single x 1)) i) =
        ∑ j : Fin d, ∑ k : Fin d,
          (M.B (U p) j k).mulVec (fderiv ℝ (fun q ↦ Q q j) p (0, Pi.single k 1)) i :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hbali ⊢
  linarith [hbali, hcomm_sum]

/-- Combined $C^2 \to C^1$ reduction: every classical $C^2$ solution of the divergence-form
dissipative balance law lifts via $\mathcal{V} = (U_t, U_{x^1}, \dots, U_{x^d}, U)$ to a $C^1$
solution of the $(d+2)n$-dimensional first-order counterpart associated to
`M.toQuasisemilinear`. -/
theorem FirstOrderDissipativeSystem.dissipativeBalance_implies_firstOrderQuasi
    (hflux : M.HasDifferentiableFluxes)
    {D : Set (ℝ × (Fin d → ℝ))} {U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ}
    (hsol : M.SatisfiesDissipativeBalance D U) :
    M.toQuasisemilinear.SatisfiesFirstOrderQuasiSystem D (quasiLiftSolution U) ∧
      ∀ p ∈ D, ContDiffAt ℝ 1 (quasiLiftSolution U) p :=
  M.toQuasisemilinear.secondOrder_implies_firstOrder
    (M.dissipativeBalance_implies_secondOrderQuasi hflux hsol)

/-- For any divergence-form first-order dissipative constitutive system whose induced principal
second-order operator is pointwise semi-strictly definitely hyperbolic, every smooth mode of its
$(d+2)n$-dimensional first-order formulation is linearly degenerate. -/
theorem FirstOrderDissipativeSystem.corollary_1
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hSSDH : M.toQuasisemilinear.IsPointwiseSSDH)
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hm : M.toQuasisemilinear.IsSmoothQuasiModeOn Vstar ξ lam R) :
    IsLinearlyDegenerateModeOn Vstar lam R :=
  M.toQuasisemilinear.proposition_1_linearly_degenerate hξ hSSDH hm

/-- Companion linear-degeneracy result for weak modes of a divergence-form first-order dissipative
system under continuity of the principal coefficients on the open state domain $\mathcal{U}$. -/
theorem FirstOrderDissipativeSystem.corollary_1_of_hasContinuousCoeffs
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hUdom : IsOpen M.Udom)
    (hSSDH : M.toQuasisemilinear.IsPointwiseSSDH)
    (hcont : M.toQuasisemilinear.HasContinuousCoeffs)
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hm : M.toQuasisemilinear.IsWeakQuasiModeOn Vstar ξ lam R) :
    IsLinearlyDegenerateModeOn Vstar lam R :=
  M.toQuasisemilinear.proposition_1_of_hasContinuousCoeffs hξ hUdom hSSDH hcont hm

end DissipativeSystemAPI

/-! ### Section 4.2: Concrete $n = 3, d = 2$ Nonlinear Dissipative Witness with $\nu = 2$ Mode -/

section ConcreteFluidWitness3D

open scoped ContDiff

/-- Diagonal vector $(2(1 + U_0), 2(1 + U_0), 12(1 + U_0))$ for the spatial viscosity tensor of
`fluidSample3D`, featuring a repeated pair (multiplicity $\nu = 2$) and a distinct third speed
(multiplicity $\nu = 1$). -/
def fluidSample3DBDiag (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * (1 + U 0), 2 * (1 + U 0), 12 * (1 + U 0)]

/-- Diagonal vector $(U_0, U_0, 2 U_0)$ for $D^{01}(U) = D^{10}(U)$, making $C^1(U) =
\mathrm{diag}(2 U_0, 2 U_0, 4 U_0)$ non-constant and non-vanishing on $\{U : U_0 > 0\}$. -/
def fluidSample3DDDiag (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 0, U 0, 2 * U 0]

/-- Concrete nonlinear $3 \times 3$ divergence-form dissipative model in $d = 2$ spatial dimensions
on the open half-space $\mathcal{U} = \{U \in \mathbb{R}^3 : U_0 > 0\}$, with nonlinear equilibrium
fluxes $F^0(U) = (U_0^2, U_1, U_2)$, $F^1(U) = (U_0 U_1, \tfrac{1}{2} U_0^2, 0)$, non-constant
principal coefficients $B^{00}(U) = -(1 + U_0) I_3$, $D^{01}(U) = D^{10}(U) =
\mathrm{diag}(U_0, U_0, 2 U_0)$, and $B^{jk}(U) = \delta_{jk}\,\mathrm{diag}(2(1+U_0), 2(1+U_0),
12(1+U_0))$. -/
noncomputable def fluidSample3D : FirstOrderDissipativeSystem 2 3 where
  Udom := {U | 0 < U 0}
  F0 U := ![U 0 ^ 2, U 1, U 2]
  Fk U k := if k = 0 then ![U 0 * U 1, (1 / 2 : ℝ) * U 0 ^ 2, 0] else 0
  B00 U := -((1 + U 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  D0j U j := if j = 0 then Matrix.diagonal (fluidSample3DDDiag U) else 0
  Dk0 U k := if k = 0 then Matrix.diagonal (fluidSample3DDDiag U) else 0
  B U j k := if j = k then Matrix.diagonal (fluidSample3DBDiag U) else 0
  G U := ![-U 0, -U 1, -U 2]

/-- The state domain $\mathcal{U} = \{U \in \mathbb{R}^3 : U_0 > 0\}$ of `fluidSample3D` is
open. -/
lemma isOpen_fluidSample3D_Udom : IsOpen fluidSample3D.Udom :=
  isOpen_lt continuous_const (continuous_apply 0)

private lemma sphere_fin2_sq_sum_eq_one
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ξ 0 ^ 2 + ξ 1 ^ 2 = 1 := by
  have hnorm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ
  have hs := EuclideanSpace.norm_sq_eq ξ
  rw [hnorm, one_pow, Fin.sum_univ_two] at hs
  simpa [Real.norm_eq_abs, sq_abs] using hs.symm

private lemma fluidSample3D_BMat (U : Fin 3 → ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (fluidSample3D.toQuasisemilinear.freeze U).BMat ξ =
      Matrix.diagonal (fluidSample3DBDiag U) := by
  have hsq := sphere_fin2_sq_sum_eq_one hξ
  ext i j
  have hsum : (fluidSample3D.toQuasisemilinear.freeze U).BMat ξ i j =
      (ξ 0 ^ 2 + ξ 1 ^ 2) * Matrix.diagonal (fluidSample3DBDiag U) i j := by
    rw [LinearSecondOrderSystem.BMat_apply]
    simp only [QuasisemilinearSecondOrderSystem.freeze_B,
      FirstOrderDissipativeSystem.toQuasisemilinear_B, fluidSample3D,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, Matrix.zero_apply, mul_zero, add_zero, zero_add]
    ring
  rw [hsum, hsq, one_mul]

private lemma fluidSample3D_CMat (U : Fin 3 → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (fluidSample3D.toQuasisemilinear.freeze U).CMat ξ =
      Matrix.diagonal ![2 * U 0 * ξ 0, 2 * U 0 * ξ 0, 4 * U 0 * ξ 0] := by
  ext i j
  rw [LinearSecondOrderSystem.CMat_apply]
  simp only [QuasisemilinearSecondOrderSystem.freeze_C,
    FirstOrderDissipativeSystem.toQuasisemilinear_C, fluidSample3D,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, Matrix.zero_apply, add_zero, mul_zero]
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [fluidSample3DDDiag] <;> ring
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma fluidSample3D_pencil (U : Fin 3 → ℝ) (ξ₀ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (fluidSample3D.toQuasisemilinear.freeze U).pencil ξ₀ ξ =
      Matrix.diagonal
        ![(negQuadPoly (1 + U 0) (2 * U 0 * ξ 0) (2 * (1 + U 0))).eval ξ₀,
          (negQuadPoly (1 + U 0) (2 * U 0 * ξ 0) (2 * (1 + U 0))).eval ξ₀,
          (negQuadPoly (1 + U 0) (4 * U 0 * ξ 0) (12 * (1 + U 0))).eval ξ₀] := by
  refine Matrix.ext fun i j ↦ ?_
  rw [LinearSecondOrderSystem.pencil_apply, fluidSample3D_BMat U hξ, fluidSample3D_CMat U ξ]
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [fluidSample3D, fluidSample3DBDiag, eval_negQuadPoly] <;> ring
  · simp [fluidSample3D, hij]

private lemma fluidSample3D_dispersionPoly (U : Fin 3 → ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (fluidSample3D.toQuasisemilinear.freeze U).dispersionPoly ξ =
      negQuadPoly (1 + U 0) (2 * U 0 * ξ 0) (2 * (1 + U 0)) ^ 2 *
        negQuadPoly (1 + U 0) (4 * U 0 * ξ 0) (12 * (1 + U 0)) := by
  rw [LinearSecondOrderSystem.dispersionPoly_def]
  dsimp only
  let q₁ := negQuadPoly (1 + U 0) (2 * U 0 * ξ 0) (2 * (1 + U 0))
  let q₃ := negQuadPoly (1 + U 0) (4 * U 0 * ξ 0) (12 * (1 + U 0))
  have hpen : (fluidSample3D.toQuasisemilinear.freeze U).polyPencil ξ =
      Matrix.diagonal ![q₁, q₁, q₃] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearSecondOrderSystem.polyPencil_apply, fluidSample3D_BMat U hξ, fluidSample3D_CMat U ξ]
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [fluidSample3D, fluidSample3DBDiag, q₁, q₃, negQuadPoly_def]
        <;> ring
    · simp [fluidSample3D, hij]
  rw [hpen, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma fluidSample3D_quads_disjoint {U : Fin 3 → ℝ} (hU : 0 < U 0)
    {ξ : EuclideanSpace ℝ (Fin 2)}
    {r s : ℝ}
    (hr : (negQuadPoly (1 + U 0) (2 * U 0 * ξ 0) (2 * (1 + U 0))).IsRoot r)
    (hs : (negQuadPoly (1 + U 0) (4 * U 0 * ξ 0) (12 * (1 + U 0))).IsRoot s) :
    r ≠ s := by
  intro hrs
  subst hrs
  rw [Polynomial.IsRoot, eval_negQuadPoly] at hr hs
  have hr2 : (1 + U 0) * r ^ 2 = -8 * (1 + U 0) := by linarith
  nlinarith [sq_nonneg r, hU]

/-- Pointwise semi-strict definite hyperbolicity of `fluidSample3D.toQuasisemilinear` on
$\mathcal{U} = \{U \in \mathbb{R}^3 : U_0 > 0\}$, with constant root-multiplicity profile
`{2, 2, 1, 1}` across $S^1$ (two repeated roots of multiplicity $\nu = 2$ and two simple roots of
multiplicity $\nu = 1$). -/
theorem isPointwiseSSDH_fluidSample3D :
    fluidSample3D.toQuasisemilinear.IsPointwiseSSDH := by
  rw [QuasisemilinearSecondOrderSystem.isPointwiseSSDH_iff]
  intro U hU
  have hU0 : 0 < U 0 := hU
  let a := 1 + U 0
  have ha : 0 < a := by positivity
  have hc1 : 0 < 2 * a := by positivity
  have hc3 : 0 < 12 * a := by positivity
  have hB00 : (-(fluidSample3D.toQuasisemilinear.freeze U).B00).PosDef := by
    have heq : -(fluidSample3D.toQuasisemilinear.freeze U).B00 =
        Matrix.diagonal (fun _ : Fin 3 ↦ a) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [fluidSample3D, a]
      · simp [fluidSample3D, hij]
    rw [heq]
    exact Matrix.PosDef.diagonal fun _ ↦ ha
  have hroots : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      let q₁ := negQuadPoly a (2 * U 0 * ξ 0) (2 * a)
      let q₃ := negQuadPoly a (4 * U 0 * ξ 0) (12 * a)
      ∃ r₁ r₂ r₃ r₄ : ℝ,
        q₁.roots = {r₁, r₂} ∧
        q₃.roots = {r₃, r₄} ∧
        (fluidSample3D.toQuasisemilinear.freeze U).dispersionPoly ξ = q₁ ^ 2 * q₃ ∧
        ((fluidSample3D.toQuasisemilinear.freeze U).dispersionPoly ξ).roots =
          r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ {r₄} ∧
        (r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ)).Nodup := by
    intro ξ hξ q₁ q₃
    have hdp := fluidSample3D_dispersionPoly U hξ
    have hq1_ne : q₁ ≠ 0 := negQuadPoly_ne_zero hc1
    have hq3_ne : q₃ ≠ 0 := negQuadPoly_ne_zero hc3
    let r₁ := (2 * U 0 * ξ 0 + √((2 * U 0 * ξ 0) ^ 2 + 4 * a * (2 * a))) / (2 * a)
    let r₂ := (2 * U 0 * ξ 0 - √((2 * U 0 * ξ 0) ^ 2 + 4 * a * (2 * a))) / (2 * a)
    let r₃ := (4 * U 0 * ξ 0 + √((4 * U 0 * ξ 0) ^ 2 + 4 * a * (12 * a))) / (2 * a)
    let r₄ := (4 * U 0 * ξ 0 - √((4 * U 0 * ξ 0) ^ 2 + 4 * a * (12 * a))) / (2 * a)
    have hrq1 : q₁.roots = {r₁, r₂} := negQuadPoly_roots ha hc1
    have hrq3 : q₃.roots = {r₃, r₄} := negQuadPoly_roots ha hc3
    have hmul : (q₁ ^ 2 * q₃).roots = r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ {r₄} := by
      rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 2 hq1_ne) hq3_ne),
        sq, Polynomial.roots_mul (mul_ne_zero hq1_ne hq1_ne), hrq1, hrq3]
      ext x
      simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
        Multiset.count_singleton]
      ring
    have hr1 : q₁.IsRoot r₁ := by rw [← Polynomial.mem_roots hq1_ne, hrq1]; simp
    have hr2 : q₁.IsRoot r₂ := by rw [← Polynomial.mem_roots hq1_ne, hrq1]; simp
    have hr3 : q₃.IsRoot r₃ := by rw [← Polynomial.mem_roots hq3_ne, hrq3]; simp
    have hr4 : q₃.IsRoot r₄ := by rw [← Polynomial.mem_roots hq3_ne, hrq3]; simp
    have h12 : r₁ ≠ r₂ := negQuadPoly_roots_ne ha hc1
    have h34 : r₃ ≠ r₄ := negQuadPoly_roots_ne ha hc3
    refine ⟨r₁, r₂, r₃, r₄, hrq1, hrq3, hdp, ?_, ?_⟩
    · rw [hdp]; exact hmul
    · simp [Multiset.nodup_cons, h12, h34,
        fluidSample3D_quads_disjoint hU0 hr1 hr3,
        fluidSample3D_quads_disjoint hU0 hr1 hr4,
        fluidSample3D_quads_disjoint hU0 hr2 hr3,
        fluidSample3D_quads_disjoint hU0 hr2 hr4]
  rw [LinearSecondOrderSystem.isSemiStrictlyDefinitelyHyperbolic_iff]
  refine ⟨hB00, ?_, ?_, ?_⟩
  · intro ξ hξ
    rw [fluidSample3D_dispersionPoly U hξ]
    have hq1_ne := negQuadPoly_ne_zero (a := a) (b := 2 * U 0 * ξ 0) hc1
    have hq3_ne := negQuadPoly_ne_zero (a := a) (b := 4 * U 0 * ξ 0) hc3
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.natDegree_mul (pow_ne_zero 2 hq1_ne) hq3_ne, Polynomial.natDegree_pow,
        negQuadPoly_natDegree ha hc1, negQuadPoly_natDegree ha hc3]
    · exact ((negQuadPoly_splits ha hc1).pow 2).mul (negQuadPoly_splits ha hc3)
    · rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_negQuadPoly, eval_negQuadPoly]
      have h1 : -((1 + U 0) * 0 ^ 2) + 2 * U 0 * ξ 0 * 0 + 2 * (1 + U 0) = 2 * a := by
        simp [a]
      have h2 : -((1 + U 0) * 0 ^ 2) + 4 * U 0 * ξ 0 * 0 + 12 * (1 + U 0) = 12 * a := by
        simp [a]
      rw [h1, h2]
      exact mul_ne_zero (pow_ne_zero 2 hc1.ne') hc3.ne'
  · intro ξ hξ η hη
    have hmult : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        polyRootMultiplicities
          ((fluidSample3D.toQuasisemilinear.freeze U).dispersionPoly ζ) = {2, 2, 1, 1} := by
      intro ζ hζ
      obtain ⟨r₁, r₂, r₃, r₄, _, _, _, hroots_all, hnd⟩ := hroots ζ hζ
      rw [polyRootMultiplicities_def]
      dsimp only
      set p := (fluidSample3D.toQuasisemilinear.freeze U).dispersionPoly ζ
      have hnd' := hnd
      simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton] at hnd'
      rcases hnd' with ⟨hr1_not, hr2_not, hr34, _⟩
      have h12 : r₁ ≠ r₂ := fun h ↦ hr1_not (Or.inl h)
      have h13 : r₁ ≠ r₃ := fun h ↦ hr1_not (Or.inr (Or.inl h))
      have h14 : r₁ ≠ r₄ := fun h ↦ hr1_not (Or.inr (Or.inr h))
      have h23 : r₂ ≠ r₃ := fun h ↦ hr2_not (Or.inl h)
      have h24 : r₂ ≠ r₄ := fun h ↦ hr2_not (Or.inr h)
      have hdedup :
          (r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ)).dedup =
            r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ {r₄} := by
        have h1 : r₁ ∈ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ) := by simp
        have h2 : r₂ ∈ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ) := by simp
        have hr1_not2 : r₁ ∉ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ) := by
          simp [h12, h13, h14]
        have hnd234 : (r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ)).Nodup := (Multiset.nodup_cons.mp hnd).2
        rw [Multiset.dedup_cons_of_mem h1, Multiset.dedup_cons_of_notMem hr1_not2,
          Multiset.dedup_cons_of_mem h2, Multiset.dedup_eq_self.mpr hnd234]
      have hcnt : ∀ x : ℝ, p.rootMultiplicity x =
          Multiset.count x (r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ)) := by
        intro x
        rw [← Polynomial.count_roots, hroots_all]
      change Multiset.map p.rootMultiplicity p.roots.dedup = {2, 2, 1, 1}
      rw [hroots_all, hdedup]
      simp only [Multiset.map_cons, Multiset.map_singleton, hcnt, Multiset.count_cons,
        Multiset.count_singleton, h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm,
        h24, h24.symm, hr34, Ne.symm hr34, ↓reduceIte]
      rfl
    rw [hmult ξ hξ, hmult η hη]
  · intro ξ hξ ξ₀ hroot
    obtain ⟨r₁, r₂, r₃, r₄, hrq1, hrq3, hdp, hroots_all, hnd⟩ := hroots ξ hξ
    let q₁ := negQuadPoly a (2 * U 0 * ξ 0) (2 * a)
    let q₃ := negQuadPoly a (4 * U 0 * ξ 0) (12 * a)
    have hq1_ne : q₁ ≠ 0 := negQuadPoly_ne_zero hc1
    have hq3_ne : q₃ ≠ 0 := negQuadPoly_ne_zero hc3
    have hp_ne : (fluidSample3D.toQuasisemilinear.freeze U).dispersionPoly ξ ≠ 0 := by
      rw [hdp]
      exact mul_ne_zero (pow_ne_zero 2 hq1_ne) hq3_ne
    let dvec : Fin 3 → ℝ := ![q₁.eval ξ₀, q₁.eval ξ₀, q₃.eval ξ₀]
    have hpen : (fluidSample3D.toQuasisemilinear.freeze U).pencil ξ₀ ξ =
        Matrix.diagonal dvec := fluidSample3D_pencil U ξ₀ hξ
    rw [LinearSecondOrderSystem.amplitudeSpace_def]
    dsimp only
    rw [congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ Module.finrank ℝ (LinearMap.ker M.mulVecLin))
      hpen, finrank_ker_diagonal_mulVecLin]
    have hmem : ξ₀ ∈ r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ) := by
      rw [← hroots_all]
      exact (Polynomial.mem_roots hp_ne).mpr hroot
    simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton] at hnd hmem
    rcases hnd with ⟨hr1_not, hr2_not, hr34, _⟩
    have h12 : r₁ ≠ r₂ := fun h ↦ hr1_not (Or.inl h)
    have h13 : r₁ ≠ r₃ := fun h ↦ hr1_not (Or.inr (Or.inl h))
    have h14 : r₁ ≠ r₄ := fun h ↦ hr1_not (Or.inr (Or.inr h))
    have h23 : r₂ ≠ r₃ := fun h ↦ hr2_not (Or.inl h)
    have h24 : r₂ ≠ r₄ := fun h ↦ hr2_not (Or.inr h)
    have h34 : r₃ ≠ r₄ := hr34
    have hrm : ((fluidSample3D.toQuasisemilinear.freeze U).dispersionPoly ξ).rootMultiplicity ξ₀ =
        Multiset.count ξ₀ (r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ)) := by
      rw [← Polynomial.count_roots, hroots_all]
    rw [hrm]
    have hcase : (ξ₀ = r₁ ∨ ξ₀ = r₂) ∨ (ξ₀ = r₃ ∨ ξ₀ = r₄) := by tauto
    rcases hcase with h12_case | h34_case
    · have hq1_zero : q₁.eval ξ₀ = 0 := by
        change q₁.IsRoot ξ₀
        rw [← Polynomial.mem_roots hq1_ne, hrq1]
        rcases h12_case with rfl | rfl <;> simp
      have hq3_nz : q₃.eval ξ₀ ≠ 0 := by
        intro h0
        have hs : q₃.IsRoot ξ₀ := h0
        exact fluidSample3D_quads_disjoint hU0 hq1_zero hs rfl
      have hcnt2 :
          Multiset.count ξ₀ (r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ)) = 2 := by
        rcases h12_case with rfl | rfl
        · rw [Multiset.count_cons_self, Multiset.count_cons_self,
            Multiset.count_cons_of_ne h12, Multiset.count_cons_of_ne h12,
            Multiset.count_cons_of_ne h13, Multiset.count_singleton, ite_eq_right h14]
        · rw [Multiset.count_cons_of_ne h12.symm, Multiset.count_cons_of_ne h12.symm,
            Multiset.count_cons_self, Multiset.count_cons_self,
            Multiset.count_cons_of_ne h23, Multiset.count_singleton, ite_eq_right h24]
      rw [hcnt2]
      have hcard : {i : Fin 3 // dvec i = 0} ≃ Fin 2 :=
        { toFun := fun ⟨i, _⟩ ↦
            if i = 0 then 0 else 1
          invFun := fun j ↦
            if j = 0 then ⟨0, by simp [dvec, hq1_zero]⟩ else ⟨1, by simp [dvec, hq1_zero]⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            fin_cases i
            · simp
            · simp
            · exfalso; exact hq3_nz (by simpa [dvec] using hi)
          right_inv := fun j ↦ by fin_cases j <;> simp }
      rw [Fintype.card_congr hcard, Fintype.card_fin]
    · have hq3_zero : q₃.eval ξ₀ = 0 := by
        change q₃.IsRoot ξ₀
        rw [← Polynomial.mem_roots hq3_ne, hrq3]
        rcases h34_case with rfl | rfl <;> simp
      have hq1_nz : q₁.eval ξ₀ ≠ 0 := by
        intro h0
        have hr : q₁.IsRoot ξ₀ := h0
        exact fluidSample3D_quads_disjoint hU0 hr hq3_zero rfl
      have hcnt1 :
          Multiset.count ξ₀ (r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ r₃ ::ₘ ({r₄} : Multiset ℝ)) = 1 := by
        rcases h34_case with rfl | rfl
        · rw [Multiset.count_cons_of_ne h13.symm, Multiset.count_cons_of_ne h13.symm,
            Multiset.count_cons_of_ne h23.symm, Multiset.count_cons_of_ne h23.symm,
            Multiset.count_cons_self, Multiset.count_singleton, ite_eq_right h34]
        · rw [Multiset.count_cons_of_ne h14.symm, Multiset.count_cons_of_ne h14.symm,
            Multiset.count_cons_of_ne h24.symm, Multiset.count_cons_of_ne h24.symm,
            Multiset.count_cons_of_ne h34.symm, Multiset.count_singleton_self]
      rw [hcnt1]
      have hcard : {i : Fin 3 // dvec i = 0} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨2, by simp [dvec, hq3_zero]⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            fin_cases i
            · exfalso; exact hq1_nz (by simpa [dvec] using hi)
            · exfalso; exact hq1_nz (by simpa [dvec] using hi)
            · rfl
          right_inv := fun j ↦ by fin_cases j; rfl }
      rw [Fintype.card_congr hcard, Fintype.card_fin]

private lemma continuous_diagonal_matrix {m : ℕ} {α : Type*} [TopologicalSpace α]
    {dvec : α → Fin m → ℝ} (hd : ∀ i : Fin m, Continuous (fun x ↦ dvec x i)) :
    Continuous (fun x ↦ Matrix.diagonal (dvec x)) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa only [Matrix.diagonal_apply_eq] using hd i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const

/-- Principal-coefficient continuity of `fluidSample3D.toQuasisemilinear` on $\mathcal{U}$. -/
theorem hasContinuousCoeffs_fluidSample3D :
    fluidSample3D.toQuasisemilinear.HasContinuousCoeffs := by
  rw [QuasisemilinearSecondOrderSystem.hasContinuousCoeffs_iff]
  have hD : Continuous (fun U : Fin 3 → ℝ ↦ Matrix.diagonal (fluidSample3DDDiag U)) :=
    continuous_diagonal_matrix fun i ↦ by
      fin_cases i <;>
        first | exact continuous_apply 0 | exact continuous_const.mul (continuous_apply 0)
  have hB : Continuous (fun U : Fin 3 → ℝ ↦ Matrix.diagonal (fluidSample3DBDiag U)) :=
    continuous_diagonal_matrix fun i ↦ by
      fin_cases i <;> exact continuous_const.mul (continuous_const.add (continuous_apply 0))
  refine ⟨Continuous.continuousOn (continuous_matrix fun i j ↦ ?_), fun k ↦ ?_, fun j k ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hfn : (fun U ↦ fluidSample3D.toQuasisemilinear.B00 U i i) =
          fun U : Fin 3 → ℝ ↦ -(1 + U 0) := by ext U; simp [fluidSample3D]
      exact hfn ▸ (continuous_const.add (continuous_apply 0)).neg
    · have hfn : (fun U ↦ fluidSample3D.toQuasisemilinear.B00 U i j) = fun _ ↦ 0 := by
        ext U; simp [fluidSample3D, hij]
      exact hfn ▸ continuous_const
  · refine Continuous.continuousOn ?_
    by_cases hk0 : k = 0
    · subst hk0
      have hfn : (fun U ↦ fluidSample3D.toQuasisemilinear.C U 0) =
          fun U ↦ Matrix.diagonal (fluidSample3DDDiag U) +
            Matrix.diagonal (fluidSample3DDDiag U) := by ext U i j; simp [fluidSample3D]
      exact hfn ▸ hD.add hD
    · have hfn : (fun U ↦ fluidSample3D.toQuasisemilinear.C U k) = fun _ ↦ 0 := by
        ext U i j; simp [fluidSample3D, hk0]
      exact hfn ▸ continuous_const
  · refine Continuous.continuousOn ?_
    by_cases hjk : j = k
    · subst hjk
      have hfn : (fun U ↦ fluidSample3D.toQuasisemilinear.B U j j) =
          fun U ↦ Matrix.diagonal (fluidSample3DBDiag U) := by ext U i l; simp [fluidSample3D]
      exact hfn ▸ hB
    · have hfn : (fun U ↦ fluidSample3D.toQuasisemilinear.B U j k) = fun _ ↦ 0 := by
        ext U i l; simp [fluidSample3D, hjk]
      exact hfn ▸ continuous_const

/-- Smooth non-constant characteristic speed $\lambda(\mathcal{V}, \boldsymbol{\xi})$ associated
to the positive $\nu = 2$ dispersion root of `fluidSample3D`:
$$
  \lambda(\mathcal{V}, \boldsymbol{\xi}) =
    -\frac{2 U_0 \xi_0 + \sqrt{(2 U_0 \xi_0)^2 + 8 (1 + U_0)^2}}{2 (1 + U_0)}.
$$ -/
noncomputable def fluidSample3DModeLam (ξ : EuclideanSpace ℝ (Fin 2))
    (v : QuasiState 2 3) : ℝ :=
  -((2 * quasiU 2 3 v 0 * ξ 0 +
      Real.sqrt ((2 * quasiU 2 3 v 0 * ξ 0) ^ 2 + 8 * (1 + quasiU 2 3 v 0) ^ 2)) /
    (2 * (1 + quasiU 2 3 v 0)))

/-- Mode space $\ker(-\lambda(\mathcal{V}, \boldsymbol{\xi})\mathcal{A}^0(\mathcal{V}) +
\mathcal{A}(\mathcal{V}, \boldsymbol{\xi}))$ for `fluidSample3DModeLam`. -/
noncomputable def fluidSample3DModeSpace (ξ : EuclideanSpace ℝ (Fin 2))
    (v : QuasiState 2 3) : Submodule ℝ (QuasiState 2 3) :=
  LinearMap.ker
    ((-fluidSample3DModeLam ξ v) • fluidSample3D.toQuasisemilinear.quasiA0 v +
      fluidSample3D.toQuasisemilinear.quasiDirMat v ξ).mulVecLin

/-- Smoothness ($C^\infty$) of `fluidSample3DModeLam ξ` on the open state neighborhood
`fluidSample3D.toQuasisemilinear.quasiDomain`. -/
theorem contDiffOn_fluidSample3DModeLam (ξ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (fluidSample3DModeLam ξ) fluidSample3D.toQuasisemilinear.quasiDomain := by
  let S := fluidSample3D.toQuasisemilinear.quasiDomain
  let uFn : QuasiState 2 3 → ℝ := fun w ↦ quasiU 2 3 w 0
  have hu : ContDiffOn ℝ ∞ uFn S :=
    (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (quasiU 2 3)).contDiff).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun w ↦ 2 * uFn w * ξ 0) S :=
    (contDiffOn_const.mul hu).mul contDiffOn_const
  have h1u : ContDiffOn ℝ ∞ (fun w ↦ 1 + uFn w) S := contDiffOn_const.add hu
  have hinside : ContDiffOn ℝ ∞ (fun w ↦ (2 * uFn w * ξ 0) ^ 2 + 8 * (1 + uFn w) ^ 2) S :=
    (h1.pow 2).add (contDiffOn_const.mul (h1u.pow 2))
  have hinside_ne : ∀ w ∈ S, (2 * uFn w * ξ 0) ^ 2 + 8 * (1 + uFn w) ^ 2 ≠ 0 := fun w hw ↦ by
    have hw0 : 0 < uFn w := by simpa [S, uFn, fluidSample3D] using hw
    positivity
  have hden_ne : ∀ w ∈ S, 2 * (1 + uFn w) ≠ 0 := fun w hw ↦ by
    have hw0 : 0 < uFn w := by simpa [S, uFn, fluidSample3D] using hw
    positivity
  have hfn : fluidSample3DModeLam ξ =
      fun w ↦ -((2 * uFn w * ξ 0 + √((2 * uFn w * ξ 0) ^ 2 + 8 * (1 + uFn w) ^ 2)) *
        (2 * (1 + uFn w))⁻¹) := by
    ext w; simp only [fluidSample3DModeLam, uFn, div_eq_mul_inv]
  rw [hfn]
  exact ((h1.add (hinside.sqrt hinside_ne)).mul ((contDiffOn_const.mul h1u).inv hden_ne)).neg

/-- Explicit global rank-2 $C^\infty$ basis frame for `fluidSample3DModeSpace ξ` on
`fluidSample3D.toQuasisemilinear.quasiDomain`. -/
noncomputable def fluidSample3DModeFrame (ξ : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) (v : QuasiState 2 3) : QuasiState 2 3 :=
  zeroEndStateLin 2 3
    (liftAmplitudeLin (-fluidSample3DModeLam ξ v) ξ
      (if i = 0 then ![1, 0, 0] else ![0, 1, 0]))

/-- Joint non-vacuity check: `(fluidSample3DModeLam ξ, fluidSample3DModeSpace ξ)` is a genuine
non-constant smooth mode (of multiplicity $\nu = 2$) on the open intended domain
`fluidSample3D.toQuasisemilinear.quasiDomain`. -/
theorem isSmoothQuasiModeOn_fluidSample3D
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    fluidSample3D.toQuasisemilinear.IsSmoothQuasiModeOn
      fluidSample3D.toQuasisemilinear.quasiDomain ξ
      (fluidSample3DModeLam ξ) (fluidSample3DModeSpace ξ) := by
  let S := fluidSample3D.toQuasisemilinear.quasiDomain
  have hopen : IsOpen S :=
    fluidSample3D.toQuasisemilinear.isOpen_quasiDomain isOpen_fluidSample3D_Udom
  let e : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then ![1, 0, 0] else ![0, 1, 0]
  have he_indep : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    fin_cases i
    · simpa [Fin.sum_univ_two, e] using congrFun hg 0
    · simpa [Fin.sum_univ_two, e] using congrFun hg 1
  have hr_smooth : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fluidSample3DModeFrame ξ i) S := fun i ↦ by
    refine contDiffOn_pi.mpr fun a ↦ ?_
    rcases a with (l | ⟨j, l⟩) | l <;>
      simp only [fluidSample3DModeFrame, zeroEndStateLin_inl, zeroEndStateLin_inr,
        liftAmplitudeLin_inl, liftAmplitudeLin_inr]
    · exact ((contDiffOn_fluidSample3DModeLam ξ).neg).mul contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hframe_at : ∀ v ∈ S,
      LinearIndependent ℝ (fun i ↦ fluidSample3DModeFrame ξ i v) ∧
        Submodule.span ℝ (Set.range fun i ↦ fluidSample3DModeFrame ξ i v) =
          fluidSample3DModeSpace ξ v := by
    intro v hv
    let U := quasiU 2 3 v
    have hUdom : U ∈ fluidSample3D.Udom := by simpa [S, U] using hv
    have hU0 : 0 < U 0 := hUdom
    let a := 1 + U 0
    have ha : 0 < a := by positivity
    have hc1 : 0 < 2 * a := by positivity
    let ξ₀ := -fluidSample3DModeLam ξ v
    have hξ₀_eq : ξ₀ = (2 * U 0 * ξ 0 + √((2 * U 0 * ξ 0) ^ 2 + 4 * a * (2 * a))) / (2 * a) := by
      change -fluidSample3DModeLam ξ v = _
      rw [fluidSample3DModeLam]; dsimp only; rw [neg_neg]
      change (2 * U 0 * ξ 0 + √((2 * U 0 * ξ 0) ^ 2 + 8 * (1 + U 0) ^ 2)) / (2 * (1 + U 0)) =
        (2 * U 0 * ξ 0 + √((2 * U 0 * ξ 0) ^ 2 + 4 * a * (2 * a))) / (2 * a)
      congr 2; congr 1; simp only [a]; ring
    have hq1_root : (negQuadPoly a (2 * U 0 * ξ 0) (2 * a)).IsRoot ξ₀ := by
      have hne := negQuadPoly_ne_zero (a := a) (b := 2 * U 0 * ξ 0) hc1
      rw [← Polynomial.mem_roots hne, negQuadPoly_roots ha hc1, hξ₀_eq]; simp
    have hq3_nz : (negQuadPoly a (4 * U 0 * ξ 0) (12 * a)).eval ξ₀ ≠ 0 :=
      fun h0 ↦ fluidSample3D_quads_disjoint hU0 hq1_root h0 rfl
    have hroot : ((fluidSample3D.toQuasisemilinear.freeze U).dispersionPoly ξ).IsRoot ξ₀ := by
      rw [Polynomial.IsRoot, fluidSample3D_dispersionPoly U hξ, Polynomial.eval_mul,
        Polynomial.eval_pow]
      change (negQuadPoly a (2 * U 0 * ξ 0) (2 * a)).eval ξ₀ ^ 2 * _ = 0
      rw [hq1_root]; simp
    have hssdh := (QuasisemilinearSecondOrderSystem.isPointwiseSSDH_iff _).mp
      isPointwiseSSDH_fluidSample3D U hUdom
    have hxi0_ne : ξ₀ ≠ 0 := hssdh.root_ne_zero hξ hroot
    have hamp : (fluidSample3D.toQuasisemilinear.freeze U).amplitudeSpace ξ₀ ξ =
        Submodule.span ℝ (Set.range e) := by
      apply le_antisymm
      · intro x hx
        rw [LinearSecondOrderSystem.mem_amplitudeSpace_iff, fluidSample3D_pencil U ξ₀ hξ] at hx
        have hx2_mul : (negQuadPoly a (4 * U 0 * ξ 0) (12 * a)).eval ξ₀ * x 2 = 0 := by
          simpa [Matrix.mulVec_diagonal, a] using congrFun hx 2
        have hx2 : x 2 = 0 := (mul_eq_zero.mp hx2_mul).resolve_left hq3_nz
        have hxeq : x = x 0 • e 0 + x 1 • e 1 := by ext l; fin_cases l <;> simp [e, hx2]
        rw [hxeq]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearSecondOrderSystem.mem_amplitudeSpace_iff,
          fluidSample3D_pencil U ξ₀ hξ]
        have hq1_ev : (negQuadPoly (1 + U 0) (2 * U 0 * ξ 0) (2 * (1 + U 0))).eval ξ₀ = 0 :=
          hq1_root
        fin_cases i <;> ext l <;> fin_cases l <;> simp [e, Matrix.mulVec_diagonal, hq1_ev]
    let L : (Fin 3 → ℝ) →ₗ[ℝ] QuasiState 2 3 :=
      (zeroEndStateLin 2 3).comp (liftAmplitudeLin ξ₀ ξ)
    have hL_inj : Function.Injective L :=
      (zeroEndStateLin_injective 2 3).comp (liftAmplitudeLin_injective hxi0_ne ξ)
    have hr_eq_Le : (fun i ↦ fluidSample3DModeFrame ξ i v) = L ∘ e := rfl
    have hlift_eq : Submodule.map (liftAmplitudeLin ξ₀ ξ)
        ((fluidSample3D.toQuasisemilinear.freeze U).amplitudeSpace ξ₀ ξ) =
        (fluidSample3D.toQuasisemilinear.freeze U).liftedAmplitudeSpace ξ₀ ξ := by
      rw [LinearSecondOrderSystem.liftedAmplitudeSpace_def]
    refine ⟨hr_eq_Le ▸ he_indep.map' L (LinearMap.ker_eq_bot.mpr hL_inj), ?_⟩
    rw [hr_eq_Le, Set.range_comp, ← LinearMap.map_span, ← hamp, Submodule.map_comp, hlift_eq,
      ← fluidSample3D.toQuasisemilinear.ker_quasiPencil_of_ne_zero v hxi0_ne ξ,
      fluidSample3DModeSpace,
      ← fluidSample3D.toQuasisemilinear.quasiPencil_apply v (-fluidSample3DModeLam ξ v) ξ]
  rw [QuasisemilinearSecondOrderSystem.isSmoothQuasiModeOn_iff]
  refine ⟨hopen, Set.Subset.rfl, contDiffOn_fluidSample3DModeLam ξ, fun v hv ↦ ⟨?_, rfl⟩,
    fun v₀ hv₀ ↦ ⟨S, 2, fluidSample3DModeFrame ξ, hopen, hv₀, Set.Subset.rfl, hr_smooth,
      hframe_at⟩⟩
  intro hbot
  have hmem0 : fluidSample3DModeFrame ξ 0 v ∈ fluidSample3DModeSpace ξ v :=
    (hframe_at v hv).2 ▸ Submodule.subset_span ⟨0, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem0
  exact (hframe_at v hv).1.ne_zero 0 hmem0

/-- Weak-mode corollary of `isSmoothQuasiModeOn_fluidSample3D` on the open intended domain
`fluidSample3D.toQuasisemilinear.quasiDomain`. -/
theorem isWeakQuasiModeOn_fluidSample3D
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    fluidSample3D.toQuasisemilinear.IsWeakQuasiModeOn
      fluidSample3D.toQuasisemilinear.quasiDomain ξ
      (fluidSample3DModeLam ξ) (fluidSample3DModeSpace ξ) :=
  (isSmoothQuasiModeOn_fluidSample3D hξ).toIsWeakQuasiModeOn

/-- Concrete non-vacuous instantiation on `fluidSample3D`: the non-constant $\nu = 2$ smooth mode
`(fluidSample3DModeLam ξ, fluidSample3DModeSpace ξ)` is linearly degenerate throughout
`fluidSample3D.toQuasisemilinear.quasiDomain`, even though its speed genuinely varies with
$U_0$. -/
theorem isLinearlyDegenerateModeOn_fluidSample3D
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsLinearlyDegenerateModeOn
      fluidSample3D.toQuasisemilinear.quasiDomain
      (fluidSample3DModeLam ξ) (fluidSample3DModeSpace ξ) ∧
    ∃ v₁ ∈ fluidSample3D.toQuasisemilinear.quasiDomain,
      ∃ v₂ ∈ fluidSample3D.toQuasisemilinear.quasiDomain,
        fluidSample3DModeLam (EuclideanSpace.single 0 1) v₁ ≠
          fluidSample3DModeLam (EuclideanSpace.single 0 1) v₂ := by
  refine ⟨fluidSample3D.corollary_1 hξ isPointwiseSSDH_fluidSample3D
    (isSmoothQuasiModeOn_fluidSample3D hξ), ?_⟩
  let v₁ : QuasiState 2 3 := uOnlyStateLin 2 3 ![1, 0, 0]
  let v₂ : QuasiState 2 3 := uOnlyStateLin 2 3 ![2, 0, 0]
  have hv₁ : v₁ ∈ fluidSample3D.toQuasisemilinear.quasiDomain := by
    simp [QuasisemilinearSecondOrderSystem.mem_quasiDomain_iff, fluidSample3D, v₁]
  have hv₂ : v₂ ∈ fluidSample3D.toQuasisemilinear.quasiDomain := by
    simp [QuasisemilinearSecondOrderSystem.mem_quasiDomain_iff, fluidSample3D, v₂]
  refine ⟨v₁, hv₁, v₂, hv₂, ?_⟩
  have hξ0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp [EuclideanSpace.single]
  have hu1 : quasiU 2 3 v₁ 0 = 1 := by simp [v₁]
  have hu2 : quasiU 2 3 v₂ 0 = 2 := by simp [v₂]
  have hl1 : fluidSample3DModeLam (EuclideanSpace.single 0 1) v₁ = -2 := by
    rw [fluidSample3DModeLam]; dsimp only; rw [hu1, hξ0]
    have hsqrt36 : √((2 * (1 : ℝ) * 1) ^ 2 + 8 * (1 + 1) ^ 2) = 6 := by
      have h36 : (2 * (1 : ℝ) * 1) ^ 2 + 8 * (1 + 1) ^ 2 = 6 ^ 2 := by norm_num
      rw [h36, Real.sqrt_sq (by norm_num)]
    rw [hsqrt36]; norm_num
  have hl2 : fluidSample3DModeLam (EuclideanSpace.single 0 1) v₂ = -(4 + √88) / 6 := by
    rw [fluidSample3DModeLam]; dsimp only; rw [hu2, hξ0]
    have h88 : (2 * (2 : ℝ) * 1) ^ 2 + 8 * (1 + 2) ^ 2 = 88 := by norm_num
    rw [h88]; ring
  rw [hl1, hl2]
  intro heq
  have hsqrt : √88 = 8 := by linarith
  have hsq88 : (√88) ^ 2 = 88 := Real.sq_sqrt (by norm_num)
  nlinarith

private def fluidSample3DZeroAmpVec (ξ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    FirstOrderState 2 3 :=
  (firstOrderStateEquiv 2 3).symm
    (0, fun j ↦ if j = 0 then (-ξ 1) • Pi.single i 1 else ξ 0 • Pi.single i 1)

/-- Constant global rank-6 basis frame for the zero-mode subbundle
$\ker \mathcal{A}(\mathcal{V}, \boldsymbol{\xi})$ of `fluidSample3D`. -/
def fluidSample3DZeroFrame (ξ : EuclideanSpace ℝ (Fin 2)) (k : Fin 6)
    (_v : QuasiState 2 3) : QuasiState 2 3 :=
  Fin.addCases (m := 3) (n := 3)
    (fun i ↦ zeroEndStateLin 2 3 (fluidSample3DZeroAmpVec ξ i))
    (fun i ↦ uOnlyStateLin 2 3 (Pi.single i 1)) k

/-- The zero-speed mode `(0, v ↦ ker (quasiPencil v 0 ξ))` of `fluidSample3D` is a smooth mode
admitting the constant rank-6 frame `fluidSample3DZeroFrame ξ` on
`fluidSample3D.toQuasisemilinear.quasiDomain`. -/
theorem isSmoothQuasiModeOn_zero_fluidSample3D
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    fluidSample3D.toQuasisemilinear.IsSmoothQuasiModeOn
      fluidSample3D.toQuasisemilinear.quasiDomain ξ (fun _ ↦ 0)
      (fun v ↦ LinearMap.ker (fluidSample3D.toQuasisemilinear.quasiPencil v 0 ξ).mulVecLin) := by
  let S := fluidSample3D.toQuasisemilinear.quasiDomain
  have hopen : IsOpen S :=
    fluidSample3D.toQuasisemilinear.isOpen_quasiDomain isOpen_fluidSample3D_Udom
  have hsq := sphere_fin2_sq_sum_eq_one hξ
  let f : Fin 6 → QuasiState 2 3 := fun k ↦ fluidSample3DZeroFrame ξ k 0
  have hf_indep : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
    have hsum : (∑ i : Fin 3, g (Fin.castAdd 3 i) •
          zeroEndStateLin 2 3 (fluidSample3DZeroAmpVec ξ i)) +
        ∑ i : Fin 3, g (Fin.natAdd 3 i) • uOnlyStateLin 2 3 (Pi.single i 1) = 0 := by
      have hsplit := Fin.sum_univ_add (a := 3) (b := 3) (fun x : Fin (3 + 3) ↦ g x • f x)
      simp only [f, fluidSample3DZeroFrame, Fin.addCases_left, Fin.addCases_right] at hsplit
      exact hsplit.symm.trans hg
    refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun i ↦ ?_) k
    · have h0 := congrFun hsum (Sum.inl (Sum.inr (0, i)))
      have h1 := congrFun hsum (Sum.inl (Sum.inr (1, i)))
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zeroEndStateLin_inl,
        uOnlyStateLin_inl, mul_zero, Finset.sum_const_zero, add_zero, fluidSample3DZeroAmpVec,
        firstOrderStateEquiv_symm_inr, ↓reduceIte, Fin.isValue, Fin.reduceEq, Pi.single_apply,
        mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, Pi.zero_apply] at h0 h1
      calc g (Fin.castAdd 3 i)
          = g (Fin.castAdd 3 i) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by rw [hsq, mul_one]
        _ = (g (Fin.castAdd 3 i) * ξ 0) * ξ 0 - (g (Fin.castAdd 3 i) * (-ξ 1)) * ξ 1 := by ring
        _ = 0 := by rw [h0, h1]; ring
    · have hr := congrFun hsum (Sum.inr i)
      simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zeroEndStateLin_inr,
        uOnlyStateLin_inr, Pi.single_apply, mul_ite, Finset.sum_ite_eq] using hr
  have hspan_at : ∀ v ∈ S,
      Submodule.span ℝ (Set.range f) =
        LinearMap.ker (fluidSample3D.toQuasisemilinear.quasiPencil v 0 ξ).mulVecLin := by
    intro v hv
    let U := quasiU 2 3 v
    have hUdom : U ∈ fluidSample3D.Udom := by simpa [S, U] using hv
    have hle : Submodule.span ℝ (Set.range f) ≤
        LinearMap.ker (fluidSample3D.toQuasisemilinear.quasiPencil v 0 ξ).mulVecLin := by
      rw [Submodule.span_le, fluidSample3D.toQuasisemilinear.ker_quasiPencil_zero v ξ]
      rintro _ ⟨k, rfl⟩
      refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [f, fluidSample3DZeroFrame, Fin.addCases_left, SetLike.mem_coe]
        refine Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨fluidSample3DZeroAmpVec ξ i, ?_, rfl⟩)
        rw [LinearSecondOrderSystem.mem_zeroModeSpace_iff,
          show (fluidSample3D.toQuasisemilinear.freeze U).firstOrderDirMat ξ =
            (fluidSample3D.toQuasisemilinear.freeze U).firstOrderPencil 0 ξ by simp,
          LinearSecondOrderSystem.firstOrderPencil_eq_fromBlocks]
        ext a
        rcases a with l | ⟨j, l⟩
        · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, fluidSample3DZeroAmpVec, firstOrderStateEquiv_symm_inl,
            Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type,
            firstOrderStateEquiv_symm_inr, LinearSecondOrderSystem.dirTopRight_apply,
            QuasisemilinearSecondOrderSystem.freeze_B,
            FirstOrderDissipativeSystem.toQuasisemilinear_B, fluidSample3D, Fin.sum_univ_two]
          simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, Matrix.zero_apply, mul_zero, add_zero,
            zero_add, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hli : l = i
          · subst hli; simp; ring
          · simp [Matrix.diagonal_apply_ne _ hli]
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fluidSample3DZeroAmpVec]
      · simp only [f, fluidSample3DZeroFrame, Fin.addCases_right, SetLike.mem_coe]
        exact Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
    have hdim1 : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = 6 := by
      rw [finrank_span_eq_card hf_indep, Fintype.card_fin]
    have hssdh := (QuasisemilinearSecondOrderSystem.isPointwiseSSDH_iff _).mp
      isPointwiseSSDH_fluidSample3D U hUdom
    have hdim2 : Module.finrank ℝ
        (LinearMap.ker (fluidSample3D.toQuasisemilinear.quasiPencil v 0 ξ).mulVecLin) = 6 :=
      fluidSample3D.toQuasisemilinear.finrank_ker_quasiPencil_zero v hssdh hξ
    exact Submodule.eq_of_le_of_finrank_eq hle (hdim1.trans hdim2.symm)
  rw [QuasisemilinearSecondOrderSystem.isSmoothQuasiModeOn_iff]
  refine ⟨hopen, Set.Subset.rfl, contDiffOn_const, fun v hv ↦ ⟨?_, ?_⟩,
    fun v₀ hv₀ ↦ ⟨S, 6, fluidSample3DZeroFrame ξ, hopen, hv₀, Set.Subset.rfl,
      fun _ ↦ contDiffOn_const, fun v hv ↦ ⟨hf_indep, hspan_at v hv⟩⟩⟩
  · intro hbot
    have hmem0 : f 0 ∈
        LinearMap.ker (fluidSample3D.toQuasisemilinear.quasiPencil v 0 ξ).mulVecLin :=
      hspan_at v hv ▸ Submodule.subset_span ⟨0, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem0
    exact hf_indep.ne_zero 0 hmem0
  · rw [neg_zero, ← fluidSample3D.toQuasisemilinear.quasiPencil_apply v 0 ξ]

/-- Linear degeneracy of the zero mode `(0, v ↦ ker (quasiPencil v 0 ξ))` of `fluidSample3D` on
`fluidSample3D.toQuasisemilinear.quasiDomain`. -/
theorem isLinearlyDegenerateModeOn_zero_fluidSample3D
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsLinearlyDegenerateModeOn fluidSample3D.toQuasisemilinear.quasiDomain (fun _ ↦ 0)
      (fun v ↦ LinearMap.ker (fluidSample3D.toQuasisemilinear.quasiPencil v 0 ξ).mulVecLin) :=
  fluidSample3D.corollary_1 hξ isPointwiseSSDH_fluidSample3D
    (isSmoothQuasiModeOn_zero_fluidSample3D hξ)

end ConcreteFluidWitness3D

end Papers.arxiv_2406_00719
