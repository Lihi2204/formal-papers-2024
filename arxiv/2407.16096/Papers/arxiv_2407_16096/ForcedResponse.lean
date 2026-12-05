module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Yassine Karoui, Remco I. Leine,
   "Extended invariant cones as Nonlinear Normal Modes of inhomogeneous piecewise linear
   systems", arXiv:2407.16096, https://arxiv.org/abs/2407.16096, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2025.105072. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AugmentedExponential
public import PaperLib.Dynamics.HybridSystem.PiecewiseLinearCone
public import Papers.arxiv_2407_16096.HomogeneousCones
public import Papers.arxiv_2407_16096.MechanicalLure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Normed

/-!
# Forced Response Curves via Extended Invariant Cones

Formalization of Section 5 (Equations (46)–(50)) of Karoui & Leine (`arXiv:2407.16096`):

- Augmented $(n+3)$-dimensional state space $z^\top = (x^\top, z_c, z_s, z_\delta) \in
  \mathbb{R}^{n+3}$ embedding harmonic excitation $z_c = \cos(\Omega t + \varphi_0)$,
  $z_s = \sin(\Omega t + \varphi_0)$ and constant gap $z_\delta = \delta$ (Eq. (46)).
- Autonomous, degree-$1$ positively homogeneous `2CPL_{n+3}` extended vector field and system
  matrices $\tilde{A}_{\mathrm{ext}}^\pm(\Omega)$ inheriting hyperplane continuity across
  $\Sigma_{\mathrm{ext}}$ (Eqs. (47)–(48)).
- Explicit matrix exponential of the $3 \times 3$ harmonic-oscillator generator and automatic
  period-$1$ periodicity of the auxiliary coordinates $(z_c, z_s, z_\delta)$ when
  $t^- + t^+ = 2\pi / \Omega$.
- Extended Poincaré map $\mathcal{P}_{\mathrm{ext}}$ (Eq. (49)) and the $(n+6)$-dimensional
  modified invariant cone nonlinear system $F_{\mathrm{ext}}(X, \Omega) = 0$ (Eq. (50)).
-/

namespace Papers.arxiv_2407_16096

open scoped Matrix

section ExtendedStateSpace

variable {n : ℕ}

/-- Augmented state vector $z^\top = (x^\top, z_c, z_s, z_\delta) \in \mathbb{R}^{n+3}$
represented on `Fin n ⊕ Fin 3 → ℝ` (Eq. (46)). -/
@[expose] public def mkExtendedState (x : Fin n → ℝ) (zc zs zδ : ℝ) : Fin n ⊕ Fin 3 → ℝ :=
  Sum.elim x fun k : Fin 3 ↦ if k = 0 then zc else if k = 1 then zs else zδ

/-- Original $n$-dimensional state projection $x$ of an augmented state $z \in \mathbb{R}^{n+3}$. -/
@[expose] public def extStateX (z : Fin n ⊕ Fin 3 → ℝ) : Fin n → ℝ :=
  fun i ↦ z (Sum.inl i)

/-- Cosine forcing coordinate $z_c$ of an augmented state $z \in \mathbb{R}^{n+3}$ (Eq. (46)). -/
@[expose] public def extStateCos (z : Fin n ⊕ Fin 3 → ℝ) : ℝ :=
  z (Sum.inr 0)

/-- Sine forcing coordinate $z_s$ of an augmented state $z \in \mathbb{R}^{n+3}$ (Eq. (46)). -/
@[expose] public def extStateSin (z : Fin n ⊕ Fin 3 → ℝ) : ℝ :=
  z (Sum.inr 1)

/-- Constant clearance-gap coordinate $z_\delta$ of an augmented state $z \in \mathbb{R}^{n+3}$
(Eq. (46)). -/
@[expose] public def extStateGap (z : Fin n ⊕ Fin 3 → ℝ) : ℝ :=
  z (Sum.inr 2)

@[simp]
public theorem mkExtendedState_inl (x : Fin n → ℝ) (zc zs zδ : ℝ) (i : Fin n) :
    mkExtendedState x zc zs zδ (Sum.inl i) = x i :=
  rfl

@[simp]
public theorem mkExtendedState_inr_zero (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    mkExtendedState x zc zs zδ (Sum.inr 0) = zc :=
  rfl

@[simp]
public theorem mkExtendedState_inr_one (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    mkExtendedState x zc zs zδ (Sum.inr 1) = zs :=
  rfl

@[simp]
public theorem mkExtendedState_inr_two (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    mkExtendedState x zc zs zδ (Sum.inr 2) = zδ :=
  rfl

@[simp]
public theorem extStateX_mkExtendedState (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    extStateX (mkExtendedState x zc zs zδ) = x :=
  rfl

@[simp]
public theorem extStateCos_mkExtendedState (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    extStateCos (mkExtendedState x zc zs zδ) = zc :=
  rfl

@[simp]
public theorem extStateSin_mkExtendedState (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    extStateSin (mkExtendedState x zc zs zδ) = zs :=
  rfl

@[simp]
public theorem extStateGap_mkExtendedState (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    extStateGap (mkExtendedState x zc zs zδ) = zδ :=
  rfl

/-- Reconstruction of an augmented state $z \in \mathbb{R}^{n+3}$ from its components
$(x, z_c, z_s, z_\delta)$. -/
public theorem mkExtendedState_eta (z : Fin n ⊕ Fin 3 → ℝ) :
    mkExtendedState (extStateX z) (extStateCos z) (extStateSin z) (extStateGap z) = z := by
  ext i
  rcases i with i | j
  · rfl
  · fin_cases j <;> rfl

/-- Scalar multiplication on `mkExtendedState`. -/
public theorem mkExtendedState_smul (β : ℝ) (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    β • mkExtendedState x zc zs zδ =
      mkExtendedState (β • x) (β * zc) (β * zs) (β * zδ) := by
  ext i
  rcases i with i | j
  · rfl
  · fin_cases j <;> rfl

/-- Time-dependent harmonic augmented trajectory
$z(t) = (x(t), \cos(\Omega t + \varphi_0), \sin(\Omega t + \varphi_0), \delta)$ (Eq. (46)). -/
@[expose] public noncomputable def harmonicExtendedState (x : ℝ → Fin n → ℝ)
    (Ω φ₀ δ t : ℝ) : Fin n ⊕ Fin 3 → ℝ :=
  mkExtendedState (x t) (Real.cos (Ω * t + φ₀)) (Real.sin (Ω * t + φ₀)) δ

/-- Definitional unfolding of `harmonicExtendedState`. -/
public theorem harmonicExtendedState_def (x : ℝ → Fin n → ℝ) (Ω φ₀ δ t : ℝ) :
    harmonicExtendedState x Ω φ₀ δ t =
      mkExtendedState (x t) (Real.cos (Ω * t + φ₀)) (Real.sin (Ω * t + φ₀)) δ :=
  rfl

/-- Initial condition at $t = 0$ of the harmonic augmented trajectory:
$z_c(0) = \cos(\varphi_0)$, $z_s(0) = \sin(\varphi_0)$, $z_\delta(0) = \delta$ (Section 5). -/
@[simp]
public theorem harmonicExtendedState_zero (x : ℝ → Fin n → ℝ) (Ω φ₀ δ : ℝ) :
    harmonicExtendedState x Ω φ₀ δ 0 =
      mkExtendedState (x 0) (Real.cos φ₀) (Real.sin φ₀) δ := by
  simp [harmonicExtendedState_def]

end ExtendedStateSpace

section ExtendedHomogeneousSystem

variable {n : ℕ}

/-- The $3 \times 3$ harmonic-oscillator and constant-gap generator matrix
$\mathrm{diag}\!\left(\begin{pmatrix} 0 & -\Omega \\ \Omega & 0 \end{pmatrix}, 0\right)$
(Eq. (48)). -/
@[expose] public def harmonicAuxMatrix (Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 1 then -Ω
    else if i = 1 ∧ j = 0 then Ω
    else 0

/-- Extended coupling block $B_{\mathrm{ext}} = \begin{pmatrix} b_t & 0 & b \end{pmatrix} \in
\mathbb{R}^{n \times 3}$ (Eq. (48)). -/
@[expose] public def extCouplingBlock (bt b : Fin n → ℝ) : Matrix (Fin n) (Fin 3) ℝ :=
  Matrix.of fun i (j : Fin 3) ↦
    if j = 0 then bt i
    else if j = 2 then b i
    else 0

/-- Extended $(n+3) \times (n+3)$ system matrix $\tilde{A}_{\mathrm{ext}}(\Omega)$ (Eq. (48)). -/
@[expose] public def extStateMatrix (A : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (Ω : ℝ) :
    Matrix (Fin n ⊕ Fin 3) (Fin n ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks A (extCouplingBlock bt b) 0 (harmonicAuxMatrix Ω)

/-- Extended switching hyperplane $\Sigma_{\mathrm{ext}} = \{ z \in \mathbb{R}^{n+3} \mid
\bar{e}_1^\top z = x_0 = 0 \}$ (Eq. (47)). -/
@[expose] public def extSwitchingHyperplane (n : ℕ) [NeZero n] : Set (Fin n ⊕ Fin 3 → ℝ) :=
  { z | z (Sum.inl 0) = 0 }

/-- Autonomous, homogeneous `2CPL_{n+3}` extended vector field (Eq. (47)):
$\dot{z} = \tilde{A}_{\mathrm{ext}}^-(\Omega) z$ for $x_0 < 0$ and
$\dot{z} = \tilde{A}_{\mathrm{ext}}^+(\Omega) z$ for $x_0 \ge 0$. -/
@[expose] public noncomputable def extHomogPWLField [NeZero n]
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (Ω : ℝ)
    (z : Fin n ⊕ Fin 3 → ℝ) : Fin n ⊕ Fin 3 → ℝ :=
  if z (Sum.inl 0) < 0 then
    extStateMatrix A_neg bt b Ω *ᵥ z
  else
    extStateMatrix A_pos bt b Ω *ᵥ z

/-- Definitional unfolding of `extHomogPWLField`. -/
public theorem extHomogPWLField_def [NeZero n]
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (Ω : ℝ)
    (z : Fin n ⊕ Fin 3 → ℝ) :
    extHomogPWLField A_neg A_pos bt b Ω z =
      if z (Sum.inl 0) < 0 then
        extStateMatrix A_neg bt b Ω *ᵥ z
      else
        extStateMatrix A_pos bt b Ω *ᵥ z :=
  rfl

/-- Explicit action of $\tilde{A}_{\mathrm{ext}}(\Omega)$ on an augmented state
$(x, z_c, z_s, z_\delta)$ (Eqs. (47)–(48)). -/
public theorem extStateMatrix_mulVec_harmonic (A : Matrix (Fin n) (Fin n) ℝ)
    (bt b : Fin n → ℝ) (Ω : ℝ) (x : Fin n → ℝ) (zc zs zδ : ℝ) :
    extStateMatrix A bt b Ω *ᵥ mkExtendedState x zc zs zδ =
      mkExtendedState (A *ᵥ x + zc • bt + zδ • b) (-Ω * zs) (Ω * zc) 0 := by
  ext idx
  rcases idx with i | j
  · simp [extStateMatrix, mkExtendedState, extCouplingBlock, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_three]
    ring
  · fin_cases j <;>
      simp [extStateMatrix, mkExtendedState, harmonicAuxMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three]

/-- Degree-$1$ positive homogeneity of the extended `2CPL_{n+3}` vector field:
$F_{\mathrm{ext}}(\beta z) = \beta F_{\mathrm{ext}}(z)$ for all $\beta \ge 0$ (Eq. (47)). -/
public theorem extHomogPWLField_smul [NeZero n]
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (Ω : ℝ)
    (z : Fin n ⊕ Fin 3 → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    extHomogPWLField A_neg A_pos bt b Ω (β • z) =
      β • extHomogPWLField A_neg A_pos bt b Ω z := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · simp [extHomogPWLField_def]
  · simp only [extHomogPWLField_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
    by_cases hz : z (Sum.inl 0) < 0
    · have hbz : β * z (Sum.inl 0) < 0 := mul_neg_of_pos_of_neg hβpos hz
      simp [hz, hbz]
    · have hbz : ¬(β * z (Sum.inl 0) < 0) := not_lt.mpr (mul_nonneg hβ (not_lt.mp hz))
      simp [hz, hbz]

/-- Agreement of the two extended linear branches on $\Sigma_{\mathrm{ext}}$ under the
switching hyperplane continuity condition (Eq. (13) and Section 5). -/
public theorem extStateMatrix_eq_on_hyperplane [NeZero n]
    {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ} (hcont : homogContinuityCond A_neg A_pos)
    (bt b : Fin n → ℝ) (Ω : ℝ) {z : Fin n ⊕ Fin 3 → ℝ}
    (hz : z ∈ extSwitchingHyperplane n) :
    extStateMatrix A_pos bt b Ω *ᵥ z = extStateMatrix A_neg bt b Ω *ᵥ z := by
  have hcol := homogContinuityCond_iff_col_eq.mp hcont
  have hx0 : extStateX z 0 = 0 := hz
  have hA : A_pos *ᵥ extStateX z = A_neg *ᵥ extStateX z := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      simp [hx0]
    · rw [hcol i j hj]
  rw [← mkExtendedState_eta z, extStateMatrix_mulVec_harmonic, extStateMatrix_mulVec_harmonic, hA]

/-- Global continuity of the extended `2CPL_{n+3}` vector field inherited from continuity of
$A^\pm$ on the switching hyperplane (Section 5). -/
public theorem continuous_extHomogPWLField [NeZero n]
    {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ} (hcont : homogContinuityCond A_neg A_pos)
    (bt b : Fin n → ℝ) (Ω : ℝ) :
    Continuous (extHomogPWLField A_neg A_pos bt b Ω) := by
  have heq : extHomogPWLField A_neg A_pos bt b Ω =
      fun z ↦
        if z (Sum.inl 0) ≤ 0 then
          extStateMatrix A_neg bt b Ω *ᵥ z
        else
          extStateMatrix A_pos bt b Ω *ᵥ z := by
    ext z
    rw [extHomogPWLField_def]
    by_cases hlt : z (Sum.inl 0) < 0
    · simp [hlt, le_of_lt hlt]
    · push Not at hlt
      rcases eq_or_lt_of_le hlt with heq0 | hgt
      · have hz_mem : z ∈ extSwitchingHyperplane n := heq0.symm
        simp [heq0.symm, extStateMatrix_eq_on_hyperplane hcont bt b Ω hz_mem]
      · simp [not_lt.mpr hlt, not_le.mpr hgt]
  rw [heq]
  let L_neg : (Fin n ⊕ Fin 3 → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin 3 → ℝ) :=
    Matrix.mulVecLin (extStateMatrix A_neg bt b Ω)
  let L_pos : (Fin n ⊕ Fin 3 → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin 3 → ℝ) :=
    Matrix.mulVecLin (extStateMatrix A_pos bt b Ω)
  refine Continuous.if ?_ L_neg.continuous_of_finiteDimensional
    L_pos.continuous_of_finiteDimensional
  intro z hz
  have hfr : frontier { y : Fin n ⊕ Fin 3 → ℝ | y (Sum.inl 0) ≤ 0 } ⊆
      { y : Fin n ⊕ Fin 3 → ℝ | y (Sum.inl 0) = 0 } :=
    frontier_le_subset_eq (continuous_apply (Sum.inl 0)) continuous_const
  exact (extStateMatrix_eq_on_hyperplane hcont bt b Ω (hfr hz)).symm

/-- Equivalence between the non-autonomous forced linear ODE
$\dot{x}(t) = A x(t) + \cos(\Omega t + \varphi_0) b_t + \delta b$ and the autonomous extended
linear ODE $\dot{z}(t) = \tilde{A}_{\mathrm{ext}}(\Omega) z(t)$ along
$z(t) = (x(t), \cos(\Omega t + \varphi_0), \sin(\Omega t + \varphi_0), \delta)$
(Eqs. (46)–(48)). -/
public theorem hasDerivAt_harmonicExtendedState (A : Matrix (Fin n) (Fin n) ℝ)
    (bt b : Fin n → ℝ) (Ω φ₀ δ : ℝ) {x : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t + Real.cos (Ω * t + φ₀) • bt + δ • b) t) :
    HasDerivAt (harmonicExtendedState x Ω φ₀ δ)
      (extStateMatrix A bt b Ω *ᵥ harmonicExtendedState x Ω φ₀ δ t) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Ω * s + φ₀) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).add_const φ₀
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Ω * s + φ₀))
      (-Ω * Real.sin (Ω * t + φ₀)) t := by
    convert harg.cos using 1
    ring
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Ω * s + φ₀))
      (Ω * Real.cos (Ω * t + φ₀)) t := by
    convert harg.sin using 1
    ring
  rw [harmonicExtendedState_def, extStateMatrix_mulVec_harmonic]
  refine (hasDerivAt_pi (φ := harmonicExtendedState x Ω φ₀ δ)
    (φ' := mkExtendedState (A *ᵥ x t + Real.cos (Ω * t + φ₀) • bt + δ • b)
      (-Ω * Real.sin (Ω * t + φ₀)) (Ω * Real.cos (Ω * t + φ₀)) 0) (x := t)).mpr fun idx ↦ ?_
  rcases idx with i | j
  · exact (hasDerivAt_pi.mp hx) i
  · fin_cases j
    · exact hcos
    · exact hsin
    · exact hasDerivAt_const t δ

/-- Exact evaluation of the autonomous extended `2CPL_{n+3}` vector field on a harmonically
forced Lur'e system $\dot{x} = A x + \max(x_0, 0) c + \delta b + \cos(\Omega t + \varphi_0) b_t$
(Section 2 Eq. (2), Section 5 Eqs. (47)–(48)). -/
public theorem extHomogPWLField_harmonicExtendedState_eq_lure [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (c bt b : Fin n → ℝ) (δ Ω φ₀ t : ℝ) (x : Fin n → ℝ) :
    extHomogPWLField A (A + Matrix.vecMulVec c (Pi.single 0 1)) bt b Ω
        (mkExtendedState x (Real.cos (Ω * t + φ₀)) (Real.sin (Ω * t + φ₀)) δ) =
      mkExtendedState
        (A *ᵥ x + max (x 0) 0 • c + δ • b + Real.cos (Ω * t + φ₀) • bt)
        (-Ω * Real.sin (Ω * t + φ₀)) (Ω * Real.cos (Ω * t + φ₀)) 0 := by
  rw [extHomogPWLField_def, mkExtendedState_inl]
  by_cases hx0 : x 0 < 0
  · simp only [hx0, ↓reduceIte, extStateMatrix_mulVec_harmonic,
      max_eq_right (le_of_lt hx0), zero_smul, add_zero]
    congr 1
    abel
  · have hx0' : 0 ≤ x 0 := not_lt.mp hx0
    simp only [hx0, ↓reduceIte, extStateMatrix_mulVec_harmonic, max_eq_left hx0']
    congr 1
    have hrank : (A + Matrix.vecMulVec c (Pi.single 0 1)) *ᵥ x = A *ᵥ x + x 0 • c := by
      ext i
      simp only [Matrix.add_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Pi.single_apply, add_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    rw [hrank]
    abel

end ExtendedHomogeneousSystem

section HarmonicExponentialAndBlocks

/-- The $3 \times 3$ planar rotation and unit-gap matrix
$\mathrm{diag}\!\left(\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta
\end{pmatrix}, 1\right)$. -/
@[expose] public noncomputable def harmonicRotMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then Real.cos θ
    else if i = 0 ∧ j = 1 then -Real.sin θ
    else if i = 1 ∧ j = 0 then Real.sin θ
    else if i = 1 ∧ j = 1 then Real.cos θ
    else if i = 2 ∧ j = 2 then 1
    else 0

@[simp]
public theorem harmonicRotMatrix_zero : harmonicRotMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [harmonicRotMatrix]

/-- Period-$2\pi$ identity `harmonicRotMatrix (2 * Real.pi) = 1`. -/
@[simp]
public theorem harmonicRotMatrix_two_pi : harmonicRotMatrix (2 * Real.pi) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [harmonicRotMatrix]

/-- Angle-addition group law for `harmonicRotMatrix`. -/
public theorem harmonicRotMatrix_add (θ₁ θ₂ : ℝ) :
    harmonicRotMatrix (θ₁ + θ₂) = harmonicRotMatrix θ₁ * harmonicRotMatrix θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [harmonicRotMatrix, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

/-- Action of `harmonicAuxMatrix Ω` on the harmonic auxiliary vector
$(\cos(\Omega t + \varphi_0), \sin(\Omega t + \varphi_0), \delta)$ (Section 5). -/
public theorem harmonicAuxMatrix_mulVec_rot (Ω t φ₀ δ : ℝ) :
    harmonicAuxMatrix Ω *ᵥ
        (fun k : Fin 3 ↦
          if k = 0 then Real.cos (Ω * t + φ₀)
          else if k = 1 then Real.sin (Ω * t + φ₀)
          else δ) =
      fun k : Fin 3 ↦
        if k = 0 then -Ω * Real.sin (Ω * t + φ₀)
        else if k = 1 then Ω * Real.cos (Ω * t + φ₀)
        else 0 := by
  ext i
  fin_cases i <;>
    simp [harmonicAuxMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma hasDerivAt_harmonicRotMatrix_mulVec (Ω : ℝ) (u : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ harmonicRotMatrix (Ω * r) *ᵥ u)
      (harmonicAuxMatrix Ω *ᵥ (harmonicRotMatrix (Ω * s) *ᵥ u)) s := by
  have harg : HasDerivAt (fun r : ℝ ↦ Ω * r) Ω s := by
    simpa using (hasDerivAt_id s).const_mul Ω
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (Ω * r)) (-Ω * Real.sin (Ω * s)) s := by
    convert harg.cos using 1
    ring
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (Ω * r)) (Ω * Real.cos (Ω * s)) s := by
    convert harg.sin using 1
    ring
  refine (hasDerivAt_pi (φ := fun r : ℝ ↦ harmonicRotMatrix (Ω * r) *ᵥ u)
    (φ' := harmonicAuxMatrix Ω *ᵥ (harmonicRotMatrix (Ω * s) *ᵥ u)) (x := s)).mpr fun i ↦ ?_
  fin_cases i
  · have h0 : HasDerivAt (fun r : ℝ ↦ Real.cos (Ω * r) * u 0 + -Real.sin (Ω * r) * u 1 + 0 * u 2)
        ((-Ω * Real.sin (Ω * s)) * u 0 + (-Ω * Real.cos (Ω * s)) * u 1 + 0 * u 2) s := by
      convert ((hcos.mul_const (u 0)).add (hsin.neg.mul_const (u 1))).add
        ((hasDerivAt_const s (0 : ℝ)).mul_const (u 2)) using 1
      ring
    convert h0 using 1
    · ext r
      simp [harmonicRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [harmonicRotMatrix, harmonicAuxMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  · have h1 : HasDerivAt (fun r : ℝ ↦ Real.sin (Ω * r) * u 0 + Real.cos (Ω * r) * u 1 + 0 * u 2)
        ((Ω * Real.cos (Ω * s)) * u 0 + (-Ω * Real.sin (Ω * s)) * u 1 + 0 * u 2) s := by
      convert ((hsin.mul_const (u 0)).add (hcos.mul_const (u 1))).add
        ((hasDerivAt_const s (0 : ℝ)).mul_const (u 2)) using 1
    convert h1 using 1
    · ext r
      simp [harmonicRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [harmonicRotMatrix, harmonicAuxMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  · have h2 : HasDerivAt (fun r : ℝ ↦ (0 : ℝ) * u 0 + 0 * u 1 + 1 * u 2) 0 s := by
      simpa using hasDerivAt_const s ((0 : ℝ) * u 0 + 0 * u 1 + 1 * u 2)
    convert h2 using 1
    · ext r
      simp [harmonicRotMatrix, Matrix.mulVec, dotProduct]
    · simp [harmonicRotMatrix, harmonicAuxMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_sub_mulVec (J : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (y : ℝ → Fin 3 → ℝ) (y' : Fin 3 → ℝ) (s : ℝ)
    (hy : HasDerivAt y y' s) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • J) *ᵥ y r)
      ((-J * NormedSpace.exp ((t - s) • J)) *ᵥ y s +
        NormedSpace.exp ((t - s) • J) *ᵥ y') s := by
  have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t
  have hexp_base : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • J))
      (J * NormedSpace.exp ((t - s) • J)) (t - s) :=
    hasDerivAt_exp_smul_const' J (t - s)
  have hexp := hexp_base.scomp s hsub
  rw [neg_smul, one_smul, ← Matrix.neg_mul] at hexp
  refine (hasDerivAt_pi (φ := fun r : ℝ ↦ NormedSpace.exp ((t - r) • J) *ᵥ y r)
    (φ' := (-J * NormedSpace.exp ((t - s) • J)) *ᵥ y s +
      NormedSpace.exp ((t - s) • J) *ᵥ y') (x := s)).mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  convert HasDerivAt.fun_sum (𝕜 := ℝ) (F := ℝ) (x := s) (u := Finset.univ)
    (A := fun j (r : ℝ) ↦ NormedSpace.exp ((t - r) • J) i j * y r j)
    (A' := fun j ↦ (-J * NormedSpace.exp ((t - s) • J)) i j * y s j +
      NormedSpace.exp ((t - s) • J) i j * y' j) (fun j _ ↦ ?_) using 1
  · rw [Finset.sum_add_distrib]
  · have hpi1 : HasDerivAt
        (fun r : ℝ ↦ fun a : Fin 3 ↦ (NormedSpace.exp ((t - r) • J) a : Fin 3 → ℝ))
        (fun a : Fin 3 ↦ ((-J * NormedSpace.exp ((t - s) • J)) a : Fin 3 → ℝ)) s := hexp
    have hpi2 : HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp ((t - r) • J) i : Fin 3 → ℝ))
        ((-J * NormedSpace.exp ((t - s) • J)) i : Fin 3 → ℝ) s :=
      (hasDerivAt_pi.mp hpi1) i
    have heij : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • J) i j)
        ((-J * NormedSpace.exp ((t - s) • J)) i j) s :=
      (hasDerivAt_pi.mp hpi2) j
    exact heij.mul ((hasDerivAt_pi.mp hy) j)

/-- Closed-form matrix exponential of the $3 \times 3$ harmonic-oscillator generator:
$\exp(t J(\Omega)) = R(\Omega t)$. -/
public theorem exp_smul_harmonicAuxMatrix (Ω t : ℝ) :
    NormedSpace.exp (t • harmonicAuxMatrix Ω) = harmonicRotMatrix (Ω * t) := by
  ext i j
  have hvec : NormedSpace.exp (t • harmonicAuxMatrix Ω) *ᵥ Pi.single j 1 =
      harmonicRotMatrix (Ω * t) *ᵥ Pi.single j 1 := by
    let g : ℝ → Fin 3 → ℝ := fun s ↦
      NormedSpace.exp ((t - s) • harmonicAuxMatrix Ω) *ᵥ
        (harmonicRotMatrix (Ω * s) *ᵥ Pi.single j 1)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have hd := hasDerivAt_exp_sub_mulVec (harmonicAuxMatrix Ω) t
        (fun r : ℝ ↦ harmonicRotMatrix (Ω * r) *ᵥ Pi.single j 1)
        (harmonicAuxMatrix Ω *ᵥ (harmonicRotMatrix (Ω * s) *ᵥ Pi.single j 1)) s
        (hasDerivAt_harmonicRotMatrix_mulVec Ω (Pi.single j 1) s)
      convert hd using 1
      have hcomm : Commute (harmonicAuxMatrix Ω)
          (NormedSpace.exp ((t - s) • harmonicAuxMatrix Ω)) :=
        (Commute.smul_right (Commute.refl _) (t - s)).exp_right
      calc
        0 = -(harmonicAuxMatrix Ω *ᵥ (NormedSpace.exp ((t - s) • harmonicAuxMatrix Ω) *ᵥ
              (harmonicRotMatrix (Ω * s) *ᵥ Pi.single j 1))) +
            NormedSpace.exp ((t - s) • harmonicAuxMatrix Ω) *ᵥ
              (harmonicAuxMatrix Ω *ᵥ (harmonicRotMatrix (Ω * s) *ᵥ Pi.single j 1)) := by
          rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec, neg_add_cancel]
        _ = ((-harmonicAuxMatrix Ω * NormedSpace.exp ((t - s) • harmonicAuxMatrix Ω)) *ᵥ
              (harmonicRotMatrix (Ω * s) *ᵥ Pi.single j 1)) +
            NormedSpace.exp ((t - s) • harmonicAuxMatrix Ω) *ᵥ
              (harmonicAuxMatrix Ω *ᵥ (harmonicRotMatrix (Ω * s) *ᵥ Pi.single j 1)) := by
          rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    have hg_eq : g t = g 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
        (fun s ↦ (hg_deriv s).deriv) t 0
    have hgt : g t = harmonicRotMatrix (Ω * t) *ᵥ Pi.single j 1 := by
      dsimp only [g]
      rw [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    have hg0 : g 0 = NormedSpace.exp (t • harmonicAuxMatrix Ω) *ᵥ Pi.single j 1 := by
      dsimp only [g]
      rw [sub_zero, mul_zero, harmonicRotMatrix_zero, Matrix.one_mulVec]
    rw [← hg0, ← hgt, hg_eq]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hvec i

/-- Automatic period-$1$ return of the harmonic auxiliary exponential whenever
$t^- + t^+ = 2\pi / \Omega$ and $\Omega \neq 0$ (Section 5, lines 1001–1023). -/
public theorem exp_period_harmonicAuxMatrix {Ω t_neg t_pos : ℝ}
    (hΩ : Ω ≠ 0) (ht : t_neg + t_pos = 2 * Real.pi / Ω) :
    NormedSpace.exp (t_pos • harmonicAuxMatrix Ω) *
      NormedSpace.exp (t_neg • harmonicAuxMatrix Ω) = 1 := by
  rw [exp_smul_harmonicAuxMatrix, exp_smul_harmonicAuxMatrix, ← harmonicRotMatrix_add]
  have hang : Ω * t_pos + Ω * t_neg = 2 * Real.pi := by
    calc
      Ω * t_pos + Ω * t_neg = Ω * (t_neg + t_pos) := by ring
      _ = Ω * (2 * Real.pi / Ω) := by rw [ht]
      _ = 2 * Real.pi := mul_div_cancel₀ _ hΩ
  rw [hang, harmonicRotMatrix_two_pi]

private def upperBlockPow {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (B : Matrix m m ℝ) (C : Matrix m p ℝ)
    (D : Matrix p p ℝ) : ℕ → Matrix m p ℝ
  | 0 => 0
  | k + 1 => B ^ k * C + upperBlockPow B C D k * D

private lemma fromBlocks_upper_pow {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (B : Matrix m m ℝ) (C : Matrix m p ℝ)
    (D : Matrix p p ℝ) (k : ℕ) :
    (Matrix.fromBlocks B C (0 : Matrix p m ℝ) D) ^ k =
      Matrix.fromBlocks (B ^ k) (upperBlockPow B C D k) 0 (D ^ k) := by
  induction k with
  | zero =>
    simp [upperBlockPow, Matrix.fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ, upperBlockPow]

private lemma hasSum_matrix_entry {p q : Type*} (f : ℕ → Matrix p q ℝ) (S : Matrix p q ℝ)
    (hf : HasSum f S) (i : p) (j : q) :
    HasSum (fun k : ℕ ↦ f k i j) (S i j) := by
  have hcont : Continuous fun X : Matrix p q ℝ ↦ X i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hcont.continuousAt.tendsto.comp hf).congr fun s ↦ by
    simp [Matrix.sum_apply]

/-- Lower-left zero block of $\exp(t \tilde{A}_{\mathrm{ext}}(\Omega))$. -/
public theorem exp_smul_extStateMatrix_inr_inl {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (Ω t : ℝ)
    (i : Fin 3) (j : Fin n) :
    (NormedSpace.exp (t • extStateMatrix A bt b Ω)) (Sum.inr i) (Sum.inl j) = 0 := by
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (t • extStateMatrix A bt b Ω) ^ k)
      (NormedSpace.exp (t • extStateMatrix A bt b Ω)) :=
    open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _
  have hij := hasSum_matrix_entry _ _ hsum (Sum.inr i) (Sum.inl j)
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
  have hcongr : (fun k : ℕ ↦ ((k.factorial⁻¹ : ℝ) • (t • extStateMatrix A bt b Ω) ^ k)
      (Sum.inr i) (Sum.inl j)) = fun _ : ℕ ↦ (0 : ℝ) := by
    ext k
    rw [smul_pow, extStateMatrix, fromBlocks_upper_pow]
    simp
  rw [hcongr] at hij
  exact hij.unique hzero

/-- Lower-right harmonic block of $\exp(t \tilde{A}_{\mathrm{ext}}(\Omega))$. -/
public theorem exp_smul_extStateMatrix_inr_inr {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (Ω t : ℝ)
    (i j : Fin 3) :
    (NormedSpace.exp (t • extStateMatrix A bt b Ω)) (Sum.inr i) (Sum.inr j) =
      harmonicRotMatrix (Ω * t) i j := by
  rw [← exp_smul_harmonicAuxMatrix Ω t]
  have hsumE : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (t • extStateMatrix A bt b Ω) ^ k)
      (NormedSpace.exp (t • extStateMatrix A bt b Ω)) :=
    open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _
  have hsumJ : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (t • harmonicAuxMatrix Ω) ^ k)
      (NormedSpace.exp (t • harmonicAuxMatrix Ω)) :=
    open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _
  have hijE := hasSum_matrix_entry _ _ hsumE (Sum.inr i) (Sum.inr j)
  have hijJ := hasSum_matrix_entry _ _ hsumJ i j
  have hcongr : (fun k : ℕ ↦ ((k.factorial⁻¹ : ℝ) • (t • extStateMatrix A bt b Ω) ^ k)
      (Sum.inr i) (Sum.inr j)) =
      fun k : ℕ ↦ ((k.factorial⁻¹ : ℝ) • (t • harmonicAuxMatrix Ω) ^ k) i j := by
    ext k
    rw [smul_pow, smul_pow, extStateMatrix, fromBlocks_upper_pow]
    simp
  rw [hcongr] at hijE
  exact hijE.unique hijJ

/-- Evolution of the auxiliary `Fin 3` coordinates under $\exp(t \tilde{A}_{\mathrm{ext}}(\Omega))$.
-/
public theorem exp_smul_extStateMatrix_mulVec_inr {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (Ω t : ℝ)
    (z : Fin n ⊕ Fin 3 → ℝ) (i : Fin 3) :
    (NormedSpace.exp (t • extStateMatrix A bt b Ω) *ᵥ z) (Sum.inr i) =
      (harmonicRotMatrix (Ω * t) *ᵥ fun j ↦ z (Sum.inr j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    exp_smul_extStateMatrix_inr_inl, exp_smul_extStateMatrix_inr_inr, zero_mul,
    Finset.sum_const_zero, zero_add]

end HarmonicExponentialAndBlocks

section ExtendedPoincareAndForcedMIC

variable {n : ℕ}

/-- Two-segment extended flow map
$\mathcal{P}_{\mathrm{ext}}(z_0) = \exp(t^+ \tilde{A}_{\mathrm{ext}}^+(\Omega))
\exp(t^- \tilde{A}_{\mathrm{ext}}^-(\Omega)) z_0$ (Eq. (49)). -/
@[expose] public noncomputable def extTwoSegmentMap
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ)
    (Ω t_neg t_pos : ℝ) (z₀ : Fin n ⊕ Fin 3 → ℝ) : Fin n ⊕ Fin 3 → ℝ :=
  (NormedSpace.exp (t_pos • extStateMatrix A_pos bt b Ω) *
    NormedSpace.exp (t_neg • extStateMatrix A_neg bt b Ω)) *ᵥ z₀

/-- Definitional unfolding of `extTwoSegmentMap`. -/
public theorem extTwoSegmentMap_def
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ)
    (Ω t_neg t_pos : ℝ) (z₀ : Fin n ⊕ Fin 3 → ℝ) :
    extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀ =
      (NormedSpace.exp (t_pos • extStateMatrix A_pos bt b Ω) *
        NormedSpace.exp (t_neg • extStateMatrix A_neg bt b Ω)) *ᵥ z₀ :=
  rfl

/-- Degree-$1$ positive homogeneity of the extended two-segment map:
$\mathcal{P}_{\mathrm{ext}}(\beta z_0) = \beta \mathcal{P}_{\mathrm{ext}}(z_0)$ for all
$\beta \in \mathbb{R}$ (Eq. (49)). -/
public theorem extTwoSegmentMap_smul
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ)
    (Ω t_neg t_pos β : ℝ) (z₀ : Fin n ⊕ Fin 3 → ℝ) :
    extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos (β • z₀) =
      β • extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀ := by
  simp [extTwoSegmentMap_def, Matrix.mulVec_smul]

/-- Evolution of the auxiliary `Fin 3` coordinates under $\mathcal{P}_{\mathrm{ext}}$ is given by
rotation through $\Omega (t^- + t^+)$. -/
public theorem extTwoSegmentMap_inr
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ)
    (Ω t_neg t_pos : ℝ) (z₀ : Fin n ⊕ Fin 3 → ℝ) (i : Fin 3) :
    extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀ (Sum.inr i) =
      (harmonicRotMatrix (Ω * (t_neg + t_pos)) *ᵥ fun j ↦ z₀ (Sum.inr j)) i := by
  rw [extTwoSegmentMap_def, ← Matrix.mulVec_mulVec,
    exp_smul_extStateMatrix_mulVec_inr A_pos bt b Ω t_pos]
  have hinner : (fun j : Fin 3 ↦
      (NormedSpace.exp (t_neg • extStateMatrix A_neg bt b Ω) *ᵥ z₀) (Sum.inr j)) =
      harmonicRotMatrix (Ω * t_neg) *ᵥ fun j ↦ z₀ (Sum.inr j) := by
    ext j
    exact exp_smul_extStateMatrix_mulVec_inr A_neg bt b Ω t_neg z₀ j
  rw [hinner, Matrix.mulVec_mulVec, ← harmonicRotMatrix_add]
  have hang : Ω * t_pos + Ω * t_neg = Ω * (t_neg + t_pos) := by ring
  rw [hang]

/-- Automatic period-$1$ invariance of the auxiliary coordinates $(z_c, z_s, z_\delta)$ under
$\mathcal{P}_{\mathrm{ext}}$ whenever $\Omega \neq 0$ and $t^- + t^+ = 2\pi / \Omega$
(Section 5, lines 1022–1023). -/
public theorem extTwoSegmentMap_lower_fixed_of_period
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ)
    {Ω t_neg t_pos : ℝ} (hΩ : Ω ≠ 0) (ht : t_neg + t_pos = 2 * Real.pi / Ω)
    (z₀ : Fin n ⊕ Fin 3 → ℝ) (i : Fin 3) :
    extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀ (Sum.inr i) = z₀ (Sum.inr i) := by
  rw [extTwoSegmentMap_inr, ht, mul_div_cancel₀ _ hΩ, harmonicRotMatrix_two_pi, Matrix.one_mulVec]

/-- Residual $F_{\mathrm{ext}}(X, \Omega) \in \mathbb{R}^{n+6}$ of the forced Modified Invariant
Cone (MIC) nonlinear problem with unknowns $X^\top = (z_0^\top, \varphi_0, t^-, t^+) \in
\mathbb{R}^{n+6}$ (Eq. (50)). -/
@[expose] public noncomputable def forcedInvConeResidual [NeZero n]
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (δ Ω : ℝ)
    (z₀ : Fin n ⊕ Fin 3 → ℝ) (φ₀ t_neg t_pos : ℝ) :
    (Fin n → ℝ) × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (fun i : Fin n ↦
     extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀ (Sum.inl i) - z₀ (Sum.inl i),
   extStateCos z₀ - Real.cos φ₀,
   extStateSin z₀ - Real.sin φ₀,
   extStateGap z₀ - δ,
   z₀ (Sum.inl 0),
   (NormedSpace.exp (t_neg • extStateMatrix A_neg bt b Ω) *ᵥ z₀) (Sum.inl 0),
   t_neg + t_pos - 2 * Real.pi / Ω)

/-- Definitional unfolding of `forcedInvConeResidual`. -/
public theorem forcedInvConeResidual_def [NeZero n]
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (δ Ω : ℝ)
    (z₀ : Fin n ⊕ Fin 3 → ℝ) (φ₀ t_neg t_pos : ℝ) :
    forcedInvConeResidual A_neg A_pos bt b δ Ω z₀ φ₀ t_neg t_pos =
      (fun i : Fin n ↦
         extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀ (Sum.inl i) - z₀ (Sum.inl i),
       extStateCos z₀ - Real.cos φ₀,
       extStateSin z₀ - Real.sin φ₀,
       extStateGap z₀ - δ,
       z₀ (Sum.inl 0),
       (NormedSpace.exp (t_neg • extStateMatrix A_neg bt b Ω) *ᵥ z₀) (Sum.inl 0),
       t_neg + t_pos - 2 * Real.pi / Ω) :=
  rfl

/-- Equivalence between vanishing of `forcedInvConeResidual` (Eq. (50)) and full
$(n+3)$-dimensional period-$1$ periodicity $\mathcal{P}_{\mathrm{ext}}(z_0) = z_0$ together
with harmonic phase initialization and switching conditions (Section 5, lines 1010–1023). -/
public theorem forcedInvConeResidual_eq_zero_iff_full_periodicity [NeZero n]
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ) (δ : ℝ)
    {Ω : ℝ} (hΩ : Ω ≠ 0) (z₀ : Fin n ⊕ Fin 3 → ℝ) (φ₀ t_neg t_pos : ℝ) :
    forcedInvConeResidual A_neg A_pos bt b δ Ω z₀ φ₀ t_neg t_pos = 0 ↔
      extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀ = z₀ ∧
      extStateCos z₀ = Real.cos φ₀ ∧
      extStateSin z₀ = Real.sin φ₀ ∧
      extStateGap z₀ = δ ∧
      z₀ (Sum.inl 0) = 0 ∧
      (NormedSpace.exp (t_neg • extStateMatrix A_neg bt b Ω) *ᵥ z₀) (Sum.inl 0) = 0 ∧
      t_neg + t_pos = 2 * Real.pi / Ω := by
  rw [forcedInvConeResidual_def]
  simp only [Prod.mk_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hx, hc, hs, hδ, h0, hneg, ht⟩
    refine ⟨?_, hc, hs, hδ, h0, hneg, ht⟩
    ext idx
    rcases idx with i | j
    · exact sub_eq_zero.mp (congrFun hx i)
    · exact extTwoSegmentMap_lower_fixed_of_period A_neg A_pos bt b hΩ ht z₀ j
  · rintro ⟨hfull, hc, hs, hδ, h0, hneg, ht⟩
    refine ⟨?_, hc, hs, hδ, h0, hneg, ht⟩
    ext i
    exact sub_eq_zero.mpr (congrFun hfull (Sum.inl i))

end ExtendedPoincareAndForcedMIC

end Papers.arxiv_2407_16096
