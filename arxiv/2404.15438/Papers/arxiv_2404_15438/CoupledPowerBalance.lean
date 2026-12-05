module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Egger, Idoia Cortes Garcia,
   Vsevolod Shashkov, and Michael Wiesheu, "A magnetic oriented approach to the systematic
   coupling of field and circuit equations", arXiv:2404.15438 (2024-04-23),
   https://arxiv.org/abs/2404.15438. Original paper copyright (c) 2024 Herbert Egger,
   Idoia Cortes Garcia, Vsevolod Shashkov, and Michael Wiesheu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15438.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Coupled Field-Circuit Power Balance and Gradient-Dissipative Structure

This module formalizes the continuous-time power balance, dissipative energy monotonicity,
compact gradient-dissipative operator formulation, subsystem reductions, and non-degenerate
graph-coupled witnesses for the coupled magneto-quasistatic field and magnetic-oriented nodal
analysis (MONA) circuit equations in Section 3 of Herbert Egger, Idoia Cortes Garcia, Vsevolod
Shashkov, and Michael Wiesheu, "A magnetic oriented approach to the systematic coupling of field
and circuit equations" (`arXiv:2404.15438v1`).

## Main declarations

* `Papers.arxiv_2404_15438.coupled_hasDerivAt_energy` and
  `Papers.arxiv_2404_15438.coupled_deriv_energy_eq`: exact instantaneous power-balance law
  $$\frac{d}{dt} H(\psi, q_C, a) =
    -\|A_R^\top \partial_t \psi\|_G^2 - \|\partial_t a\|_{M_\sigma}^2
    - \langle v_I, i_{\mathrm{src}} \rangle - \langle v_{\mathrm{src}}, i_V \rangle$$
  for differentiable trajectories solving the coupled field-circuit DAE, assuming symmetry of the
  inductive, capacitive, and magnetic-reluctance storage matrices $L$, $C$, and $K_\nu$.
* `Papers.arxiv_2404_15438.coupled_energy_antitone` and
  `Papers.arxiv_2404_15438.coupled_energy_le_of_zero_sources`: monotonic energy dissipation
  $H(y(t_1)) \le H(y(t_0))$ on $[t_0, t_1]$ when independent current and voltage sources vanish
  and $G$ and $M_\sigma$ are positive semidefinite.
* `Papers.arxiv_2404_15438.coupledDissipationOp`,
  `Papers.arxiv_2404_15438.coupledEnergyGrad`, and
  `Papers.arxiv_2404_15438.coupledSourceVec`: the dissipation-coupling operator $C(\partial_t y)$,
  stored energy gradient $\partial_y H(y)$, and source vector
  $f(i_{\mathrm{src}}, v_{\mathrm{src}})$ on composite state vectors.
* `Papers.arxiv_2404_15438.isSolutionAt_iff_compactEq`,
  `Papers.arxiv_2404_15438.dot_coupledDissipationOp_self`,
  `Papers.arxiv_2404_15438.coupledDissipationOp_dot_nonneg`,
  `Papers.arxiv_2404_15438.dot_coupledSourceVec`,
  `Papers.arxiv_2404_15438.hasDerivAt_energy_compact`, and
  `Papers.arxiv_2404_15438.compact_power_balance`: equivalence of the coupled DAE with
  $C(y') + \partial_y H(y) = f$, skew-symmetric cancellation of all capacitive, voltage-source, and
  winding coupling blocks in $\langle C(v), v \rangle$, monotonicity
  $\langle C(v), v \rangle \ge 0$, and the compact power balance
  $\frac{d}{dt} H(y) = \langle \partial_y H(y), \partial_t y \rangle =
  -\langle C(\partial_t y), \partial_t y \rangle + \langle f, \partial_t y \rangle$.
* `Papers.arxiv_2404_15438.MagneticDevice.galerkinProject`,
  `Papers.arxiv_2404_15438.FieldCircuitCoupling.galerkinProject`, and
  `Papers.arxiv_2404_15438.galerkinProject_coupled_hasDerivAt_energy`: structure-preserving
  model order reduction by Galerkin projection of the magnetic potential space.
* `Papers.arxiv_2404_15438.coupled_isSolutionAt_iff_circuit_of_isEmpty`,
  `Papers.arxiv_2404_15438.deviceOnlyCoupling`, and
  `Papers.arxiv_2404_15438.coupled_hasDerivAt_deviceOnlyCoupling_energy`: reductions of the
  coupled DAE and power balance to the standalone MONA circuit and magneto-quasistatic device
  subsystems.
* `Papers.arxiv_2404_15438.unitGraphCoupling`,
  `Papers.arxiv_2404_15438.hasDerivAt_energy_unitGraphCoupling`, and
  `Papers.arxiv_2404_15438.unitGraphCoupling_compactEq_ne_voltageOnly`: explicit non-degenerate
  2-vertex graph-coupled circuit-field trajectory verifying joint hypothesis inhabitation and
  source-vector sharpness when $i_{\mathrm{src}} \neq 0$.

## Source correspondence

* Section 3, Theorem 3.1 and Eq. (15) (`arXiv:2404.15438v1`, lines 262–326):
  `Papers.arxiv_2404_15438.coupled_hasDerivAt_energy`,
  `Papers.arxiv_2404_15438.coupled_deriv_energy_eq`,
  `Papers.arxiv_2404_15438.coupled_energy_antitone`, and
  `Papers.arxiv_2404_15438.coupled_energy_le_of_zero_sources`.
* Section 3, Remark 2 (`arXiv:2404.15438v1`, lines 328–330):
  `Papers.arxiv_2404_15438.coupled_energy_eq_circuit_of_isEmpty`,
  `Papers.arxiv_2404_15438.coupled_isSolutionAt_iff_circuit_of_isEmpty`,
  `Papers.arxiv_2404_15438.deviceOnlyCoupling`,
  `Papers.arxiv_2404_15438.deviceOnlyCoupling_isSolutionAt_iff`, and
  `Papers.arxiv_2404_15438.coupled_hasDerivAt_deviceOnlyCoupling_energy`.
* Section 3, "Abstract problem structure and consequences" (`arXiv:2404.15438v1`, lines 334–364):
  `Papers.arxiv_2404_15438.coupledDissipationOp`,
  `Papers.arxiv_2404_15438.coupledEnergyGrad`,
  `Papers.arxiv_2404_15438.coupledSourceVec`,
  `Papers.arxiv_2404_15438.isSolutionAt_iff_compactEq`,
  `Papers.arxiv_2404_15438.dot_coupledDissipationOp_self`,
  `Papers.arxiv_2404_15438.coupledDissipationOp_dot_nonneg`,
  `Papers.arxiv_2404_15438.dot_coupledSourceVec`,
  `Papers.arxiv_2404_15438.hasDerivAt_energy_compact`,
  `Papers.arxiv_2404_15438.compact_power_balance`, and
  `Papers.arxiv_2404_15438.galerkinProject_coupled_hasDerivAt_energy`.
-/

@[expose] public section

namespace Papers.arxiv_2404_15438

open Matrix

/-- Adjointness of matrix-vector multiplication with respect to `dotProduct`. -/
private lemma mulVec_dotProduct_transpose {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (B *ᵥ x) ⬝ᵥ y = (Bᵀ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]

/-! ### Continuous-time power balance and dissipative monotonicity -/

section PowerBalance

variable {nNode nR nC nL nV nI nM nA : Type*}
  [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
  [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]

/-- Continuous-time power balance of the coupled field-circuit differential-algebraic equations:
along any componentwise differentiable trajectory `y` with derivative `y'` at `t` solving the
coupled equations for symmetric storage matrices `L`, `C`, and `Kν`, the time derivative of the
total stored energy equals minus the resistive and eddy-current losses minus the power drawn at
the current-source and voltage-source terminals. -/
theorem coupled_hasDerivAt_energy
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (hL : (fc.cir.L : Matrix nL nL ℝ).IsSymm)
    (hC : (fc.cir.C : Matrix nC nC ℝ).IsSymm)
    (hKν : fc.dev.Kν.IsSymm)
    {y : ℝ → CoupledState nNode nC nV nM nA}
    {y' : CoupledState nNode nC nV nM nA} {t : ℝ}
    {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hy : HasCoupledDerivAt y y' t)
    (hsol : fc.IsSolutionAt (y t) y' iSrc vSrc) :
    HasDerivAt (fun s ↦ fc.energy (y s))
      (-(quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ y'.ψ)) - quadForm fc.dev.Mσ y'.a -
        (fc.cir.terminalVoltageI y'.ψ) ⬝ᵥ iSrc - vSrc ⬝ᵥ y'.qV) t := by
  obtain ⟨hψ, hqC, _, _, ha⟩ := (hasCoupledDerivAt_iff y y' t).mp hy
  have dL := hasDerivAt_half_quadForm_transpose_mulVec fc.cir.AL (isSymm_coe_inv hL) hψ
  have dC := hasDerivAt_half_quadForm (isSymm_coe_inv hC) hqC
  have dA := hasDerivAt_half_quadForm hKν ha
  have hsum : HasDerivAt (fun s ↦ fc.energy (y s))
      (((fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ (y t).ψ) ⬝ᵥ y'.ψ +
        ((↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ (y t).qC) ⬝ᵥ y'.qC +
        (fc.dev.Kν *ᵥ (y t).a) ⬝ᵥ y'.a) t := by
    have hfun : (fun s ↦ fc.energy (y s)) = fun s ↦
        (1 / 2 : ℝ) * quadForm (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) (fc.cir.ALᵀ *ᵥ (y s).ψ) +
          (1 / 2 : ℝ) * quadForm (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) (y s).qC +
          (1 / 2 : ℝ) * quadForm fc.dev.Kν (y s).a := by
      ext s
      rw [FieldCircuitCoupling.energy_def]
      ring
    rw [hfun]
    exact (dL.add dC).add dA
  obtain ⟨heq1, heq2, heq3, heq4, heq5⟩ :=
    (FieldCircuitCoupling.isSolutionAt_iff fc (y t) y' iSrc vSrc).mp hsol
  have h1 := congrArg (· ⬝ᵥ y'.ψ) heq1
  have h2 := congrArg (· ⬝ᵥ y'.qC) heq2
  have h3 := congrArg (· ⬝ᵥ y'.qV) heq3
  have h4 := congrArg (· ⬝ᵥ y'.qM) heq4
  have h5 := congrArg (· ⬝ᵥ y'.a) heq5
  simp only [add_dotProduct, sub_dotProduct, neg_dotProduct, zero_dotProduct] at h1 h2 h3 h4 h5
  rw [mulVec_transpose_dotProduct_eq_quadForm,
    mulVec_dotProduct_transpose fc.cir.AC,
    mulVec_dotProduct_transpose fc.cir.AV,
    mulVec_dotProduct_transpose fc.AM,
    mulVec_dotProduct_transpose fc.cir.AI,
    ← LinearCircuit.terminalVoltageI_def] at h1
  rw [dotProduct_comm (fc.dev.Mσ *ᵥ y'.a) y'.a, ← quadForm_def,
    mulVec_dotProduct_transpose fc.dev.X] at h5
  have hbal :
      (((fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ (y t).ψ) ⬝ᵥ y'.ψ +
        ((↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ (y t).qC) ⬝ᵥ y'.qC +
        (fc.dev.Kν *ᵥ (y t).a) ⬝ᵥ y'.a) =
      -(quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ y'.ψ)) - quadForm fc.dev.Mσ y'.a -
        (fc.cir.terminalVoltageI y'.ψ) ⬝ᵥ iSrc - vSrc ⬝ᵥ y'.qV := by
    linarith
  rwa [hbal] at hsum

/-- `deriv` formulation of the coupled field-circuit power-balance identity. -/
theorem coupled_deriv_energy_eq
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (hL : (fc.cir.L : Matrix nL nL ℝ).IsSymm)
    (hC : (fc.cir.C : Matrix nC nC ℝ).IsSymm)
    (hKν : fc.dev.Kν.IsSymm)
    {y : ℝ → CoupledState nNode nC nV nM nA}
    {y' : CoupledState nNode nC nV nM nA} {t : ℝ}
    {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hy : HasCoupledDerivAt y y' t)
    (hsol : fc.IsSolutionAt (y t) y' iSrc vSrc) :
    deriv (fun s ↦ fc.energy (y s)) t =
      -(quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ y'.ψ)) - quadForm fc.dev.Mσ y'.a -
        (fc.cir.terminalVoltageI y'.ψ) ⬝ᵥ iSrc - vSrc ⬝ᵥ y'.qV :=
  (coupled_hasDerivAt_energy fc hL hC hKν hy hsol).deriv

/-- When all independent current and voltage sources vanish on `[t₀, t₁]` and the conductance
and eddy-current matrices `G` and `Mσ` are positive semidefinite, the total stored energy of any
differentiable coupled solution is antitone on `[t₀, t₁]`. -/
theorem coupled_energy_antitone
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (hL : (fc.cir.L : Matrix nL nL ℝ).IsSymm)
    (hC : (fc.cir.C : Matrix nC nC ℝ).IsSymm)
    (hKν : fc.dev.Kν.IsSymm)
    (hG : fc.cir.G.PosSemidef)
    (hMσ : fc.dev.Mσ.PosSemidef)
    {y y' : ℝ → CoupledState nNode nC nV nM nA} {t₀ t₁ : ℝ}
    (hy : ∀ s ∈ Set.Icc t₀ t₁, HasCoupledDerivAt y (y' s) s)
    (hsol : ∀ s ∈ Set.Icc t₀ t₁, fc.IsSolutionAt (y s) (y' s) 0 0) :
    AntitoneOn (fun s ↦ fc.energy (y s)) (Set.Icc t₀ t₁) := by
  have hderiv : ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun τ ↦ fc.energy (y τ))
        (-(quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ (y' s).ψ)) - quadForm fc.dev.Mσ (y' s).a) s := by
    intro s hs
    have hd := coupled_hasDerivAt_energy fc hL hC hKν (hy s hs) (hsol s hs)
    simpa only [dotProduct_zero, zero_dotProduct, sub_zero] using hd
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
    (f' := fun s ↦ -(quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ (y' s).ψ)) - quadForm fc.dev.Mσ (y' s).a)
    ?_ ?_ ?_
  · intro s hs
    exact (hderiv s hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (hderiv s (interior_subset hs)).hasDerivWithinAt
  · intro s hs
    have hR := quadForm_nonneg_of_posSemidef hG (fc.cir.ARᵀ *ᵥ (y' s).ψ)
    have hA := quadForm_nonneg_of_posSemidef hMσ (y' s).a
    linarith

/-- Total stored energy decreases between `t₀` and `t₁` (`t₀ ≤ t₁`) along any source-free
coupled trajectory when `G` and `Mσ` are positive semidefinite. -/
theorem coupled_energy_le_of_zero_sources
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (hL : (fc.cir.L : Matrix nL nL ℝ).IsSymm)
    (hC : (fc.cir.C : Matrix nC nC ℝ).IsSymm)
    (hKν : fc.dev.Kν.IsSymm)
    (hG : fc.cir.G.PosSemidef)
    (hMσ : fc.dev.Mσ.PosSemidef)
    {y y' : ℝ → CoupledState nNode nC nV nM nA} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hy : ∀ s ∈ Set.Icc t₀ t₁, HasCoupledDerivAt y (y' s) s)
    (hsol : ∀ s ∈ Set.Icc t₀ t₁, fc.IsSolutionAt (y s) (y' s) 0 0) :
    fc.energy (y t₁) ≤ fc.energy (y t₀) :=
  coupled_energy_antitone fc hL hC hKν hG hMσ hy hsol
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

end PowerBalance

/-! ### Compact gradient-dissipative operator formulation -/

section DissipationOp

variable {nNode nR nC nL nV nI nM nA : Type*}
  [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
  [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nM] [Fintype nA]

/-- Composite dissipation and skew-symmetric inter-element coupling operator $C(v)$ acting on a
composite state rate $v = (\psi', q_C', q_V', q_M', a')$. -/
noncomputable def coupledDissipationOp
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (v : CoupledState nNode nC nV nM nA) :
    CoupledState nNode nC nV nM nA where
  ψ := (fc.cir.AR * fc.cir.G * fc.cir.ARᵀ) *ᵥ v.ψ + fc.cir.AC *ᵥ v.qC +
    fc.cir.AV *ᵥ v.qV + fc.AM *ᵥ v.qM
  qC := -(fc.cir.ACᵀ *ᵥ v.ψ)
  qV := -(fc.cir.AVᵀ *ᵥ v.ψ)
  qM := -(fc.AMᵀ *ᵥ v.ψ) + fc.dev.Xᵀ *ᵥ v.a
  a := fc.dev.Mσ *ᵥ v.a - fc.dev.X *ᵥ v.qM

/-- Unfolding identity for `coupledDissipationOp`. -/
theorem coupledDissipationOp_def
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (v : CoupledState nNode nC nV nM nA) :
    coupledDissipationOp fc v =
      { ψ := (fc.cir.AR * fc.cir.G * fc.cir.ARᵀ) *ᵥ v.ψ + fc.cir.AC *ᵥ v.qC +
          fc.cir.AV *ᵥ v.qV + fc.AM *ᵥ v.qM
        qC := -(fc.cir.ACᵀ *ᵥ v.ψ)
        qV := -(fc.cir.AVᵀ *ᵥ v.ψ)
        qM := -(fc.AMᵀ *ᵥ v.ψ) + fc.dev.Xᵀ *ᵥ v.a
        a := fc.dev.Mσ *ᵥ v.a - fc.dev.X *ᵥ v.qM } :=
  rfl

@[simp, grind =]
theorem coupledDissipationOp_ψ
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (v : CoupledState nNode nC nV nM nA) :
    (coupledDissipationOp fc v).ψ =
      (fc.cir.AR * fc.cir.G * fc.cir.ARᵀ) *ᵥ v.ψ + fc.cir.AC *ᵥ v.qC +
        fc.cir.AV *ᵥ v.qV + fc.AM *ᵥ v.qM :=
  rfl

@[simp, grind =]
theorem coupledDissipationOp_qC
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (v : CoupledState nNode nC nV nM nA) :
    (coupledDissipationOp fc v).qC = -(fc.cir.ACᵀ *ᵥ v.ψ) :=
  rfl

@[simp, grind =]
theorem coupledDissipationOp_qV
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (v : CoupledState nNode nC nV nM nA) :
    (coupledDissipationOp fc v).qV = -(fc.cir.AVᵀ *ᵥ v.ψ) :=
  rfl

@[simp, grind =]
theorem coupledDissipationOp_qM
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (v : CoupledState nNode nC nV nM nA) :
    (coupledDissipationOp fc v).qM = -(fc.AMᵀ *ᵥ v.ψ) + fc.dev.Xᵀ *ᵥ v.a :=
  rfl

@[simp, grind =]
theorem coupledDissipationOp_a
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (v : CoupledState nNode nC nV nM nA) :
    (coupledDissipationOp fc v).a = fc.dev.Mσ *ᵥ v.a - fc.dev.X *ᵥ v.qM :=
  rfl

@[simp, grind =]
theorem coupledDissipationOp_zero
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) :
    coupledDissipationOp fc 0 = 0 := by
  ext <;> simp

/-- Additivity of `coupledDissipationOp`. -/
theorem coupledDissipationOp_add
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (u v : CoupledState nNode nC nV nM nA) :
    coupledDissipationOp fc (u + v) =
      coupledDissipationOp fc u + coupledDissipationOp fc v := by
  ext i <;> simp [mulVec_add] <;> ring

/-- Scalar linearity of `coupledDissipationOp`. -/
theorem coupledDissipationOp_smul
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (c : ℝ) (v : CoupledState nNode nC nV nM nA) :
    coupledDissipationOp fc (c • v) = c • coupledDissipationOp fc v := by
  ext i <;> simp [mulVec_smul] <;> ring

/-- Pairing `coupledDissipationOp fc v` with `v` cancels all capacitive, voltage-source, and
magnetic-winding skew-symmetric coupling blocks, leaving strictly the resistive and eddy-current
quadratic forms. -/
theorem dot_coupledDissipationOp_self
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (v : CoupledState nNode nC nV nM nA) :
    (coupledDissipationOp fc v).dot v =
      quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ v.ψ) + quadForm fc.dev.Mσ v.a := by
  rw [CoupledState.dot_def, coupledDissipationOp_ψ, coupledDissipationOp_qC,
    coupledDissipationOp_qV, coupledDissipationOp_qM, coupledDissipationOp_a]
  simp only [add_dotProduct, sub_dotProduct, neg_dotProduct]
  rw [mulVec_transpose_dotProduct_eq_quadForm,
    mulVec_dotProduct_transpose fc.cir.AC,
    mulVec_dotProduct_transpose fc.cir.AV,
    mulVec_dotProduct_transpose fc.AM,
    mulVec_dotProduct_transpose fc.dev.X,
    dotProduct_comm (fc.dev.Mσ *ᵥ v.a) v.a, ← quadForm_def]
  ring

/-- Monotonicity $\langle C(v), v \rangle \ge 0$ of the coupled dissipation-coupling operator when
`G` and `Mσ` are positive semidefinite. -/
theorem coupledDissipationOp_dot_nonneg
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (hG : fc.cir.G.PosSemidef) (hMσ : fc.dev.Mσ.PosSemidef)
    (v : CoupledState nNode nC nV nM nA) :
    0 ≤ (coupledDissipationOp fc v).dot v := by
  rw [dot_coupledDissipationOp_self]
  exact add_nonneg (quadForm_nonneg_of_posSemidef hG _) (quadForm_nonneg_of_posSemidef hMσ _)

end DissipationOp

section EnergyGrad

variable {nNode nR nC nL nV nI nM nA : Type*}
  [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] [Fintype nA]

/-- Euclidean gradient $\partial_y H(y)$ of the total stored energy functional $H(\psi, q_C, a)$
on the composite state space. -/
noncomputable def coupledEnergyGrad
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    CoupledState nNode nC nV nM nA where
  ψ := (fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ y.ψ
  qC := (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC
  qV := 0
  qM := 0
  a := fc.dev.Kν *ᵥ y.a

/-- Unfolding identity for `coupledEnergyGrad`. -/
theorem coupledEnergyGrad_def
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    coupledEnergyGrad fc y =
      { ψ := (fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ y.ψ
        qC := (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC
        qV := 0
        qM := 0
        a := fc.dev.Kν *ᵥ y.a } :=
  rfl

@[simp, grind =]
theorem coupledEnergyGrad_ψ
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    (coupledEnergyGrad fc y).ψ =
      (fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ y.ψ :=
  rfl

@[simp, grind =]
theorem coupledEnergyGrad_qC
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    (coupledEnergyGrad fc y).qC = (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC :=
  rfl

@[simp, grind =]
theorem coupledEnergyGrad_qV
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    (coupledEnergyGrad fc y).qV = 0 :=
  rfl

@[simp, grind =]
theorem coupledEnergyGrad_qM
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    (coupledEnergyGrad fc y).qM = 0 :=
  rfl

@[simp, grind =]
theorem coupledEnergyGrad_a
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    (coupledEnergyGrad fc y).a = fc.dev.Kν *ᵥ y.a :=
  rfl

@[simp, grind =]
theorem coupledEnergyGrad_zero
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) :
    coupledEnergyGrad fc 0 = 0 := by
  ext <;> simp

/-- Additivity of `coupledEnergyGrad`. -/
theorem coupledEnergyGrad_add
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (x y : CoupledState nNode nC nV nM nA) :
    coupledEnergyGrad fc (x + y) =
      coupledEnergyGrad fc x + coupledEnergyGrad fc y := by
  ext <;> simp [mulVec_add]

/-- Scalar linearity of `coupledEnergyGrad`. -/
theorem coupledEnergyGrad_smul
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (c : ℝ) (y : CoupledState nNode nC nV nM nA) :
    coupledEnergyGrad fc (c • y) = c • coupledEnergyGrad fc y := by
  ext <;> simp [mulVec_smul]

end EnergyGrad

section SourceVec

variable {nNode nR nC nL nV nI nM nA : Type*}
  [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] [Fintype nI]

/-- Composite source excitation vector
$f(i_{\mathrm{src}}, v_{\mathrm{src}}) = (-A_I i_{\mathrm{src}}, 0, -v_{\mathrm{src}}, 0, 0)$
collecting independent current-source and voltage-source inputs on the right-hand side of the
coupled field-circuit DAE. -/
noncomputable def coupledSourceVec
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    CoupledState nNode nC nV nM nA where
  ψ := -(fc.cir.AI *ᵥ iSrc)
  qC := 0
  qV := -vSrc
  qM := 0
  a := 0

/-- Unfolding identity for `coupledSourceVec`. -/
theorem coupledSourceVec_def
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    coupledSourceVec fc iSrc vSrc =
      { ψ := -(fc.cir.AI *ᵥ iSrc)
        qC := 0
        qV := -vSrc
        qM := 0
        a := 0 } :=
  rfl

@[simp, grind =]
theorem coupledSourceVec_ψ
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    (coupledSourceVec fc iSrc vSrc).ψ = -(fc.cir.AI *ᵥ iSrc) :=
  rfl

@[simp, grind =]
theorem coupledSourceVec_qC
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    (coupledSourceVec fc iSrc vSrc).qC = 0 :=
  rfl

@[simp, grind =]
theorem coupledSourceVec_qV
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    (coupledSourceVec fc iSrc vSrc).qV = -vSrc :=
  rfl

@[simp, grind =]
theorem coupledSourceVec_qM
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    (coupledSourceVec fc iSrc vSrc).qM = 0 :=
  rfl

@[simp, grind =]
theorem coupledSourceVec_a
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    (coupledSourceVec fc iSrc vSrc).a = 0 :=
  rfl

@[simp, grind =]
theorem coupledSourceVec_zero
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) :
    coupledSourceVec fc 0 0 = 0 := by
  ext <;> simp

/-- When independent current sources vanish (`iSrc = 0`), `coupledSourceVec` reduces to the
voltage-source-only vector `(0, 0, -vSrc, 0, 0)`. -/
theorem coupledSourceVec_zero_left
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (vSrc : nV → ℝ) :
    coupledSourceVec fc 0 vSrc = ⟨0, 0, -vSrc, 0, 0⟩ := by
  ext <;> simp

/-- Joint additivity of `coupledSourceVec` in the current and voltage source vectors. -/
theorem coupledSourceVec_add
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (i₁ i₂ : nI → ℝ) (v₁ v₂ : nV → ℝ) :
    coupledSourceVec fc (i₁ + i₂) (v₁ + v₂) =
      coupledSourceVec fc i₁ v₁ + coupledSourceVec fc i₂ v₂ := by
  ext <;> simp [mulVec_add, neg_add_rev, add_comm]

/-- Joint scalar linearity of `coupledSourceVec`. -/
theorem coupledSourceVec_smul
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (c : ℝ) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    coupledSourceVec fc (c • iSrc) (c • vSrc) = c • coupledSourceVec fc iSrc vSrc := by
  ext <;> simp [mulVec_smul]

end SourceVec

section CompactFormulation

/-- Pairing `coupledSourceVec fc iSrc vSrc` with a composite rate `v` yields minus the power
drawn at the current-source and voltage-source branches. -/
theorem dot_coupledSourceVec {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) (v : CoupledState nNode nC nV nM nA) :
    (coupledSourceVec fc iSrc vSrc).dot v =
      -(fc.cir.terminalVoltageI v.ψ ⬝ᵥ iSrc) - vSrc ⬝ᵥ v.qV := by
  rw [CoupledState.dot_def, coupledSourceVec_ψ, coupledSourceVec_qC, coupledSourceVec_qV,
    coupledSourceVec_qM, coupledSourceVec_a]
  simp only [neg_dotProduct, zero_dotProduct, add_zero]
  rw [mulVec_dotProduct_transpose fc.cir.AI, ← LinearCircuit.terminalVoltageI_def]
  ring

/-- Chain rule $\frac{d}{dt} H(y(s)) = \langle \partial_y H(y(t)), y' \rangle$ in composite state
coordinates for symmetric storage matrices `L`, `C`, and `Kν`. -/
theorem hasDerivAt_energy_compact {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (hL : (fc.cir.L : Matrix nL nL ℝ).IsSymm)
    (hC : (fc.cir.C : Matrix nC nC ℝ).IsSymm)
    (hKν : fc.dev.Kν.IsSymm)
    {y : ℝ → CoupledState nNode nC nV nM nA}
    {y' : CoupledState nNode nC nV nM nA} {t : ℝ}
    (hy : HasCoupledDerivAt y y' t) :
    HasDerivAt (fun s ↦ fc.energy (y s)) ((coupledEnergyGrad fc (y t)).dot y') t := by
  obtain ⟨hψ, hqC, _, _, ha⟩ := (hasCoupledDerivAt_iff y y' t).mp hy
  have dL := hasDerivAt_half_quadForm_transpose_mulVec fc.cir.AL (isSymm_coe_inv hL) hψ
  have dC := hasDerivAt_half_quadForm (isSymm_coe_inv hC) hqC
  have dA := hasDerivAt_half_quadForm hKν ha
  have hfun : (fun s ↦ fc.energy (y s)) = fun s ↦
      (1 / 2 : ℝ) * quadForm (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) (fc.cir.ALᵀ *ᵥ (y s).ψ) +
        (1 / 2 : ℝ) * quadForm (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) (y s).qC +
        (1 / 2 : ℝ) * quadForm fc.dev.Kν (y s).a := by
    ext s
    rw [FieldCircuitCoupling.energy_def]
    ring
  have hdot :
      (((fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ (y t).ψ) ⬝ᵥ y'.ψ +
        ((↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ (y t).qC) ⬝ᵥ y'.qC +
        (fc.dev.Kν *ᵥ (y t).a) ⬝ᵥ y'.a) =
      (coupledEnergyGrad fc (y t)).dot y' := by
    rw [CoupledState.dot_def, coupledEnergyGrad_ψ, coupledEnergyGrad_qC, coupledEnergyGrad_qV,
      coupledEnergyGrad_qM, coupledEnergyGrad_a, zero_dotProduct, zero_dotProduct]
    ring
  rw [hfun, ← hdot]
  exact (dL.add dC).add dA

/-- The coupled field-circuit DAE is equivalent to the compact operator equation
$C(y') + \partial_y H(y) = f(i_{\mathrm{src}}, v_{\mathrm{src}})$. -/
theorem isSolutionAt_iff_compactEq {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    fc.IsSolutionAt y y' iSrc vSrc ↔
      coupledDissipationOp fc y' + coupledEnergyGrad fc y = coupledSourceVec fc iSrc vSrc := by
  rw [FieldCircuitCoupling.isSolutionAt_iff, CoupledState.ext_iff]
  simp only [CoupledState.add_ψ, CoupledState.add_qC, CoupledState.add_qV, CoupledState.add_qM,
    CoupledState.add_a, coupledDissipationOp_ψ, coupledDissipationOp_qC, coupledDissipationOp_qV,
    coupledDissipationOp_qM, coupledDissipationOp_a, coupledEnergyGrad_ψ, coupledEnergyGrad_qC,
    coupledEnergyGrad_qV, coupledEnergyGrad_qM, coupledEnergyGrad_a, coupledSourceVec_ψ,
    coupledSourceVec_qC, coupledSourceVec_qV, coupledSourceVec_qM, coupledSourceVec_a, add_zero,
    sub_add_eq_add_sub]

/-- Compact operator power-balance identity
$\langle \partial_y H(y), y' \rangle = -\langle C(y'), y' \rangle + \langle f, y' \rangle$ for any
state `y` and rate `y'` satisfying the coupled field-circuit DAE. -/
theorem compact_power_balance {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    {y y' : CoupledState nNode nC nV nM nA} {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hsol : fc.IsSolutionAt y y' iSrc vSrc) :
    (coupledEnergyGrad fc y).dot y' =
      -((coupledDissipationOp fc y').dot y') + (coupledSourceVec fc iSrc vSrc).dot y' := by
  have hEq := (isSolutionAt_iff_compactEq fc y y' iSrc vSrc).mp hsol
  have hdot := congrArg (fun z ↦ z.dot y') hEq
  rw [CoupledState.dot_add_left] at hdot
  linarith

/-- Whenever `A_I iSrc ≠ 0`, any solution of the coupled DAE satisfies
$C(y') + \partial_y H(y) \neq (0, 0, -v_{\mathrm{src}}, 0, 0)$, showing that the current-source
term $-A_I i_{\mathrm{src}}$ cannot be omitted from `coupledSourceVec`. -/
theorem coupled_compactEq_ne_voltageOnly_of_mulVec_ne_zero
    {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    {y y' : CoupledState nNode nC nV nM nA} {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hsol : fc.IsSolutionAt y y' iSrc vSrc)
    (hAI : fc.cir.AI *ᵥ iSrc ≠ 0) :
    coupledDissipationOp fc y' + coupledEnergyGrad fc y ≠ ⟨0, 0, -vSrc, 0, 0⟩ := by
  rw [(isSolutionAt_iff_compactEq fc y y' iSrc vSrc).mp hsol]
  intro hEq
  have hψ : -(fc.cir.AI *ᵥ iSrc) = 0 := congrArg CoupledState.ψ hEq
  exact hAI (neg_eq_zero.mp hψ)

end CompactFormulation

/-! ### Structure-preserving Galerkin model-order reduction -/

section GalerkinReduction

/-- Galerkin projection of a `MagneticDevice` onto a reduced basis matrix
$P : \mathbb{R}^{n_A \times r_A}$, forming $M_{\sigma,r} = P^\top M_\sigma P$,
$K_{\nu,r} = P^\top K_\nu P$, and $X_r = P^\top X$. -/
noncomputable def MagneticDevice.galerkinProject {nA rA nM : Type*} [Fintype nA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) : MagneticDevice rA nM where
  Mσ := Pᵀ * dev.Mσ * P
  Kν := Pᵀ * dev.Kν * P
  X := Pᵀ * dev.X

/-- Unfolding identity for `MagneticDevice.galerkinProject`. -/
theorem MagneticDevice.galerkinProject_def {nA rA nM : Type*} [Fintype nA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) :
    dev.galerkinProject P =
      { Mσ := Pᵀ * dev.Mσ * P, Kν := Pᵀ * dev.Kν * P, X := Pᵀ * dev.X } := rfl

@[simp, grind =]
theorem MagneticDevice.galerkinProject_Mσ {nA rA nM : Type*} [Fintype nA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) :
    (dev.galerkinProject P).Mσ = Pᵀ * dev.Mσ * P := rfl

@[simp, grind =]
theorem MagneticDevice.galerkinProject_Kν {nA rA nM : Type*} [Fintype nA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) :
    (dev.galerkinProject P).Kν = Pᵀ * dev.Kν * P := rfl

@[simp, grind =]
theorem MagneticDevice.galerkinProject_X {nA rA nM : Type*} [Fintype nA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) :
    (dev.galerkinProject P).X = Pᵀ * dev.X := rfl

/-- Galerkin projection preserves symmetry of $K_\nu$. -/
theorem isSymm_galerkinProject_Kν {nA rA nM : Type*} [Fintype nA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) (hKν : dev.Kν.IsSymm) :
    (dev.galerkinProject P).Kν.IsSymm := by
  rw [MagneticDevice.galerkinProject_Kν, Matrix.IsSymm, transpose_mul, transpose_mul,
    transpose_transpose, hKν.eq, Matrix.mul_assoc]

/-- Galerkin projection preserves positive semidefiniteness of $M_\sigma$. -/
theorem posSemidef_galerkinProject_Mσ {nA rA nM : Type*} [Fintype nA] [Finite rA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) (hMσ : dev.Mσ.PosSemidef) :
    (dev.galerkinProject P).Mσ.PosSemidef := by
  simpa only [MagneticDevice.galerkinProject_Mσ, conjTranspose_eq_transpose_of_trivial] using
    hMσ.conjTranspose_mul_mul_same P

/-- Galerkin-projected magnetic energy at reduced coordinates $\hat{a}$ equals the full-order
magnetic energy at reconstructed potential $a = P \hat{a}$. -/
@[simp, grind =]
theorem MagneticDevice.galerkinProject_energy {nA rA nM : Type*} [Fintype nA] [Fintype rA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) (aHat : rA → ℝ) :
    (dev.galerkinProject P).energy aHat = dev.energy (P *ᵥ aHat) := by
  rw [MagneticDevice.energy_def, MagneticDevice.energy_def, MagneticDevice.galerkinProject_Kν,
    quadForm_def, quadForm_def, dotProduct_comm aHat]
  nth_rw 2 [← transpose_transpose P]
  rw [mulVec_transpose_sandwich_dotProduct, transpose_transpose, dotProduct_comm]

/-- Galerkin-projected terminal voltage at reduced rate $\hat{a}'$ equals the full-order terminal
voltage at reconstructed rate $a' = P \hat{a}'$. -/
@[simp, grind =]
theorem MagneticDevice.galerkinProject_terminalVoltage {nA rA nM : Type*}
    [Fintype nA] [Fintype rA]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ) (aHat' : rA → ℝ) :
    (dev.galerkinProject P).terminalVoltage aHat' = dev.terminalVoltage (P *ᵥ aHat') := by
  rw [MagneticDevice.terminalVoltage_def, MagneticDevice.terminalVoltage_def,
    MagneticDevice.galerkinProject_X, transpose_mul, transpose_transpose, mulVec_mulVec]

/-- Reduced-order equation `(dev.galerkinProject P).IsSolutionAt aHat aHat' iM` holds if and only
if the full-order residual $M_\sigma (P \hat{a}') + K_\nu (P \hat{a}) - X i_M$ is orthogonal to
every test vector $P w$ in the column space of $P$. -/
theorem MagneticDevice.galerkinProject_isSolutionAt_iff {nA rA nM : Type*}
    [Fintype nA] [Fintype rA] [Fintype nM]
    (dev : MagneticDevice nA nM) (P : Matrix nA rA ℝ)
    (aHat aHat' : rA → ℝ) (iM : nM → ℝ) :
    (dev.galerkinProject P).IsSolutionAt aHat aHat' iM ↔
      ∀ w : rA → ℝ,
        ((dev.Mσ *ᵥ (P *ᵥ aHat') + dev.Kν *ᵥ (P *ᵥ aHat) - dev.X *ᵥ iM) ⬝ᵥ (P *ᵥ w)) = 0 := by
  classical
  rw [MagneticDevice.isSolutionAt_iff, MagneticDevice.galerkinProject_Mσ,
    MagneticDevice.galerkinProject_Kν, MagneticDevice.galerkinProject_X]
  have hres :
      (Pᵀ * dev.Mσ * P) *ᵥ aHat' + (Pᵀ * dev.Kν * P) *ᵥ aHat - (Pᵀ * dev.X) *ᵥ iM =
        Pᵀ *ᵥ (dev.Mσ *ᵥ (P *ᵥ aHat') + dev.Kν *ᵥ (P *ᵥ aHat) - dev.X *ᵥ iM) := by
    simp only [Matrix.mul_assoc, ← mulVec_mulVec, mulVec_add, mulVec_sub]
  rw [← sub_eq_zero, hres]
  refine ⟨fun h0 w ↦ ?_, fun horth ↦ ?_⟩
  · rw [dotProduct_comm, mulVec_dotProduct_transpose, h0, zero_dotProduct]
  · ext i
    have hi := horth (Pi.single i 1)
    rw [dotProduct_comm, mulVec_dotProduct_transpose, dotProduct_single, mul_one] at hi
    exact hi

/-- Galerkin-projected coupled field-circuit model obtained by replacing `fc.dev` with
`fc.dev.galerkinProject P`. -/
noncomputable def FieldCircuitCoupling.galerkinProject {nNode nR nC nL nV nI nM nA rA : Type*}
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) (P : Matrix nA rA ℝ) :
    FieldCircuitCoupling nNode nR nC nL nV nI nM rA where
  cir := fc.cir
  dev := fc.dev.galerkinProject P
  AM := fc.AM

/-- Exact continuous-time power balance for the Galerkin-projected coupled field-circuit system. -/
theorem galerkinProject_coupled_hasDerivAt_energy {nNode nR nC nL nV nI nM nA rA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM]
    [Fintype nA] [Fintype rA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) (P : Matrix nA rA ℝ)
    (hL : (fc.cir.L : Matrix nL nL ℝ).IsSymm)
    (hC : (fc.cir.C : Matrix nC nC ℝ).IsSymm)
    (hKν : fc.dev.Kν.IsSymm)
    {y : ℝ → CoupledState nNode nC nV nM rA}
    {y' : CoupledState nNode nC nV nM rA} {t : ℝ}
    {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hy : HasCoupledDerivAt y y' t)
    (hsol : (fc.galerkinProject P).IsSolutionAt (y t) y' iSrc vSrc) :
    HasDerivAt (fun s ↦ (fc.galerkinProject P).energy (y s))
      (-(quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ y'.ψ)) - quadForm fc.dev.Mσ (P *ᵥ y'.a) -
        (fc.cir.terminalVoltageI y'.ψ) ⬝ᵥ iSrc - vSrc ⬝ᵥ y'.qV) t := by
  have hd := coupled_hasDerivAt_energy (fc.galerkinProject P) hL hC
    (isSymm_galerkinProject_Kν fc.dev P hKν) hy hsol
  have hm : quadForm (fc.dev.galerkinProject P).Mσ y'.a = quadForm fc.dev.Mσ (P *ᵥ y'.a) := by
    rw [MagneticDevice.galerkinProject_Mσ, quadForm_def, quadForm_def, dotProduct_comm y'.a]
    nth_rw 2 [← transpose_transpose P]
    rw [mulVec_transpose_sandwich_dotProduct, transpose_transpose, dotProduct_comm]
  dsimp only [FieldCircuitCoupling.galerkinProject] at hd ⊢
  rw [hm] at hd
  exact hd

end GalerkinReduction

/-! ### Reductions to standalone electric-circuit and magnetic-device subsystems -/

section SubsystemReductions

/-- When the magnetic potential index type `nA` is empty, the coupled stored energy coincides
with the standalone MONA circuit energy. -/
theorem coupled_energy_eq_circuit_of_isEmpty {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    [Fintype nA] [IsEmpty nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    fc.energy y = fc.cir.energy y.ψ y.qC := by
  rw [FieldCircuitCoupling.energy_eq_add_subsystem_energy, MagneticDevice.energy_def, quadForm_def]
  simp [dotProduct]

/-- When both magnetic terminal and magnetic potential index types `nM` and `nA` are empty, the
coupled field-circuit DAE reduces equivalently to `LinearCircuit.IsSolutionAt`. -/
theorem coupled_isSolutionAt_iff_circuit_of_isEmpty {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    [Fintype nM] [IsEmpty nM] [Fintype nA] [IsEmpty nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    fc.IsSolutionAt y y' iSrc vSrc ↔
      fc.cir.IsSolutionAt y.ψ y'.ψ y.qC y'.qC y'.qV iSrc vSrc := by
  rw [FieldCircuitCoupling.isSolutionAt_iff, LinearCircuit.isSolutionAt_iff]
  have hAM : fc.AM *ᵥ y'.qM = 0 := by
    ext i
    simp [mulVec_apply_eq_sum]
  have heq4 : -(fc.AMᵀ *ᵥ y'.ψ) + fc.dev.Xᵀ *ᵥ y'.a = 0 := Subsingleton.elim _ _
  have heq5 : fc.dev.Mσ *ᵥ y'.a + fc.dev.Kν *ᵥ y.a - fc.dev.X *ᵥ y'.qM = 0 :=
    Subsingleton.elim _ _
  rw [hAM, add_zero]
  exact ⟨fun ⟨h1, h2, h3, _, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, heq4, heq5⟩⟩

/-- Canonical embedding of a standalone `MagneticDevice` into `FieldCircuitCoupling` by attaching
each device terminal directly to an independent current-source node. -/
noncomputable def deviceOnlyCoupling {nA nM : Type*} [DecidableEq nM]
    (dev : MagneticDevice nA nM) :
    FieldCircuitCoupling nM Empty Empty Empty Empty nM nM nA where
  cir :=
    { AR := 0
      AC := 0
      AL := 0
      AV := 0
      AI := -1
      G := 0
      C := 1
      L := 1 }
  dev := dev
  AM := 1

/-- Unfolding identity for `deviceOnlyCoupling`. -/
theorem deviceOnlyCoupling_def {nA nM : Type*} [DecidableEq nM]
    (dev : MagneticDevice nA nM) :
    deviceOnlyCoupling dev =
      { cir :=
          { AR := 0
            AC := 0
            AL := 0
            AV := 0
            AI := -1
            G := 0
            C := 1
            L := 1 }
        dev := dev
        AM := 1 } :=
  rfl

/-- Total stored energy of `deviceOnlyCoupling dev` equals the standalone magnetic device energy. -/
@[simp, grind =]
theorem deviceOnlyCoupling_energy {nA nM : Type*} [Fintype nM] [DecidableEq nM] [Fintype nA]
    (dev : MagneticDevice nA nM)
    (y : CoupledState nM Empty Empty nM nA) :
    (deviceOnlyCoupling dev).energy y = dev.energy y.a := by
  rw [FieldCircuitCoupling.energy_eq_add_subsystem_energy, LinearCircuit.energy_def,
    deviceOnlyCoupling_def]
  simp [quadForm_def, dotProduct]

/-- Evaluating `(deviceOnlyCoupling dev).IsSolutionAt` at terminal rate `dev.terminalVoltage a'`
and terminal current rate `iM` is equivalent to `dev.IsSolutionAt a a' iM`. -/
theorem deviceOnlyCoupling_isSolutionAt_iff {nA nM : Type*}
    [Fintype nM] [DecidableEq nM] [Fintype nA]
    (dev : MagneticDevice nA nM)
    (ψ qM : nM → ℝ) (a a' : nA → ℝ) (iM : nM → ℝ) :
    (deviceOnlyCoupling dev).IsSolutionAt
        ⟨ψ, Empty.elim, Empty.elim, qM, a⟩
        ⟨dev.terminalVoltage a', Empty.elim, Empty.elim, iM, a'⟩
        iM Empty.elim ↔
      dev.IsSolutionAt a a' iM := by
  rw [FieldCircuitCoupling.isSolutionAt_iff, MagneticDevice.isSolutionAt_iff,
    MagneticDevice.terminalVoltage_def]
  dsimp only [deviceOnlyCoupling_def]
  have hEmpty : (Empty.elim : Empty → ℝ) = 0 := Subsingleton.elim _ _
  have hZeroT : -((0 : Matrix nM Empty ℝ)ᵀ *ᵥ (dev.Xᵀ *ᵥ a')) = 0 :=
    Subsingleton.elim _ _
  rw [hEmpty, hZeroT]
  simp only [Matrix.zero_mul, zero_mulVec, mulVec_zero, neg_zero, zero_add, add_zero, one_mulVec,
    neg_mulVec, neg_neg, transpose_one, neg_add_cancel, true_and, sub_eq_zero]

/-- Specializing `coupled_hasDerivAt_energy` to `deviceOnlyCoupling dev` recovers the standalone
magneto-quasistatic power balance
$\frac{d}{dt} H(a) = -\|a'\|_{M_\sigma}^2 + \langle i_M, v_M \rangle$. -/
theorem coupled_hasDerivAt_deviceOnlyCoupling_energy {nA nM : Type*}
    [Fintype nM] [Fintype nA]
    (dev : MagneticDevice nA nM) (hKν : dev.Kν.IsSymm)
    {a : ℝ → nA → ℝ} {a' : nA → ℝ}
    {ψ qM : ℝ → nM → ℝ} {iM : nM → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t)
    (hψ : HasDerivAt ψ (dev.terminalVoltage a') t)
    (hqM : HasDerivAt qM iM t)
    (hsol : dev.IsSolutionAt (a t) a' iM) :
    HasDerivAt (fun s ↦ dev.energy (a s))
      (-quadForm dev.Mσ a' + iM ⬝ᵥ dev.terminalVoltage a') t := by
  classical
  let y : ℝ → CoupledState nM Empty Empty nM nA :=
    fun s ↦ ⟨ψ s, Empty.elim, Empty.elim, qM s, a s⟩
  let y' : CoupledState nM Empty Empty nM nA :=
    ⟨dev.terminalVoltage a', Empty.elim, Empty.elim, iM, a'⟩
  have hEmpty : HasDerivAt (fun _ : ℝ ↦ (Empty.elim : Empty → ℝ)) Empty.elim t := by
    rw [hasDerivAt_pi]
    exact fun e ↦ Empty.elim e
  have hy : HasCoupledDerivAt y y' t :=
    (hasCoupledDerivAt_iff y y' t).mpr ⟨hψ, hEmpty, hEmpty, hqM, ha⟩
  have hfcSol : (deviceOnlyCoupling dev).IsSolutionAt (y t) y' iM Empty.elim :=
    (deviceOnlyCoupling_isSolutionAt_iff dev (ψ t) (qM t) (a t) a' iM).mpr hsol
  have hL : (((deviceOnlyCoupling dev).cir.L : Matrix Empty Empty ℝ)).IsSymm := by
    ext e
    exact Empty.elim e
  have hC : (((deviceOnlyCoupling dev).cir.C : Matrix Empty Empty ℝ)).IsSymm := by
    ext e
    exact Empty.elim e
  have hd := coupled_hasDerivAt_energy (deviceOnlyCoupling dev) hL hC hKν hy hfcSol
  have hfun : (fun s ↦ (deviceOnlyCoupling dev).energy (y s)) = fun s ↦ dev.energy (a s) := by
    ext s
    exact deviceOnlyCoupling_energy dev (y s)
  have hval :
      -(quadForm (deviceOnlyCoupling dev).cir.G ((deviceOnlyCoupling dev).cir.ARᵀ *ᵥ y'.ψ)) -
        quadForm (deviceOnlyCoupling dev).dev.Mσ y'.a -
        ((deviceOnlyCoupling dev).cir.terminalVoltageI y'.ψ) ⬝ᵥ iM -
        (Empty.elim : Empty → ℝ) ⬝ᵥ y'.qV =
      -quadForm dev.Mσ a' + iM ⬝ᵥ dev.terminalVoltage a' := by
    have hG0 :
        quadForm (deviceOnlyCoupling dev).cir.G ((deviceOnlyCoupling dev).cir.ARᵀ *ᵥ y'.ψ) = 0 := by
      simp [quadForm_def, dotProduct]
    have hV0 : (Empty.elim : Empty → ℝ) ⬝ᵥ y'.qV = 0 := by
      simp [dotProduct]
    rw [hG0, hV0, LinearCircuit.terminalVoltageI_def]
    dsimp only [deviceOnlyCoupling_def, y']
    simp only [transpose_neg, transpose_one, neg_mulVec, one_mulVec, neg_dotProduct]
    rw [dotProduct_comm (dev.terminalVoltage a') iM]
    ring
  rwa [hfun, hval] at hd

end SubsystemReductions

/-! ### Non-degenerate 2-vertex graph-coupled benchmark witness -/

section GraphWitness

/-- Non-reference vertex type of the 2-vertex directed circuit graph with reference node `0`. -/
abbrev UnitNonRefNode : Type := {v : Fin 2 // v ∉ ({0} : Finset (Fin 2))}

/-- Explicit coupled field-circuit model constructed via `LinearCircuit.ofGraph` on a 2-vertex
directed graph (`refNodes = {0}`) with one branch of every type (`R`, `C`, `L`, `V`, `I`, `M`)
oriented from vertex `1` to reference vertex `0` and unit positive-definite constitutive
matrices. -/
noncomputable def unitGraphCoupling :
    FieldCircuitCoupling UnitNonRefNode (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1)
    where
  cir := LinearCircuit.ofGraph ({0} : Finset (Fin 2))
    (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 0)
    1 1 1
  dev := { Mσ := 1, Kν := 1, X := 1 }
  AM := reducedIncidenceMatrix ({0} : Finset (Fin 2)) (fun _ ↦ 1) (fun _ ↦ 0)

/-- Time-dependent composite trajectory on `unitGraphCoupling` with nonvanishing potential,
charge, and magnetic vector potential rates. -/
noncomputable def unitGraphTrajectory (s : ℝ) :
    CoupledState UnitNonRefNode (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  ψ := fun _ ↦ 1 + s
  qC := fun _ ↦ 1
  qV := fun _ ↦ -5 * s
  qM := fun _ ↦ 2 * s
  a := fun _ ↦ 1 + s

/-- Composite time derivative of `unitGraphTrajectory` at `t = 0`. -/
noncomputable def unitGraphRate :
    CoupledState UnitNonRefNode (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  ψ := fun _ ↦ 1
  qC := 0
  qV := fun _ ↦ -5
  qM := fun _ ↦ 2
  a := fun _ ↦ 1

@[simp]
private lemma unitNonRefNode_coe (v : UnitNonRefNode) : (v : Fin 2) = 1 := by
  rcases v with ⟨⟨val, hlt⟩, hv⟩
  interval_cases val
  · exact False.elim (hv (Finset.mem_singleton_self 0))
  · rfl

@[simp]
private lemma univ_unitNonRefNode :
    (Finset.univ : Finset UnitNonRefNode) = {⟨1, by decide⟩} := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Subtype.ext (unitNonRefNode_coe v)

/-- `unitGraphTrajectory` has composite time derivative `unitGraphRate` at `t = 0`. -/
theorem hasCoupledDerivAt_unitGraphTrajectory :
    HasCoupledDerivAt unitGraphTrajectory unitGraphRate 0 := by
  rw [hasCoupledDerivAt_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro _
    exact (hasDerivAt_id' (0 : ℝ)).const_add 1
  · rw [hasDerivAt_pi]
    intro _
    exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · rw [hasDerivAt_pi]
    intro _
    dsimp only [unitGraphTrajectory, unitGraphRate]
    simpa only [Pi.smul_def, smul_eq_mul, mul_one] using
      (hasDerivAt_id' (0 : ℝ)).const_smul (-5 : ℝ)
  · rw [hasDerivAt_pi]
    intro _
    dsimp only [unitGraphTrajectory, unitGraphRate]
    simpa only [Pi.smul_def, smul_eq_mul, mul_one] using
      (hasDerivAt_id' (0 : ℝ)).const_smul (2 : ℝ)
  · rw [hasDerivAt_pi]
    intro _
    exact (hasDerivAt_id' (0 : ℝ)).const_add 1

/-- `unitGraphTrajectory` and `unitGraphRate` solve the coupled field-circuit DAE on
`unitGraphCoupling` at `t = 0` under unit current and voltage excitations. -/
theorem isSolutionAt_unitGraphCoupling :
    unitGraphCoupling.IsSolutionAt (unitGraphTrajectory 0) unitGraphRate
      (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [FieldCircuitCoupling.isSolutionAt_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [unitGraphCoupling, unitGraphTrajectory, unitGraphRate, LinearCircuit.ofGraph_AR,
      LinearCircuit.ofGraph_G, LinearCircuit.ofGraph_AC, LinearCircuit.ofGraph_AV,
      LinearCircuit.ofGraph_AL, LinearCircuit.ofGraph_L, LinearCircuit.ofGraph_AI,
      Pi.add_apply, Pi.neg_apply, mulVec_apply_eq_sum, Matrix.mul_one, Matrix.mul_apply,
      transpose_apply, reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply,
      unitNonRefNode_coe, univ_unitNonRefNode, Finset.sum_singleton, Fin.sum_univ_one, inv_one,
      Units.val_one]
    norm_num
  · ext e
    rw [Fin.eq_zero e]
    simp only [unitGraphCoupling, unitGraphTrajectory, unitGraphRate, LinearCircuit.ofGraph_AC,
      LinearCircuit.ofGraph_C, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, mulVec_apply_eq_sum,
      transpose_apply, reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply,
      univ_unitNonRefNode, Finset.sum_singleton, Fin.sum_univ_one, inv_one, Units.val_one,
      one_apply_eq]
    norm_num
  · ext e
    simp only [unitGraphCoupling, unitGraphRate, LinearCircuit.ofGraph_AV, Pi.neg_apply,
      mulVec_apply_eq_sum, transpose_apply, reducedIncidenceMatrix_apply,
      branchIncidenceMatrix_apply, univ_unitNonRefNode, Finset.sum_singleton]
    norm_num
  · ext e
    rw [Fin.eq_zero e]
    simp only [unitGraphCoupling, unitGraphRate, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
      mulVec_apply_eq_sum, transpose_apply, reducedIncidenceMatrix_apply,
      branchIncidenceMatrix_apply, univ_unitNonRefNode, Finset.sum_singleton, Fin.sum_univ_one,
      one_apply_eq]
    norm_num
  · ext e
    rw [Fin.eq_zero e]
    simp only [unitGraphCoupling, unitGraphTrajectory, unitGraphRate, Pi.sub_apply, Pi.add_apply,
      Pi.zero_apply, mulVec_apply_eq_sum, Fin.sum_univ_one, one_apply_eq]
    norm_num

/-- Non-vacuous instantiation of `coupled_hasDerivAt_energy` on `unitGraphCoupling`: at `t = 0`
the stored energy grows at rate `+2` (`-2` from resistive and eddy-current dissipation plus `+4`
net supplied power from the voltage and current sources). -/
theorem hasDerivAt_energy_unitGraphCoupling :
    HasDerivAt (fun s ↦ unitGraphCoupling.energy (unitGraphTrajectory s)) 2 0 := by
  have hL : (unitGraphCoupling.cir.L : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := isSymm_one
  have hC : (unitGraphCoupling.cir.C : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := isSymm_one
  have hKν : unitGraphCoupling.dev.Kν.IsSymm := isSymm_one
  have hd := coupled_hasDerivAt_energy unitGraphCoupling hL hC hKν
    hasCoupledDerivAt_unitGraphTrajectory isSolutionAt_unitGraphCoupling
  have hval :
      -(quadForm unitGraphCoupling.cir.G (unitGraphCoupling.cir.ARᵀ *ᵥ unitGraphRate.ψ)) -
        quadForm unitGraphCoupling.dev.Mσ unitGraphRate.a -
        (unitGraphCoupling.cir.terminalVoltageI unitGraphRate.ψ) ⬝ᵥ (fun _ ↦ 1) -
        (fun _ ↦ 1) ⬝ᵥ unitGraphRate.qV = 2 := by
    rw [LinearCircuit.terminalVoltageI_def]
    simp only [unitGraphCoupling, unitGraphRate, LinearCircuit.ofGraph_G, LinearCircuit.ofGraph_AR,
      LinearCircuit.ofGraph_AI, quadForm_def, dotProduct, mulVec_apply_eq_sum, transpose_apply,
      reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply, univ_unitNonRefNode,
      Finset.sum_singleton, Fin.sum_univ_one, one_apply_eq]
    norm_num
  rwa [hval] at hd

/-- Concrete non-degenerate witness on `unitGraphCoupling` (with symmetric positive-definite
matrices `G = 1`, `C = 1`, `L = 1`, `Mσ = 1`, `Kν = 1`) showing that
$C(y') + \partial_y H(y) \neq (0, 0, -v_{\mathrm{src}}, 0, 0)$ when $i_{\mathrm{src}} = 1$. -/
theorem unitGraphCoupling_compactEq_ne_voltageOnly :
    coupledDissipationOp unitGraphCoupling unitGraphRate +
      coupledEnergyGrad unitGraphCoupling (unitGraphTrajectory 0) ≠
      ⟨0, 0, -(fun _ ↦ 1), 0, 0⟩ := by
  refine coupled_compactEq_ne_voltageOnly_of_mulVec_ne_zero unitGraphCoupling
    isSolutionAt_unitGraphCoupling ?_
  intro hAI
  have hv := congrFun hAI ⟨1, by decide⟩
  simp only [unitGraphCoupling, LinearCircuit.ofGraph_AI, Pi.zero_apply, mulVec_apply_eq_sum,
    reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply, Fin.sum_univ_one] at hv
  norm_num at hv

end GraphWitness

end Papers.arxiv_2404_15438
