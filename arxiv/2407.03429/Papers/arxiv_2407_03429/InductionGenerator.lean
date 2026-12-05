module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Satish Vedula, Koto
   Omiloli, and Olugbenga Moses Anubi, "Fault-Ride-Through (FRT) Control of a grid-connected
   Fixed-Speed Wind Energy Conversion System using STATCOM", arXiv:2407.03429 (v1),
   https://arxiv.org/abs/2407.03429v1. Original paper copyright (c) 2024 Ayobami Olajube, Satish
   Vedula, Koto Omiloli, and Olugbenga Moses Anubi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2407_03429.ParkTransform
public import Papers.arxiv_2407_03429.WindTurbine
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Squirrel-Cage Induction Generator (SCIG) Model in Synchronous $dq$ Coordinates

This module formalizes the synchronous-frame mathematical model of a shorted-rotor squirrel-cage
induction generator (SCIG) from Section IV-B of `arXiv:2407.03429v1`, connecting three-phase
stator and rotor Faraday laws via H. Park's $dq$ transformation (`parkDQProj`) to the four-state
direct-quadrature flux-current differential equations, the electromagnetic torque, the rotor swing
equation, frame-invariant magnetic energy balance, and fault-induced rotor speed monotonicity (all
declarations in `namespace Papers.arxiv_2407_03429`).

## Main declarations

* **Stator-rotor $dq$ vector packing and shorted-rotor voltage**:
  `dqStack`, `statorDQ`, `rotorDQ`, `shortedRotorVoltage`, `dotProduct_dqStack`.
* **Physical SCIG parameter bundle and rated instantiation**:
  `ScigParameters`, `ScigParameters.IsPhysical`, `table1ScigParameters`,
  `isPhysical_table1ScigParameters`, `nonempty_physical_scigParameters`.
* **Resistance matrix $N$, inductance matrix $L$, inverse $L^{-1}$, and positive definiteness**:
  `scigResistanceMatrix`, `posDef_scigResistanceMatrix`, `scigInductanceMatrix`, `scigFluxLinkage`,
  `det_scigInductanceMatrix`, `isUnit_scigInductanceMatrix_iff`, `scigInductanceInvMatrix`,
  `scigInductanceMatrix_mul_inv`, `scigInductanceInvMatrix_mul`, `posDef_scigInductanceMatrix`,
  `posDef_table1_resistance`, `posDef_table1_inductance`.
* **Flux-coupling matrix $F$, Park derivation, and column-placement discrepancy analysis**:
  `scigFluxMatrix`, `transpose_scigFluxMatrix`, `scigFluxMatrixPrinted`,
  `scigFluxMatrixPrinted_eq_scigFluxMatrix_iff`, `not_skewSymm_scigFluxMatrixPrinted`,
  `scigFluxRHS`, `scigFluxRHSPrinted`, `scig_dq_flux_hasDerivAt_of_abc`,
  `erratum_scigFluxRHSPrinted_counterexample`.
* **Electromagnetic torque, swing equation, magnetic energy balance, and rotor acceleration**:
  `scigElectromagneticTorque`, `scigSwingRHS`, `scigMagneticEnergy`,
  `scigMagneticEnergy_pos_of_ne_zero`, `IsScigTrajectory`, `hasDerivAt_scigMagneticEnergy`,
  `hasDerivAt_scigMagneticEnergy_zero_input`, `scigMagneticEnergy_deriv_neg_of_zero_input`,
  `scig_rotor_speed_lt_of_torque_imbalance`, `scig_rotor_speed_gt_of_torque_imbalance`.

## Source correspondence

* Section IV-B, SCIG state-space equations (`\label{sec:models}`, `main.tex` lines 198–249):
  * Stacked $dq$ flux, current, and shorted-rotor voltage vectors (`main.tex` lines 218, 228):
    `dqStack`, `statorDQ`, `rotorDQ`, `shortedRotorVoltage`.
  * Diagonal resistance matrix $N = \mathrm{diag}(r_s, r_s, r_r, r_r)$ and $4 \times 4$ inductance
    matrix $\mathbf{\Phi} = L \mathbf{i}$ (`main.tex` lines 218, 230–249):
    `scigResistanceMatrix`, `scigInductanceMatrix`, `scigFluxLinkage`, `scigInductanceInvMatrix`,
    `posDef_scigResistanceMatrix`, `posDef_scigInductanceMatrix`.
  * Synchronous-frame flux differential equation
    $\dot{\mathbf{\Phi}} = F \mathbf{\Phi} - N \mathbf{i} + \mathbf{v}$ (`main.tex` lines 200–202,
    220–228):
    `scigFluxMatrix`, `scigFluxRHS`, `scig_dq_flux_hasDerivAt_of_abc`.
  * Electromagnetic torque (`\label{torque equation}`, `main.tex` lines 206–208) and rotor swing
    equation (`\label{swing equation}`, `main.tex` lines 203–205) together with fault torque
    imbalance acceleration (`main.tex` line 98):
    `scigElectromagneticTorque`, `scigSwingRHS`, `IsScigTrajectory`,
    `hasDerivAt_scigMagneticEnergy`, `scig_rotor_speed_lt_of_torque_imbalance`.
* Section III, rated SCIG parameters (`\label{tab:rated}`, `main.tex` lines 165–172):
  `table1ScigParameters`, `isPhysical_table1ScigParameters`, `posDef_table1_resistance`,
  `posDef_table1_inductance`.

## Formalization Notes

* **Section IV-B, unnumbered display for $F$ (`arXiv:2407.03429v1`, `main.tex` lines 221–226)**:
  In the $4 \times 4$ flux-coupling matrix $F$, rows 3 and 4 place the slip-frequency block
  $(\omega - \omega_r) J$ in columns 1–2 (multiplying stator flux $\psi_{ds}, \psi_{qs}$) rather
  than columns 3–4 (multiplying rotor flux $\psi_{dr}, \psi_{qr}$). Applying the rotating-frame
  Park differentiation identity at slip angle $\theta_s - \theta_r$ yields the block-diagonal
  skew-symmetric matrix $\mathrm{diag}(\omega J, (\omega - \omega_r) J)$ formalized in
  `scigFluxMatrix` and derived from three-phase Faraday laws in `scig_dq_flux_hasDerivAt_of_abc`.
  The verbatim display (`scigFluxMatrixPrinted`) agrees with `scigFluxMatrix` if and only if
  $\omega = \omega_r$ (`scigFluxMatrixPrinted_eq_scigFluxMatrix_iff`), and
  `erratum_scigFluxRHSPrinted_counterexample` constructs an explicit smooth balanced three-phase
  sinusoidal operating point on `table1ScigParameters` with $\omega > 0$, $\omega_r > 0$, and
  $\omega \neq \omega_r$ where the verbatim right-hand side disagrees with the time derivative of
  $\mathbf{\Phi}$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_03429

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ ⟨_ | _ | _ | i, hi⟩
    · exact h0
    · exact h1
    · exact h2
    · omega

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ ⟨_ | _ | _ | _ | i, hi⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · omega

/-! ### 4D stator-rotor $dq$ vector packing and projections -/

/-- Stacks two-axis stator $dq$ coordinates `xs = [x_{ds}, x_{qs}]^\top` and rotor $dq$ coordinates
`xr = [x_{dr}, x_{qr}]^\top` into a four-component vector `[x_{ds}, x_{qs}, x_{dr}, x_{qr}]^\top`.
-/
def dqStack (xs xr : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![xs 0, xs 1, xr 0, xr 1]

lemma dqStack_def (xs xr : Fin 2 → ℝ) : dqStack xs xr = ![xs 0, xs 1, xr 0, xr 1] := by
  rfl

/-- Extracts the two-axis stator $dq$ subvector `[x_0, x_1]^\top` from `x : Fin 4 → ℝ`. -/
def statorDQ (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![x 0, x 1]

lemma statorDQ_def (x : Fin 4 → ℝ) : statorDQ x = ![x 0, x 1] := by
  rfl

/-- Extracts the two-axis rotor $dq$ subvector `[x_2, x_3]^\top` from `x : Fin 4 → ℝ`. -/
def rotorDQ (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![x 2, x 3]

lemma rotorDQ_def (x : Fin 4 → ℝ) : rotorDQ x = ![x 2, x 3] := by
  rfl

/-- Four-component synchronous voltage vector $\mathbf{v} = [v_{ds}, v_{qs}, 0, 0]^\top$ of a
squirrel-cage induction generator with shorted rotor bars ($v_{dr} = v_{qr} = 0$). -/
def shortedRotorVoltage (v_dqs : Fin 2 → ℝ) : Fin 4 → ℝ :=
  dqStack v_dqs 0

lemma shortedRotorVoltage_def (v_dqs : Fin 2 → ℝ) :
    shortedRotorVoltage v_dqs = dqStack v_dqs 0 := by
  rfl

@[simp, grind =]
lemma dqStack_zero (xs xr : Fin 2 → ℝ) : dqStack xs xr 0 = xs 0 := by
  rfl

@[simp, grind =]
lemma dqStack_one (xs xr : Fin 2 → ℝ) : dqStack xs xr 1 = xs 1 := by
  rfl

@[simp, grind =]
lemma dqStack_two (xs xr : Fin 2 → ℝ) : dqStack xs xr 2 = xr 0 := by
  rfl

@[simp, grind =]
lemma dqStack_three (xs xr : Fin 2 → ℝ) : dqStack xs xr 3 = xr 1 := by
  rfl

@[simp, grind =]
lemma statorDQ_zero (x : Fin 4 → ℝ) : statorDQ x 0 = x 0 := by
  rfl

@[simp, grind =]
lemma statorDQ_one (x : Fin 4 → ℝ) : statorDQ x 1 = x 1 := by
  rfl

@[simp, grind =]
lemma rotorDQ_zero (x : Fin 4 → ℝ) : rotorDQ x 0 = x 2 := by
  rfl

@[simp, grind =]
lemma rotorDQ_one (x : Fin 4 → ℝ) : rotorDQ x 1 = x 3 := by
  rfl

@[simp, grind =]
lemma statorDQ_dqStack (xs xr : Fin 2 → ℝ) : statorDQ (dqStack xs xr) = xs := by
  rw [funext_iff, Fin.forall_fin_two]
  exact ⟨rfl, rfl⟩

@[simp, grind =]
lemma rotorDQ_dqStack (xs xr : Fin 2 → ℝ) : rotorDQ (dqStack xs xr) = xr := by
  rw [funext_iff, Fin.forall_fin_two]
  exact ⟨rfl, rfl⟩

@[simp, grind =]
lemma dqStack_statorDQ_rotorDQ (x : Fin 4 → ℝ) : dqStack (statorDQ x) (rotorDQ x) = x := by
  rw [funext_iff, forall_fin_four]
  exact ⟨rfl, rfl, rfl, rfl⟩

@[simp, grind =]
lemma statorDQ_shortedRotorVoltage (v_dqs : Fin 2 → ℝ) :
    statorDQ (shortedRotorVoltage v_dqs) = v_dqs := by
  simp [shortedRotorVoltage]

@[simp, grind =]
lemma rotorDQ_shortedRotorVoltage (v_dqs : Fin 2 → ℝ) :
    rotorDQ (shortedRotorVoltage v_dqs) = 0 := by
  simp [shortedRotorVoltage]

@[simp, grind =]
lemma shortedRotorVoltage_zero_idx (v_dqs : Fin 2 → ℝ) :
    shortedRotorVoltage v_dqs 0 = v_dqs 0 := by
  rfl

@[simp, grind =]
lemma shortedRotorVoltage_one_idx (v_dqs : Fin 2 → ℝ) :
    shortedRotorVoltage v_dqs 1 = v_dqs 1 := by
  rfl

@[simp, grind =]
lemma shortedRotorVoltage_two_idx (v_dqs : Fin 2 → ℝ) :
    shortedRotorVoltage v_dqs 2 = 0 := by
  rfl

@[simp, grind =]
lemma shortedRotorVoltage_three_idx (v_dqs : Fin 2 → ℝ) :
    shortedRotorVoltage v_dqs 3 = 0 := by
  rfl

/-- Orthogonal decomposition of the four-dimensional Euclidean dot product across the stator and
rotor $dq$ subspaces. -/
lemma dotProduct_dqStack (xs xr ys yr : Fin 2 → ℝ) :
    dotProduct (dqStack xs xr) (dqStack ys yr) = dotProduct xs ys + dotProduct xr yr := by
  simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, dqStack_zero, dqStack_one,
    dqStack_two, dqStack_three]
  ring

/-- Inner product with a shorted-rotor voltage vector depends only on the stator $dq$ components. -/
lemma dotProduct_shortedRotorVoltage_right (x : Fin 4 → ℝ) (v_dqs : Fin 2 → ℝ) :
    dotProduct x (shortedRotorVoltage v_dqs) = dotProduct (statorDQ x) v_dqs := by
  rw [← dqStack_statorDQ_rotorDQ x, shortedRotorVoltage_def, dotProduct_dqStack, statorDQ_dqStack]
  simp

/-! ### Physical SCIG parameters and rated instantiation -/

/-- Electrical and mechanical parameters of a three-phase squirrel-cage induction generator (SCIG)
in synchronous $dq$ coordinates. -/
@[ext]
structure ScigParameters where
  /-- Stator per-phase winding resistance $r_s$ (in $\Omega$). -/
  rs : ℝ
  /-- Rotor per-phase winding resistance $r_r$ referred to the stator (in $\Omega$). -/
  rr : ℝ
  /-- Stator per-phase self-inductance $l_s$ (in $\mathrm{H}$). -/
  ls : ℝ
  /-- Rotor per-phase self-inductance $l_r$ referred to the stator (in $\mathrm{H}$). -/
  lr : ℝ
  /-- Stator-rotor magnetizing mutual inductance $l_m$ (in $\mathrm{H}$). -/
  lm : ℝ
  /-- Number of magnetic poles $p$ of the induction machine. -/
  poles : ℝ
  /-- Combined rotor mechanical moment of inertia $J$ (in $\mathrm{kg\,m^2}$ or per-unit inertia
  constant). -/
  inertia : ℝ

/-- Physical admissibility conditions on SCIG machine parameters: strictly positive resistances,
self-inductances, single-axis inductance determinant $l_s l_r - l_m^2 > 0$, pole count, and rotor
inertia. -/
def ScigParameters.IsPhysical (P : ScigParameters) : Prop :=
  0 < P.rs ∧ 0 < P.rr ∧ 0 < P.ls ∧ 0 < P.lr ∧ 0 < P.ls * P.lr - P.lm ^ 2 ∧
    0 < P.poles ∧ 0 < P.inertia

lemma ScigParameters.isPhysical_def (P : ScigParameters) :
    P.IsPhysical ↔
      0 < P.rs ∧ 0 < P.rr ∧ 0 < P.ls ∧ 0 < P.lr ∧ 0 < P.ls * P.lr - P.lm ^ 2 ∧
        0 < P.poles ∧ 0 < P.inertia := by
  rfl

@[simp, grind =]
lemma ScigParameters.isPhysical_iff (P : ScigParameters) :
    P.IsPhysical ↔
      0 < P.rs ∧ 0 < P.rr ∧ 0 < P.ls ∧ 0 < P.lr ∧ 0 < P.ls * P.lr - P.lm ^ 2 ∧
        0 < P.poles ∧ 0 < P.inertia := by
  rfl

lemma ScigParameters.IsPhysical.rs_pos {P : ScigParameters} (h : P.IsPhysical) : 0 < P.rs :=
  h.1

lemma ScigParameters.IsPhysical.rr_pos {P : ScigParameters} (h : P.IsPhysical) : 0 < P.rr :=
  h.2.1

lemma ScigParameters.IsPhysical.ls_pos {P : ScigParameters} (h : P.IsPhysical) : 0 < P.ls :=
  h.2.2.1

lemma ScigParameters.IsPhysical.lr_pos {P : ScigParameters} (h : P.IsPhysical) : 0 < P.lr :=
  h.2.2.2.1

lemma ScigParameters.IsPhysical.det_pos {P : ScigParameters} (h : P.IsPhysical) :
    0 < P.ls * P.lr - P.lm ^ 2 :=
  h.2.2.2.2.1

lemma ScigParameters.IsPhysical.poles_pos {P : ScigParameters} (h : P.IsPhysical) :
    0 < P.poles :=
  h.2.2.2.2.2.1

lemma ScigParameters.IsPhysical.inertia_pos {P : ScigParameters} (h : P.IsPhysical) :
    0 < P.inertia :=
  h.2.2.2.2.2.2

/-- Concrete SCIG parameter set populated from the rated $1.5\,\mathrm{MW}$, $500\,\mathrm{V}$,
$50\,\mathrm{Hz}$ four-pole wind-turbine induction generator benchmark. -/
noncomputable def table1ScigParameters : ScigParameters where
  rs := ratedStatorResistance
  rr := ratedRotorResistance
  ls := ratedStatorInductance
  lr := ratedRotorInductance
  lm := ratedMutualInductance
  poles := 4
  inertia := ratedInertiaConst

@[simp, grind =]
lemma table1ScigParameters_rs : table1ScigParameters.rs = ratedStatorResistance := by rfl

@[simp, grind =]
lemma table1ScigParameters_rr : table1ScigParameters.rr = ratedRotorResistance := by rfl

@[simp, grind =]
lemma table1ScigParameters_ls : table1ScigParameters.ls = ratedStatorInductance := by rfl

@[simp, grind =]
lemma table1ScigParameters_lr : table1ScigParameters.lr = ratedRotorInductance := by rfl

@[simp, grind =]
lemma table1ScigParameters_lm : table1ScigParameters.lm = ratedMutualInductance := by rfl

@[simp, grind =]
lemma table1ScigParameters_poles : table1ScigParameters.poles = 4 := by rfl

@[simp, grind =]
lemma table1ScigParameters_inertia : table1ScigParameters.inertia = ratedInertiaConst := by rfl

/-- The rated benchmark SCIG parameter set satisfies all physical positivity and magnetic-leakage
determinant conditions. -/
theorem isPhysical_table1ScigParameters : table1ScigParameters.IsPhysical := by
  rw [ScigParameters.isPhysical_iff]
  refine ⟨ratedStatorResistance_pos, ratedRotorResistance_pos, ratedStatorInductance_pos,
    ratedRotorInductance_pos, ratedInductance_det_pos, by norm_num, ratedInertiaConst_pos⟩

/-- Witness that the subtype of physically admissible SCIG parameter sets is inhabited. -/
theorem nonempty_physical_scigParameters : Nonempty {P : ScigParameters // P.IsPhysical} :=
  ⟨⟨table1ScigParameters, isPhysical_table1ScigParameters⟩⟩

/-! ### Resistance matrix $N$, inductance matrix $L$, inverse $L^{-1}$, and positive definiteness -/

/-- Diagonal $4 \times 4$ stator-rotor resistance matrix $N = \mathrm{diag}(r_s, r_s, r_r, r_r)$. -/
def scigResistanceMatrix (rs rr : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![rs, rs, rr, rr]

lemma scigResistanceMatrix_def (rs rr : ℝ) :
    scigResistanceMatrix rs rr = Matrix.diagonal ![rs, rs, rr, rr] := by
  rfl

/-- Action of `scigResistanceMatrix` on a stacked stator-rotor $dq$ current vector. -/
lemma scigResistanceMatrix_mulVec_dqStack (rs rr : ℝ) (is ir : Fin 2 → ℝ) :
    (scigResistanceMatrix rs rr).mulVec (dqStack is ir) = dqStack (rs • is) (rr • ir) := by
  rw [funext_iff, forall_fin_four]
  simp [scigResistanceMatrix, Matrix.mulVec_diagonal]

/-- `scigResistanceMatrix` is symmetric for all `rs` and `rr`. -/
theorem isSymm_scigResistanceMatrix (rs rr : ℝ) : (scigResistanceMatrix rs rr).IsSymm := by
  rw [scigResistanceMatrix_def]
  exact Matrix.isSymm_diagonal _

/-- Determinant of the $4 \times 4$ SCIG resistance matrix: $\det N = r_s^2 r_r^2$. -/
theorem det_scigResistanceMatrix (rs rr : ℝ) :
    (scigResistanceMatrix rs rr).det = rs ^ 2 * rr ^ 2 := by
  rw [scigResistanceMatrix_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Ohmic copper-loss quadratic form $\mathbf{i}^\top N \mathbf{i} = r_s \|\mathbf{i}_{dqs}\|_2^2 +
r_r \|\mathbf{i}_{dqr}\|_2^2$. -/
theorem dotProduct_scigResistanceMatrix_mulVec (rs rr : ℝ) (i : Fin 4 → ℝ) :
    dotProduct i ((scigResistanceMatrix rs rr).mulVec i) =
      rs * dotProduct (statorDQ i) (statorDQ i) + rr * dotProduct (rotorDQ i) (rotorDQ i) := by
  simp only [scigResistanceMatrix, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    statorDQ_zero, statorDQ_one, rotorDQ_zero, rotorDQ_one]
  ring

/-- For strictly positive stator and rotor resistances, `scigResistanceMatrix rs rr` is positive
definite. -/
theorem posDef_scigResistanceMatrix {rs rr : ℝ} (hrs : 0 < rs) (hrr : 0 < rr) :
    (scigResistanceMatrix rs rr).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_scigResistanceMatrix rs rr)) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_scigResistanceMatrix_mulVec]
  simp only [dotProduct, Fin.sum_univ_two, statorDQ_zero, statorDQ_one, rotorDQ_zero, rotorDQ_one]
  have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h3 : x 3 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    apply hx
    rw [funext_iff, forall_fin_four]
    exact ⟨h0, h1, h2, h3⟩
  rcases lt_or_ge 0 (x 0 ^ 2 + x 1 ^ 2) with hs | hs
  · have hr : 0 ≤ rr * (x 2 * x 2 + x 3 * x 3) := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    have hs' : 0 < rs * (x 0 * x 0 + x 1 * x 1) := by
      have : 0 < x 0 * x 0 + x 1 * x 1 := by linarith
      exact mul_pos hrs this
    linarith
  · have hr_pos : 0 < x 2 * x 2 + x 3 * x 3 := by linarith
    have hs' : 0 ≤ rs * (x 0 * x 0 + x 1 * x 1) := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hr' : 0 < rr * (x 2 * x 2 + x 3 * x 3) := mul_pos hrr hr_pos
    linarith

/-- Symmetric $4 \times 4$ SCIG inductance matrix coupling direct-axis and quadrature-axis stator
and rotor currents to magnetic flux linkages. -/
def scigInductanceMatrix (ls lr lm : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![ls, 0, lm, 0],
      ![0, ls, 0, lm],
      ![lm, 0, lr, 0],
      ![0, lm, 0, lr]]

lemma scigInductanceMatrix_def (ls lr lm : ℝ) :
    scigInductanceMatrix ls lr lm =
      Matrix.of
        ![![ls, 0, lm, 0],
          ![0, ls, 0, lm],
          ![lm, 0, lr, 0],
          ![0, lm, 0, lr]] := by
  rfl

/-- Linear flux-current map $\mathbf{\Phi} = L \mathbf{i}$ sending the $dq$ current vector `i` to
the stacked stator-rotor $dq$ flux-linkage vector. -/
def scigFluxLinkage (ls lr lm : ℝ) (i : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (scigInductanceMatrix ls lr lm).mulVec i

lemma scigFluxLinkage_def (ls lr lm : ℝ) (i : Fin 4 → ℝ) :
    scigFluxLinkage ls lr lm i = (scigInductanceMatrix ls lr lm).mulVec i := by
  rfl

/-- `scigInductanceMatrix` is symmetric for all `ls`, `lr`, and `lm`. -/
theorem isSymm_scigInductanceMatrix (ls lr lm : ℝ) : (scigInductanceMatrix ls lr lm).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.ext_iff, forall_fin_four]
  simp [forall_fin_four, scigInductanceMatrix]

/-- Explicit stator-rotor $dq$ block form of the flux-linkage map:
$\mathbf{\psi}_{dqs} = l_s \mathbf{i}_{dqs} + l_m \mathbf{i}_{dqr}$ and
$\mathbf{\psi}_{dqr} = l_m \mathbf{i}_{dqs} + l_r \mathbf{i}_{dqr}$. -/
theorem scigFluxLinkage_dqStack (ls lr lm : ℝ) (is ir : Fin 2 → ℝ) :
    scigFluxLinkage ls lr lm (dqStack is ir) =
      dqStack (ls • is + lm • ir) (lm • is + lr • ir) := by
  rw [funext_iff, forall_fin_four]
  simp only [scigFluxLinkage, scigInductanceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    dqStack_zero, dqStack_one, dqStack_two, dqStack_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Determinant of the $4 \times 4$ SCIG inductance matrix:
$\det L = (l_s l_r - l_m^2)^2$. -/
theorem det_scigInductanceMatrix (ls lr lm : ℝ) :
    (scigInductanceMatrix ls lr lm).det = (ls * lr - lm ^ 2) ^ 2 := by
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hp0 : (-1 : ℝ) ^ (0 : Fin 4).val = 1 := by norm_num
  have hp2 : (-1 : ℝ) ^ (2 : Fin 4).val = 1 := by norm_num
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [scigInductanceMatrix, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, h00, h01, h02, h20, h21, h22, hp0, hp2,
    zero_mul, mul_zero, add_zero]
  ring

/-- The $4 \times 4$ SCIG inductance matrix is invertible if and only if $l_s l_r - l_m^2 \neq 0$.
-/
theorem isUnit_scigInductanceMatrix_iff (ls lr lm : ℝ) :
    IsUnit (scigInductanceMatrix ls lr lm) ↔ ls * lr - lm ^ 2 ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_scigInductanceMatrix, isUnit_iff_ne_zero, ne_eq,
    sq_eq_zero_iff]

/-- Closed-form inverse matrix $L^{-1} = (l_s l_r - l_m^2)^{-1} L(l_r, l_s, -l_m)$ of the $4 \times
4$ SCIG inductance matrix when $l_s l_r - l_m^2 \neq 0$. -/
noncomputable def scigInductanceInvMatrix (ls lr lm : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (ls * lr - lm ^ 2)⁻¹ • scigInductanceMatrix lr ls (-lm)

lemma scigInductanceInvMatrix_def (ls lr lm : ℝ) :
    scigInductanceInvMatrix ls lr lm = (ls * lr - lm ^ 2)⁻¹ • scigInductanceMatrix lr ls (-lm) := by
  rfl

private lemma scigInductanceMatrix_mul_adjugate_block (ls lr lm : ℝ) :
    scigInductanceMatrix ls lr lm * scigInductanceMatrix lr ls (-lm) =
      (ls * lr - lm ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [← Matrix.ext_iff, forall_fin_four]
  simp only [forall_fin_four, Matrix.mul_apply, Fin.sum_univ_four, scigInductanceMatrix,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  refine ⟨⟨by ring, trivial, by ring, trivial⟩,
    ⟨trivial, by ring, trivial, by ring⟩,
    ⟨by ring, trivial, by ring, trivial⟩,
    ⟨trivial, by ring, trivial, by ring⟩⟩

/-- Right-inverse identity $L L^{-1} = I_4$ for `scigInductanceInvMatrix` when
$l_s l_r - l_m^2 \neq 0$. -/
theorem scigInductanceMatrix_mul_inv {ls lr lm : ℝ} (hd : ls * lr - lm ^ 2 ≠ 0) :
    scigInductanceMatrix ls lr lm * scigInductanceInvMatrix ls lr lm = 1 := by
  rw [scigInductanceInvMatrix_def, Matrix.mul_smul, scigInductanceMatrix_mul_adjugate_block,
    smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Left-inverse identity $L^{-1} L = I_4$ for `scigInductanceInvMatrix` when
$l_s l_r - l_m^2 \neq 0$. -/
theorem scigInductanceInvMatrix_mul {ls lr lm : ℝ} (hd : ls * lr - lm ^ 2 ≠ 0) :
    scigInductanceInvMatrix ls lr lm * scigInductanceMatrix ls lr lm = 1 :=
  mul_eq_one_comm.mp (scigInductanceMatrix_mul_inv hd)

/-- Recovering the current vector $\mathbf{i} = L^{-1} \mathbf{\Phi}$ from its flux linkage when
$l_s l_r - l_m^2 \neq 0$. -/
theorem scigInductanceInvMatrix_mulVec_fluxLinkage {ls lr lm : ℝ} (hd : ls * lr - lm ^ 2 ≠ 0)
    (i : Fin 4 → ℝ) :
    (scigInductanceInvMatrix ls lr lm).mulVec (scigFluxLinkage ls lr lm i) = i := by
  rw [scigFluxLinkage_def, Matrix.mulVec_mulVec, scigInductanceInvMatrix_mul hd, Matrix.one_mulVec]

/-- Completion-of-squares identity for the SCIG inductance quadratic form:
$l_s (\mathbf{i}^\top L \mathbf{i}) = (l_s i_{ds} + l_m i_{dr})^2 + (l_s l_r - l_m^2) i_{dr}^2 +
(l_s i_{qs} + l_m i_{qr})^2 + (l_s l_r - l_m^2) i_{qr}^2$. -/
theorem mul_dotProduct_scigInductanceMatrix_mulVec (ls lr lm : ℝ) (i : Fin 4 → ℝ) :
    ls * dotProduct i ((scigInductanceMatrix ls lr lm).mulVec i) =
      (ls * i 0 + lm * i 2) ^ 2 + (ls * lr - lm ^ 2) * i 2 ^ 2 +
        (ls * i 1 + lm * i 3) ^ 2 + (ls * lr - lm ^ 2) * i 3 ^ 2 := by
  simp only [scigInductanceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Positive definiteness of the $4 \times 4$ SCIG inductance matrix under Sylvester's physical
magnetic-leakage criteria $l_s > 0$ and $l_s l_r - l_m^2 > 0$. -/
theorem posDef_scigInductanceMatrix {ls lr lm : ℝ} (hls : 0 < ls) (hdet : 0 < ls * lr - lm ^ 2) :
    (scigInductanceMatrix ls lr lm).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_scigInductanceMatrix ls lr lm)) fun x hx ↦ ?_
  rw [star_trivial]
  have hquad := mul_dotProduct_scigInductanceMatrix_mulVec ls lr lm x
  have hpos : 0 < ls * dotProduct x ((scigInductanceMatrix ls lr lm).mulVec x) := by
    rw [hquad]
    have h02 : 0 ≤ (ls * x 0 + lm * x 2) ^ 2 := sq_nonneg _
    have h13 : 0 ≤ (ls * x 1 + lm * x 3) ^ 2 := sq_nonneg _
    have hd2 : 0 ≤ (ls * lr - lm ^ 2) * x 2 ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
    have hd3 : 0 ≤ (ls * lr - lm ^ 2) * x 3 ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
    by_contra hle
    push Not at hle
    have hz2 : (ls * lr - lm ^ 2) * x 2 ^ 2 = 0 := by linarith
    have hz3 : (ls * lr - lm ^ 2) * x 3 ^ 2 = 0 := by linarith
    have hz02 : (ls * x 0 + lm * x 2) ^ 2 = 0 := by linarith
    have hz13 : (ls * x 1 + lm * x 3) ^ 2 = 0 := by linarith
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hdet.ne')
    have hx3 : x 3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hdet.ne')
    have hx0 : x 0 = 0 := by
      have hlin : ls * x 0 + lm * x 2 = 0 := sq_eq_zero_iff.mp hz02
      rw [hx2, mul_zero, add_zero] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left hls.ne'
    have hx1 : x 1 = 0 := by
      have hlin : ls * x 1 + lm * x 3 = 0 := sq_eq_zero_iff.mp hz13
      rw [hx3, mul_zero, add_zero] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left hls.ne'
    apply hx
    rw [funext_iff, forall_fin_four]
    exact ⟨hx0, hx1, hx2, hx3⟩
  exact pos_of_mul_pos_right hpos hls.le

/-- Positive definiteness of the resistance matrix at the rated benchmark SCIG parameters. -/
theorem posDef_table1_resistance :
    (scigResistanceMatrix table1ScigParameters.rs table1ScigParameters.rr).PosDef :=
  posDef_scigResistanceMatrix isPhysical_table1ScigParameters.rs_pos
    isPhysical_table1ScigParameters.rr_pos

/-- Positive definiteness of the inductance matrix at the rated benchmark SCIG parameters. -/
theorem posDef_table1_inductance :
    (scigInductanceMatrix table1ScigParameters.ls table1ScigParameters.lr
      table1ScigParameters.lm).PosDef :=
  posDef_scigInductanceMatrix isPhysical_table1ScigParameters.ls_pos
    isPhysical_table1ScigParameters.det_pos

/-! ### Flux-coupling matrix $F$, Park derivation, and Erratum 1 counterexample -/

/-- Block-diagonal skew-symmetric $4 \times 4$ synchronous flux-coupling matrix
$F(\omega, \omega_r) = \mathrm{diag}(\omega J, (\omega - \omega_r) J)$ rotating stator $dq$ flux at
synchronous speed $\omega$ and rotor $dq$ flux at slip speed $\omega - \omega_r$. -/
def scigFluxMatrix (ω ωr : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, ω, 0, 0],
      ![-ω, 0, 0, 0],
      ![0, 0, 0, ω - ωr],
      ![0, 0, -(ω - ωr), 0]]

lemma scigFluxMatrix_def (ω ωr : ℝ) :
    scigFluxMatrix ω ωr =
      Matrix.of
        ![![0, ω, 0, 0],
          ![-ω, 0, 0, 0],
          ![0, 0, 0, ω - ωr],
          ![0, 0, -(ω - ωr), 0]] := by
  rfl

/-- `scigFluxMatrix ω ωr` is skew-symmetric: $F^\top = -F$. -/
theorem transpose_scigFluxMatrix (ω ωr : ℝ) :
    (scigFluxMatrix ω ωr).transpose = -scigFluxMatrix ω ωr := by
  rw [← Matrix.ext_iff, forall_fin_four]
  simp only [forall_fin_four, scigFluxMatrix, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_zero, neg_neg]
  exact ⟨⟨trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial⟩⟩

/-- Block action of `scigFluxMatrix ω ωr` on a stacked stator-rotor flux vector in terms of the
$2 \times 2$ rotation generator `skewJ`. -/
theorem scigFluxMatrix_mulVec_dqStack (ω ωr : ℝ) (ψs ψr : Fin 2 → ℝ) :
    (scigFluxMatrix ω ωr).mulVec (dqStack ψs ψr) =
      dqStack (ω • skewJ.mulVec ψs) ((ω - ωr) • skewJ.mulVec ψr) := by
  rw [funext_iff, forall_fin_four]
  simp only [dqStack_zero, dqStack_one, dqStack_two, dqStack_three, Pi.smul_apply, smul_eq_mul,
    skewJ_mulVec_zero, skewJ_mulVec_one]
  simp only [scigFluxMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dqStack_zero, dqStack_one,
    dqStack_two, dqStack_three]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Verbatim $4 \times 4$ matrix printed in the source display, where the slip-frequency block
$(\omega - \omega_r) J$ in rows 3 and 4 is placed in columns 1–2 rather than columns 3–4. -/
def scigFluxMatrixPrinted (ω ωr : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, ω, 0, 0],
      ![-ω, 0, 0, 0],
      ![0, ω - ωr, 0, 0],
      ![-(ω - ωr), 0, 0, 0]]

lemma scigFluxMatrixPrinted_def (ω ωr : ℝ) :
    scigFluxMatrixPrinted ω ωr =
      Matrix.of
        ![![0, ω, 0, 0],
          ![-ω, 0, 0, 0],
          ![0, ω - ωr, 0, 0],
          ![-(ω - ωr), 0, 0, 0]] := by
  rfl

/-- The verbatim printed matrix `scigFluxMatrixPrinted ω ωr` coincides with the block-diagonal
matrix `scigFluxMatrix ω ωr` if and only if the slip $\omega - \omega_r$ vanishes ($\omega =
\omega_r$). -/
theorem scigFluxMatrixPrinted_eq_scigFluxMatrix_iff (ω ωr : ℝ) :
    scigFluxMatrixPrinted ω ωr = scigFluxMatrix ω ωr ↔ ω = ωr := by
  constructor
  · intro h
    have h21 := congr_arg (fun M ↦ M 2 1) h
    simp only [scigFluxMatrixPrinted, scigFluxMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h21
    exact sub_eq_zero.mp h21
  · rintro rfl
    rw [← Matrix.ext_iff, forall_fin_four]
    simp [scigFluxMatrixPrinted, scigFluxMatrix]

/-- Whenever $\omega \neq \omega_r$ (nonzero slip), `scigFluxMatrixPrinted ω ωr` fails to be
skew-symmetric. -/
theorem not_skewSymm_scigFluxMatrixPrinted {ω ωr : ℝ} (h : ω ≠ ωr) :
    (scigFluxMatrixPrinted ω ωr).transpose ≠ -scigFluxMatrixPrinted ω ωr := by
  intro hskew
  have h12 := congr_arg (fun M ↦ M 1 2) hskew
  simp only [scigFluxMatrixPrinted, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_zero] at h12
  exact h (sub_eq_zero.mp h12)

/-- Right-hand side $F(\omega, \omega_r) \mathbf{\Phi} - N \mathbf{i} + \mathbf{v}$ of the SCIG
synchronous $dq$ flux differential equation using the block-diagonal matrix `scigFluxMatrix`. -/
def scigFluxRHS (P : ScigParameters) (ω ωr : ℝ) (Φ i : Fin 4 → ℝ) (v_dqs : Fin 2 → ℝ) :
    Fin 4 → ℝ :=
  (scigFluxMatrix ω ωr).mulVec Φ - (scigResistanceMatrix P.rs P.rr).mulVec i +
    shortedRotorVoltage v_dqs

lemma scigFluxRHS_def (P : ScigParameters) (ω ωr : ℝ) (Φ i : Fin 4 → ℝ) (v_dqs : Fin 2 → ℝ) :
    scigFluxRHS P ω ωr Φ i v_dqs =
      (scigFluxMatrix ω ωr).mulVec Φ - (scigResistanceMatrix P.rs P.rr).mulVec i +
        shortedRotorVoltage v_dqs := by
  rfl

/-- Verbatim right-hand side of the SCIG flux equation evaluated with `scigFluxMatrixPrinted`. -/
def scigFluxRHSPrinted (P : ScigParameters) (ω ωr : ℝ) (Φ i : Fin 4 → ℝ) (v_dqs : Fin 2 → ℝ) :
    Fin 4 → ℝ :=
  (scigFluxMatrixPrinted ω ωr).mulVec Φ - (scigResistanceMatrix P.rs P.rr).mulVec i +
    shortedRotorVoltage v_dqs

lemma scigFluxRHSPrinted_def (P : ScigParameters) (ω ωr : ℝ) (Φ i : Fin 4 → ℝ)
    (v_dqs : Fin 2 → ℝ) :
    scigFluxRHSPrinted P ω ωr Φ i v_dqs =
      (scigFluxMatrixPrinted ω ωr).mulVec Φ - (scigResistanceMatrix P.rs P.rr).mulVec i +
        shortedRotorVoltage v_dqs := by
  rfl

/-- Exact Park coordinate derivation of the four-dimensional SCIG synchronous $dq$ flux ODE from
three-phase Faraday laws: if $\dot{\theta}_s(t) = \omega(t)$, $\dot{\theta}_r(t) = \omega_r(t)$,
stator three-phase flux satisfies $\dot{\psi}_{s,abc}(t) = -r_s i_{s,abc}(t) + v_{s,abc}(t)$, and
shorted-rotor three-phase flux satisfies $\dot{\psi}_{r,abc}(t) = -r_r i_{r,abc}(t)$, then the
stacked synchronous $dq$ flux $\mathbf{\Phi}(s) = [P(\theta_s(s)) \psi_{s,abc}(s),\,
P(\theta_s(s) - \theta_r(s)) \psi_{r,abc}(s)]^\top$ satisfies
$\dot{\mathbf{\Phi}}(t) = F(\omega(t), \omega_r(t)) \mathbf{\Phi}(t) - N \mathbf{i}_{dq}(t) +
\mathbf{v}(t)$. -/
theorem scig_dq_flux_hasDerivAt_of_abc (P : ScigParameters)
    {θs θr ω ωr : ℝ → ℝ} {ψs_abc ψr_abc is_abc ir_abc vs_abc : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθs : HasDerivAt θs (ω t) t) (hθr : HasDerivAt θr (ωr t) t)
    (hψs : ∀ j : Fin 3,
      HasDerivAt (fun s ↦ ψs_abc s j) (-P.rs * is_abc t j + vs_abc t j) t)
    (hψr : ∀ j : Fin 3,
      HasDerivAt (fun s ↦ ψr_abc s j) (-P.rr * ir_abc t j) t)
    (k : Fin 4) :
    let Φ := fun s ↦ dqStack ((parkDQProj (θs s)).mulVec (ψs_abc s))
      ((parkDQProj (θs s - θr s)).mulVec (ψr_abc s))
    let i_dq := dqStack ((parkDQProj (θs t)).mulVec (is_abc t))
      ((parkDQProj (θs t - θr t)).mulVec (ir_abc t))
    let v_dqs := (parkDQProj (θs t)).mulVec (vs_abc t)
    HasDerivAt (fun s ↦ Φ s k) (scigFluxRHS P (ω t) (ωr t) (Φ t) i_dq v_dqs k) t := by
  dsimp only
  have hθslip : HasDerivAt (fun s ↦ θs s - θr s) ((fun s ↦ ω s - ωr s) t) t := hθs.sub hθr
  have hs_lin : (parkDQProj (θs t)).mulVec (fun j ↦ -P.rs * is_abc t j + vs_abc t j) =
      -(P.rs • (parkDQProj (θs t)).mulVec (is_abc t)) + (parkDQProj (θs t)).mulVec (vs_abc t) := by
    have hvec : (fun j ↦ -P.rs * is_abc t j + vs_abc t j) =
        -(P.rs • is_abc t) + vs_abc t := by
      ext j
      simp [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
  have hr_lin : (parkDQProj (θs t - θr t)).mulVec (fun j ↦ -P.rr * ir_abc t j) =
      -(P.rr • (parkDQProj (θs t - θr t)).mulVec (ir_abc t)) := by
    have hvec : (fun j ↦ -P.rr * ir_abc t j) = -(P.rr • ir_abc t) := by
      ext j
      simp [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    rw [hvec, Matrix.mulVec_neg, Matrix.mulVec_smul]
  have hrhs :
      scigFluxRHS P (ω t) (ωr t)
        (dqStack ((parkDQProj (θs t)).mulVec (ψs_abc t))
          ((parkDQProj (θs t - θr t)).mulVec (ψr_abc t)))
        (dqStack ((parkDQProj (θs t)).mulVec (is_abc t))
          ((parkDQProj (θs t - θr t)).mulVec (ir_abc t)))
        ((parkDQProj (θs t)).mulVec (vs_abc t)) =
      dqStack
        (ω t • skewJ.mulVec ((parkDQProj (θs t)).mulVec (ψs_abc t)) +
          (parkDQProj (θs t)).mulVec (fun j ↦ -P.rs * is_abc t j + vs_abc t j))
        ((ω t - ωr t) • skewJ.mulVec ((parkDQProj (θs t - θr t)).mulVec (ψr_abc t)) +
          (parkDQProj (θs t - θr t)).mulVec (fun j ↦ -P.rr * ir_abc t j)) := by
    rw [scigFluxRHS_def, scigFluxMatrix_mulVec_dqStack, scigResistanceMatrix_mulVec_dqStack,
      shortedRotorVoltage_def, hs_lin, hr_lin]
    rw [funext_iff, forall_fin_four]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, dqStack_zero, dqStack_one, dqStack_two,
      dqStack_three, Pi.zero_apply]
    refine ⟨by ring, by ring, by ring, by ring⟩
  rw [hrhs]
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · exact hasDerivAt_parkDQProj_mulVec hθs hψs 0
  · exact hasDerivAt_parkDQProj_mulVec hθs hψs 1
  · exact hasDerivAt_parkDQProj_mulVec (θ := fun s ↦ θs s - θr s) (ω := fun s ↦ ω s - ωr s)
      hθslip hψr 0
  · exact hasDerivAt_parkDQProj_mulVec (θ := fun s ↦ θs s - θr s) (ω := fun s ↦ ω s - ωr s)
      hθslip hψr 1
  · omega

private lemma isBalancedThreePhase_parkDQProj_transpose_mulVec (θ : ℝ) (y : Fin 2 → ℝ) :
    IsBalancedThreePhase ((parkDQProj θ).transpose.mulVec y) := by
  have heq : (parkDQProj θ).transpose.mulVec y = parkInverseTransform θ ![y 0, y 1, 0] := by
    rw [parkInverseTransform_def]
    ext j
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [heq, isBalancedThreePhase_parkInverseTransform_iff]
  rfl

private lemma hasDerivAt_parkDQProj_transpose_mulVec {θ : ℝ → ℝ} {Ω t : ℝ}
    (hθ : HasDerivAt θ Ω t) (y : Fin 2 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s ↦ ((parkDQProj (θ s)).transpose.mulVec y) j)
      (((parkDQProj (θ t)).transpose.mulVec (-(Ω • skewJ.mulVec y))) j) t := by
  have hfun : (fun s ↦ ((parkDQProj (θ s)).transpose.mulVec y) j) =
      fun s ↦ parkMatrix (θ s) 0 j * y 0 + parkMatrix (θ s) 1 j * y 1 := by
    ext s
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hfun]
  have hd : (j = 0 ∨ j = 1 ∨ j = 2) := by
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  rcases hd with rfl | rfl | rfl
  · simp only [parkMatrix_zero_zero, parkMatrix_one_zero]
    have h0 :=
      (((Real.hasDerivAt_sin (θ t)).comp t hθ).const_mul (Real.sqrt (2 / 3))).mul_const (y 0)
    have h1 :=
      (((Real.hasDerivAt_cos (θ t)).comp t hθ).const_mul (Real.sqrt (2 / 3))).mul_const (y 1)
    refine (h0.add h1).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, parkDQProj_apply, Fin.castSucc_zero, Fin.castSucc_one,
      parkMatrix_zero_zero, parkMatrix_one_zero, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      skewJ_mulVec_zero, skewJ_mulVec_one]
    ring
  · simp only [parkMatrix_zero_one, parkMatrix_one_one]
    have h0 := (((Real.hasDerivAt_sin (θ t - 2 * Real.pi / 3)).comp t
      (hθ.sub_const (2 * Real.pi / 3))).const_mul (Real.sqrt (2 / 3))).mul_const (y 0)
    have h1 := (((Real.hasDerivAt_cos (θ t - 2 * Real.pi / 3)).comp t
      (hθ.sub_const (2 * Real.pi / 3))).const_mul (Real.sqrt (2 / 3))).mul_const (y 1)
    refine (h0.add h1).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, parkDQProj_apply, Fin.castSucc_zero, Fin.castSucc_one,
      parkMatrix_zero_one, parkMatrix_one_one, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      skewJ_mulVec_zero, skewJ_mulVec_one]
    ring
  · simp only [parkMatrix_zero_two, parkMatrix_one_two]
    have h0 := (((Real.hasDerivAt_sin (θ t + 2 * Real.pi / 3)).comp t
      (hθ.add_const (2 * Real.pi / 3))).const_mul (Real.sqrt (2 / 3))).mul_const (y 0)
    have h1 := (((Real.hasDerivAt_cos (θ t + 2 * Real.pi / 3)).comp t
      (hθ.add_const (2 * Real.pi / 3))).const_mul (Real.sqrt (2 / 3))).mul_const (y 1)
    refine (h0.add h1).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, parkDQProj_apply, Fin.castSucc_zero, Fin.castSucc_one,
      parkMatrix_zero_two, parkMatrix_one_two, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      skewJ_mulVec_zero, skewJ_mulVec_one]
    ring

/-- Concrete non-degenerate counterexample on the rated SCIG parameters (`table1ScigParameters`) at
rated positive grid angular frequency $\omega > 0$ and positive slip-shifted rotor angular frequency
$\omega_r = 0.98\,\omega > 0$ ($\omega \neq \omega_r$): there exist smooth balanced three-phase
stator and shorted-rotor trajectories satisfying Faraday's laws in $abc$ coordinates and the linear
flux-current law $\mathbf{\Phi}(t) = L \mathbf{i}(t)$ for all $t \in \mathbb{R}$, whose
Park-transformed $dq$ trajectory satisfies $\dot{\mathbf{\Phi}} = F \mathbf{\Phi} - N \mathbf{i} +
\mathbf{v}$ with `scigFluxMatrix` everywhere, yet disagrees with the verbatim right-hand side
`scigFluxRHSPrinted` at $t = 0$. -/
theorem erratum_scigFluxRHSPrinted_counterexample :
    ∃ (ω ωr : ℝ) (θs θr : ℝ → ℝ) (ψs_abc ψr_abc is_abc ir_abc vs_abc : ℝ → Fin 3 → ℝ),
      0 < ω ∧ 0 < ωr ∧ ω ≠ ωr ∧
      (∀ t, HasDerivAt θs ω t ∧ HasDerivAt θr ωr t) ∧
      (∀ t, IsBalancedThreePhase (ψs_abc t) ∧ IsBalancedThreePhase (ψr_abc t) ∧
        IsBalancedThreePhase (is_abc t) ∧ IsBalancedThreePhase (ir_abc t) ∧
        IsBalancedThreePhase (vs_abc t)) ∧
      (∀ t, ∀ j : Fin 3,
        HasDerivAt (fun s ↦ ψs_abc s j)
          (-table1ScigParameters.rs * is_abc t j + vs_abc t j) t) ∧
      (∀ t, ∀ j : Fin 3,
        HasDerivAt (fun s ↦ ψr_abc s j) (-table1ScigParameters.rr * ir_abc t j) t) ∧
      (let Φ := fun s ↦ dqStack ((parkDQProj (θs s)).mulVec (ψs_abc s))
          ((parkDQProj (θs s - θr s)).mulVec (ψr_abc s))
        let i_dq := fun s ↦ dqStack ((parkDQProj (θs s)).mulVec (is_abc s))
          ((parkDQProj (θs s - θr s)).mulVec (ir_abc s))
        let v_dqs := fun s ↦ (parkDQProj (θs s)).mulVec (vs_abc s)
        (∀ t, Φ t = scigFluxLinkage table1ScigParameters.ls table1ScigParameters.lr
          table1ScigParameters.lm (i_dq t)) ∧
        (∀ t, ∀ k : Fin 4, HasDerivAt (fun s ↦ Φ s k)
          (scigFluxRHS table1ScigParameters ω ωr (Φ t) (i_dq t) (v_dqs t) k) t) ∧
        (∃ k : Fin 4, ¬ HasDerivAt (fun s ↦ Φ s k)
          (scigFluxRHSPrinted table1ScigParameters ω ωr (Φ 0) (i_dq 0) (v_dqs 0) k) 0)) := by
  let P := table1ScigParameters
  have hP : P.IsPhysical := isPhysical_table1ScigParameters
  let ω : ℝ := ratedGridAngularFreq
  let ωr : ℝ := (98 / 100) * ratedGridAngularFreq
  have hω : 0 < ω := ratedGridAngularFreq_pos
  have hωr : 0 < ωr := mul_pos (by norm_num) hω
  have hslip_pos : 0 < ω - ωr := by
    change 0 < ratedGridAngularFreq - (98 / 100) * ratedGridAngularFreq
    linarith
  have hω_ne : ω ≠ ωr := sub_ne_zero.mp hslip_pos.ne'
  let θs : ℝ → ℝ := fun t ↦ ω * t
  let θr : ℝ → ℝ := fun t ↦ ωr * t
  have hθs : ∀ t, HasDerivAt θs ω t := fun t ↦ by
    simpa [θs] using (hasDerivAt_id t).const_mul ω
  have hθr : ∀ t, HasDerivAt θr ωr t := fun t ↦ by
    simpa [θr] using (hasDerivAt_id t).const_mul ωr
  let ir0 : Fin 2 → ℝ := ![P.lm * (ω - ωr), 0]
  let is0 : Fin 2 → ℝ := ![-(P.lr * (ω - ωr)), P.rr]
  let ψs0 : Fin 2 → ℝ := P.ls • is0 + P.lm • ir0
  let ψr0 : Fin 2 → ℝ := P.lm • is0 + P.lr • ir0
  let vs0 : Fin 2 → ℝ := -(ω • skewJ.mulVec ψs0) + P.rs • is0
  let ψs_abc : ℝ → Fin 3 → ℝ := fun t ↦ (parkDQProj (θs t)).transpose.mulVec ψs0
  let ψr_abc : ℝ → Fin 3 → ℝ := fun t ↦ (parkDQProj (θs t - θr t)).transpose.mulVec ψr0
  let is_abc : ℝ → Fin 3 → ℝ := fun t ↦ (parkDQProj (θs t)).transpose.mulVec is0
  let ir_abc : ℝ → Fin 3 → ℝ := fun t ↦ (parkDQProj (θs t - θr t)).transpose.mulVec ir0
  let vs_abc : ℝ → Fin 3 → ℝ := fun t ↦ (parkDQProj (θs t)).transpose.mulVec vs0
  have hproj_s : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      (parkDQProj (θs t)).mulVec ((parkDQProj (θs t)).transpose.mulVec y) = y := fun y t ↦ by
    rw [Matrix.mulVec_mulVec, parkDQProj_mul_transpose, Matrix.one_mulVec]
  have hproj_r : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      (parkDQProj (θs t - θr t)).mulVec ((parkDQProj (θs t - θr t)).transpose.mulVec y) = y :=
    fun y t ↦ by
      rw [Matrix.mulVec_mulVec, parkDQProj_mul_transpose, Matrix.one_mulVec]
  have hrot_eq : -((ω - ωr) • skewJ.mulVec ψr0) = -(P.rr • ir0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [ψr0, is0, ir0, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      skewJ_mulVec_zero, skewJ_mulVec_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by ring, by ring⟩
  have hstat_eq : -(ω • skewJ.mulVec ψs0) = -(P.rs • is0) + vs0 := by
    ext idx
    simp [vs0]
  have hfaraday_s : ∀ t, ∀ j : Fin 3,
      HasDerivAt (fun s ↦ ψs_abc s j) (-P.rs * is_abc t j + vs_abc t j) t := by
    intro t j
    refine (hasDerivAt_parkDQProj_transpose_mulVec (hθs t) ψs0 j).congr_deriv ?_
    rw [hstat_eq, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
    simp [is_abc, vs_abc, neg_mul]
  have hfaraday_r : ∀ t, ∀ j : Fin 3,
      HasDerivAt (fun s ↦ ψr_abc s j) (-P.rr * ir_abc t j) t := by
    intro t j
    have hθslip : HasDerivAt (fun s ↦ θs s - θr s) (ω - ωr) t := (hθs t).sub (hθr t)
    refine (hasDerivAt_parkDQProj_transpose_mulVec hθslip ψr0 j).congr_deriv ?_
    rw [hrot_eq, Matrix.mulVec_neg, Matrix.mulVec_smul]
    simp [ir_abc, neg_mul]
  refine ⟨ω, ωr, θs, θr, ψs_abc, ψr_abc, is_abc, ir_abc, vs_abc,
    hω, hωr, hω_ne, fun t ↦ ⟨hθs t, hθr t⟩, ?_, hfaraday_s, hfaraday_r, ?_⟩
  · intro t
    exact ⟨isBalancedThreePhase_parkDQProj_transpose_mulVec _ _,
      isBalancedThreePhase_parkDQProj_transpose_mulVec _ _,
      isBalancedThreePhase_parkDQProj_transpose_mulVec _ _,
      isBalancedThreePhase_parkDQProj_transpose_mulVec _ _,
      isBalancedThreePhase_parkDQProj_transpose_mulVec _ _⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rw [hproj_s ψs0 t, hproj_r ψr0 t, hproj_s is0 t, hproj_r ir0 t, scigFluxLinkage_dqStack]
    · intro t k
      exact scig_dq_flux_hasDerivAt_of_abc P (ω := fun _ ↦ ω) (ωr := fun _ ↦ ωr)
        (hθs t) (hθr t) (hfaraday_s t) (hfaraday_r t) k
    · refine ⟨3, ?_⟩
      have hconst : (fun s ↦ dqStack ((parkDQProj (θs s)).mulVec (ψs_abc s))
          ((parkDQProj (θs s - θr s)).mulVec (ψr_abc s)) 3) = fun _ ↦ ψr0 1 := by
        ext s
        rw [hproj_s ψs0 s, hproj_r ψr0 s, dqStack_three]
      have hderiv0 : HasDerivAt (fun s ↦ dqStack ((parkDQProj (θs s)).mulVec (ψs_abc s))
          ((parkDQProj (θs s - θr s)).mulVec (ψr_abc s)) 3) 0 0 := by
        rw [hconst]
        exact hasDerivAt_const 0 (ψr0 1)
      intro hbad
      have heq0 : scigFluxRHSPrinted P ω ωr
          (dqStack ((parkDQProj (θs 0)).mulVec (ψs_abc 0))
            ((parkDQProj (θs 0 - θr 0)).mulVec (ψr_abc 0)))
          (dqStack ((parkDQProj (θs 0)).mulVec (is_abc 0))
            ((parkDQProj (θs 0 - θr 0)).mulVec (ir_abc 0)))
          ((parkDQProj (θs 0)).mulVec (vs_abc 0)) 3 = 0 :=
        hbad.unique hderiv0
      rw [hproj_s ψs0 0, hproj_r ψr0 0, hproj_s is0 0, hproj_r ir0 0, hproj_s vs0 0] at heq0
      have hval : scigFluxRHSPrinted P ω ωr (dqStack ψs0 ψr0) (dqStack is0 ir0) vs0 3 =
          (ω - ωr) ^ 2 * (P.ls * P.lr - P.lm ^ 2) := by
        simp only [scigFluxRHSPrinted, scigFluxMatrixPrinted, scigResistanceMatrix,
          shortedRotorVoltage, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
          Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue, ↓reduceIte, Fin.reduceEq, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
          dqStack_zero, dqStack_one, dqStack_two, dqStack_three, ψs0, is0, ir0, Pi.smul_apply,
          smul_eq_mul]
        ring
      have hpos : 0 < (ω - ωr) ^ 2 * (P.ls * P.lr - P.lm ^ 2) :=
        mul_pos (sq_pos_of_pos hslip_pos) hP.det_pos
      linarith

/-! ### Electromagnetic torque, swing equation, magnetic power balance, and fault acceleration -/

/-- Electromagnetic air-gap torque $T_e = \frac{3 p}{4} l_m (\mathbf{i}_{dqs}^\top J
\mathbf{i}_{dqr})$ developed by a squirrel-cage induction machine with pole count `poles` and
magnetizing inductance `lm`. -/
noncomputable def scigElectromagneticTorque (poles lm : ℝ) (i_dqs i_dqr : Fin 2 → ℝ) : ℝ :=
  (3 * poles / 4) * lm * dotProduct i_dqs (skewJ.mulVec i_dqr)

lemma scigElectromagneticTorque_def (poles lm : ℝ) (i_dqs i_dqr : Fin 2 → ℝ) :
    scigElectromagneticTorque poles lm i_dqs i_dqr =
      (3 * poles / 4) * lm * dotProduct i_dqs (skewJ.mulVec i_dqr) := by
  rfl

/-- Explicit coordinate expansion $T_e = \frac{3 p}{4} l_m (i_{ds} i_{qr} - i_{qs} i_{dr})$ of the
SCIG electromagnetic torque. -/
theorem scigElectromagneticTorque_eq (poles lm : ℝ) (i_dqs i_dqr : Fin 2 → ℝ) :
    scigElectromagneticTorque poles lm i_dqs i_dqr =
      (3 * poles / 4) * lm * (i_dqs 0 * i_dqr 1 - i_dqs 1 * i_dqr 0) := by
  rw [scigElectromagneticTorque_def]
  simp only [dotProduct, Fin.sum_univ_two, skewJ_mulVec_zero, skewJ_mulVec_one]
  ring

/-- Right-hand side $\frac{p}{J} (T_e - T_m)$ of the SCIG rotor swing differential equation. -/
noncomputable def scigSwingRHS (poles inertia Te Tm : ℝ) : ℝ :=
  (poles / inertia) * (Te - Tm)

lemma scigSwingRHS_def (poles inertia Te Tm : ℝ) :
    scigSwingRHS poles inertia Te Tm = (poles / inertia) * (Te - Tm) := by
  rfl

/-- Stored magnetic field co-energy $W_{\mathrm{mag}}(\mathbf{i}) = \frac{1}{2} \mathbf{i}^\top L
\mathbf{i}$ in the coupled stator and rotor windings of the SCIG. -/
noncomputable def scigMagneticEnergy (P : ScigParameters) (i : Fin 4 → ℝ) : ℝ :=
  (1 / 2) * dotProduct i (scigFluxLinkage P.ls P.lr P.lm i)

lemma scigMagneticEnergy_def (P : ScigParameters) (i : Fin 4 → ℝ) :
    scigMagneticEnergy P i = (1 / 2) * dotProduct i (scigFluxLinkage P.ls P.lr P.lm i) := by
  rfl

@[simp, grind =]
lemma scigMagneticEnergy_zero (P : ScigParameters) : scigMagneticEnergy P 0 = 0 := by
  simp [scigMagneticEnergy, scigFluxLinkage]

/-- Under physical SCIG parameters, the stored magnetic energy is strictly positive for every
nonzero stator-rotor current vector `i ≠ 0`. -/
theorem scigMagneticEnergy_pos_of_ne_zero {P : ScigParameters} (hP : P.IsPhysical)
    {i : Fin 4 → ℝ} (hi : i ≠ 0) :
    0 < scigMagneticEnergy P i := by
  rw [scigMagneticEnergy_def, scigFluxLinkage_def]
  have hpd := (posDef_scigInductanceMatrix hP.ls_pos hP.det_pos).dotProduct_mulVec_pos hi
  rw [star_trivial] at hpd
  linarith

/-- Coupled electromechanical SCIG trajectory predicate in synchronous $dq$ coordinates: at every
instant `t`, the current trajectory `i` is differentiable with derivative `di` satisfying
$L \dot{\mathbf{i}}(t) = F(\omega(t), \omega_r(t)) (L \mathbf{i}(t)) - N \mathbf{i}(t) +
\mathbf{v}(t)$, and the rotor electrical angular speed `ωr` satisfies the swing equation
$\dot{\omega}_r(t) = \frac{p}{J} (T_e(t) - T_m(t))$. -/
def IsScigTrajectory (P : ScigParameters) (ω ωr Tm : ℝ → ℝ) (i : ℝ → Fin 4 → ℝ)
    (v_dqs : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ,
    (∃ di : Fin 4 → ℝ,
      (∀ k : Fin 4, HasDerivAt (fun s ↦ i s k) (di k) t) ∧
      (scigInductanceMatrix P.ls P.lr P.lm).mulVec di =
        scigFluxRHS P (ω t) (ωr t) (scigFluxLinkage P.ls P.lr P.lm (i t)) (i t) (v_dqs t)) ∧
    HasDerivAt ωr
      (scigSwingRHS P.poles P.inertia
        (scigElectromagneticTorque P.poles P.lm (statorDQ (i t)) (rotorDQ (i t))) (Tm t)) t

@[simp, grind =]
lemma isScigTrajectory_iff {P : ScigParameters} {ω ωr Tm : ℝ → ℝ} {i : ℝ → Fin 4 → ℝ}
    {v_dqs : ℝ → Fin 2 → ℝ} :
    IsScigTrajectory P ω ωr Tm i v_dqs ↔
      ∀ t : ℝ,
        (∃ di : Fin 4 → ℝ,
          (∀ k : Fin 4, HasDerivAt (fun s ↦ i s k) (di k) t) ∧
          (scigInductanceMatrix P.ls P.lr P.lm).mulVec di =
            scigFluxRHS P (ω t) (ωr t) (scigFluxLinkage P.ls P.lr P.lm (i t)) (i t) (v_dqs t)) ∧
        HasDerivAt ωr
          (scigSwingRHS P.poles P.inertia
            (scigElectromagneticTorque P.poles P.lm (statorDQ (i t)) (rotorDQ (i t)))
            (Tm t)) t := by
  rfl

private lemma hasDerivAt_dotProduct_symm_mulVec {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm)
    {i : ℝ → Fin 4 → ℝ} {di : Fin 4 → ℝ} {t : ℝ}
    (hi : ∀ k : Fin 4, HasDerivAt (fun s ↦ i s k) (di k) t) :
    HasDerivAt (fun s ↦ (1 / 2) * dotProduct (i s) (M.mulVec (i s)))
      (dotProduct (i t) (M.mulVec di)) t := by
  have hlin : ∀ k : Fin 4,
      HasDerivAt (fun s ↦ (M.mulVec (i s)) k) ((M.mulVec di) k) t := fun k ↦ by
    have hfun : (fun s ↦ (M.mulVec (i s)) k) =
        fun s ↦ ((M k 0 * i s 0 + M k 1 * i s 1) + M k 2 * i s 2) + M k 3 * i s 3 := by
      ext s
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hfun]
    refine (((((hi 0).const_mul (M k 0)).add ((hi 1).const_mul (M k 1))).add
      ((hi 2).const_mul (M k 2))).add ((hi 3).const_mul (M k 3))).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hprod : ∀ k : Fin 4,
      HasDerivAt (fun s ↦ i s k * (M.mulVec (i s)) k)
        (di k * (M.mulVec (i t)) k + i t k * (M.mulVec di) k) t :=
    fun k ↦ (hi k).mul (hlin k)
  have hsum := (((hprod 0).add (hprod 1)).add (hprod 2)).add (hprod 3)
  have hfun2 : (fun s ↦ (1 / 2) * dotProduct (i s) (M.mulVec (i s))) =
      fun s ↦ (1 / 2) * (((i s 0 * (M.mulVec (i s)) 0 + i s 1 * (M.mulVec (i s)) 1) +
        i s 2 * (M.mulVec (i s)) 2) + i s 3 * (M.mulVec (i s)) 3) := by
    ext s
    simp [dotProduct, Fin.sum_univ_four]
  rw [hfun2]
  refine (hsum.const_mul (1 / 2)).congr_deriv ?_
  have hsymm_dot : dotProduct di (M.mulVec (i t)) = dotProduct (i t) (M.mulVec di) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  have hsplit : ((di 0 * (M.mulVec (i t)) 0 + i t 0 * (M.mulVec di) 0) +
      (di 1 * (M.mulVec (i t)) 1 + i t 1 * (M.mulVec di) 1) +
      (di 2 * (M.mulVec (i t)) 2 + i t 2 * (M.mulVec di) 2) +
      (di 3 * (M.mulVec (i t)) 3 + i t 3 * (M.mulVec di) 3)) =
      dotProduct di (M.mulVec (i t)) + dotProduct (i t) (M.mulVec di) := by
    simp only [dotProduct, Fin.sum_univ_four]
    ring
  rw [hsplit, hsymm_dot]
  ring

private lemma dotProduct_scigFluxMatrix_fluxLinkage (P : ScigParameters) (ω ωr : ℝ)
    (i : Fin 4 → ℝ) :
    dotProduct i ((scigFluxMatrix ω ωr).mulVec (scigFluxLinkage P.ls P.lr P.lm i)) =
      ωr * P.lm * dotProduct (statorDQ i) (skewJ.mulVec (rotorDQ i)) := by
  rw [← dqStack_statorDQ_rotorDQ i, statorDQ_dqStack, rotorDQ_dqStack,
    scigFluxLinkage_dqStack, scigFluxMatrix_mulVec_dqStack, dotProduct_dqStack]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_skewJ_mulVec_self, mul_zero, zero_add, add_zero,
    dotProduct_skewJ_mulVec_comm (rotorDQ i) (statorDQ i)]
  ring

/-- Frame-invariant magnetic power balance along any SCIG trajectory (`P.poles ≠ 0`): the time
derivative of stored magnetic energy equals electrical input power $\mathbf{i}_{dqs}^\top
\mathbf{v}_{dqs}$ minus stator-rotor Ohmic copper losses $\mathbf{i}^\top N \mathbf{i}$ plus the
air-gap electromechanical conversion term $\frac{4}{3 p} \omega_r T_e$, with synchronous reference
frequency $\omega(t)$ canceling identically. -/
theorem hasDerivAt_scigMagneticEnergy {P : ScigParameters} {ω ωr Tm : ℝ → ℝ}
    {i : ℝ → Fin 4 → ℝ} {v_dqs : ℝ → Fin 2 → ℝ}
    (htraj : IsScigTrajectory P ω ωr Tm i v_dqs) (hp : P.poles ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ scigMagneticEnergy P (i s))
      (dotProduct (statorDQ (i t)) (v_dqs t) -
        dotProduct (i t) ((scigResistanceMatrix P.rs P.rr).mulVec (i t)) +
        (4 / (3 * P.poles)) * ωr t *
          scigElectromagneticTorque P.poles P.lm (statorDQ (i t)) (rotorDQ (i t))) t := by
  obtain ⟨⟨di, hdi, hode⟩, _⟩ := htraj t
  have hbase := hasDerivAt_dotProduct_symm_mulVec
    (isSymm_scigInductanceMatrix P.ls P.lr P.lm) hdi
  have hfun : (fun s ↦ scigMagneticEnergy P (i s)) =
      fun s ↦ (1 / 2) * dotProduct (i s) ((scigInductanceMatrix P.ls P.lr P.lm).mulVec (i s)) :=
    rfl
  rw [hfun]
  refine hbase.congr_deriv ?_
  rw [hode, scigFluxRHS_def, dotProduct_add, dotProduct_sub,
    dotProduct_scigFluxMatrix_fluxLinkage, dotProduct_shortedRotorVoltage_right,
    scigElectromagneticTorque_def]
  have hp3 : 3 * P.poles ≠ 0 := mul_ne_zero (by norm_num) hp
  field_simp [hp3]
  ring

/-- Zero-input, zero-mechanical-power magnetic energy dissipation: when stator terminals are
shorted (`v_dqs t = 0`) and either `ωr t = 0` or `scigElectromagneticTorque ... = 0`, stored
magnetic energy decays at rate $-\mathbf{i}(t)^\top N \mathbf{i}(t)$. -/
theorem hasDerivAt_scigMagneticEnergy_zero_input {P : ScigParameters} {ω ωr Tm : ℝ → ℝ}
    {i : ℝ → Fin 4 → ℝ} {v_dqs : ℝ → Fin 2 → ℝ}
    (htraj : IsScigTrajectory P ω ωr Tm i v_dqs) (hp : P.poles ≠ 0) {t : ℝ}
    (hv : v_dqs t = 0)
    (hmech : ωr t = 0 ∨
      scigElectromagneticTorque P.poles P.lm (statorDQ (i t)) (rotorDQ (i t)) = 0) :
    HasDerivAt (fun s ↦ scigMagneticEnergy P (i s))
      (-dotProduct (i t) ((scigResistanceMatrix P.rs P.rr).mulVec (i t))) t := by
  refine (hasDerivAt_scigMagneticEnergy htraj hp t).congr_deriv ?_
  rcases hmech with hω0 | hT0
  · simp [hv, hω0]
  · simp [hv, hT0]

/-- Strict Ohmic decay of magnetic energy for nonzero current under shorted stator terminals and
vanishing air-gap mechanical power on physical SCIG parameters. -/
theorem scigMagneticEnergy_deriv_neg_of_zero_input {P : ScigParameters} (hP : P.IsPhysical)
    {ω ωr Tm : ℝ → ℝ} {i : ℝ → Fin 4 → ℝ} {v_dqs : ℝ → Fin 2 → ℝ}
    (htraj : IsScigTrajectory P ω ωr Tm i v_dqs) {t : ℝ}
    (hv : v_dqs t = 0)
    (hmech : ωr t = 0 ∨
      scigElectromagneticTorque P.poles P.lm (statorDQ (i t)) (rotorDQ (i t)) = 0)
    (hi : i t ≠ 0) :
    HasDerivAt (fun s ↦ scigMagneticEnergy P (i s))
      (-dotProduct (i t) ((scigResistanceMatrix P.rs P.rr).mulVec (i t))) t ∧
      -dotProduct (i t) ((scigResistanceMatrix P.rs P.rr).mulVec (i t)) < 0 := by
  refine ⟨hasDerivAt_scigMagneticEnergy_zero_input htraj hP.poles_pos.ne' hv hmech, ?_⟩
  have hpos := (posDef_scigResistanceMatrix hP.rs_pos hP.rr_pos).dotProduct_mulVec_pos hi
  rw [star_trivial] at hpos
  linarith

/-- Strict rotor angular acceleration over a fault interval $[t_0, t_1]$ under positive torque
imbalance $T_m(t) < T_e(t)$ on $(t_0, t_1)$ via Lagrange's mean value theorem. -/
theorem scig_rotor_speed_lt_of_torque_imbalance {poles inertia t0 t1 : ℝ} {ωr Te Tm : ℝ → ℝ}
    (ht : t0 < t1) (hp : 0 < poles) (hJ : 0 < inertia)
    (hcont : ContinuousOn ωr (Set.Icc t0 t1))
    (hswing : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt ωr (scigSwingRHS poles inertia (Te t) (Tm t)) t)
    (himbal : ∀ t ∈ Set.Ioo t0 t1, Tm t < Te t) :
    ωr t0 < ωr t1 := by
  have hmono : StrictMonoOn ωr (Set.Icc t0 t1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t0 t1) hcont fun t ht_int ↦ ?_
    rw [interior_Icc] at ht_int
    rw [(hswing t ht_int).deriv, scigSwingRHS_def]
    exact mul_pos (div_pos hp hJ) (sub_pos.mpr (himbal t ht_int))
  exact hmono (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht

/-- Strict rotor angular deceleration (or speed increase in generator sign convention where
$T_e(t) < T_m(t)$) over a fault interval $[t_0, t_1]$ when $T_e(t) < T_m(t)$ on $(t_0, t_1)$. -/
theorem scig_rotor_speed_gt_of_torque_imbalance {poles inertia t0 t1 : ℝ} {ωr Te Tm : ℝ → ℝ}
    (ht : t0 < t1) (hp : 0 < poles) (hJ : 0 < inertia)
    (hcont : ContinuousOn ωr (Set.Icc t0 t1))
    (hswing : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt ωr (scigSwingRHS poles inertia (Te t) (Tm t)) t)
    (himbal : ∀ t ∈ Set.Ioo t0 t1, Te t < Tm t) :
    ωr t1 < ωr t0 := by
  have hanti : StrictAntiOn ωr (Set.Icc t0 t1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t0 t1) hcont fun t ht_int ↦ ?_
    rw [interior_Icc] at ht_int
    rw [(hswing t ht_int).deriv, scigSwingRHS_def]
    exact mul_neg_of_pos_of_neg (div_pos hp hJ) (sub_neg.mpr (himbal t ht_int))
  exact hanti (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht

end Papers.arxiv_2407_03429

end
