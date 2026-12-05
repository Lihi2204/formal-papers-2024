module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakir Showkat Sofi, Mosaib Ul Munieeb,
   Fazil Bashir, Munieeb Ul Hassan, Shahkar Ahmad Nahvi, "Some contributions to Lagrangian
   modelling of Power Converters", arXiv:2406.09826 (v1), https://arxiv.org/abs/2406.09826, DOI:
   https://doi.org/10.1016/j.fraope.2024.100125. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09826.SimpleDiode

/-!
# Incorporation of Constraints in the Euler-Lagrange Formulation

Formalizes Section 3 of `arXiv:2406.09826v1` (*Some contributions to Lagrangian modelling of
Power Converters* by M. U. Munieeb, S. S. Sofi, F. Bashir, M. U. Hassan, and S. A. Nahvi) under
standard Lean axioms:

1. **Case 1 (Dimension reduction under $m$ constraints among $n$ generalized coordinates,
   lines 249–251)**: Choosing $N = n - m$ independent generalized coordinates via a linear
   parameterization $z = P q$ spanning the kernel of $A^T$ ($A^T P = 0$) automatically satisfies
   $A^T \dot{z} = 0$, eliminates $P^T(A \lambda) = 0$, and reduces the constrained Euler-Lagrange
   system (Eqs. 2–3) to the unconstrained Euler-Lagrange equation (Eq. 1) on the pulled-back
   Lagrangian, dissipation, and forcing (`constrainedEulerLagrange_reduce_coords`).
2. **Case 2 (Dissipative branch constraints via the Rayleigh dissipation function,
   lines 252–253)**: Expressing the diode-circuit resistor current $i_R = u \dot{q}_L - \dot{q}_C$
   directly in $\mathcal{D}(\dot{q}, u)$ satisfies KCL automatically with $A = 0$.
3. **Case 3 (Voltage-source branch constraints via electric field energy — Figure 3 two-source
   RLC circuit, Eqs. 24–26, lines 279–285)**: Verification of KCL at both nodes, unconstrained
   Euler-Lagrange derivation from Eqs. (24)–(26), equivalence between embedding the source work
   in $\mathcal{V}(q)$ and supplying an external forcing vector $\mathcal{F}$ on the purely
   capacitive potential $\mathcal{V}_0(q) = \frac{q_C^2}{2C}$, and smooth trajectory non-vacuity.
4. **Case 4 (Conservative dynamic branch constraints — Figure 4 two-inductor LC circuit,
   Eqs. 27–29, lines 310–319)**: Unconstrained Euler-Lagrange derivation from Eqs. (27)–(29),
   equivalence with the 3-dimensional state-space ODE in terms of `vecDeriv`, automatic derivation
   from $q_{C_1} = q_{L_1} - q_{L_2}$, and smooth trajectory non-vacuity.

## Main declarations

* `Papers.«arxiv-2406.09826».kcl_constraint_of_reduced_coords`: $A^T(P \dot{q}) = 0$ when
  $A^T P = 0$.
* `Papers.«arxiv-2406.09826».multiplier_projection_zero_of_orthog`: $P^T(A \lambda) = 0$ when
  $A^T P = 0$.
* `Papers.«arxiv-2406.09826».constrainedEulerLagrange_reduce_coords`: Variational reduction from
  `ConstrainedEulerLagrange` to unconstrained `EulerLagrangeEquation` under $z = P q$.
* `Papers.«arxiv-2406.09826».twoSourceRLC_el_iff`: Unconstrained EL equations for Figure 3
  (Eqs. 24–26).
* `Papers.«arxiv-2406.09826».twoSourceRLC_potential_forcing_equiv`: Equivalence between potential
  energy forcing inclusion and external forcing $\mathcal{F}$ for Figure 3.
* `Papers.«arxiv-2406.09826».lcCircuit_el_iff`: Unconstrained EL equations for Figure 4
  (Eqs. 27–29).
* `Papers.«arxiv-2406.09826».lcCircuit_stateSpace_iff`: 3D state-space derivation for Figure 4
  (line 318).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_09826

open Matrix BigOperators

/-! ## Section 3.1: Reduced Coordinates and Variational KCL Elimination (Lines 249–251) -/

/-- Number of independent generalized coordinates $N = n - m$ when $n$ dynamic-element coordinates
are subject to $m$ independent linear constraints (Section 3, line 250). -/
def reducedCoordDim (n m : ℕ) : ℕ := n - m

@[simp]
theorem reducedCoordDim_add (n m : ℕ) (h : m ≤ n) :
    reducedCoordDim n m + m = n :=
  Nat.sub_add_cancel h

/-- Parameterizing $n$ branch currents $\dot{z} = P \dot{q}$ in terms of $N$ independent
generalized current coordinates $\dot{q}$ via a matrix $P$ satisfying $A^T P = 0$ automatically
satisfies the Kirchhoff current law constraint $A^T \dot{z} = 0$ (Section 3, lines 249–250). -/
theorem kcl_constraint_of_reduced_coords {n m N : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin N) ℝ)
    (hAP : transpose A * P = 0) (dq : Fin N → ℝ) :
    mulVec (transpose A) (mulVec P dq) = 0 := by
  rw [mulVec_mulVec, hAP, zero_mulVec]

/-- When the coordinate parameterization $P$ satisfies $A^T P = 0$, projecting the constraint
force $A \lambda$ onto the reduced generalized coordinate space via $P^T$ eliminates the Lagrange
multiplier $\lambda$ identically: $P^T (A \lambda) = 0$ (Section 3, lines 249–251). -/
theorem multiplier_projection_zero_of_orthog {n m N : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin N) ℝ)
    (hAP : transpose A * P = 0) (lam : Fin m → ℝ) :
    mulVec (transpose P) (mulVec A lam) = 0 := by
  have hPA : transpose P * A = 0 := by
    calc transpose P * A
        = transpose (transpose A * P) := by rw [transpose_mul, transpose_transpose]
      _ = transpose (0 : Matrix (Fin m) (Fin N) ℝ) := by rw [hAP]
      _ = 0 := transpose_zero
  rw [mulVec_mulVec, hPA, zero_mulVec]

/-- Full variational coordinate-reduction theorem for Case 1 (Section 3, lines 249–251): if
$A^T P = 0$ and $z(\tau) = P q(\tau)$ satisfies the constrained Euler-Lagrange system (Eqs. 2–3)
for $(\mathcal{L}, \mathcal{D}, \mathcal{F}, A, \lambda)$ at time $t$, then the reduced
coordinates $q$ satisfy the unconstrained Euler-Lagrange equation (Eq. 1) for the pulled-back
Lagrangian $\tilde{\mathcal{L}}(x, \dot{x}) = \mathcal{L}(P x, P \dot{x})$, dissipation
$\tilde{\mathcal{D}}(\dot{x}) = \mathcal{D}(P \dot{x})$, and forcing
$\tilde{\mathcal{F}}(x) = P^T \mathcal{F}(P x)$. -/
theorem constrainedEulerLagrange_reduce_coords {n m N : ℕ}
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → ℝ)
    (F : (Fin n → ℝ) → Fin n → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin N) ℝ) (hAP : transpose A * P = 0)
    (z : Fin n → ℝ → ℝ) (q : Fin N → ℝ → ℝ) (lam : ℝ → Fin m → ℝ) (t : ℝ)
    (hz : ∀ τ, posAt z τ = mulVec P (posAt q τ))
    (hq_diff : ∀ τ j, DifferentiableAt ℝ (q j) τ)
    (hL_vel : ∀ τ, DifferentiableAt ℝ (L (posAt z τ)) (velAt z τ))
    (hL_pos : DifferentiableAt ℝ (fun x => L x (velAt z t)) (posAt z t))
    (hD : DifferentiableAt ℝ D (velAt z t))
    (hmom : ∀ i, DifferentiableAt ℝ (fun τ => partialVel L i (posAt z τ) (velAt z τ)) t)
    (hCEL : ConstrainedEulerLagrange L D F (fun _ => A) z lam t) :
    EulerLagrangeEquation
      (fun x dx => L (mulVec P x) (mulVec P dx))
      (fun dx => D (mulVec P dx))
      (fun x => mulVec (transpose P) (F (mulVec P x))) q t := by
  have hvel : ∀ τ, velAt z τ = mulVec P (velAt q τ) :=
    fun τ => velAt_eq_mulVec P z q τ hz (hq_diff τ)
  intro j
  rw [eulerLagrangeLHS_def, eulerLagrangeRHS_def]
  have h_pvel_eq :
      (fun τ => partialVel (fun x dx => L (mulVec P x) (mulVec P dx))
        j (posAt q τ) (velAt q τ)) =
      fun τ => ∑ i : Fin n, P i j * partialVel L i (posAt z τ) (velAt z τ) := by
    ext τ
    change coordPartial (fun dx => L (mulVec P (posAt q τ)) (mulVec P dx)) j (velAt q τ) = _
    rw [← hz τ]
    have hΦ : DifferentiableAt ℝ (L (posAt z τ)) (mulVec P (velAt q τ)) := by
      rw [← hvel τ]; exact hL_vel τ
    rw [coordPartial_comp_mulVec (L (posAt z τ)) P (velAt q τ) j hΦ, ← hvel τ]
    rfl
  have h_dt :
      deriv (fun τ => partialVel (fun x dx => L (mulVec P x) (mulVec P dx))
        j (posAt q τ) (velAt q τ)) t =
      ∑ i : Fin n, P i j *
        deriv (fun τ => partialVel L i (posAt z τ) (velAt z τ)) t := by
    rw [h_pvel_eq]
    have hd : HasDerivAt
        (fun τ => ∑ i : Fin n, P i j * partialVel L i (posAt z τ) (velAt z τ))
        (∑ i : Fin n, P i j *
          deriv (fun τ => partialVel L i (posAt z τ) (velAt z τ)) t) t := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ)
        (fun i _ => (hmom i).hasDerivAt.const_mul (P i j))
    exact hd.deriv
  have h_ppos :
      partialPos (fun x dx => L (mulVec P x) (mulVec P dx)) j (posAt q t) (velAt q t) =
      ∑ i : Fin n, P i j * partialPos L i (posAt z t) (velAt z t) := by
    change coordPartial (fun x => L (mulVec P x) (mulVec P (velAt q t))) j (posAt q t) = _
    rw [← hvel t]
    have hΦ : DifferentiableAt ℝ (fun x => L x (velAt z t)) (mulVec P (posAt q t)) := by
      rw [← hz t]; exact hL_pos
    rw [coordPartial_comp_mulVec (fun x => L x (velAt z t)) P (posAt q t) j hΦ, ← hz t]
    rfl
  have h_pD :
      coordPartial (fun dx => D (mulVec P dx)) j (velAt q t) =
      ∑ i : Fin n, P i j * coordPartial D i (velAt z t) := by
    have hΦ : DifferentiableAt ℝ D (mulVec P (velAt q t)) := by
      rw [← hvel t]; exact hD
    rw [coordPartial_comp_mulVec D P (velAt q t) j hΦ, ← hvel t]
  have h_lam : ∑ i : Fin n, P i j * mulVec A (lam t) i = 0 := by
    have h0 := congrFun (multiplier_projection_zero_of_orthog A P hAP (lam t)) j
    simpa [mulVec, dotProduct, transpose_apply] using h0
  rw [h_dt, h_ppos, h_pD, ← Finset.sum_sub_distrib]
  have h_lhs :
      (∑ i : Fin n,
        (P i j * deriv (fun τ => partialVel L i (posAt z τ) (velAt z τ)) t -
          P i j * partialPos L i (posAt z t) (velAt z t))) =
      ∑ i : Fin n, P i j *
        (-coordPartial D i (velAt z t) + mulVec A (lam t) i + F (posAt z t) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← eulerLagrangeLHS_def, hCEL.1 i]
  rw [h_lhs]
  have h_split :
      (∑ i : Fin n, P i j *
        (-coordPartial D i (velAt z t) + mulVec A (lam t) i + F (posAt z t) i)) =
      -(∑ i : Fin n, P i j * coordPartial D i (velAt z t)) +
        (∑ i : Fin n, P i j * mulVec A (lam t) i) +
        (∑ i : Fin n, P i j * F (posAt z t) i) := by
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [h_split, h_lam, add_zero, hz t]
  simp [mulVec, dotProduct, transpose_apply]

/-- Universal quantification over $\mathrm{Fin}\, 3$ unfolded into its three coordinates
$0, 1, 2$. -/
theorem forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

/-! ## Section 3.2: Dissipative Branch Constraints (Case 2, Lines 252–253) -/

/-- Branch current $i_R(\dot{q}, u) = u \dot{q}_L - \dot{q}_C$ through the load resistor $R$ in
the simple diode circuit of Section 2 (Section 2, line 171; Section 3, lines 252–253). -/
def diodeResistorCurrent (u : ℝ) (dq : Fin 2 → ℝ) : ℝ :=
  u * dq 0 - dq 1

/-- Expressing the resistor branch current as $i_R = u \dot{q}_L - \dot{q}_C$ satisfies Kirchhoff's
current law $u \dot{q}_L = \dot{q}_C + i_R$ identically and embeds the constraint directly into
the Rayleigh dissipation function $\mathcal{D}(\dot{q}, u)$ so the unconstrained Euler-Lagrange
form ($A = 0$) applies (Section 3, lines 252–253). -/
theorem diode_dissipative_branch_kcl (R_s R u : ℝ) (dq : Fin 2 → ℝ) :
    u * dq 0 = dq 1 + diodeResistorCurrent u dq ∧
    diodeDissipationSwitched R_s R u dq =
      (1 / 2) * ((u * dq 0) ^ 2 * R_s + (diodeResistorCurrent u dq) ^ 2 * R) := by
  rw [diodeDissipationSwitched_def]
  unfold diodeResistorCurrent
  exact ⟨by ring, rfl⟩

/-! ## Section 3.3: Two-Source RLC Circuit with Source Branch Constraints (Fig. 3, Eqs. 24–26) -/

/-- Branch current $i_R(\dot{q}) = \dot{q}_{L_1} - \dot{q}_C$ through the resistor $R$ in the
example circuit of Figure 3 (Section 3, Eq. 26, line 282), with generalized coordinates
$(q_0, q_1, q_2) = (q_{L_1}, q_{L_2}, q_C)$. -/
def twoSourceRLCResistorCurrent (dq : Fin 3 → ℝ) : ℝ :=
  dq 0 - dq 2

/-- Branch current $i_{E_2}(\dot{q}) = \dot{q}_C - \dot{q}_{L_1} + \dot{q}_{L_2}$ through the
second voltage source $E_2$ in Figure 3 (Section 3, Eq. 25, `\label{r2}`, line 281). -/
def twoSourceRLCSourceTwoCurrent (dq : Fin 3 → ℝ) : ℝ :=
  dq 2 - dq 0 + dq 1

/-- The branch current labelling in Figure 3 automatically satisfies Kirchhoff's current law at
both upper nodes: $\dot{q}_{L_1} = \dot{q}_C + i_R(\dot{q})$ and
$i_R(\dot{q}) + i_{E_2}(\dot{q}) = \dot{q}_{L_2}$ (Section 3, lines 279–285). -/
theorem twoSourceRLC_kcl_nodes (dq : Fin 3 → ℝ) :
    dq 0 = dq 2 + twoSourceRLCResistorCurrent dq ∧
    twoSourceRLCResistorCurrent dq + twoSourceRLCSourceTwoCurrent dq = dq 1 := by
  unfold twoSourceRLCResistorCurrent twoSourceRLCSourceTwoCurrent
  constructor <;> ring

/-- Magnetic co-energy
$\mathcal{T}(q, \dot{q}) = \frac{1}{2}(L_1 \dot{q}_{L_1}^2 + L_2 \dot{q}_{L_2}^2)$ for the
two-source RLC circuit of Figure 3 (Section 3, Eq. 24, `\label{r1}`, line 281), with coordinates
$(q_0, q_1, q_2) = (q_{L_1}, q_{L_2}, q_C)$. -/
def twoSourceRLCKinetic (L_1 L_2 : ℝ) (_q dq : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (L_1 * (dq 0) ^ 2 + L_2 * (dq 1) ^ 2)

/-- Electric field energy with embedded voltage-source terms
$\mathcal{V}(q) = \frac{q_C^2}{2C} - E_1 q_{L_1} - E_2(q_C - q_{L_1} + q_{L_2})$ for the
two-source RLC circuit of Figure 3 (Section 3, Eq. 25, `\label{r2}`, line 281). -/
def twoSourceRLCPotential (C E_1 E_2 : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (q 2) ^ 2 / (2 * C) - E_1 * q 0 - E_2 * (q 2 - q 0 + q 1)

/-- Rayleigh dissipation function
$\mathcal{D}(\dot{q}) = \frac{1}{2} R (\dot{q}_{L_1} - \dot{q}_C)^2$ for the two-source RLC
circuit of Figure 3 (Section 3, Eq. 26, line 282). -/
def twoSourceRLCDissipation (R : ℝ) (dq : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * R * (dq 0 - dq 2) ^ 2

/-- Lagrangian $\mathcal{L}(q, \dot{q}) = \mathcal{T}(q, \dot{q}) - \mathcal{V}(q)$ for the
two-source RLC circuit of Figure 3 (Section 3, Eqs. 24–25). -/
def twoSourceRLCLagrangian (L_1 L_2 C E_1 E_2 : ℝ) (q dq : Fin 3 → ℝ) : ℝ :=
  lagrangianFromEnergy (twoSourceRLCKinetic L_1 L_2)
    (twoSourceRLCPotential C E_1 E_2) q dq

@[simp]
theorem partialVel_twoSourceRLCLagrangian_zero (L_1 L_2 C E_1 E_2 : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialVel (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) 0 q dq = L_1 * dq 0 := by
  rw [partialVel_of_quadratic _ 0 q dq ((1 / 2) * L_1) 0
    ((1 / 2) * L_2 * (dq 1) ^ 2 - twoSourceRLCPotential C E_1 E_2 q)]
  · ring
  · intro s
    simp [twoSourceRLCLagrangian, twoSourceRLCKinetic, show (1 : Fin 3) ≠ 0 by decide]; ring

@[simp]
theorem partialVel_twoSourceRLCLagrangian_one (L_1 L_2 C E_1 E_2 : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialVel (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) 1 q dq = L_2 * dq 1 := by
  rw [partialVel_of_quadratic _ 1 q dq ((1 / 2) * L_2) 0
    ((1 / 2) * L_1 * (dq 0) ^ 2 - twoSourceRLCPotential C E_1 E_2 q)]
  · ring
  · intro s
    simp [twoSourceRLCLagrangian, twoSourceRLCKinetic, show (0 : Fin 3) ≠ 1 by decide]; ring

@[simp]
theorem partialVel_twoSourceRLCLagrangian_two (L_1 L_2 C E_1 E_2 : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialVel (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) 2 q dq = 0 := by
  rw [partialVel_of_quadratic _ 2 q dq 0 0
    (twoSourceRLCKinetic L_1 L_2 q dq - twoSourceRLCPotential C E_1 E_2 q)]
  · ring
  · intro s
    simp [twoSourceRLCLagrangian, twoSourceRLCKinetic,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

@[simp]
theorem partialPos_twoSourceRLCLagrangian_zero (L_1 L_2 C E_1 E_2 : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialPos (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) 0 q dq = E_1 - E_2 := by
  rw [partialPos_of_quadratic _ 0 q dq 0 (E_1 - E_2)
    (twoSourceRLCKinetic L_1 L_2 q dq - (q 2) ^ 2 / (2 * C) + E_2 * (q 2 + q 1))]
  · ring
  · intro s
    simp [twoSourceRLCLagrangian, twoSourceRLCKinetic, twoSourceRLCPotential,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]; ring

@[simp]
theorem partialPos_twoSourceRLCLagrangian_one (L_1 L_2 C E_1 E_2 : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialPos (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) 1 q dq = E_2 := by
  rw [partialPos_of_quadratic _ 1 q dq 0 E_2
    (twoSourceRLCKinetic L_1 L_2 q dq - (q 2) ^ 2 / (2 * C) +
      E_1 * q 0 + E_2 * (q 2 - q 0))]
  · ring
  · intro s
    simp [twoSourceRLCLagrangian, twoSourceRLCKinetic, twoSourceRLCPotential,
      show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring

@[simp]
theorem partialPos_twoSourceRLCLagrangian_two (L_1 L_2 C E_1 E_2 : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialPos (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) 2 q dq =
      -q 2 / C + E_2 := by
  rw [partialPos_of_quadratic _ 2 q dq (-1 / (2 * C)) E_2
    (twoSourceRLCKinetic L_1 L_2 q dq + E_1 * q 0 + E_2 * (-q 0 + q 1))]
  · ring
  · intro s
    simp [twoSourceRLCLagrangian, twoSourceRLCKinetic, twoSourceRLCPotential,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring

@[simp]
theorem coordPartial_twoSourceRLCDissipation_zero (R : ℝ) (dq : Fin 3 → ℝ) :
    coordPartial (twoSourceRLCDissipation R) 0 dq = R * (dq 0 - dq 2) := by
  rw [coordPartial_of_quadratic _ 0 dq ((1 / 2) * R) (-R * dq 2) ((1 / 2) * R * (dq 2) ^ 2)]
  · ring
  · intro s; simp [twoSourceRLCDissipation, show (2 : Fin 3) ≠ 0 by decide]; ring

@[simp]
theorem coordPartial_twoSourceRLCDissipation_one (R : ℝ) (dq : Fin 3 → ℝ) :
    coordPartial (twoSourceRLCDissipation R) 1 dq = 0 := by
  rw [coordPartial_of_quadratic _ 1 dq 0 0 (twoSourceRLCDissipation R dq)]
  · ring
  · intro s
    simp [twoSourceRLCDissipation, show (0 : Fin 3) ≠ 1 by decide,
      show (2 : Fin 3) ≠ 1 by decide]

@[simp]
theorem coordPartial_twoSourceRLCDissipation_two (R : ℝ) (dq : Fin 3 → ℝ) :
    coordPartial (twoSourceRLCDissipation R) 2 dq = -R * (dq 0 - dq 2) := by
  rw [coordPartial_of_quadratic _ 2 dq ((1 / 2) * R) (-R * dq 0) ((1 / 2) * R * (dq 0) ^ 2)]
  · ring
  · intro s; simp [twoSourceRLCDissipation, show (0 : Fin 3) ≠ 2 by decide]; ring

/-- Applying the unconstrained Euler-Lagrange equation (Eq. 1 with $\mathcal{F} = 0$, since forcing
is included in $\mathcal{V}$) to the two-source RLC circuit of Figure 3 (Eqs. 24–26) yields the
three circuit equations (Section 3, lines 280–285):
$$L_1 \ddot{q}_{L_1} - (E_1 - E_2) = -R(\dot{q}_{L_1} - \dot{q}_C), \qquad
  L_2 \ddot{q}_{L_2} - E_2 = 0, \qquad
  \frac{q_C}{C} - E_2 = R(\dot{q}_{L_1} - \dot{q}_C).$$ -/
theorem twoSourceRLC_el_iff (L_1 L_2 C R E_1 E_2 : ℝ)
    (q : Fin 3 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2)
      (twoSourceRLCDissipation R) (fun _ => 0) q t ↔
      L_1 * accAt q t 0 - (E_1 - E_2) = -R * (velAt q t 0 - velAt q t 2) ∧
      L_2 * accAt q t 1 - E_2 = 0 ∧
      posAt q t 2 / C - E_2 = R * (velAt q t 0 - velAt q t 2) := by
  rw [eulerLagrangeEquation_iff, forall_fin_three]
  have h0 : eulerLagrangeLHS (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) q 0 t =
      L_1 * accAt q t 0 - (E_1 - E_2) := by simp [eulerLagrangeLHS_def]
  have h1 : eulerLagrangeLHS (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) q 1 t =
      L_2 * accAt q t 1 - E_2 := by simp [eulerLagrangeLHS_def]
  have h2 : eulerLagrangeLHS (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2) q 2 t =
      posAt q t 2 / C - E_2 := by simp [eulerLagrangeLHS_def]; ring
  have hr0 : eulerLagrangeRHS (twoSourceRLCDissipation R) (fun _ => 0) q 0 t =
      -R * (velAt q t 0 - velAt q t 2) := by simp [eulerLagrangeRHS_def]
  have hr1 : eulerLagrangeRHS (twoSourceRLCDissipation R) (fun _ => 0) q 1 t = 0 := by
    simp [eulerLagrangeRHS_def]
  have hr2 : eulerLagrangeRHS (twoSourceRLCDissipation R) (fun _ => 0) q 2 t =
      R * (velAt q t 0 - velAt q t 2) := by simp [eulerLagrangeRHS_def]
  rw [h0, h1, h2, hr0, hr1, hr2]

/-- Purely capacitive electric field energy $\mathcal{V}_0(q) = \frac{q_C^2}{2C}$ without
embedded source terms for the Figure 3 circuit. -/
def twoSourceRLCCapacitivePotential (C : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (q 2) ^ 2 / (2 * C)

/-- External generalized forcing vector $\mathcal{F} = [E_1 - E_2, E_2, E_2]^T$ corresponding to
the source terms $-E_1 q_{L_1} - E_2(q_C - q_{L_1} + q_{L_2})$ in Eq. (25) (Section 3,
lines 284–285). -/
def twoSourceRLCExternalForcing (E_1 E_2 : ℝ) (_q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![E_1 - E_2, E_2, E_2]

private theorem twoSourceRLCLagrangian_zero_eq_capacitive (L_1 L_2 C : ℝ) :
    twoSourceRLCLagrangian L_1 L_2 C 0 0 =
      lagrangianFromEnergy (twoSourceRLCKinetic L_1 L_2)
        (twoSourceRLCCapacitivePotential C) := by
  ext q dq
  simp [twoSourceRLCLagrangian, twoSourceRLCPotential, twoSourceRLCCapacitivePotential]

/-- Including the forcing functions $E_1, E_2$ inside the electric field energy $\mathcal{V}(q)$
(Eq. 25) with zero external forcing is equivalent to using the purely capacitive potential
$\mathcal{V}_0(q) = \frac{q_C^2}{2C}$ together with the external generalized forcing vector
$\mathcal{F} = [E_1 - E_2, E_2, E_2]^T$ (Section 3, lines 284–285). -/
theorem twoSourceRLC_potential_forcing_equiv (L_1 L_2 C R E_1 E_2 : ℝ)
    (q : Fin 3 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2)
      (twoSourceRLCDissipation R) (fun _ => 0) q t ↔
    EulerLagrangeEquation
      (lagrangianFromEnergy (twoSourceRLCKinetic L_1 L_2)
        (twoSourceRLCCapacitivePotential C))
      (twoSourceRLCDissipation R) (twoSourceRLCExternalForcing E_1 E_2) q t := by
  rw [← twoSourceRLCLagrangian_zero_eq_capacitive, twoSourceRLC_el_iff,
    eulerLagrangeEquation_iff, forall_fin_three]
  have h0 : eulerLagrangeLHS (twoSourceRLCLagrangian L_1 L_2 C 0 0) q 0 t =
      L_1 * accAt q t 0 := by simp [eulerLagrangeLHS_def]
  have h1 : eulerLagrangeLHS (twoSourceRLCLagrangian L_1 L_2 C 0 0) q 1 t =
      L_2 * accAt q t 1 := by simp [eulerLagrangeLHS_def]
  have h2 : eulerLagrangeLHS (twoSourceRLCLagrangian L_1 L_2 C 0 0) q 2 t =
      posAt q t 2 / C := by simp [eulerLagrangeLHS_def]; ring
  have hr0 : eulerLagrangeRHS (twoSourceRLCDissipation R)
      (twoSourceRLCExternalForcing E_1 E_2) q 0 t =
      -R * (velAt q t 0 - velAt q t 2) + (E_1 - E_2) := by
    simp [eulerLagrangeRHS_def, twoSourceRLCExternalForcing]
  have hr1 : eulerLagrangeRHS (twoSourceRLCDissipation R)
      (twoSourceRLCExternalForcing E_1 E_2) q 1 t = E_2 := by
    simp [eulerLagrangeRHS_def, twoSourceRLCExternalForcing]
  have hr2 : eulerLagrangeRHS (twoSourceRLCDissipation R)
      (twoSourceRLCExternalForcing E_1 E_2) q 2 t =
      R * (velAt q t 0 - velAt q t 2) + E_2 := by
    simp [eulerLagrangeRHS_def, twoSourceRLCExternalForcing]
  rw [h0, h1, h2, hr0, hr1, hr2]
  constructor
  · rintro ⟨e0, e1, e2⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e0, e1, e2⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- Joint intended-domain non-vacuity for the Figure 3 two-source RLC circuit: on positive
parameters ($L_1 = 1, L_2 = 2, C = 1, R = 1, E_1 = 5, E_2 = 3$), there exists a smooth ($C^\infty$)
trajectory satisfying the unconstrained Euler-Lagrange equations at $t = 0$. -/
theorem twoSourceRLC_nonvacuous :
    ∃ (L_1 L_2 C R E_1 E_2 : ℝ) (q : Fin 3 → ℝ → ℝ),
      0 < L_1 ∧ 0 < L_2 ∧ 0 < C ∧ 0 < R ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
      EulerLagrangeEquation (twoSourceRLCLagrangian L_1 L_2 C E_1 E_2)
        (twoSourceRLCDissipation R) (fun _ => 0) q 0 := by
  refine ⟨1, 2, 1, 1, 5, 3, quadTraj ![0, 0, 3] ![0, 0, 0] ![2, 3 / 2, 0],
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun i => contDiff_quadTraj _ _ _ i, ?_⟩
  rw [twoSourceRLC_el_iff]
  simp
  norm_num

/-! ## Section 3.4: Two-Inductor LC Circuit with Dynamic Branch Constraint (Fig. 4, Eqs. 27–29) -/

/-- Magnetic co-energy
$\mathcal{T}(q, \dot{q}) = \frac{1}{2}(L_1 \dot{q}_{L_1}^2 + L_2 \dot{q}_{L_2}^2)$ for the LC
circuit of Figure 4 (Section 3, Eq. 27, `\label{s1}`, line 313), with coordinates
$(q_0, q_1) = (q_{L_1}, q_{L_2})$. -/
def lcCircuitKinetic (L_1 L_2 : ℝ) (_q dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (L_1 * (dq 0) ^ 2 + L_2 * (dq 1) ^ 2)

/-- Electric field energy
$\mathcal{V}(q) = \frac{(q_{L_1} - q_{L_2})^2}{2 C_1} - E q_{L_1}$ for the LC circuit of Figure 4
(Section 3, Eq. 28, `\label{s2}`, line 313). -/
def lcCircuitPotential (C_1 E : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  (q 0 - q 1) ^ 2 / (2 * C_1) - E * q 0

/-- Rayleigh dissipation function $\mathcal{D}(\dot{q}) = 0$ for the lossless LC circuit of
Figure 4 (Section 3, Eq. 28, `\label{s2}`, line 313). -/
def lcCircuitDissipation (_dq : Fin 2 → ℝ) : ℝ := 0

@[simp]
theorem coordPartial_lcCircuitDissipation (i : Fin 2) (dq : Fin 2 → ℝ) :
    coordPartial lcCircuitDissipation i dq = 0 :=
  coordPartial_const 0 i dq

/-- Lagrangian
$\mathcal{L}(q, \dot{q}) = \frac{1}{2}(L_1 \dot{q}_{L_1}^2 + L_2 \dot{q}_{L_2}^2)
  - \frac{(q_{L_1} - q_{L_2})^2}{2 C_1} + E q_{L_1}$
for the LC circuit of Figure 4 (Section 3, Eq. 29, `\label{s3}`, lines 315–316). -/
def lcCircuitLagrangian (L_1 L_2 C_1 E : ℝ) (q dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (L_1 * (dq 0) ^ 2 + L_2 * (dq 1) ^ 2) -
    (q 0 - q 1) ^ 2 / (2 * C_1) + E * q 0

theorem lcCircuitLagrangian_eq_lagrangianFromEnergy (L_1 L_2 C_1 E : ℝ)
    (q dq : Fin 2 → ℝ) :
    lcCircuitLagrangian L_1 L_2 C_1 E q dq =
      lagrangianFromEnergy (lcCircuitKinetic L_1 L_2) (lcCircuitPotential C_1 E) q dq := by
  simp [lcCircuitLagrangian, lcCircuitKinetic, lcCircuitPotential]
  ring

@[simp]
theorem partialVel_lcCircuitLagrangian_zero (L_1 L_2 C_1 E : ℝ)
    (q dq : Fin 2 → ℝ) :
    partialVel (lcCircuitLagrangian L_1 L_2 C_1 E) 0 q dq = L_1 * dq 0 := by
  rw [partialVel_of_quadratic _ 0 q dq ((1 / 2) * L_1) 0
    ((1 / 2) * L_2 * (dq 1) ^ 2 - (q 0 - q 1) ^ 2 / (2 * C_1) + E * q 0)]
  · ring
  · intro s; simp [lcCircuitLagrangian, show (1 : Fin 2) ≠ 0 by decide]; ring

@[simp]
theorem partialVel_lcCircuitLagrangian_one (L_1 L_2 C_1 E : ℝ)
    (q dq : Fin 2 → ℝ) :
    partialVel (lcCircuitLagrangian L_1 L_2 C_1 E) 1 q dq = L_2 * dq 1 := by
  rw [partialVel_of_quadratic _ 1 q dq ((1 / 2) * L_2) 0
    ((1 / 2) * L_1 * (dq 0) ^ 2 - (q 0 - q 1) ^ 2 / (2 * C_1) + E * q 0)]
  · ring
  · intro s; simp [lcCircuitLagrangian, show (0 : Fin 2) ≠ 1 by decide]; ring

@[simp]
theorem partialPos_lcCircuitLagrangian_zero (L_1 L_2 C_1 E : ℝ)
    (q dq : Fin 2 → ℝ) :
    partialPos (lcCircuitLagrangian L_1 L_2 C_1 E) 0 q dq =
      -(q 0 - q 1) / C_1 + E := by
  rw [partialPos_of_quadratic _ 0 q dq (-1 / (2 * C_1)) (q 1 / C_1 + E)
    ((1 / 2) * (L_1 * (dq 0) ^ 2 + L_2 * (dq 1) ^ 2) - (q 1) ^ 2 / (2 * C_1))]
  · ring
  · intro s; simp [lcCircuitLagrangian, show (1 : Fin 2) ≠ 0 by decide]; ring

@[simp]
theorem partialPos_lcCircuitLagrangian_one (L_1 L_2 C_1 E : ℝ)
    (q dq : Fin 2 → ℝ) :
    partialPos (lcCircuitLagrangian L_1 L_2 C_1 E) 1 q dq =
      (q 0 - q 1) / C_1 := by
  rw [partialPos_of_quadratic _ 1 q dq (-1 / (2 * C_1)) (q 0 / C_1)
    ((1 / 2) * (L_1 * (dq 0) ^ 2 + L_2 * (dq 1) ^ 2) -
      (q 0) ^ 2 / (2 * C_1) + E * q 0)]
  · ring
  · intro s; simp [lcCircuitLagrangian, show (0 : Fin 2) ≠ 1 by decide]; ring

/-- Substituting Eqs. (27)–(29) into the unconstrained Euler-Lagrange equation (Eq. 1) yields the
two inductor voltage-balance equations for the LC circuit of Figure 4 (Section 3, line 318):
$$L_1 \ddot{q}_{L_1} + \frac{q_{L_1} - q_{L_2}}{C_1} - E = 0, \qquad
  L_2 \ddot{q}_{L_2} - \frac{q_{L_1} - q_{L_2}}{C_1} = 0.$$ -/
theorem lcCircuit_el_iff (L_1 L_2 C_1 E : ℝ) (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (lcCircuitLagrangian L_1 L_2 C_1 E)
      lcCircuitDissipation (fun _ => 0) q t ↔
      L_1 * accAt q t 0 + (posAt q t 0 - posAt q t 1) / C_1 - E = 0 ∧
      L_2 * accAt q t 1 - (posAt q t 0 - posAt q t 1) / C_1 = 0 := by
  rw [eulerLagrangeEquation_iff, Fin.forall_fin_two]
  have h0 : eulerLagrangeLHS (lcCircuitLagrangian L_1 L_2 C_1 E) q 0 t =
      L_1 * accAt q t 0 + (posAt q t 0 - posAt q t 1) / C_1 - E := by
    simp [eulerLagrangeLHS_def]; ring
  have h1 : eulerLagrangeLHS (lcCircuitLagrangian L_1 L_2 C_1 E) q 1 t =
      L_2 * accAt q t 1 - (posAt q t 0 - posAt q t 1) / C_1 := by
    simp [eulerLagrangeLHS_def]
  have hr0 : eulerLagrangeRHS lcCircuitDissipation (fun _ => 0) q 0 t = 0 := by
    simp [eulerLagrangeRHS_def]
  have hr1 : eulerLagrangeRHS lcCircuitDissipation (fun _ => 0) q 1 t = 0 := by
    simp [eulerLagrangeRHS_def]
  rw [h0, h1, hr0, hr1]

/-- 3-dimensional state vector
$\mathbf{x}(t) = [\dot{q}_{L_1}(t), \dot{q}_{L_2}(t), q_{C_1}(t)]^T$ for the LC circuit of
Figure 4 (Section 3, line 318). -/
def lcCircuitStateVec (q : Fin 2 → ℝ → ℝ) (q_C1 : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![velAt q t 0, velAt q t 1, q_C1 t]

/-- Componentwise time derivative of the LC circuit state vector equals
$[\ddot{q}_{L_1}(t), \ddot{q}_{L_2}(t), \dot{q}_{C_1}(t)]^T$. -/
@[simp]
theorem vecDeriv_lcCircuitStateVec (q : Fin 2 → ℝ → ℝ) (q_C1 : ℝ → ℝ) (t : ℝ) :
    vecDeriv (lcCircuitStateVec q q_C1) t = ![accAt q t 0, accAt q t 1, deriv q_C1 t] := by
  ext i
  fin_cases i
  · simp [lcCircuitStateVec]
  · simp [lcCircuitStateVec]
  · simp [lcCircuitStateVec]

/-- State matrix $\begin{bmatrix} 0 & 0 & -\frac{1}{L_1 C_1} \\ 0 & 0 & \frac{1}{L_2 C_1} \\
1 & -1 & 0 \end{bmatrix}$ of the 3-dimensional state-space representation for the LC circuit of
Figure 4 (Section 3, line 318). -/
def lcCircuitMatrixA (L_1 L_2 C_1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, -1 / (L_1 * C_1)],
    ![0, 0, 1 / (L_2 * C_1)],
    ![1, -1, 0]]

/-- Input vector $\begin{bmatrix} \frac{1}{L_1} \\ 0 \\ 0 \end{bmatrix}$ for the LC circuit of
Figure 4 (Section 3, line 318). -/
def lcCircuitInputVecB (L_1 : ℝ) : Fin 3 → ℝ :=
  ![1 / L_1, 0, 0]

/-- Combining the unconstrained Euler-Lagrange equations for $(q_{L_1}, q_{L_2})$ (Eqs. 27–29)
with the capacitor charge relation $q_{C_1} = q_{L_1} - q_{L_2}$ and the third state equation
$\dot{q}_{C_1} = \dot{q}_{L_1} - \dot{q}_{L_2}$ yields the 3-dimensional linear state-space
representation for the LC circuit of Figure 4 (Section 3, line 318). -/
theorem lcCircuit_stateSpace_iff (L_1 L_2 C_1 E : ℝ)
    (hL1 : L_1 ≠ 0) (hL2 : L_2 ≠ 0) (q : Fin 2 → ℝ → ℝ) (q_C1 : ℝ → ℝ) (t : ℝ)
    (hqC1 : q_C1 t = posAt q t 0 - posAt q t 1) :
    (EulerLagrangeEquation (lcCircuitLagrangian L_1 L_2 C_1 E)
      lcCircuitDissipation (fun _ => 0) q t ∧
      deriv q_C1 t = velAt q t 0 - velAt q t 1) ↔
      vecDeriv (lcCircuitStateVec q q_C1) t =
        mulVec (lcCircuitMatrixA L_1 L_2 C_1) (lcCircuitStateVec q q_C1 t) +
          E • lcCircuitInputVecB L_1 := by
  rw [lcCircuit_el_iff, vecDeriv_lcCircuitStateVec, funext_iff, forall_fin_three]
  have rhs0 : (mulVec (lcCircuitMatrixA L_1 L_2 C_1) (lcCircuitStateVec q q_C1 t) +
      E • lcCircuitInputVecB L_1) 0 =
      -1 / (L_1 * C_1) * (posAt q t 0 - posAt q t 1) + E * (1 / L_1) := by
    simp [lcCircuitMatrixA, lcCircuitStateVec, lcCircuitInputVecB, mulVec, dotProduct,
      Fin.sum_univ_three, hqC1]
  have rhs1 : (mulVec (lcCircuitMatrixA L_1 L_2 C_1) (lcCircuitStateVec q q_C1 t) +
      E • lcCircuitInputVecB L_1) 1 =
      1 / (L_2 * C_1) * (posAt q t 0 - posAt q t 1) := by
    simp [lcCircuitMatrixA, lcCircuitStateVec, lcCircuitInputVecB, mulVec, dotProduct,
      Fin.sum_univ_three, hqC1]
  have rhs2 : (mulVec (lcCircuitMatrixA L_1 L_2 C_1) (lcCircuitStateVec q q_C1 t) +
      E • lcCircuitInputVecB L_1) 2 =
      velAt q t 0 - velAt q t 1 := by
    simp [lcCircuitMatrixA, lcCircuitStateVec, lcCircuitInputVecB, mulVec, dotProduct,
      Fin.sum_univ_three, hqC1]; ring
  rw [rhs0, rhs1, rhs2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨?_, ?_, h2⟩
    · have h0' : L_1 * accAt q t 0 = -((posAt q t 0 - posAt q t 1) / C_1) + E := by linarith
      calc accAt q t 0
          = (L_1 * accAt q t 0) / L_1 := by field_simp [hL1]
        _ = (-((posAt q t 0 - posAt q t 1) / C_1) + E) / L_1 := by rw [h0']
        _ = -1 / (L_1 * C_1) * (posAt q t 0 - posAt q t 1) + E * (1 / L_1) := by
            field_simp [hL1]
    · have h1' : L_2 * accAt q t 1 = (posAt q t 0 - posAt q t 1) / C_1 := by linarith
      calc accAt q t 1
          = (L_2 * accAt q t 1) / L_2 := by field_simp [hL2]
        _ = ((posAt q t 0 - posAt q t 1) / C_1) / L_2 := by rw [h1']
        _ = 1 / (L_2 * C_1) * (posAt q t 0 - posAt q t 1) := by field_simp [hL2]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, h2⟩
    · rw [h0]; field_simp [hL1]; ring
    · rw [h1]; field_simp [hL2]; ring

/-- When $q_{C_1}(\tau) = q_{L_1}(\tau) - q_{L_2}(\tau)$ identically and $q_{L_1}, q_{L_2}$ are
differentiable at $t$, the third state equation $\dot{q}_{C_1} = \dot{q}_{L_1} - \dot{q}_{L_2}$
holds automatically, so the unconstrained Euler-Lagrange equations alone are equivalent to the
3D state-space model (Section 3, line 318). -/
theorem lcCircuit_stateSpace_of_charge_diff (L_1 L_2 C_1 E : ℝ)
    (hL1 : L_1 ≠ 0) (hL2 : L_2 ≠ 0) (q : Fin 2 → ℝ → ℝ) (q_C1 : ℝ → ℝ) (t : ℝ)
    (hqC1 : ∀ τ, q_C1 τ = posAt q τ 0 - posAt q τ 1)
    (hd0 : DifferentiableAt ℝ (q 0) t) (hd1 : DifferentiableAt ℝ (q 1) t) :
    EulerLagrangeEquation (lcCircuitLagrangian L_1 L_2 C_1 E)
      lcCircuitDissipation (fun _ => 0) q t ↔
      vecDeriv (lcCircuitStateVec q q_C1) t =
        mulVec (lcCircuitMatrixA L_1 L_2 C_1) (lcCircuitStateVec q q_C1 t) +
          E • lcCircuitInputVecB L_1 := by
  have hderiv : deriv q_C1 t = velAt q t 0 - velAt q t 1 := by
    have hfun : q_C1 = fun τ => q 0 τ - q 1 τ := funext hqC1
    rw [hfun, deriv_fun_sub hd0 hd1]
    rfl
  rw [← lcCircuit_stateSpace_iff L_1 L_2 C_1 E hL1 hL2 q q_C1 t (hqC1 t)]
  exact ⟨fun h => ⟨h, hderiv⟩, fun h => h.1⟩

/-- Joint intended-domain non-vacuity for the Figure 4 LC circuit: on positive parameters
($L_1 = 1, L_2 = 2, C_1 = 1, E = 4$), there exist smooth ($C^\infty$) trajectories satisfying the
unconstrained Euler-Lagrange equations and the 3D state-space system simultaneously. -/
theorem lcCircuit_nonvacuous :
    ∃ (L_1 L_2 C_1 E : ℝ) (q : Fin 2 → ℝ → ℝ) (q_C1 : ℝ → ℝ),
      0 < L_1 ∧ 0 < L_2 ∧ 0 < C_1 ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
      (∀ τ, q_C1 τ = posAt q τ 0 - posAt q τ 1) ∧
      EulerLagrangeEquation (lcCircuitLagrangian L_1 L_2 C_1 E)
        lcCircuitDissipation (fun _ => 0) q 0 ∧
      vecDeriv (lcCircuitStateVec q q_C1) 0 =
        mulVec (lcCircuitMatrixA L_1 L_2 C_1) (lcCircuitStateVec q q_C1 0) +
          E • lcCircuitInputVecB L_1 := by
  let q := quadTraj ![1, 0] ![0, 0] ![3, 1 / 2]
  let q_C1 := fun τ => posAt q τ 0 - posAt q τ 1
  refine ⟨1, 2, 1, 4, q, q_C1, by norm_num, by norm_num, by norm_num,
    fun i => contDiff_quadTraj _ _ _ i, fun _ => rfl, ?_, ?_⟩
  · rw [lcCircuit_el_iff]
    simp [q]
    norm_num
  · rw [← lcCircuit_stateSpace_of_charge_diff 1 2 1 4 (by norm_num) (by norm_num) q q_C1 0
      (fun _ => rfl) ((contDiff_quadTraj _ _ _ 0).differentiable (by simp) 0)
      ((contDiff_quadTraj _ _ _ 1).differentiable (by simp) 0), lcCircuit_el_iff]
    simp [q]
    norm_num

end Papers.arxiv_2406_09826

end
