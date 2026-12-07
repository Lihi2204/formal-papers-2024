module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.FRRBMLimitation

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three Non-Local Hidden Neurons ($h_x, h_y, h_z$) & Exact Sector Amplitudes

This module formalizes the non-local RBM ansatz and exact sector amplitude formulas of Section 6
(Equations (15)–(20) / `\label{eqn:the RBM wave function}`–`\label{eqn:ratio_11}` and Figure 5)
of Penghua Chen, Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground states of the toric
code by a restricted Boltzmann machine* (`arXiv:2407.01451v3`), under standard Lean axioms.

## Main declarations

- `NonLocalRBMParams`, `nonLocalRbmQuarterPiParams`, `loopMagEh`, `loopMagEv`, `gammaHx`,
  `gammaHy`, `gammaHz`, `nonLocalRbmWave`, `nonLocalRbmState`: three non-local hidden neurons
  $(h_x, h_y, h_z)$ coupled to the non-contractible loops $E_h$ and $E_v$ (Equations (15)–(16),
  Figure 5).
- `loopMagEh_vertexFlip_shift`, `loopMagEv_vertexFlip_shift`, `nonLocalRbmState_isToricGroundState`:
  shift of loop magnetizations by multiples of $4$ under vertex flips $A_v$ and exact toric code
  ground-state invariance for every choice of complex biases $(b_x, b_y, b_z) \in \mathbb{C}^3$.
- `loopMag_configS1` .. `loopMag_configS4`, `nonLocalRbmWave_sector00` ..
  `nonLocalRbmWave_sector11`, `nonLocalRbmState_eq_basis_expansion`: exact four-sector amplitude
  formulas (Equations (17)–(20)) and full Hilbert-space basis decomposition on $(4k+3) \times
  (4m+3)$ tori (covering $3 \times 3$).
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

/-! ### Section 1: Non-Local Hidden Neurons ($h_x, h_y, h_z$) & Ground-State Invariance -/

private lemma sub_one_ne_self' {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) : x - 1 ≠ x := by
  intro h; have hv := congr_arg Fin.val (sub_eq_self.mp h)
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

private lemma bitSpin_not_nl (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp

/-- Network parameters $(b_x, b_y, b_z, w_x, w_y, w_z)$ of the three non-local hidden neurons
$h_x, h_y, h_z$ coupled to the non-contractible loops $E_h$ and $E_v$ (Equations (15)–(16) and
Figure 5). -/
structure NonLocalRBMParams where
  /-- Bias weight $b_x$ of hidden neuron $h_x$ (coupled to horizontal loop $E_h$). -/
  bx : ℂ
  /-- Bias weight $b_y$ of hidden neuron $h_y$ (coupled to vertical loop $E_v$). -/
  «by» : ℂ
  /-- Bias weight $b_z$ of hidden neuron $h_z$ (coupled to $E_h \cup E_v$). -/
  bz : ℂ
  /-- Interaction weight $w_x$ along $E_h$. -/
  wx : ℂ
  /-- Interaction weight $w_y$ along $E_v$. -/
  wy : ℂ
  /-- Interaction weight $w_z$ along $E_h \cup E_v$. -/
  wz : ℂ

/-- Standard non-local RBM parameters with uniform $\frac{\pi}{4} i$ loop weights
$w_x = w_y = w_z = \frac{\pi}{4} i$ and arbitrary complex biases $(b_x, b_y, b_z)$ (Section 6). -/
noncomputable def nonLocalRbmQuarterPiParams (bx «by» bz : ℂ) : NonLocalRBMParams where
  bx := bx; «by» := «by»; bz := bz; wx := (Real.pi / 4 : ℂ) * Complex.I
  wy := (Real.pi / 4 : ℂ) * Complex.I; wz := (Real.pi / 4 : ℂ) * Complex.I

@[simp] lemma nonLocalRbmQuarterPiParams_bx (bx «by» bz : ℂ) :
    (nonLocalRbmQuarterPiParams bx «by» bz).bx = bx := by unfold nonLocalRbmQuarterPiParams; rfl
@[simp] lemma nonLocalRbmQuarterPiParams_by (bx «by» bz : ℂ) :
    (nonLocalRbmQuarterPiParams bx «by» bz).«by» = «by» := by
  unfold nonLocalRbmQuarterPiParams; rfl
@[simp] lemma nonLocalRbmQuarterPiParams_bz (bx «by» bz : ℂ) :
    (nonLocalRbmQuarterPiParams bx «by» bz).bz = bz := by unfold nonLocalRbmQuarterPiParams; rfl
@[simp] lemma nonLocalRbmQuarterPiParams_wx (bx «by» bz : ℂ) : (nonLocalRbmQuarterPiParams bx
    «by» bz).wx = (Real.pi / 4 : ℂ) * Complex.I := by unfold nonLocalRbmQuarterPiParams; rfl
@[simp] lemma nonLocalRbmQuarterPiParams_wy (bx «by» bz : ℂ) : (nonLocalRbmQuarterPiParams bx
    «by» bz).wy = (Real.pi / 4 : ℂ) * Complex.I := by unfold nonLocalRbmQuarterPiParams; rfl
@[simp] lemma nonLocalRbmQuarterPiParams_wz (bx «by» bz : ℂ) : (nonLocalRbmQuarterPiParams bx
    «by» bz).wz = (Real.pi / 4 : ℂ) * Complex.I := by unfold nonLocalRbmQuarterPiParams; rfl

/-- Total spin magnetization $\sum_{e \in E_h} \sigma_e^z$ along the horizontal non-contractible
loop $E_h$ coupled to $h_x$. -/
def loopMagEh (Lx Ly : ℕ) [NeZero Ly] (S : SpinConfig Lx Ly) : ℂ :=
  ∑ e ∈ loopEh Lx Ly, spinAtC S e

lemma loopMagEh_def (Lx Ly : ℕ) [NeZero Ly] (S : SpinConfig Lx Ly) :
    loopMagEh Lx Ly S = ∑ e ∈ loopEh Lx Ly, spinAtC S e := by unfold loopMagEh; rfl

/-- Total spin magnetization $\sum_{e \in E_v} \sigma_e^z$ along the vertical non-contractible
loop $E_v$ coupled to $h_y$. -/
def loopMagEv (Lx Ly : ℕ) [NeZero Lx] (S : SpinConfig Lx Ly) : ℂ :=
  ∑ e ∈ loopEv Lx Ly, spinAtC S e

lemma loopMagEv_def (Lx Ly : ℕ) [NeZero Lx] (S : SpinConfig Lx Ly) :
    loopMagEv Lx Ly S = ∑ e ∈ loopEv Lx Ly, spinAtC S e := by unfold loopMagEv; rfl

/-- Traced-out hidden-neuron factor $\Gamma_x(S) = 2\cosh(b_x + w_x \sum_{e \in E_h} \sigma_e^z)$
(Equation (16)). -/
noncomputable def gammaHx (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Ly]
    (S : SpinConfig Lx Ly) : ℂ := 2 * Complex.cosh (P.bx + P.wx * loopMagEh Lx Ly S)

lemma gammaHx_def (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Ly]
    (S : SpinConfig Lx Ly) : gammaHx P Lx Ly S =
      2 * Complex.cosh (P.bx + P.wx * loopMagEh Lx Ly S) := by unfold gammaHx; rfl

/-- Traced-out hidden-neuron factor $\Gamma_y(S) = 2\cosh(b_y + w_y \sum_{e \in E_v} \sigma_e^z)$
(Equation (16)). -/
noncomputable def gammaHy (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Lx]
    (S : SpinConfig Lx Ly) : ℂ := 2 * Complex.cosh (P.«by» + P.wy * loopMagEv Lx Ly S)

lemma gammaHy_def (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Lx]
    (S : SpinConfig Lx Ly) : gammaHy P Lx Ly S =
      2 * Complex.cosh (P.«by» + P.wy * loopMagEv Lx Ly S) := by unfold gammaHy; rfl

/-- Traced-out hidden-neuron factor
$\Gamma_z(S) = 2\cosh(b_z + w_z (\sum_{e \in E_h} \sigma_e^z + \sum_{e \in E_v} \sigma_e^z))$
coupled to $E_h \cup E_v$ (Equation (16) and Figure 5). -/
noncomputable def gammaHz (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) : ℂ :=
  2 * Complex.cosh (P.bz + P.wz * (loopMagEh Lx Ly S + loopMagEv Lx Ly S))

lemma gammaHz_def (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) : gammaHz P Lx Ly S = 2 * Complex.cosh (P.bz +
      P.wz * (loopMagEh Lx Ly S + loopMagEv Lx Ly S)) := by unfold gammaHz; rfl

/-- Augmented RBM wave function $\Psi_M(S; \mathcal{W}) = \Gamma_x(S)\Gamma_y(S)\Gamma_z(S)
\Psi_{\mathrm{FRRBM}}(S; \mathcal{W}_{\mathrm{iso}})$ (Equation (15)). -/
noncomputable def nonLocalRbmWave (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) : ℂ :=
  gammaHx P Lx Ly S * gammaHy P Lx Ly S * gammaHz P Lx Ly S *
    frrbmWave dengIsotropicParams Lx Ly S

lemma nonLocalRbmWave_def (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) :
    nonLocalRbmWave P Lx Ly S = gammaHx P Lx Ly S * gammaHy P Lx Ly S * gammaHz P Lx Ly S *
      frrbmWave dengIsotropicParams Lx Ly S := by unfold nonLocalRbmWave; rfl

/-- Quantum state $|\Psi\rangle = \sum_S \Psi_M(S; \mathcal{W}) |S\rangle$ of the three-neuron
non-local RBM on `QubitSpace (numQubits Lx Ly)`. -/
noncomputable def nonLocalRbmState (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    QubitSpace (numQubits Lx Ly) := WithLp.toLp 2 (fun S ↦ nonLocalRbmWave P Lx Ly S)

@[simp] lemma nonLocalRbmState_apply (P : NonLocalRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) : (nonLocalRbmState P Lx Ly).ofLp S =
      nonLocalRbmWave P Lx Ly S := by unfold nonLocalRbmState; rfl

private lemma loopMagEh_eq_sum_fin {Lx Ly : ℕ} [NeZero Ly] (S : SpinConfig Lx Ly) :
    loopMagEh Lx Ly S = ∑ x : Fin Lx, spinAtC S (horizEdge x 0) := by
  rw [loopMagEh_def, loopEh_def, Finset.sum_image fun x₁ _ x₂ _ h ↦ by
    simpa [horizEdge_def] using h]

private lemma loopMagEv_eq_sum_fin {Lx Ly : ℕ} [NeZero Lx] (S : SpinConfig Lx Ly) :
    loopMagEv Lx Ly S = ∑ y : Fin Ly, spinAtC S (vertEdge (-1) y) := by
  rw [loopMagEv_def, loopEv_def, Finset.sum_image fun y₁ _ y₂ _ h ↦ by
    simpa [vertEdge_def] using h]

private lemma spin_pair_half_int (b1 b2 : Bool) :
    ∃ k : ℤ, -((bitSpin b1 : ℂ) + (bitSpin b2 : ℂ)) = 2 * (k : ℂ) := by
  cases b1 <;> cases b2 <;>
    [exact ⟨-1, by simp; norm_num⟩; exact ⟨0, by simp⟩; exact ⟨0, by simp⟩;
     exact ⟨1, by simp; norm_num⟩]

/-- Applying any vertex flip $A_v$ flips $0$ or $2$ edges of the horizontal loop $E_h$, shifting
`loopMagEh` by a multiple of $4$. -/
theorem loopMagEh_vertexFlip_shift {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx)
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    ∃ k : ℤ, loopMagEh Lx Ly (vertexFlip v S) = loopMagEh Lx Ly S + 4 * (k : ℂ) := by
  rw [loopMagEh_eq_sum_fin, loopMagEh_eq_sum_fin]
  by_cases hy : v.2 = 0
  · obtain ⟨k, hk⟩ := spin_pair_half_int (S (edgeEquiv Lx Ly (horizEdge v.1 0)))
      (S (edgeEquiv Lx Ly (horizEdge (v.1 - 1) 0)))
    refine ⟨k, ?_⟩
    have hdiff : (∑ x : Fin Lx, spinAtC (vertexFlip v S) (horizEdge x 0)) -
        (∑ x : Fin Lx, spinAtC S (horizEdge x 0)) =
        -2 * (spinAtC S (horizEdge v.1 0) + spinAtC S (horizEdge (v.1 - 1) 0)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (x : Fin Lx) : spinAtC (vertexFlip v S) (horizEdge x 0) -
          spinAtC S (horizEdge x 0) =
            if x = v.1 ∨ x = v.1 - 1 then -2 * spinAtC S (horizEdge x 0) else 0 := by
        rw [spinAtC_def, spinAtC_def, spinAt_def, spinAt_def, vertexFlip_def, flipEdges_apply]
        have hmem : horizEdge x 0 ∈ vertexEdges v ↔ x = v.1 ∨ x = v.1 - 1 := by
          rw [mem_vertexEdges_iff]
          simp [hy]
        by_cases hx : x = v.1 ∨ x = v.1 - 1
        · simp only [hx, hmem.mpr hx, ↓reduceIte, bitSpin_not_nl]; push_cast; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx (hmem.mp h))]; simp [hx]
      simp_rw [hterm, ← Finset.sum_filter, show Finset.univ.filter
          (fun x : Fin Lx ↦ x = v.1 ∨ x = v.1 - 1) = {v.1, v.1 - 1} by ext x; simp,
        Finset.sum_pair (sub_one_ne_self' hLx v.1).symm]; ring
    simp only [spinAtC_def, spinAt_def] at *; linear_combination hdiff + 2 * hk
  · refine ⟨0, ?_⟩; simp only [Int.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [spinAtC_def, spinAtC_def, spinAt_def, spinAt_def, vertexFlip_def, flipEdges_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (by
        rw [mem_vertexEdges_iff] at h
        simp only [vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
          horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, or_false,
          false_or] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hy h2.symm)]

/-- Applying any vertex flip $A_v$ flips $0$ or $2$ edges of the vertical loop $E_v$, shifting
`loopMagEv` by a multiple of $4$. -/
theorem loopMagEv_vertexFlip_shift {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly)
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    ∃ m : ℤ, loopMagEv Lx Ly (vertexFlip v S) = loopMagEv Lx Ly S + 4 * (m : ℂ) := by
  rw [loopMagEv_eq_sum_fin, loopMagEv_eq_sum_fin]
  by_cases hx : v.1 = -1
  · obtain ⟨m, hm⟩ := spin_pair_half_int (S (edgeEquiv Lx Ly (vertEdge (-1) v.2)))
      (S (edgeEquiv Lx Ly (vertEdge (-1) (v.2 - 1))))
    refine ⟨m, ?_⟩
    have hdiff : (∑ y : Fin Ly, spinAtC (vertexFlip v S) (vertEdge (-1) y)) -
        (∑ y : Fin Ly, spinAtC S (vertEdge (-1) y)) =
        -2 * (spinAtC S (vertEdge (-1) v.2) + spinAtC S (vertEdge (-1) (v.2 - 1))) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (y : Fin Ly) : spinAtC (vertexFlip v S) (vertEdge (-1) y) -
          spinAtC S (vertEdge (-1) y) =
            if y = v.2 ∨ y = v.2 - 1 then -2 * spinAtC S (vertEdge (-1) y) else 0 := by
        rw [spinAtC_def, spinAtC_def, spinAt_def, spinAt_def, vertexFlip_def, flipEdges_apply]
        have hmem : vertEdge (-1) y ∈ vertexEdges v ↔ y = v.2 ∨ y = v.2 - 1 := by
          rw [mem_vertexEdges_iff]
          simp only [vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
            horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
          exact ⟨fun h ↦ by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp, fun h ↦ by
            rcases h with rfl | rfl <;>
              [exact Or.inr ⟨hx.symm, rfl⟩; exact Or.inl ⟨hx.symm, rfl⟩]⟩
        by_cases hmem' : vertEdge (-1) y ∈ vertexEdges v
        · simp only [hmem', hmem.mp hmem', ↓reduceIte, bitSpin_not_nl]; push_cast; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem' h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem' (hmem.mpr h)))]; simp
      simp_rw [hterm, ← Finset.sum_filter, show Finset.univ.filter
          (fun y : Fin Ly ↦ y = v.2 ∨ y = v.2 - 1) = {v.2, v.2 - 1} by ext y; simp,
        Finset.sum_pair (sub_one_ne_self' hLy v.2).symm]; ring
    simp only [spinAtC_def, spinAt_def] at *; linear_combination hdiff + 2 * hm
  · refine ⟨0, ?_⟩; simp only [Int.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [spinAtC_def, spinAtC_def, spinAt_def, spinAt_def, vertexFlip_def, flipEdges_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (by
        rw [mem_vertexEdges_iff] at h
        simp only [vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
          horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          false_or] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx h1.symm)]

private lemma cos_add_int_mul_pi_nl (z : ℂ) (k : ℤ) :
    Complex.cos (z + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.cos z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (z + ((n : ℤ) : ℂ) * Real.pi) + Real.pi
      by push_cast; ring, Complex.cos_add_pi, ih, zpow_add₀ (by norm_num), zpow_one]; ring
  | pred n ih =>
    have h := Complex.cos_add_pi (z + ((-n : ℤ) : ℂ) * Real.pi - Real.pi)
    simp only [sub_add_cancel] at h
    rw [show z + ((-n - 1 : ℤ) : ℂ) * Real.pi = (z + ((-n : ℤ) : ℂ) * Real.pi) - Real.pi by
      push_cast; ring, show Complex.cos ((z + ((-n : ℤ) : ℂ) * Real.pi) - Real.pi) =
        -Complex.cos (z + ((-n : ℤ) : ℂ) * Real.pi) by rw [h, neg_neg], ih,
      zpow_sub₀ (by norm_num), zpow_one]; norm_num; ring

/-- Hyperbolic cosine shift under integer multiples of $\pi i$:
$\cosh(z + k \pi i) = (-1)^k \cosh z$. -/
lemma cosh_add_int_mul_pi_I (z : ℂ) (k : ℤ) :
    Complex.cosh (z + (k : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ k * Complex.cosh z := by
  have hI2 : Complex.I * (-Complex.I) = 1 := by simp
  rw [show z + (k : ℂ) * (Real.pi * Complex.I) =
      ((-Complex.I * z) + (k : ℂ) * Real.pi) * Complex.I by linear_combination -z * hI2,
    Complex.cosh_mul_I, cos_add_int_mul_pi_nl, ← Complex.cosh_mul_I,
    show (-Complex.I * z) * Complex.I = z by linear_combination z * hI2]

/-- **Non-Local RBM Toric Code Ground-State Theorem (Section 6)**: for every choice of complex
biases $(b_x, b_y, b_z) \in \mathbb{C}^3$ and uniform $\frac{\pi}{4} i$ loop couplings
$w_x = w_y = w_z = \frac{\pi}{4} i$, the augmented state `nonLocalRbmState` is an exact ground
state of the 2D toric code on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem nonLocalRbmState_isToricGroundState (bx «by» bz : ℂ) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) : IsToricGroundState Lx Ly
      (nonLocalRbmState (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly) := by
  rw [isToricGroundState_iff]; refine ⟨fun v ↦ ?_, fun f ↦ ?_⟩
  · ext S; simp only [vertexOp_apply, nonLocalRbmState_apply, nonLocalRbmWave_def]
    have hdeng_v : frrbmWave dengIsotropicParams Lx Ly (vertexFlip v S) =
        frrbmWave dengIsotropicParams Lx Ly S := by
      have hgs := dengIsotropic_isToricGroundState Lx Ly hLx hLy
      rw [isToricGroundState_iff] at hgs
      simpa using congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S) (hgs.1 v)
    obtain ⟨k, hk⟩ := loopMagEh_vertexFlip_shift hLx v S
    obtain ⟨m, hm⟩ := loopMagEv_vertexFlip_shift hLy v S
    have hgx : gammaHx (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (vertexFlip v S) =
        (-1 : ℂ) ^ k * gammaHx (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly S := by
      rw [gammaHx_def, gammaHx_def, nonLocalRbmQuarterPiParams_bx, nonLocalRbmQuarterPiParams_wx,
        hk, show bx + (Real.pi / 4 : ℂ) * Complex.I * (loopMagEh Lx Ly S + 4 * (k : ℂ)) =
          (bx + (Real.pi / 4 : ℂ) * Complex.I * loopMagEh Lx Ly S) +
            (k : ℂ) * (Real.pi * Complex.I) by ring, cosh_add_int_mul_pi_I]; ring
    have hgy : gammaHy (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (vertexFlip v S) =
        (-1 : ℂ) ^ m * gammaHy (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly S := by
      rw [gammaHy_def, gammaHy_def, nonLocalRbmQuarterPiParams_by, nonLocalRbmQuarterPiParams_wy,
        hm, show «by» + (Real.pi / 4 : ℂ) * Complex.I * (loopMagEv Lx Ly S + 4 * (m : ℂ)) =
          («by» + (Real.pi / 4 : ℂ) * Complex.I * loopMagEv Lx Ly S) +
            (m : ℂ) * (Real.pi * Complex.I) by ring, cosh_add_int_mul_pi_I]; ring
    have hgz : gammaHz (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (vertexFlip v S) =
        (-1 : ℂ) ^ (k + m) * gammaHz (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly S := by
      rw [gammaHz_def, gammaHz_def, nonLocalRbmQuarterPiParams_bz, nonLocalRbmQuarterPiParams_wz,
        hk, hm, show bz + (Real.pi / 4 : ℂ) * Complex.I *
          (loopMagEh Lx Ly S + 4 * (k : ℂ) + (loopMagEv Lx Ly S + 4 * (m : ℂ))) =
          (bz + (Real.pi / 4 : ℂ) * Complex.I * (loopMagEh Lx Ly S + loopMagEv Lx Ly S)) +
            ((k + m : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
        cosh_add_int_mul_pi_I]; ring
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ m * (-1 : ℂ) ^ (k + m) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
        show (k + m + (k + m) : ℤ) = 2 * (k + m) by omega, zpow_mul]; norm_num
    rw [hgx, hgy, hgz, hdeng_v]; linear_combination
      (gammaHx (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly S * gammaHy
        (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly S *
        gammaHz (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly S *
        frrbmWave dengIsotropicParams Lx Ly S) * hsign
  · ext S; simp only [faceOp_apply, nonLocalRbmState_apply, nonLocalRbmWave_def]
    by_cases hflux : ∀ a : Fin Lx, ∀ b : Fin Ly, faceFlux (a, b) S = 1
    · simp [faceFluxC_def, hflux f.1 f.2]
    · rw [show frrbmWave dengIsotropicParams Lx Ly S = 0 by
        rw [frrbmWave_dengIsotropic_eq]; simp [hflux]]; simp

/-! ### Section 2: Exact Four-Sector Amplitude Formulas (Equations (17)–(20)) -/

private lemma sum_fin_ite_zero {n : ℕ} [NeZero n] :
    (∑ i : Fin n, if (0 : Fin n) = i then (1 : ℂ) else -1) = -(n : ℂ) + 2 := by
  have h1 : (∑ i : Fin n, if (0 : Fin n) = i then (1 : ℂ) else -1) =
      (∑ i : Fin n, ((-1 : ℂ) + if (0 : Fin n) = i then 2 else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma spinAtC_configS2_horiz {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (x : Fin Lx) :
    spinAtC (configS2 Lx Ly) (horizEdge x 0) = if (0 : Fin Lx) = x then (1 : ℂ) else -1 := by
  rw [spinAtC_def, spinAt_def, configS2_def, flipEdges_apply]
  simp only [dualLoopXv_def, Finset.mem_image, Finset.mem_univ, true_and, horizEdge_def,
    Sum.inl.injEq, Prod.mk.injEq, exists_eq_right, configS1_apply, Bool.not_true]
  by_cases hx : (0 : Fin Lx) = x <;> simp [hx]

private lemma spinAtC_configS3_vert {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (y : Fin Ly) :
    spinAtC (configS3 Lx Ly) (vertEdge (-1) y) = if (0 : Fin Ly) = y then (1 : ℂ) else -1 := by
  rw [spinAtC_def, spinAt_def, configS3_def, flipEdges_apply]
  simp only [dualLoopXh_def, Finset.mem_image, Finset.mem_univ, true_and, vertEdge_def,
    Sum.inr.injEq, Prod.mk.injEq, true_and, exists_eq_left, configS1_apply, Bool.not_true]
  by_cases hy : (0 : Fin Ly) = y <;> simp [hy]

/-- Loop magnetizations $(M_h, M_v) = (-L_x, -L_y)$ on the all-down sector representative $S_1$.
-/
theorem loopMag_configS1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    loopMagEh Lx Ly (configS1 Lx Ly) = -(Lx : ℂ) ∧ loopMagEv Lx Ly (configS1 Lx Ly) = -(Ly : ℂ) :=
  ⟨by rw [loopMagEh_eq_sum_fin]; simp [spinAtC_def, spinAt_def, configS1_apply],
   by rw [loopMagEv_eq_sum_fin]; simp [spinAtC_def, spinAt_def, configS1_apply]⟩

/-- Loop magnetizations $(M_h, M_v) = (-L_x + 2, -L_y)$ on $S_2 = X_v S_1$. -/
theorem loopMag_configS2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    loopMagEh Lx Ly (configS2 Lx Ly) = -(Lx : ℂ) + 2 ∧
    loopMagEv Lx Ly (configS2 Lx Ly) = -(Ly : ℂ) :=
  ⟨by rw [loopMagEh_eq_sum_fin]; simp_rw [spinAtC_configS2_horiz]; exact sum_fin_ite_zero,
   by rw [loopMagEv_eq_sum_fin]; simp [spinAtC_def, spinAt_def, configS2_def, flipEdges_apply,
     dualLoopXv_def, horizEdge_def, vertEdge_def, configS1_apply]⟩

/-- Loop magnetizations $(M_h, M_v) = (-L_x, -L_y + 2)$ on $S_3 = X_h S_1$. -/
theorem loopMag_configS3 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    loopMagEh Lx Ly (configS3 Lx Ly) = -(Lx : ℂ) ∧
    loopMagEv Lx Ly (configS3 Lx Ly) = -(Ly : ℂ) + 2 :=
  ⟨by rw [loopMagEh_eq_sum_fin]; simp [spinAtC_def, spinAt_def, configS3_def, flipEdges_apply,
     dualLoopXh_def, horizEdge_def, vertEdge_def, configS1_apply],
   by rw [loopMagEv_eq_sum_fin]; simp_rw [spinAtC_configS3_vert]; exact sum_fin_ite_zero⟩

/-- Loop magnetizations $(M_h, M_v) = (-L_x + 2, -L_y + 2)$ on $S_4 = X_h X_v S_1$. -/
theorem loopMag_configS4 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    loopMagEh Lx Ly (configS4 Lx Ly) = -(Lx : ℂ) + 2 ∧
    loopMagEv Lx Ly (configS4 Lx Ly) = -(Ly : ℂ) + 2 :=
  ⟨by rw [loopMagEh_eq_sum_fin]; simp_rw [show ∀ x : Fin Lx, spinAtC (configS4 Lx Ly)
        (horizEdge x 0) = spinAtC (configS2 Lx Ly) (horizEdge x 0) by
        intro x; rw [spinAtC_def, spinAtC_def, spinAt_def, spinAt_def, configS4_def,
          flipEdges_apply]; simp [dualLoopXh_def, horizEdge_def, vertEdge_def],
        spinAtC_configS2_horiz]
      exact sum_fin_ite_zero,
   by rw [loopMagEv_eq_sum_fin]; simp_rw [show ∀ y : Fin Ly, spinAtC (configS4 Lx Ly)
        (vertEdge (-1) y) = spinAtC (configS3 Lx Ly) (vertEdge (-1) y) by
        intro y; rw [spinAtC_def, spinAtC_def, spinAt_def, spinAt_def, configS4_def, configS3_def,
          configS2_def, flipEdges_apply, flipEdges_apply, flipEdges_apply]
        simp [dualLoopXv_def, horizEdge_def, vertEdge_def], spinAtC_configS3_vert]
      exact sum_fin_ite_zero⟩

private lemma mod_four_three_odd_and_nat {L : ℕ} (h : L ≡ 3 [MOD 4]) :
    Odd L ∧ ∃ k : ℕ, L = 4 * k + 3 :=
  ⟨⟨2 * (L / 4) + 1, by have : L % 4 = 3 := h; omega⟩, ⟨L / 4, by have : L % 4 = 3 := h; omega⟩⟩

private lemma cosh_triple_shift_sign (a b c : ℂ) (sx sy sz : ℤ) (hev : sx + sy + sz = 2 * sz) :
    (2 * Complex.cosh (a + (sx : ℂ) * (Real.pi * Complex.I))) *
      (2 * Complex.cosh (b + (sy : ℂ) * (Real.pi * Complex.I))) *
      (2 * Complex.cosh (c + (sz : ℂ) * (Real.pi * Complex.I))) =
    8 * (Complex.cosh a * Complex.cosh b * Complex.cosh c) := by
  have hsign : (-1 : ℂ) ^ sx * (-1 : ℂ) ^ sy * (-1 : ℂ) ^ sz = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hev,
      zpow_mul]; norm_num
  rw [cosh_add_int_mul_pi_I, cosh_add_int_mul_pi_I, cosh_add_int_mul_pi_I]
  linear_combination (8 * (Complex.cosh a * Complex.cosh b * Complex.cosh c)) * hsign

private lemma nonLocalRbmWave_quarterPi_eq (bx «by» bz : ℂ) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) (S : SpinConfig Lx Ly) {mh mv : ℂ}
    (a b c sgn : ℂ) (hmh : loopMagEh Lx Ly S = mh) (hmv : loopMagEv Lx Ly S = mv)
    (hdeng : frrbmWave dengIsotropicParams Lx Ly S = sgn * (4 : ℂ) ^ (Lx * Ly))
    (hshift : ∀ kx ky : ℕ, (Lx : ℂ) = 4 * (kx : ℂ) + 3 → (Ly : ℂ) = 4 * (ky : ℂ) + 3 →
      ∃ sx sy sz : ℤ,
        bx + (Real.pi / 4 : ℂ) * Complex.I * mh = a + (sx : ℂ) * (Real.pi * Complex.I) ∧
        «by» + (Real.pi / 4 : ℂ) * Complex.I * mv = b + (sy : ℂ) * (Real.pi * Complex.I) ∧
        bz + (Real.pi / 4 : ℂ) * Complex.I * (mh + mv) = c + (sz : ℂ) * (Real.pi * Complex.I) ∧
        sx + sy + sz = 2 * sz) :
    nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly S =
      (8 * (2 : ℂ) ^ (2 * (Lx * Ly))) *
        (sgn * Complex.cosh a * Complex.cosh b * Complex.cosh c) := by
  obtain ⟨_, kx, hkx⟩ := mod_four_three_odd_and_nat hLx
  obtain ⟨_, ky, hky⟩ := mod_four_three_odd_and_nat hLy
  obtain ⟨sx, sy, sz, hargx, hargy, hargz, hev⟩ :=
    hshift kx ky (by exact_mod_cast hkx) (by exact_mod_cast hky)
  rw [nonLocalRbmWave_def, gammaHx_def, gammaHy_def, gammaHz_def,
    nonLocalRbmQuarterPiParams_bx, nonLocalRbmQuarterPiParams_by, nonLocalRbmQuarterPiParams_bz,
    nonLocalRbmQuarterPiParams_wx, nonLocalRbmQuarterPiParams_wy, nonLocalRbmQuarterPiParams_wz,
    hmh, hmv, hargx, hargy, hargz, cosh_triple_shift_sign a b c sx sy sz hev, hdeng,
    show (4 : ℂ) ^ (Lx * Ly) = (2 : ℂ) ^ (2 * (Lx * Ly)) by
      rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]]; ring

/-- **Exact Sector $|00\rangle$ Amplitude Formula (Equation (17) / `eqn:ratio_00`)**: on any
$(4k+3) \times (4m+3)$ torus (including $3 \times 3$), with $w_x = w_y = w_z = \frac{\pi}{4} i$,
$\Psi_M(S_1) = 8 \cdot 2^{2 L_x L_y} \bigl(-\cosh(b_x + \frac{\pi}{4}i)\cosh(b_y + \frac{\pi}{4}i)
\cosh(b_z + \frac{\pi}{2}i)\bigr)$. -/
theorem nonLocalRbmWave_sector00 (bx «by» bz : ℂ) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS1 Lx Ly) =
      (8 * (2 : ℂ) ^ (2 * (Lx * Ly))) *
        (-Complex.cosh (bx + (Real.pi / 4 : ℂ) * Complex.I) *
          Complex.cosh («by» + (Real.pi / 4 : ℂ) * Complex.I) *
          Complex.cosh (bz + (Real.pi / 2 : ℂ) * Complex.I)) :=
  (nonLocalRbmWave_quarterPi_eq bx «by» bz Lx Ly hLx hLy _ (bx + (Real.pi / 4 : ℂ) * Complex.I)
    («by» + (Real.pi / 4 : ℂ) * Complex.I) (bz + (Real.pi / 2 : ℂ) * Complex.I) (-1)
    (loopMag_configS1 Lx Ly).1 (loopMag_configS1 Lx Ly).2
    (by rw [(frrbmWave_dengIsotropic_odd_lattice_signs Lx Ly (mod_four_three_odd_and_nat hLx).1
      (mod_four_three_odd_and_nat hLy).1).1]; ring) fun kx ky hLxC hLyC ↦
    ⟨-((kx : ℤ) + 1), -((ky : ℤ) + 1), -((kx : ℤ) + (ky : ℤ) + 2), by rw [hLxC]; push_cast; ring,
      by rw [hLyC]; push_cast; ring, by rw [hLxC, hLyC]; push_cast; ring, by omega⟩).trans
    (by ring)

/-- **Exact Sector $|01\rangle$ Amplitude Formula (Equation (18) / `eqn:ratio_01`)**: on any
$(4k+3) \times (4m+3)$ torus, $\Psi_M(S_2) = 8 \cdot 2^{2 L_x L_y} \cosh(b_x - \frac{\pi}{4}i)
\cosh(b_y + \frac{\pi}{4}i)\cosh(b_z)$. -/
theorem nonLocalRbmWave_sector01 (bx «by» bz : ℂ) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS2 Lx Ly) =
      (8 * (2 : ℂ) ^ (2 * (Lx * Ly))) *
        (Complex.cosh (bx - (Real.pi / 4 : ℂ) * Complex.I) *
          Complex.cosh («by» + (Real.pi / 4 : ℂ) * Complex.I) * Complex.cosh bz) :=
  (nonLocalRbmWave_quarterPi_eq bx «by» bz Lx Ly hLx hLy _ (bx - (Real.pi / 4 : ℂ) * Complex.I)
    («by» + (Real.pi / 4 : ℂ) * Complex.I) bz 1
    (loopMag_configS2 Lx Ly).1 (loopMag_configS2 Lx Ly).2
    (by rw [(frrbmWave_dengIsotropic_odd_lattice_signs Lx Ly (mod_four_three_odd_and_nat hLx).1
      (mod_four_three_odd_and_nat hLy).1).2.1]; ring) fun kx ky hLxC hLyC ↦
    ⟨-(kx : ℤ), -((ky : ℤ) + 1), -((kx : ℤ) + (ky : ℤ) + 1), by rw [hLxC]; push_cast; ring,
      by rw [hLyC]; push_cast; ring, by rw [hLxC, hLyC]; push_cast; ring, by omega⟩).trans
    (by ring)

/-- **Exact Sector $|10\rangle$ Amplitude Formula (Equation (19) / `eqn:ratio_10`)**: on any
$(4k+3) \times (4m+3)$ torus, $\Psi_M(S_3) = 8 \cdot 2^{2 L_x L_y} \cosh(b_x + \frac{\pi}{4}i)
\cosh(b_y - \frac{\pi}{4}i)\cosh(b_z)$. -/
theorem nonLocalRbmWave_sector10 (bx «by» bz : ℂ) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS3 Lx Ly) =
      (8 * (2 : ℂ) ^ (2 * (Lx * Ly))) *
        (Complex.cosh (bx + (Real.pi / 4 : ℂ) * Complex.I) *
          Complex.cosh («by» - (Real.pi / 4 : ℂ) * Complex.I) * Complex.cosh bz) :=
  (nonLocalRbmWave_quarterPi_eq bx «by» bz Lx Ly hLx hLy _ (bx + (Real.pi / 4 : ℂ) * Complex.I)
    («by» - (Real.pi / 4 : ℂ) * Complex.I) bz 1
    (loopMag_configS3 Lx Ly).1 (loopMag_configS3 Lx Ly).2
    (by rw [(frrbmWave_dengIsotropic_odd_lattice_signs Lx Ly (mod_four_three_odd_and_nat hLx).1
      (mod_four_three_odd_and_nat hLy).1).2.2.1]; ring) fun kx ky hLxC hLyC ↦
    ⟨-((kx : ℤ) + 1), -(ky : ℤ), -((kx : ℤ) + (ky : ℤ) + 1), by rw [hLxC]; push_cast; ring,
      by rw [hLyC]; push_cast; ring, by rw [hLxC, hLyC]; push_cast; ring, by omega⟩).trans
    (by ring)

/-- **Exact Sector $|11\rangle$ Amplitude Formula (Equation (20) / `eqn:ratio_11`)**: on any
$(4k+3) \times (4m+3)$ torus,
$\Psi_M(S_4) = 8 \cdot 2^{2 L_x L_y} \bigl(-\cosh(b_x - \frac{\pi}{4}i)\cosh(b_y - \frac{\pi}{4}i)
\cosh(b_z - \frac{\pi}{2}i)\bigr)$. -/
theorem nonLocalRbmWave_sector11 (bx «by» bz : ℂ) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS4 Lx Ly) =
      (8 * (2 : ℂ) ^ (2 * (Lx * Ly))) *
        (-Complex.cosh (bx - (Real.pi / 4 : ℂ) * Complex.I) *
          Complex.cosh («by» - (Real.pi / 4 : ℂ) * Complex.I) *
          Complex.cosh (bz - (Real.pi / 2 : ℂ) * Complex.I)) :=
  (nonLocalRbmWave_quarterPi_eq bx «by» bz Lx Ly hLx hLy _ (bx - (Real.pi / 4 : ℂ) * Complex.I)
    («by» - (Real.pi / 4 : ℂ) * Complex.I) (bz - (Real.pi / 2 : ℂ) * Complex.I) (-1)
    (loopMag_configS4 Lx Ly).1 (loopMag_configS4 Lx Ly).2
    (by rw [(frrbmWave_dengIsotropic_odd_lattice_signs Lx Ly (mod_four_three_odd_and_nat hLx).1
      (mod_four_three_odd_and_nat hLy).1).2.2.2]; ring) fun kx ky hLxC hLyC ↦
    ⟨-(kx : ℤ), -(ky : ℤ), -((kx : ℤ) + (ky : ℤ)), by rw [hLxC]; push_cast; ring,
      by rw [hLyC]; push_cast; ring, by rw [hLxC, hLyC]; push_cast; ring, by omega⟩).trans
    (by ring)

/-- Full Hilbert-space basis decomposition of `nonLocalRbmState` on any $(4k+3) \times (4m+3)$
torus (Equations (15)–(20)): expresses $|\Psi_M\rangle$ explicitly as a linear combination of
$|00\rangle, |01\rangle, |10\rangle, |11\rangle$. -/
theorem nonLocalRbmState_eq_basis_expansion (bx «by» bz : ℂ) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmState (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly =
      (8 * (2 : ℂ) ^ (2 * (Lx * Ly))) •
        ((-Complex.cosh (bx + (Real.pi / 4 : ℂ) * Complex.I) *
            Complex.cosh («by» + (Real.pi / 4 : ℂ) * Complex.I) *
            Complex.cosh (bz + (Real.pi / 2 : ℂ) * Complex.I)) • groundBasis00 Lx Ly +
          (Complex.cosh (bx - (Real.pi / 4 : ℂ) * Complex.I) *
            Complex.cosh («by» + (Real.pi / 4 : ℂ) * Complex.I) *
            Complex.cosh bz) • groundBasis01 Lx Ly +
          (Complex.cosh (bx + (Real.pi / 4 : ℂ) * Complex.I) *
            Complex.cosh («by» - (Real.pi / 4 : ℂ) * Complex.I) *
            Complex.cosh bz) • groundBasis10 Lx Ly +
          (-Complex.cosh (bx - (Real.pi / 4 : ℂ) * Complex.I) *
            Complex.cosh («by» - (Real.pi / 4 : ℂ) * Complex.I) *
            Complex.cosh (bz - (Real.pi / 2 : ℂ) * Complex.I)) • groundBasis11 Lx Ly) := by
  have hLx2 : 2 ≤ Lx := by have : Lx % 4 = 3 := hLx; omega
  have hLy2 : 2 ≤ Ly := by have : Ly % 4 = 3 := hLy; omega
  have hexp := isToricGroundState_eq_basis_expansion hLx2 hLy2
    (nonLocalRbmState_isToricGroundState bx «by» bz Lx Ly hLx2 hLy2)
  simp only [nonLocalRbmState_apply] at hexp
  rw [nonLocalRbmWave_sector00 bx «by» bz Lx Ly hLx hLy,
    nonLocalRbmWave_sector01 bx «by» bz Lx Ly hLx hLy,
    nonLocalRbmWave_sector10 bx «by» bz Lx Ly hLx hLy,
    nonLocalRbmWave_sector11 bx «by» bz Lx Ly hLx hLy] at hexp
  rw [hexp]
  ext S
  simp
  ring

end

end Papers.arxiv_2407_01451
