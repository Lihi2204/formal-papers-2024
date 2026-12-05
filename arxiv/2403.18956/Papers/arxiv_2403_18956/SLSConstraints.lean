module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Yiheng Lin, Adam Wierman,
   Eric Mazumdar, "Characterizing Controllability and Observability for Systems with Locality,
   Communication, and Actuation Constraints", arXiv:2403.18956,
   https://arxiv.org/abs/2403.18956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18956.NetworkConstraints
public import Papers.arxiv_2403_18956.SLSParameterization

/-!
# Block Dynamics Operator $Z_{AB0}$ and Unrolled SLS Constraint Decomposition

This module formalizes the block dynamics-and-terminal operator $Z_{AB0}$, the unrolled linear
constraint system $(S_c, C_c)$ and its observability dual $(S_o, C_o)$, column-wise constraint
independence, and per-column decomposition $(S_i, C_i)$ from Lauren Conger, Yiheng Lin, Adam
Wierman, and Eric Mazumdar, *Characterizing Controllability and Observability for Systems with
Locality, Communication, and Actuation Constraints* (`arXiv:2403.18956v1`):

1. **Block dynamics operator $Z_{AB0}$**: `slsDynamicsMatrix`, `slsInitialTarget` ($[I; 0]$),
   `slsInitialVec` ($[x_0; 0]$), trajectory equivalence `slsDynamicsMatrix_mulVec_eq_iff`, and
   operator characterization `slsDynamicsMatrix_mul_fromRows_eq_iff`.
2. **Unrolled constraint system $(S_c, C_c)$ and observability dual $(S_o, C_o)$**:
   `slsConstraintMatrix`, `slsConstraintVector`, `slsConstraintMatrix_mulVec_add_eq_zero_iff`,
   `slsObsConstraintMatrix`, `slsObsConstraintVector`, and the unconstrained reduction lemma
   `slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff`.
3. **Per-column independence and decomposition**: owner column map `slsConstraintRowCol`,
   column-independence theorem `slsConstraintMatrix_independent_columns` (Lemma 2), decoupled
   column constraints `slsColConstraintMatrix` ($S_i$), `slsColConstraintVector` ($C_i$),
   `slsConstraintMatrix_mulVec_add_eq_zero_iff_forall_col`, column assembly `assembleCols`, and
   terminal-block extraction for `horizonControllabilityMatrix`.

## Main declarations

- `slsDynamicsMatrix`, `slsDynamicsMatrix_def`, `slsDynamicsMatrix_apply_inl`,
  `slsDynamicsMatrix_apply_inr`, `slsInitialTarget`, `slsInitialTarget_def`,
  `slsInitialTarget_apply`, `slsInitialVec`, `slsInitialVec_def`, `slsInitialVec_apply`,
  `slsInitialTarget_mulVec`, `slsDynamicsMatrix_mulVec_eq_iff`,
  `slsDynamicsMatrix_mul_fromRows_eq_iff`.
- `slsConstraintMatrix`, `slsConstraintMatrix_def`, `slsConstraintVector`,
  `slsConstraintVector_def`, `slsConstraintMatrix_mulVec_add_eq_zero_iff`,
  `slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff`, `slsObsConstraintMatrix`,
  `slsObsConstraintMatrix_def`, `slsObsConstraintVector`, `slsObsConstraintVector_def`.
- `slsConstraintRowCol`, `slsConstraintMatrix_eq_zero_of_ne_slsConstraintRowCol`,
  `slsConstraintMatrix_independent_columns`, `slsColConstraintMatrix`,
  `slsColConstraintMatrix_def`, `slsColConstraintMatrix_apply`, `slsColConstraintVector`,
  `slsColConstraintVector_def`, `slsColConstraintVector_apply`,
  `slsConstraintMatrix_mulVec_add_eq_zero_iff_forall_col`,
  `slsColConstraintMatrix_terminal_mulVec`, `slsColConstraintVector_terminal`, `assembleCols`,
  `assembleCols_def`, `assembleCols_apply`, `assembleCols_col`.

## Source correspondence

Formalizes `output.tex` (`arXiv:2403.18956v1`):
- Section 3:
  `slsConstraintMatrix`, `slsConstraintVector`, `slsConstraintMatrix_mulVec_add_eq_zero_iff`,
  `slsObsConstraintMatrix`, `slsObsConstraintVector`.
- Section 4.2, Lemma 2 and Step 1 of Algorithm 1: `slsConstraintMatrix_independent_columns`,
  `slsColConstraintMatrix`, `slsColConstraintVector`,
  `slsConstraintMatrix_mulVec_add_eq_zero_iff_forall_col`.
- Section 4.3 and Appendix A: `slsDynamicsMatrix`,
  `slsInitialTarget`, `slsInitialVec`, `slsDynamicsMatrix_mulVec_eq_iff`,
  `slsDynamicsMatrix_mul_fromRows_eq_iff`.

## Formalization Notes

Two minor display conventions in `arXiv:2403.18956v1` are resolved to match the surrounding
derivations and proofs:
- In Section 3 (unnumbered display following `\label{eq:controllability_SLS}`), the schematic
  blocks $(v_1, D_1)$ omit the $t = 0$ block $S_x[0] \vec{I}$, write $S_x[1] \vec{I}$ in place
  of $S_x[1] \hat{A} \vec{I}$, and omit the leading $S_x[T - 1]$ factor on the final $\hat{B}$
  block of $D_1$; `slsConstraintMatrix` and `slsConstraintVector` formalize the exact unrolled
  identity $S_x \vec{\phi}_x = v_1 + D_1 \vec{\phi}_u$ for
  $\phi_x = \mathrm{slsRolloutState}(A, B, T, \phi_u)$ used in Theorem 1 and Lemma 2.
- In Section 4.3, prose following the display of $Z_{AB0}$ writes
  $\mathbb{R}^{N_x T \times (N_x + N_u) T}$ for a block matrix with $T + 1$ block rows (one
  initial-state block $\phi_x(0) = I$ plus $T$ transition/terminal blocks up to $x_T = 0$);
  `slsDynamicsMatrix` uses row index `Fin (T + 1) × Fin N_x`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18956

open Matrix

/-! ### Block dynamics operator $Z_{AB0}$ -/

section DynamicsOperator
variable {N_x N_u T : ℕ}

/-- Block dynamics-and-terminal operator $Z_{AB0}$ enforcing $\phi_x(0) = I$,
$-A \phi_x(t) + \phi_x(t + 1) - B \phi_u(t) = 0$ ($t + 1 < T$), and
$-A \phi_x(T - 1) - B \phi_u(T - 1) = 0$. -/
noncomputable def slsDynamicsMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    Matrix (Fin (T + 1) × Fin N_x) ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) ℝ :=
  Matrix.of fun rj col ↦
    match col with
    | Sum.inl tk =>
      if rj.1.1 = tk.1.1 then (1 : Matrix (Fin N_x) (Fin N_x) ℝ) rj.2 tk.2
      else if tk.1.1 + 1 = rj.1.1 then -A rj.2 tk.2
      else 0
    | Sum.inr ta => if ta.1.1 + 1 = rj.1.1 then -B rj.2 ta.2 else 0

/-- Defining formula for `slsDynamicsMatrix`. -/
theorem slsDynamicsMatrix_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    slsDynamicsMatrix A B T =
      Matrix.of fun rj col ↦
        match col with
        | Sum.inl tk =>
          if rj.1.1 = tk.1.1 then (1 : Matrix (Fin N_x) (Fin N_x) ℝ) rj.2 tk.2
          else if tk.1.1 + 1 = rj.1.1 then -A rj.2 tk.2
          else 0
        | Sum.inr ta => if ta.1.1 + 1 = rj.1.1 then -B rj.2 ta.2 else 0 := rfl

@[simp, grind =]
theorem slsDynamicsMatrix_apply_inl (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (rj : Fin (T + 1) × Fin N_x) (tk : Fin T × Fin N_x) :
    slsDynamicsMatrix A B T rj (Sum.inl tk) =
      if rj.1.1 = tk.1.1 then (1 : Matrix (Fin N_x) (Fin N_x) ℝ) rj.2 tk.2
      else if tk.1.1 + 1 = rj.1.1 then -A rj.2 tk.2
      else 0 := rfl

@[simp, grind =]
theorem slsDynamicsMatrix_apply_inr (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (rj : Fin (T + 1) × Fin N_x) (ta : Fin T × Fin N_u) :
    slsDynamicsMatrix A B T rj (Sum.inr ta) =
      if ta.1.1 + 1 = rj.1.1 then -B rj.2 ta.2 else 0 := rfl

/-- Right-hand side block matrix $[I; 0]$ of the SLS operator equation $Z_{AB0} \phi = [I; 0]$. -/
def slsInitialTarget (N_x T : ℕ) : Matrix (Fin (T + 1) × Fin N_x) (Fin N_x) ℝ :=
  Matrix.of fun rj i ↦ if rj.1.1 = 0 then (1 : Matrix (Fin N_x) (Fin N_x) ℝ) rj.2 i else 0

/-- Defining formula for `slsInitialTarget`. -/
theorem slsInitialTarget_def (N_x T : ℕ) :
    slsInitialTarget N_x T =
      Matrix.of fun rj i ↦
        if rj.1.1 = 0 then (1 : Matrix (Fin N_x) (Fin N_x) ℝ) rj.2 i else 0 := rfl

@[simp, grind =]
theorem slsInitialTarget_apply (N_x T : ℕ) (rj : Fin (T + 1) × Fin N_x) (i : Fin N_x) :
    slsInitialTarget N_x T rj i =
      if rj.1.1 = 0 then (1 : Matrix (Fin N_x) (Fin N_x) ℝ) rj.2 i else 0 := rfl

/-- Right-hand side trajectory vector $[x_0; 0]$ of $Z_{AB0} \mathbf{s} = [x_0; 0]$. -/
def slsInitialVec (T : ℕ) (x₀ : Fin N_x → ℝ) : Fin (T + 1) × Fin N_x → ℝ :=
  fun rj ↦ if rj.1.1 = 0 then x₀ rj.2 else 0

/-- Defining formula for `slsInitialVec`. -/
theorem slsInitialVec_def (T : ℕ) (x₀ : Fin N_x → ℝ) :
    slsInitialVec T x₀ = fun rj ↦ if rj.1.1 = 0 then x₀ rj.2 else 0 := rfl

@[simp, grind =]
theorem slsInitialVec_apply (T : ℕ) (x₀ : Fin N_x → ℝ) (rj : Fin (T + 1) × Fin N_x) :
    slsInitialVec T x₀ rj = if rj.1.1 = 0 then x₀ rj.2 else 0 := rfl

/-- Applying `slsInitialTarget` to $x_0$ produces `slsInitialVec`. -/
@[simp]
theorem slsInitialTarget_mulVec (T : ℕ) (x₀ : Fin N_x → ℝ) :
    slsInitialTarget N_x T *ᵥ x₀ = slsInitialVec T x₀ := by
  ext ⟨r, j⟩; by_cases hr : r.1 = 0 <;> simp [mulVec, dotProduct, hr, Matrix.one_apply]

private theorem slsDynamicsMatrix_mulVec_zero_row (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (x_traj : Fin T × Fin N_x → ℝ)
    (u_traj : Fin T × Fin N_u → ℝ) (hT : 0 < T) (j : Fin N_x) :
    (slsDynamicsMatrix A B T *ᵥ Sum.elim x_traj u_traj) (⟨0, Nat.succ_pos T⟩, j) =
      x_traj (⟨0, hT⟩, j) := by
  conv_lhs => simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  have h1 : (∑ t : Fin T, ∑ k : Fin N_x,
      slsDynamicsMatrix A B T (⟨0, Nat.succ_pos T⟩, j) (Sum.inl (t, k)) * x_traj (t, k)) =
      x_traj (⟨0, hT⟩, j) := by
    rw [Finset.sum_eq_single ⟨0, hT⟩]
    · simp [Matrix.one_apply]
    · intro t _ ht; simp [show 0 ≠ t.1 from fun h ↦ ht (Fin.ext h.symm)]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have h2 : (∑ t : Fin T, ∑ a : Fin N_u,
      slsDynamicsMatrix A B T (⟨0, Nat.succ_pos T⟩, j) (Sum.inr (t, a)) * u_traj (t, a)) = 0 := by
    simp
  rw [h1, h2, add_zero]

private theorem slsDynamicsMatrix_mulVec_mid_row (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (x_traj : Fin T × Fin N_x → ℝ)
    (u_traj : Fin T × Fin N_u → ℝ) (t : Fin T) (ht : t.1 + 1 < T) (j : Fin N_x) :
    (slsDynamicsMatrix A B T *ᵥ Sum.elim x_traj u_traj)
        (⟨t.1 + 1, Nat.lt_succ_of_lt ht⟩, j) =
      x_traj (⟨t.1 + 1, ht⟩, j) - (A *ᵥ fun k ↦ x_traj (t, k)) j -
        (B *ᵥ fun a ↦ u_traj (t, a)) j := by
  let t1 : Fin T := ⟨t.1 + 1, ht⟩
  have htt1 : t ≠ t1 := by intro h; have := congrArg Fin.val h; dsimp [t1] at this; omega
  conv_lhs => simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  have h1 : (∑ τ : Fin T, ∑ k : Fin N_x,
      slsDynamicsMatrix A B T (⟨t.1 + 1, Nat.lt_succ_of_lt ht⟩, j) (Sum.inl (τ, k)) *
        x_traj (τ, k)) = x_traj (t1, j) - (A *ᵥ fun k ↦ x_traj (t, k)) j := by
    rw [← Finset.sum_subset (s₁ := {t1, t}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair htt1.symm]
      have h_t1 : (∑ k : Fin N_x,
          slsDynamicsMatrix A B T (⟨t.1 + 1, Nat.lt_succ_of_lt ht⟩, j) (Sum.inl (t1, k)) *
            x_traj (t1, k)) = x_traj (t1, j) := by simp [t1, Matrix.one_apply]
      have h_t : (∑ k : Fin N_x,
          slsDynamicsMatrix A B T (⟨t.1 + 1, Nat.lt_succ_of_lt ht⟩, j) (Sum.inl (t, k)) *
            x_traj (t, k)) = -(A *ᵥ fun k ↦ x_traj (t, k)) j := by
        simp [mulVec, dotProduct, ← Finset.sum_neg_distrib]
      rw [h_t1, h_t, sub_eq_add_neg]
    · intro τ _ hτ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, t1] at hτ
      simp [show t.1 + 1 ≠ τ.1 from fun h ↦ hτ.1 h.symm, hτ.2]
  have h2 : (∑ τ : Fin T, ∑ a : Fin N_u,
      slsDynamicsMatrix A B T (⟨t.1 + 1, Nat.lt_succ_of_lt ht⟩, j) (Sum.inr (τ, a)) *
        u_traj (τ, a)) = -(B *ᵥ fun a ↦ u_traj (t, a)) j := by
    rw [Finset.sum_eq_single t]
    · simp [mulVec, dotProduct, ← Finset.sum_neg_distrib]
    · intro τ _ hτ; simp [Fin.val_ne_of_ne hτ]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [h1, h2]
  ring

private theorem slsDynamicsMatrix_mulVec_last_row (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (x_traj : Fin T × Fin N_x → ℝ)
    (u_traj : Fin T × Fin N_u → ℝ) (hT : 0 < T) (j : Fin N_x) :
    (slsDynamicsMatrix A B T *ᵥ Sum.elim x_traj u_traj) (⟨T, Nat.lt_succ_self T⟩, j) =
      -(A *ᵥ fun k ↦ x_traj (⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩, k)) j -
        (B *ᵥ fun a ↦ u_traj (⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩, a)) j := by
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  conv_lhs => simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  have h1 : (∑ τ : Fin T, ∑ k : Fin N_x,
      slsDynamicsMatrix A B T (⟨T, Nat.lt_succ_self T⟩, j) (Sum.inl (τ, k)) * x_traj (τ, k)) =
      -(A *ᵥ fun k ↦ x_traj (tLast, k)) j := by
    rw [Finset.sum_eq_single tLast]
    · simp [show T ≠ tLast.1 by dsimp [tLast]; omega,
        show tLast.1 + 1 = T by dsimp [tLast]; omega, mulVec, dotProduct, ← Finset.sum_neg_distrib]
    · intro τ _ hτ
      simp [show T ≠ τ.1 by have := τ.2; omega,
        show τ.1 + 1 ≠ T from fun h ↦ hτ (Fin.ext (by dsimp [tLast]; omega))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have h2 : (∑ τ : Fin T, ∑ a : Fin N_u,
      slsDynamicsMatrix A B T (⟨T, Nat.lt_succ_self T⟩, j) (Sum.inr (τ, a)) * u_traj (τ, a)) =
      -(B *ᵥ fun a ↦ u_traj (tLast, a)) j := by
    rw [Finset.sum_eq_single tLast]
    · simp [show tLast.1 + 1 = T by dsimp [tLast]; omega, mulVec, dotProduct,
        ← Finset.sum_neg_distrib]
    · intro τ _ hτ; simp [show τ.1 + 1 ≠ T from fun h ↦ hτ (Fin.ext (by dsimp [tLast]; omega))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [h1, h2]
  ring

/-- Trajectory-level characterization of $Z_{AB0} \mathbf{s} = [x_0; 0]$ in terms of
`Matrix.controlTrajectory` and zero terminal state at horizon $T$. -/
theorem slsDynamicsMatrix_mulVec_eq_iff (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (x_traj : Fin T × Fin N_x → ℝ)
    (u_traj : Fin T × Fin N_u → ℝ) (x₀ : Fin N_x → ℝ) :
    slsDynamicsMatrix A B T *ᵥ Sum.elim x_traj u_traj = slsInitialVec T x₀ ↔
      (∀ t : Fin T,
        (fun j ↦ x_traj (t, j)) =
          controlTrajectory A B x₀
            (fun k ↦ if hk : k < T then fun a ↦ u_traj (⟨k, hk⟩, a) else 0) t.1) ∧
        controlTrajectory A B x₀
          (fun k ↦ if hk : k < T then fun a ↦ u_traj (⟨k, hk⟩, a) else 0) T = 0 := by
  let uExt : ℕ → Fin N_u → ℝ := fun k ↦ if hk : k < T then fun a ↦ u_traj (⟨k, hk⟩, a) else 0
  change _ ↔ (∀ t : Fin T, (fun j ↦ x_traj (t, j)) = controlTrajectory A B x₀ uExt t.1) ∧
    controlTrajectory A B x₀ uExt T = 0
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine ⟨fun h ↦ ⟨fun t ↦ Fin.elim0 t, ?_⟩, fun ⟨_, h0⟩ ↦ ?_⟩
    · ext j; simpa [mulVec, dotProduct, slsInitialVec_apply] using
        (congrFun h (⟨0, Nat.succ_pos 0⟩, j)).symm
    · ext ⟨r, j⟩; fin_cases r
      simpa [mulVec, dotProduct, slsInitialVec_apply] using (congrFun h0 j).symm
  · refine ⟨fun h ↦ ?_, fun ⟨htraj, hterm⟩ ↦ ?_⟩
    · have h0 : (fun j ↦ x_traj (⟨0, hT⟩, j)) = x₀ := by
        ext j
        have hj := congrFun h (⟨0, Nat.succ_pos T⟩, j)
        rw [slsDynamicsMatrix_mulVec_zero_row A B x_traj u_traj hT j] at hj
        simpa [slsInitialVec_apply] using hj
      have hstep : ∀ (t : Fin T) (ht : t.1 + 1 < T),
          (fun j ↦ x_traj (⟨t.1 + 1, ht⟩, j)) =
            A *ᵥ (fun j ↦ x_traj (t, j)) + B *ᵥ (fun a ↦ u_traj (t, a)) := fun t ht ↦ by
        ext j
        have hj := congrFun h (⟨t.1 + 1, Nat.lt_succ_of_lt ht⟩, j)
        rw [slsDynamicsMatrix_mulVec_mid_row A B x_traj u_traj t ht j, slsInitialVec_apply] at hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Pi.add_apply] at hj ⊢
        linarith
      have htraj : ∀ t : Fin T, (fun j ↦ x_traj (t, j)) = controlTrajectory A B x₀ uExt t.1 := by
        rintro ⟨k, hk⟩
        induction k with
        | zero => simpa using h0
        | succ k ih =>
          have hkT : k < T := Nat.lt_of_succ_lt hk
          rw [hstep ⟨k, hkT⟩ hk, ih hkT, controlTrajectory_succ]
          simp [uExt, hkT]
      refine ⟨htraj, ?_⟩
      let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
      have hlast : A *ᵥ (fun j ↦ x_traj (tLast, j)) + B *ᵥ (fun a ↦ u_traj (tLast, a)) = 0 := by
        ext j
        have hj := congrFun h (⟨T, Nat.lt_succ_self T⟩, j)
        rw [slsDynamicsMatrix_mulVec_last_row A B x_traj u_traj hT j, slsInitialVec_apply] at hj
        simp only [Nat.ne_of_gt hT, ↓reduceIte, Pi.add_apply, Pi.zero_apply] at hj ⊢
        linarith
      rw [congrArg (controlTrajectory A B x₀ uExt)
        (show T = tLast.1 + 1 by dsimp [tLast]; omega), controlTrajectory_succ, ← htraj tLast]
      simpa [uExt, tLast, Nat.sub_lt hT Nat.one_pos] using hlast
    · ext ⟨⟨r, hr⟩, j⟩
      by_cases hr0 : r = 0
      · subst hr0
        rw [slsDynamicsMatrix_mulVec_zero_row A B x_traj u_traj hT j]
        simpa [slsInitialVec_apply] using congrFun (htraj ⟨0, hT⟩) j
      · by_cases hrT : r < T
        · let t : Fin T := ⟨r - 1, by omega⟩
          have ht : t.1 + 1 < T := by dsimp [t]; omega
          have hrow : (⟨r, hr⟩ : Fin (T + 1)) = ⟨t.1 + 1, Nat.lt_succ_of_lt ht⟩ :=
            Fin.ext (by dsimp [t]; omega)
          rw [hrow, slsDynamicsMatrix_mulVec_mid_row A B x_traj u_traj t ht j, slsInitialVec_apply]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have h1 := congrFun (htraj ⟨t.1 + 1, ht⟩) j
          have hu : uExt t.1 = fun a ↦ u_traj (t, a) := by simp [uExt, t.2]
          rw [controlTrajectory_succ, ← htraj t, hu, Pi.add_apply] at h1
          linarith
        · have hr_eq : r = T := by omega
          cases hr_eq
          rw [slsDynamicsMatrix_mulVec_last_row A B x_traj u_traj hT j, slsInitialVec_apply]
          simp only [Nat.ne_of_gt hT, ↓reduceIte]
          let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
          have hlast : controlTrajectory A B x₀ uExt (tLast.1 + 1) = 0 :=
            (congrArg (controlTrajectory A B x₀ uExt)
              (show tLast.1 + 1 = T by dsimp [tLast]; omega)).trans hterm
          have hu : uExt tLast.1 = fun a ↦ u_traj (tLast, a) := by simp [uExt, tLast.2]
          rw [controlTrajectory_succ, ← htraj tLast, hu] at hlast
          have hj := congrFun hlast j
          simp only [Pi.add_apply, Pi.zero_apply] at hj
          linarith

/-- Closed-loop operator characterization of $Z_{AB0} \phi = [I; 0]$: for all $N_x, N_u, T \in
\mathbb{N}$, `slsDynamicsMatrix A B T * Matrix.fromRows ϕ_x ϕ_u = slsInitialTarget N_x T` holds
iff `IsSLSClosedLoop A B T ϕ_x ϕ_u` and `slsTerminalState A B T ϕ_u = 0`. -/
theorem slsDynamicsMatrix_mul_fromRows_eq_iff (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsDynamicsMatrix A B T * Matrix.fromRows ϕ_x ϕ_u = slsInitialTarget N_x T ↔
      IsSLSClosedLoop A B T ϕ_x ϕ_u ∧ slsTerminalState A B T ϕ_u = 0 := by
  have hcol : slsDynamicsMatrix A B T * Matrix.fromRows ϕ_x ϕ_u = slsInitialTarget N_x T ↔
      ∀ x₀ : Fin N_x → ℝ,
        slsDynamicsMatrix A B T *ᵥ Sum.elim (ϕ_x *ᵥ x₀) (ϕ_u *ᵥ x₀) = slsInitialVec T x₀ := by
    refine ⟨fun h x₀ ↦ ?_, fun h ↦ Matrix.ext_of_mulVec_single fun i ↦ ?_⟩
    · rw [← slsInitialTarget_mulVec T x₀, ← h, ← mulVec_mulVec, fromRows_mulVec]
    · have hi := h (Pi.single i 1)
      rwa [← fromRows_mulVec, mulVec_mulVec, ← slsInitialTarget_mulVec] at hi
  rw [hcol]
  have hu_eq : ∀ (x₀ : Fin N_x → ℝ) (k : ℕ),
      (if hk : k < T then fun a ↦ (ϕ_u *ᵥ x₀) (⟨k, hk⟩, a) else 0) =
        (if hk : k < T then slsInputBlock ϕ_u ⟨k, hk⟩ *ᵥ x₀ else 0) := fun x₀ k ↦ by
    by_cases hk : k < T
    · simp only [hk, ↓reduceDIte]; ext a; simp [mulVec, dotProduct, slsInputBlock_apply]
    · simp [hk]
  refine ⟨fun h ↦ ?_, fun ⟨hCL, hterm⟩ x₀ ↦ ?_⟩
  · have hCL : IsSLSClosedLoop A B T ϕ_x ϕ_u := by
      rw [isSLSClosedLoop_iff_eq_slsRolloutState]
      refine slsStateBlock_ext_iff.mpr fun t ↦ Matrix.ext_of_mulVec_single fun i ↦ ?_
      have hx := (slsDynamicsMatrix_mulVec_eq_iff A B (ϕ_x *ᵥ Pi.single i 1)
        (ϕ_u *ᵥ Pi.single i 1) (Pi.single i 1)).mp (h (Pi.single i 1))
      have ht := hx.1 t
      simp_rw [hu_eq] at ht
      rw [controlTrajectory_eq_slsStateBlock (isSLSClosedLoop_slsRolloutState A B T ϕ_u)] at ht
      ext j
      simpa [mulVec, dotProduct, slsStateBlock_apply] using congrFun ht j
    refine ⟨hCL, Matrix.ext_of_mulVec_single fun i ↦ ?_⟩
    have hx := (slsDynamicsMatrix_mulVec_eq_iff A B (ϕ_x *ᵥ Pi.single i 1)
      (ϕ_u *ᵥ Pi.single i 1) (Pi.single i 1)).mp (h (Pi.single i 1))
    have h0 := hx.2
    simp_rw [hu_eq] at h0
    rw [controlTrajectory_horizon_eq_slsTerminalState] at h0
    rw [zero_mulVec]; exact h0
  · rw [slsDynamicsMatrix_mulVec_eq_iff]
    simp_rw [hu_eq]
    refine ⟨fun t ↦ ?_, ?_⟩
    · rw [controlTrajectory_eq_slsStateBlock hCL]
      ext j; simp [mulVec, dotProduct, slsStateBlock_apply]
    · rw [controlTrajectory_horizon_eq_slsTerminalState, hterm, zero_mulVec]

end DynamicsOperator

/-! ### Unrolled constraint system $(S_c, C_c)$ and per-column constraint decomposition -/

section UnrolledConstraints
variable {N_x N_u N_y T : ℕ} {r_x r_u : Type*}

/-- Unrolled linear constraint matrix $S_c = [S_u; D_1; D_2]$ on $\vec{\phi}_u$. -/
noncomputable def slsConstraintMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    Matrix (r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x)) (Fin N_x × (Fin T × Fin N_u)) ℝ :=
  Matrix.fromRows S_u
    (Matrix.fromRows (S_x * hatMul (slsRolloutInputMatrix A B T) (Fin N_x))
      (hatMul (horizonControllabilityMatrix A B T) (Fin N_x)))

/-- Defining block-row formula for `slsConstraintMatrix`. -/
theorem slsConstraintMatrix_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    slsConstraintMatrix A B T S_x S_u =
      Matrix.fromRows S_u
        (Matrix.fromRows (S_x * hatMul (slsRolloutInputMatrix A B T) (Fin N_x))
          (hatMul (horizonControllabilityMatrix A B T) (Fin N_x))) := rfl

/-- Unrolled affine offset vector $C_c = [0; v_1; \hat{A}^T \vec{I}]$. -/
noncomputable def slsConstraintVector (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ) :
    r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x) → ℝ :=
  Sum.elim (0 : r_u → ℝ)
    (Sum.elim
      (S_x *ᵥ Matrix.vec (Matrix.of fun (tj : Fin T × Fin N_x) (i : Fin N_x) ↦ (A ^ tj.1.1) tj.2 i))
      (Matrix.vec (A ^ T)))

/-- Defining block formula for `slsConstraintVector`. -/
theorem slsConstraintVector_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ) :
    slsConstraintVector (r_u := r_u) A T S_x =
      Sum.elim (0 : r_u → ℝ)
        (Sum.elim
          (S_x *ᵥ Matrix.vec
            (Matrix.of fun (tj : Fin T × Fin N_x) (i : Fin N_x) ↦ (A ^ tj.1.1) tj.2 i))
          (Matrix.vec (A ^ T))) := rfl

/-- Observability dual constraint matrix $S_o(A, C, T, S_x, S_u) = S_c(A^\top, C^\top, T, S_x,
S_u)$. -/
noncomputable def slsObsConstraintMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) :
    Matrix (r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x)) (Fin N_x × (Fin T × Fin N_y)) ℝ :=
  slsConstraintMatrix Aᵀ Cᵀ T S_x S_u

/-- Defining transpose-duality formula for `slsObsConstraintMatrix`. -/
theorem slsObsConstraintMatrix_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) :
    slsObsConstraintMatrix A C T S_x S_u = slsConstraintMatrix Aᵀ Cᵀ T S_x S_u := rfl

/-- Observability dual affine offset vector $C_o(A, T, S_x) = C_c(A^\top, T, S_x)$. -/
noncomputable def slsObsConstraintVector (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ) :
    r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x) → ℝ :=
  slsConstraintVector Aᵀ T S_x

/-- Defining transpose-duality formula for `slsObsConstraintVector`. -/
theorem slsObsConstraintVector_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ) :
    slsObsConstraintVector (r_u := r_u) A T S_x = slsConstraintVector Aᵀ T S_x := rfl

/-- Exact equivalence of $S_c \vec{\phi}_u + C_c = 0$ with $S_u \vec{\phi}_u = 0$,
$S_x \vec{\phi}_x = 0$, and `slsTerminalState A B T ϕ_u = 0`. -/
theorem slsConstraintMatrix_mulVec_add_eq_zero_iff (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 ↔
      S_u *ᵥ Matrix.vec ϕ_u = 0 ∧
        S_x *ᵥ Matrix.vec (slsRolloutState A B T ϕ_u) = 0 ∧
        slsTerminalState A B T ϕ_u = 0 := by
  rw [slsConstraintMatrix_def, slsConstraintVector_def, fromRows_mulVec, fromRows_mulVec,
    ← mulVec_mulVec, hatMul_mulVec_vec, hatMul_mulVec_vec]
  have hroll : (S_x *ᵥ Matrix.vec (slsRolloutInputMatrix A B T * ϕ_u)) +
      S_x *ᵥ Matrix.vec
        (Matrix.of fun (tj : Fin T × Fin N_x) (i : Fin N_x) ↦ (A ^ tj.1.1) tj.2 i) =
      S_x *ᵥ Matrix.vec (slsRolloutState A B T ϕ_u) := by
    rw [← slsRolloutState_zero (N_u := N_u) A B T, add_comm, ← mulVec_add, ← vec_add,
      ← slsRolloutState_eq_zero_add_mul]
  have hterm : Matrix.vec (horizonControllabilityMatrix A B T * ϕ_u) + Matrix.vec (A ^ T) =
      Matrix.vec (slsTerminalState A B T ϕ_u) := by
    rw [add_comm, ← vec_add, ← slsTerminalState_def]
  have hsum : Sum.elim (S_u *ᵥ Matrix.vec ϕ_u)
        (Sum.elim (S_x *ᵥ Matrix.vec (slsRolloutInputMatrix A B T * ϕ_u))
          (Matrix.vec (horizonControllabilityMatrix A B T * ϕ_u))) +
      Sum.elim (0 : r_u → ℝ)
        (Sum.elim
          (S_x *ᵥ Matrix.vec
            (Matrix.of fun (tj : Fin T × Fin N_x) (i : Fin N_x) ↦ (A ^ tj.1.1) tj.2 i))
          (Matrix.vec (A ^ T))) =
      Sum.elim (S_u *ᵥ Matrix.vec ϕ_u)
        (Sum.elim (S_x *ᵥ Matrix.vec (slsRolloutState A B T ϕ_u))
          (Matrix.vec (slsTerminalState A B T ϕ_u))) := by
    ext (ku | kx | ij)
    · simp
    · exact congrFun hroll kx
    · exact congrFun hterm ij
  rw [hsum]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · ext ku; exact congrFun h (Sum.inl ku)
  · ext kx; exact congrFun h (Sum.inr (Sum.inl kx))
  · rw [← vec_eq_zero_iff]; ext ij; exact congrFun h (Sum.inr (Sum.inr ij))
  · ext (ku | kx | ij)
    · exact congrFun h1 ku
    · exact congrFun h2 kx
    · simp [h3]

/-- When $S_x = 0$ and $S_u = 0$, $S_c \vec{\phi}_u + C_c = 0$ reduces to
`slsTerminalState A B T ϕ_u = 0`. -/
@[simp]
theorem slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsConstraintMatrix A B T (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) *ᵥ Matrix.vec ϕ_u +
      slsConstraintVector A T (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ) = 0 ↔
      slsTerminalState A B T ϕ_u = 0 := by
  simp [slsConstraintMatrix_mulVec_add_eq_zero_iff]

/-- Canonical column index $i \in \mathrm{Fin}\,N_x$ owning row $k$ of $S_c$ under
`IsRowSelector S_x` and `IsRowSelector S_u`. -/
noncomputable def slsConstraintRowCol {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x) → Fin N_x
  | Sum.inl ku => (isRowSelector_iff.mp hSu ku).choose.1
  | Sum.inr (Sum.inl kx) => (isRowSelector_iff.mp hSx kx).choose.1
  | Sum.inr (Sum.inr ij) => ij.1

/-- Outside its owner column `slsConstraintRowCol hSx hSu k`, row $k$ of `slsConstraintMatrix`
vanishes identically. -/
theorem slsConstraintMatrix_eq_zero_of_ne_slsConstraintRowCol (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (k : r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x)) {j : Fin N_x}
    (hj : j ≠ slsConstraintRowCol hSx hSu k) (v : Fin T × Fin N_u) :
    slsConstraintMatrix A B T S_x S_u k (j, v) = 0 := by
  rcases k with ku | kx | ⟨i₀, j₀⟩
  · exact (isRowSelector_iff.mp hSu ku).choose_spec (j, v) fun h ↦ hj (congrArg Prod.fst h)
  · simp only [slsConstraintMatrix_def, fromRows_apply_inr, fromRows_apply_inl, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨i', tx⟩ _ ↦ ?_
    by_cases hi' : i' = j
    · subst hi'
      have h0 : S_x kx (i', tx) = 0 :=
        (isRowSelector_iff.mp hSx kx).choose_spec (i', tx) fun h ↦ hj (congrArg Prod.fst h)
      simp [h0]
    · simp [hatMul_apply, hi']
  · simp only [slsConstraintMatrix_def, fromRows_apply_inr, hatMul_apply, ite_eq_right_iff]
    exact fun hij ↦ (hj hij.symm).elim

/-- Column-independence of the unrolled SLS constraints: when $S_x$ and $S_u$ satisfy
`IsRowSelector`, no single row $k$ of $S_c$ has nonzero entries in two distinct state columns
$\Phi_i$ and $\Phi_j$ ($i \ne j$). -/
theorem slsConstraintMatrix_independent_columns (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (k : r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x)) {i j : Fin N_x} (hij : i ≠ j)
    (hi : ∃ u : Fin T × Fin N_u, slsConstraintMatrix A B T S_x S_u k (i, u) ≠ 0) :
    ∀ v : Fin T × Fin N_u, slsConstraintMatrix A B T S_x S_u k (j, v) = 0 := by
  rcases hi with ⟨u, hu⟩
  have hi_eq : i = slsConstraintRowCol hSx hSu k := by_contra fun hne ↦
    hu (slsConstraintMatrix_eq_zero_of_ne_slsConstraintRowCol A B hSx hSu k hne u)
  exact slsConstraintMatrix_eq_zero_of_ne_slsConstraintRowCol A B hSx hSu k
    (fun hj ↦ hij (hi_eq.trans hj.symm))

/-- Per-column linear constraint matrix $S_i$ acting on $\Phi_i = \phi_u(:, i)$. -/
noncomputable def slsColConstraintMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    Matrix {k : r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x) // slsConstraintRowCol hSx hSu k = i}
      (Fin T × Fin N_u) ℝ :=
  Matrix.of fun k u ↦ slsConstraintMatrix A B T S_x S_u k.1 (i, u)

/-- Defining formula for `slsColConstraintMatrix`. -/
theorem slsColConstraintMatrix_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    slsColConstraintMatrix A B T S_x S_u hSx hSu i =
      Matrix.of fun k u ↦ slsConstraintMatrix A B T S_x S_u k.1 (i, u) := rfl

@[simp, grind =]
theorem slsColConstraintMatrix_apply (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x)
    (k : {k : r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x) // slsConstraintRowCol hSx hSu k = i})
    (u : Fin T × Fin N_u) :
    slsColConstraintMatrix A B T S_x S_u hSx hSu i k u =
      slsConstraintMatrix A B T S_x S_u k.1 (i, u) := rfl

/-- Per-column affine offset vector $C_i$ in the decoupled system $S_i \Phi_i + C_i = 0$. -/
noncomputable def slsColConstraintVector (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    {k : r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x) // slsConstraintRowCol hSx hSu k = i} → ℝ :=
  fun k ↦ slsConstraintVector A T S_x k.1

/-- Defining formula for `slsColConstraintVector`. -/
theorem slsColConstraintVector_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    slsColConstraintVector A T S_x hSx hSu i = fun k ↦ slsConstraintVector A T S_x k.1 := rfl

@[simp, grind =]
theorem slsColConstraintVector_apply (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x)
    (k : {k : r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x) // slsConstraintRowCol hSx hSu k = i}) :
    slsColConstraintVector A T S_x hSx hSu i k = slsConstraintVector A T S_x k.1 := rfl

/-- Evaluating row `Sum.inr (Sum.inr (i, j))` of `slsColConstraintMatrix ... i *ᵥ v` recovers
`(horizonControllabilityMatrix A B T *ᵥ v) j`. -/
theorem slsColConstraintMatrix_terminal_mulVec (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (v : Fin T × Fin N_u → ℝ) (i j : Fin N_x) :
    (slsColConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ v) ⟨Sum.inr (Sum.inr (i, j)), rfl⟩ =
      (horizonControllabilityMatrix A B T *ᵥ v) j := by
  simp [mulVec, dotProduct, slsColConstraintMatrix_apply, slsConstraintMatrix_def]

/-- Evaluating row `Sum.inr (Sum.inr (i, j))` of `slsColConstraintVector ... i` recovers
`(A ^ T) j i`. -/
theorem slsColConstraintVector_terminal (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i j : Fin N_x) :
    slsColConstraintVector A T S_x hSx hSu i ⟨Sum.inr (Sum.inr (i, j)), rfl⟩ = (A ^ T) j i := by
  simp [slsColConstraintVector_apply, slsConstraintVector_def, Matrix.vec]

/-- Assemble column vectors `Φ : Fin N_x → (Fin T × Fin N_u → ℝ)` into a single matrix
`Matrix (Fin T × Fin N_u) (Fin N_x) ℝ`. -/
def assembleCols (Φ : Fin N_x → (Fin T × Fin N_u) → ℝ) : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ :=
  Matrix.of fun u i ↦ Φ i u

/-- Defining formula for `assembleCols`. -/
theorem assembleCols_def (Φ : Fin N_x → (Fin T × Fin N_u) → ℝ) :
    assembleCols Φ = Matrix.of fun u i ↦ Φ i u := rfl

@[simp, grind =]
theorem assembleCols_apply (Φ : Fin N_x → (Fin T × Fin N_u) → ℝ)
    (u : Fin T × Fin N_u) (i : Fin N_x) :
    assembleCols Φ u i = Φ i u := rfl

/-- Extracting column `i` of `assembleCols Φ` recovers `Φ i`. -/
theorem assembleCols_col (Φ : Fin N_x → (Fin T × Fin N_u) → ℝ) (i : Fin N_x) :
    (fun u ↦ assembleCols Φ u i) = Φ i := rfl

/-- Exact per-column constraint decoupling: under `IsRowSelector S_x` and `IsRowSelector S_u`,
$S_c \vec{\phi}_u + C_c = 0$ holds iff $S_i \Phi_i + C_i = 0$ for all $i \in \mathrm{Fin}\,N_x$. -/
theorem slsConstraintMatrix_mulVec_add_eq_zero_iff_forall_col
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 ↔
      ∀ i : Fin N_x,
        slsColConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ (fun u ↦ ϕ_u u i) +
          slsColConstraintVector A T S_x hSx hSu i = 0 := by
  have hrow : ∀ k : r_u ⊕ r_x ⊕ (Fin N_x × Fin N_x),
      (slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u +
          slsConstraintVector (r_u := r_u) A T S_x) k =
        (slsColConstraintMatrix A B T S_x S_u hSx hSu (slsConstraintRowCol hSx hSu k) *ᵥ
            (fun u ↦ ϕ_u u (slsConstraintRowCol hSx hSu k)) +
          slsColConstraintVector A T S_x hSx hSu (slsConstraintRowCol hSx hSu k)) ⟨k, rfl⟩ := by
    intro k
    simp only [Pi.add_apply, mulVec, dotProduct, slsColConstraintMatrix_apply,
      slsColConstraintVector_apply]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (slsConstraintRowCol hSx hSu k)]
    · rfl
    · intro j _ hj
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [slsConstraintMatrix_eq_zero_of_ne_slsConstraintRowCol A B hSx hSu k hj v, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · ext ⟨k, hk⟩; subst hk; rw [← hrow k, h, Pi.zero_apply, Pi.zero_apply]
  · ext k; rw [hrow k, h (slsConstraintRowCol hSx hSu k), Pi.zero_apply, Pi.zero_apply]

end UnrolledConstraints

end Papers.arxiv_2403_18956
