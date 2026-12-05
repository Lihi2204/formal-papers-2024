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
public import Papers.arxiv_2407_16096.MechanicalLure
public import Papers.arxiv_2407_16096.HomogeneousCones
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Augmented Invariant Cones and Modified Invariant Cone Formulation

Formalization of Section 4 and Subsection 4.1 (Equations (27)–(40)) of Karoui & Leine
(`arXiv:2407.16096`):

- Unforced autonomous inhomogeneous `2CPL_n` vector fields and state-space augmentation to a
  homogeneous `2CPL_{n+1}` system via $\tilde{A}^\pm(\alpha)$.
- Exact matrix-exponential and $\varphi_1$-function solution of the augmented autonomous system
  (Saad 1992).
- Total mechanical energy in physical and transformed coordinates, quadratic scaling in
  $(x, v_\delta)$, and energy conservation along conservative $\ominus$-subsystem trajectories.
- Augmented invariant cone problem, gap-length scaling $\beta^* = \delta / v_{\delta,s}$,
  equivalence with the $(n+3)$-dimensional modified invariant cone (MIC) system, and periodic
  orbit closure.
- Subsection 4.1 monodromy matrix $\Phi = e^{t^+ \tilde{A}^+(\alpha)} e^{t^- \tilde{A}^-(\alpha)}$
  and its block upper-triangular structure.
-/

namespace Papers.arxiv_2407_16096

open scoped Matrix

section AutonomousAndAugmentation

variable {n : ℕ} [NeZero n]

/-- Unforced autonomous inhomogeneous `2CPL_n` vector field in Lur'e coordinates (Eq. (27)):
$\dot{x} = A^- x + \delta b$ for $x_0 < 0$ and $\dot{x} = A^+ x + \delta b$ for $x_0 \ge 0$. -/
public noncomputable def autonomousInhomogRHS
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (δ : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  if x 0 < 0 then A_neg *ᵥ x + δ • b else A_pos *ᵥ x + δ • b

/-- Evaluation of `autonomousInhomogRHS` in the negative subregion $\{x_0 < 0\}$. -/
@[simp]
public theorem autonomousInhomogRHS_of_neg {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {δ : ℝ} {x : Fin n → ℝ} (hx : x 0 < 0) :
    autonomousInhomogRHS A_neg A_pos b δ x = A_neg *ᵥ x + δ • b :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `autonomousInhomogRHS` in the nonnegative subregion $\{x_0 \ge 0\}$. -/
@[simp]
public theorem autonomousInhomogRHS_of_nonneg {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {δ : ℝ} {x : Fin n → ℝ} (hx : 0 ≤ x 0) :
    autonomousInhomogRHS A_neg A_pos b δ x = A_pos *ᵥ x + δ • b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Equivalence of `autonomousInhomogRHS` with `Dynamics.lurePWLField` when
$A^+ = A^- + c e_1^\top$ (Eq. (27)). -/
public theorem autonomousInhomogRHS_eq_lurePWLField
    (A_neg : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) :
    autonomousInhomogRHS A_neg (A_neg + Matrix.vecMulVec c (Pi.single 0 1)) b δ x =
      Dynamics.lurePWLField A_neg (δ • b) c x := by
  by_cases hx : x 0 < 0
  · rw [autonomousInhomogRHS_of_neg hx, Dynamics.lurePWLField_of_neg hx]
  · push Not at hx
    rw [autonomousInhomogRHS_of_nonneg hx, Dynamics.lurePWLField_of_nonneg hx]

/-- Unforced first-order Lur'e right-hand side (`lureForceVec = 0`, corresponding to $f = 0$)
splits into the two autonomous affine branches of Eq. (27). -/
public theorem lureFirstOrderRHS_unforced_eq_ite {N : ℕ} [NeZero N]
    (M C K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (k_n δ : ℝ)
    {f : Fin N → ℝ} (hf : lureForceVec M f w = 0) (α Ω t : ℝ)
    (x : Fin N ⊕ Fin N → ℝ) :
    lureFirstOrderRHS M C K w k_n δ f α Ω t x =
      if dotProduct stateBasisOne x < 0 then
        lureStateMatrixNeg M C K w α *ᵥ x + δ • lureGapVec M K w
      else
        lureStateMatrixPos M C K w k_n α *ᵥ x + δ • lureGapVec M K w := by
  rw [lureFirstOrderRHS_eq_ite]
  simp [hf]

/-- Identification of the unforced first-order mechanical Lur'e system (`f = 0`) on
$\mathbb{R}^N \oplus \mathbb{R}^N$ with `autonomousInhomogRHS` on $\mathbb{R}^{N+N}$ under
`finSumFinEquiv` (Eq. (27)). -/
public theorem autonomousInhomogRHS_reindex_eq_lureFirstOrderRHS {N : ℕ} [NeZero N]
    (M C K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (k_n δ : ℝ)
    {f : Fin N → ℝ} (hf : lureForceVec M f w = 0) (α Ω t : ℝ)
    (x : Fin N ⊕ Fin N → ℝ) (hdot : dotProduct stateBasisOne x = x (Sum.inl 0)) :
    let e : Fin N ⊕ Fin N ≃ Fin (N + N) := finSumFinEquiv
    autonomousInhomogRHS
        (Matrix.reindex e e (lureStateMatrixNeg M C K w α))
        (Matrix.reindex e e (lureStateMatrixPos M C K w k_n α))
        (lureGapVec M K w ∘ e.symm) δ (x ∘ e.symm) =
      (lureFirstOrderRHS M C K w k_n δ f α Ω t x) ∘ e.symm := by
  intro e
  have h0 : e.symm 0 = Sum.inl 0 := by
    apply e.injective
    ext
    simp [e]
  have hcond : (x ∘ e.symm) 0 < 0 ↔ dotProduct stateBasisOne x < 0 := by
    simp [hdot, h0]
  rw [lureFirstOrderRHS_unforced_eq_ite M C K w k_n δ hf α Ω t x]
  by_cases hlt : dotProduct stateBasisOne x < 0
  · have hlt' : (x ∘ e.symm) 0 < 0 := hcond.mpr hlt
    rw [autonomousInhomogRHS_of_neg hlt', ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    ext k
    simp [e, Matrix.reindex_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]
  · have hge' : 0 ≤ (x ∘ e.symm) 0 := not_lt.mp (fun h ↦ hlt (hcond.mp h))
    rw [autonomousInhomogRHS_of_nonneg hge', ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    ext k
    simp [e, Matrix.reindex_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]

omit [NeZero n] in
/-- Augmented state vector $v = (x^\top, v_\delta)^\top \in \mathbb{R}^n \oplus \mathbb{R}$
(Eq. (28)). -/
@[expose] public def augState (x : Fin n → ℝ) (v_δ : ℝ) : Fin n ⊕ Unit → ℝ :=
  Sum.elim x (fun _ ↦ v_δ)

omit [NeZero n] in
/-- Projection of an augmented state $v \in \mathbb{R}^n \oplus \mathbb{R}$ onto its first $n$
state coordinates $x \in \mathbb{R}^n$. -/
@[expose] public def augStateProj (v : Fin n ⊕ Unit → ℝ) : Fin n → ℝ :=
  fun i ↦ v (Sum.inl i)

omit [NeZero n] in
/-- Gap coordinate $v_\delta = \hat{e}_{n+1}^\top v$ of an augmented state. -/
@[expose] public def augStateGap (v : Fin n ⊕ Unit → ℝ) : ℝ :=
  v (Sum.inr ())

omit [NeZero n] in
@[simp]
public theorem augStateProj_augState (x : Fin n → ℝ) (v_δ : ℝ) :
    augStateProj (augState x v_δ) = x :=
  rfl

omit [NeZero n] in
@[simp]
public theorem augStateGap_augState (x : Fin n → ℝ) (v_δ : ℝ) :
    augStateGap (augState x v_δ) = v_δ :=
  rfl

omit [NeZero n] in
@[simp]
public theorem augState_proj_gap (v : Fin n ⊕ Unit → ℝ) :
    augState (augStateProj v) (augStateGap v) = v := by
  ext i
  cases i with
  | inl i => rfl
  | inr u => cases u; rfl

omit [NeZero n] in
@[simp]
public theorem augState_smul (β : ℝ) (x : Fin n → ℝ) (v_δ : ℝ) :
    β • augState x v_δ = augState (β • x) (β * v_δ) := by
  ext i
  cases i <;> simp [augState, smul_eq_mul]

omit [NeZero n] in
/-- Augmented $(n+1)\times(n+1)$ system matrix
$\tilde{A} = \begin{pmatrix} A & b \\ 0^\top & 0 \end{pmatrix}$ (Eq. (29)). -/
@[expose] public def augmentedStateMatrix (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit b) 0 0

/-- Homogeneous augmented `2CPL_{n+1}` vector field $\dot{v} = \tilde{A}^\pm v$ (Eq. (28)). -/
public noncomputable def augmentedHomogField
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (v : Fin n ⊕ Unit → ℝ) : Fin n ⊕ Unit → ℝ :=
  if v (Sum.inl 0) < 0 then augmentedStateMatrix A_neg b *ᵥ v
  else augmentedStateMatrix A_pos b *ᵥ v

/-- Switching hyperplane $\Sigma_{\mathrm{aug}} = \{ v \in \mathbb{R}^{n+1} \mid v_0 = 0 \}$
in augmented state space (Eq. (30)). -/
@[expose] public def augSwitchingHyperplane : Set (Fin n ⊕ Unit → ℝ) :=
  { v | v (Sum.inl 0) = 0 }

/-- Open negative subregion $\mathcal{A}^-_{\mathrm{aug}}$ in augmented state space (Eq. (30)). -/
@[expose] public def augSubregionNeg : Set (Fin n ⊕ Unit → ℝ) :=
  { v | v (Sum.inl 0) < 0 }

/-- Open positive subregion $\mathcal{A}^+_{\mathrm{aug}}$ in augmented state space (Eq. (30)). -/
@[expose] public def augSubregionPos : Set (Fin n ⊕ Unit → ℝ) :=
  { v | 0 < v (Sum.inl 0) }

/-- Augmented state-space trichotomy
$\mathbb{R}^{n+1} = \mathcal{A}^-_{\mathrm{aug}} \cup \Sigma_{\mathrm{aug}} \cup
\mathcal{A}^+_{\mathrm{aug}}$ (Eq. (30)). -/
public theorem augStateSpace_trichotomy :
    (Set.univ : Set (Fin n ⊕ Unit → ℝ)) =
      augSubregionNeg ∪ augSwitchingHyperplane ∪ augSubregionPos := by
  ext v
  simp only [Set.mem_univ, Set.mem_union, augSubregionNeg, augSwitchingHyperplane,
    augSubregionPos, Set.mem_ofPred_eq, true_iff]
  rcases lt_trichotomy (v (Sum.inl 0)) 0 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact Or.inl (Or.inr heq)
  · exact Or.inr hgt

/-- Negative crossing subset $\Sigma^-_{\mathrm{aug}} \subset \Sigma_{\mathrm{aug}}$ of the
augmented homogeneous system (Eq. (30)). -/
public noncomputable def augCrossingNeg
    (A_neg : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Set (Fin n ⊕ Unit → ℝ) :=
  { v ∈ augSwitchingHyperplane |
    ∃ τ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) τ,
      (NormedSpace.exp (t • augmentedStateMatrix A_neg b) *ᵥ v) (Sum.inl 0) < 0 }

omit [NeZero n] in
/-- The last row of $\tilde{A} v$ vanishes identically, so $\dot{v}_\delta = 0$ (Eq. (29)). -/
@[simp]
public theorem augmentedStateMatrix_mulVec_last_zero
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (v : Fin n ⊕ Unit → ℝ) :
    (augmentedStateMatrix A b *ᵥ v) (Sum.inr ()) = 0 := by
  simp [augmentedStateMatrix, Matrix.fromBlocks_mulVec]

omit [NeZero n] in
/-- The upper $n$ coordinates of $\tilde{A} v$ equal $A x + v_\delta b$ (Eq. (29)). -/
@[simp]
public theorem augmentedStateMatrix_mulVec_inl
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (v : Fin n ⊕ Unit → ℝ) (i : Fin n) :
    (augmentedStateMatrix A b *ᵥ v) (Sum.inl i) =
      (A *ᵥ augStateProj v + augStateGap v • b) i := by
  simp [augmentedStateMatrix, augStateProj, augStateGap, Matrix.mulVec, dotProduct, mul_comm]

omit [NeZero n] in
/-- Action of $\tilde{A}$ on an augmented state `augState x v_δ` (Eq. (29)). -/
@[simp]
public theorem augmentedStateMatrix_mulVec_augState
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (x : Fin n → ℝ) (v_δ : ℝ) :
    augmentedStateMatrix A b *ᵥ augState x v_δ = augState (A *ᵥ x + v_δ • b) 0 := by
  ext i
  cases i with
  | inl i =>
    simp
    rfl
  | inr u =>
    cases u
    simp
    rfl

/-- Setting $v_\delta = \delta$ in the augmented homogeneous system recovers the unforced
autonomous inhomogeneous `2CPL_n` vector field (Eqs. (27)–(28)). -/
public theorem augmentedHomogField_augState_eq
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) :
    augmentedHomogField A_neg A_pos b (augState x δ) =
      augState (autonomousInhomogRHS A_neg A_pos b δ x) 0 := by
  have h0 : augState x δ (Sum.inl 0) = x 0 := rfl
  simp only [augmentedHomogField, autonomousInhomogRHS, h0]
  split_ifs <;> simp

/-- Degree-$1$ positive homogeneity of the augmented vector field:
$F_{\mathrm{aug}}(\beta v) = \beta F_{\mathrm{aug}}(v)$ for all $\beta \ge 0$ (Eq. (28)). -/
public theorem augmentedHomogField_smul
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (v : Fin n ⊕ Unit → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    augmentedHomogField A_neg A_pos b (β • v) = β • augmentedHomogField A_neg A_pos b v := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · simp [augmentedHomogField]
  · simp only [augmentedHomogField, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
    by_cases hv : v (Sum.inl 0) < 0
    · have hbv : β * v (Sum.inl 0) < 0 := mul_neg_of_pos_of_neg hβpos hv
      simp [hv, hbv]
    · have hbv : ¬(β * v (Sum.inl 0) < 0) := not_lt.mpr (mul_nonneg hβ (not_lt.mp hv))
      simp [hv, hbv]

/-- Continuity across $\Sigma_{\mathrm{aug}}$ inherited from `homogContinuityCond A_neg A_pos`
(Eqs. (28)–(30)). -/
public theorem augmentedContinuity_of_homogContinuity
    {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ)
    (hcont : homogContinuityCond A_neg A_pos) :
    (∀ v ∈ augSwitchingHyperplane,
      augmentedStateMatrix A_pos b *ᵥ v = augmentedStateMatrix A_neg b *ᵥ v) ∧
    Continuous (augmentedHomogField A_neg A_pos b) := by
  have hcol := (homogContinuityCond_iff_col_eq).mp hcont
  have hmatch : ∀ v ∈ augSwitchingHyperplane,
      augmentedStateMatrix A_pos b *ᵥ v = augmentedStateMatrix A_neg b *ᵥ v := by
    intro v hv
    have hv0 : v (Sum.inl 0) = 0 := hv
    have hA : A_pos *ᵥ augStateProj v = A_neg *ᵥ augStateProj v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, augStateProj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = 0
      · subst hj
        simp [hv0]
      · rw [hcol i j hj]
    ext i
    cases i with
    | inl i => simp [hA]
    | inr u =>
      cases u
      simp
  refine ⟨hmatch, ?_⟩
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let A_neg' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.reindex e e (augmentedStateMatrix A_neg b)
  let A_pos' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.reindex e e (augmentedStateMatrix A_pos b)
  let normal : Fin (n + 1) → ℝ := Pi.single (e (Sum.inl 0)) 1
  have hnormal : normal ≠ 0 := by
    intro h0
    have h00 := congrFun h0 (e (Sum.inl 0))
    simp [normal] at h00
  have hcont_two : Continuous (Dynamics.twoZonePWLField A_neg' A_pos' 0 0 normal 0) := by
    refine (Dynamics.continuous_twoZonePWLField_iff hnormal 0).mpr fun y hy ↦ ?_
    let v : Fin n ⊕ Unit → ℝ := y ∘ e
    have hv : v ∈ augSwitchingHyperplane := by
      simpa [augSwitchingHyperplane, v, normal, dotProduct, Pi.single_apply] using hy
    have hmv := (hmatch v hv).symm
    ext k
    have hk := congrFun hmv (e.symm k)
    simpa [A_neg', A_pos', v, Matrix.reindex_apply, Matrix.mulVec, dotProduct,
      ← e.sum_comp] using hk
  have hfactor : augmentedHomogField A_neg A_pos b =
      fun v i ↦ Dynamics.twoZonePWLField A_neg' A_pos' 0 0 normal 0 (v ∘ e.symm) (e i) := by
    ext v i
    have hdot : dotProduct normal (v ∘ e.symm) = v (Sum.inl 0) := by
      simp [normal, dotProduct, Pi.single_apply]
    simp only [augmentedHomogField, Dynamics.twoZonePWLField_def, hdot, add_zero]
    split_ifs <;>
      simp [A_neg', A_pos', Matrix.reindex_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]
  rw [hfactor]
  have hpre : Continuous fun v : Fin n ⊕ Unit → ℝ ↦ v ∘ e.symm :=
    continuous_pi fun k ↦ continuous_apply (e.symm k)
  exact continuous_pi fun i ↦ (continuous_apply (e i)).comp (hcont_two.comp hpre)

omit [NeZero n] in
/-- Saad's block matrix exponential applied to $t \tilde{A}$ (Eqs. (29), (36)):
$$\exp(t \tilde{A}) =
\begin{pmatrix} \exp(t A) & t \varphi_1(t A) b \\ 0^\top & 1 \end{pmatrix}.$$ -/
public theorem exp_augmentedStateMatrix_eq
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (t : ℝ) :
    NormedSpace.exp (t • augmentedStateMatrix A b) =
      Matrix.fromBlocks (NormedSpace.exp (t • A))
        (t • (Matrix.phiOne (t • A) * Matrix.replicateCol Unit b)) 0 1 := by
  have hsmul : t • augmentedStateMatrix A b =
      Matrix.fromBlocks (t • A) (t • Matrix.replicateCol Unit b) 0 0 := by
    simp [augmentedStateMatrix, Matrix.fromBlocks_smul]
  rw [hsmul, Matrix.exp_fromBlocks_zero_row, Matrix.mul_smul]

omit [NeZero n] in
/-- Action of $\exp(t \tilde{A})$ on `Sum.elim x (fun _ ↦ v_δ)` (Eqs. (28)–(29), (36)). -/
public theorem exp_augmentedStateMatrix_mulVec_elim
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (x : Fin n → ℝ) (v_δ t : ℝ) :
    NormedSpace.exp (t • augmentedStateMatrix A b) *ᵥ Sum.elim x (fun _ ↦ v_δ) =
      Sum.elim (NormedSpace.exp (t • A) *ᵥ x + (t • Matrix.phiOne (t • A)) *ᵥ (v_δ • b))
        (fun _ ↦ v_δ) := by
  rw [exp_augmentedStateMatrix_eq, Matrix.fromBlocks_mulVec]
  have hcol : Matrix.replicateCol Unit b *ᵥ (fun _ : Unit ↦ v_δ) = v_δ • b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have htop :
      NormedSpace.exp (t • A) *ᵥ (Sum.elim x (fun _ : Unit ↦ v_δ) ∘ Sum.inl) +
        (t • (Matrix.phiOne (t • A) * Matrix.replicateCol Unit b)) *ᵥ
          (Sum.elim x (fun _ : Unit ↦ v_δ) ∘ Sum.inr) =
      NormedSpace.exp (t • A) *ᵥ x + (t • Matrix.phiOne (t • A)) *ᵥ (v_δ • b) := by
    have hinl : Sum.elim x (fun _ : Unit ↦ v_δ) ∘ Sum.inl = x := rfl
    have hinr : Sum.elim x (fun _ : Unit ↦ v_δ) ∘ Sum.inr = fun _ : Unit ↦ v_δ := rfl
    rw [hinl, hinr, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hcol, Matrix.smul_mulVec]
  have hbot :
      (0 : Matrix Unit (Fin n) ℝ) *ᵥ (Sum.elim x (fun _ : Unit ↦ v_δ) ∘ Sum.inl) +
        (1 : Matrix Unit Unit ℝ) *ᵥ (Sum.elim x (fun _ : Unit ↦ v_δ) ∘ Sum.inr) =
      fun _ : Unit ↦ v_δ := by
    simp
  rw [htop, hbot]

omit [NeZero n] in
/-- Time derivative of $t \mapsto \exp(t \tilde{A}) \binom{x}{v_\delta}$, showing it solves
$\dot{v} = \tilde{A} v$ with constant gap state $v_\delta$ and affine state ODE
$\dot{x} = A x + v_\delta b$ (Eqs. (27)–(29)). -/
public theorem hasDerivAt_exp_augmentedStateMatrix_mulVec
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (x : Fin n → ℝ) (v_δ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • augmentedStateMatrix A b) *ᵥ augState x v_δ)
      (augmentedStateMatrix A b *ᵥ
        (NormedSpace.exp (t • augmentedStateMatrix A b) *ᵥ augState x v_δ)) t := by
  have hfun : (fun u : ℝ ↦ NormedSpace.exp (u • augmentedStateMatrix A b) *ᵥ augState x v_δ) =
      fun u : ℝ ↦
        augState (NormedSpace.exp (u • A) *ᵥ x + (u • Matrix.phiOne (u • A)) *ᵥ (v_δ • b)) v_δ := by
    funext u
    exact exp_augmentedStateMatrix_mulVec_elim A b x v_δ u
  have heval : augmentedStateMatrix A b *ᵥ
      (NormedSpace.exp (t • augmentedStateMatrix A b) *ᵥ augState x v_δ) =
      augState
        (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x + (t • Matrix.phiOne (t • A)) *ᵥ (v_δ • b)) +
          v_δ • b) 0 := by
    rw [augState, exp_augmentedStateMatrix_mulVec_elim A b x v_δ t]
    exact augmentedStateMatrix_mulVec_augState A b _ v_δ
  rw [hfun, heval]
  have hode := Matrix.hasDerivAt_exp_mulVec_add_phiOne A x (v_δ • b) t
  refine (hasDerivAt_pi).mpr fun i ↦ ?_
  cases i with
  | inl i =>
    simpa [augState] using ((hasDerivAt_pi).mp hode) i
  | inr u =>
    cases u
    simpa [augState] using hasDerivAt_const t v_δ

end AutonomousAndAugmentation

section MechanicalEnergy

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Linear mechanical energy $E(q, \dot{q}) = \frac{1}{2}(q^\top K q + \dot{q}^\top M \dot{q})$
of the unconstrained $\ominus$ subsystem (Eq. (31)). -/
public noncomputable def physicalLinearEnergy (K M : Matrix (Fin N) (Fin N) ℝ)
    (q qd : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (dotProduct q (K *ᵥ q) + dotProduct qd (M *ᵥ qd))

/-- Total mechanical energy including the unilateral elastic contact potential
$\frac{1}{2} k_n \max(g(q), 0)^2$ (Eqs. (3), (31)). -/
public noncomputable def physicalTotalEnergy (K M : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (k_n δ : ℝ) (q qd : Fin N → ℝ) : ℝ :=
  physicalLinearEnergy K M q qd + (1 / 2 : ℝ) * k_n * (max (contactGap w δ q) 0) ^ 2

omit [NeZero N] in
/-- On the negative contact subregion ($g(q) \le 0$) and switching hyperplane ($g(q) = 0$),
the total mechanical energy reduces to the linear mechanical energy (Eq. (31)). -/
public theorem physicalTotalEnergy_eq_physicalLinearEnergy_of_nonpos
    (K M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (k_n δ : ℝ)
    {q qd : Fin N → ℝ} (hg : contactGap w δ q ≤ 0) :
    physicalTotalEnergy K M w k_n δ q qd = physicalLinearEnergy K M q qd := by
  simp [physicalTotalEnergy, max_eq_right hg]

/-- Mechanical energy on the $\ominus$ subregion expressed in transformed coordinates
$(\tilde{q}, \dot{\tilde{q}}, \delta)$ (Eq. (32)):
$$\tilde{E}^-(\tilde{q}, \dot{\tilde{q}}, \delta) =
\frac{1}{2}(\tilde{q} + \delta e_1)^\top \tilde{K} (\tilde{q} + \delta e_1) +
\frac{1}{2}\dot{\tilde{q}}^\top \tilde{M} \dot{\tilde{q}}.$$ -/
public noncomputable def transformedEnergyNeg (K M : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (δ : ℝ) (qtilde qdtilde : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (dotProduct (qtilde + δ • Pi.single 0 1)
        (tildeStiffness K w *ᵥ (qtilde + δ • Pi.single 0 1)) +
      dotProduct qdtilde (tildeMass M w *ᵥ qdtilde))

/-- Transformed mechanical energy evaluated on the first-order state vector
$x = (\tilde{q}^\top, \dot{\tilde{q}}^\top)^\top \in \mathbb{R}^N \oplus \mathbb{R}^N$
(Eqs. (32)–(33)). -/
public noncomputable def transformedEnergyState (K M : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (δ : ℝ) (x : Fin N ⊕ Fin N → ℝ) : ℝ :=
  transformedEnergyNeg K M w δ (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i))

omit [NeZero N] in
/-- Congruence invariance of quadratic energy under an invertible coordinate matrix $V$ with
inverse $V^{-1}$ ($V^{-1} V = I$) (Eq. (32)). -/
public theorem transformedEnergyNeg_congr_eq_physicalLinearEnergy
    (K M V Vinv : Matrix (Fin N) (Fin N) ℝ) (hV : Vinv * V = 1)
    (q qd : Fin N → ℝ) :
    (1 / 2 : ℝ) *
      (dotProduct (V *ᵥ q) (((Vinv)ᵀ * K * Vinv) *ᵥ (V *ᵥ q)) +
        dotProduct (V *ᵥ qd) (((Vinv)ᵀ * M * Vinv) *ᵥ (V *ᵥ qd))) =
      physicalLinearEnergy K M q qd := by
  have hK : dotProduct (V *ᵥ q) (((Vinv)ᵀ * K * Vinv) *ᵥ (V *ᵥ q)) = dotProduct q (K *ᵥ q) := by
    have h1 : ((Vinv)ᵀ * K * Vinv) *ᵥ (V *ᵥ q) = (Vinv)ᵀ *ᵥ (K *ᵥ q) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec (V *ᵥ q),
        ← Matrix.mulVec_mulVec (V *ᵥ q), Matrix.mulVec_mulVec q, hV, Matrix.one_mulVec]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      hV, Matrix.one_mulVec]
  have hM : dotProduct (V *ᵥ qd) (((Vinv)ᵀ * M * Vinv) *ᵥ (V *ᵥ qd)) =
      dotProduct qd (M *ᵥ qd) := by
    have h1 : ((Vinv)ᵀ * M * Vinv) *ᵥ (V *ᵥ qd) = (Vinv)ᵀ *ᵥ (M *ᵥ qd) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec (V *ᵥ qd),
        ← Matrix.mulVec_mulVec (V *ᵥ qd), Matrix.mulVec_mulVec qd, hV, Matrix.one_mulVec]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      hV, Matrix.one_mulVec]
  rw [physicalLinearEnergy, hK, hM]

/-- Equivalence of the transformed energy $\tilde{E}^-(\tilde{q}, \dot{\tilde{q}}, \delta)$
and physical linear energy $E(q, \dot{q})$ under the coordinate transformation $V$
(Eqs. (4), (9), (32)) whenever $w_0 \neq 0$. -/
public theorem transformedEnergyNeg_eq_physicalLinearEnergy
    (K M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (hw0 : w 0 ≠ 0)
    (δ : ℝ) (q qd : Fin N → ℝ)
    (hpos : toTransformedPos w δ q + δ • Pi.single 0 1 = coordTransformV w *ᵥ q)
    (hvel : toTransformedVel w qd = coordTransformV w *ᵥ qd)
    (hK : tildeStiffness K w = (coordTransformVInv w)ᵀ * K * coordTransformVInv w)
    (hM : tildeMass M w = (coordTransformVInv w)ᵀ * M * coordTransformVInv w) :
    transformedEnergyNeg K M w δ (toTransformedPos w δ q) (toTransformedVel w qd) =
      physicalLinearEnergy K M q qd := by
  rw [transformedEnergyNeg, hpos, hvel, hK, hM]
  exact transformedEnergyNeg_congr_eq_physicalLinearEnergy K M
    (coordTransformV w) (coordTransformVInv w) (coordTransformVInv_mul_coordTransformV hw0) q qd

/-- Quadratic homogeneity of $\tilde{E}^-$ under simultaneous scaling of $(\tilde{q},
\dot{\tilde{q}}, \delta)$ by $\beta \in \mathbb{R}$ (Eq. (32)). -/
public theorem transformedEnergyNeg_smul (K M : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (δ β : ℝ) (qtilde qdtilde : Fin N → ℝ) :
    transformedEnergyNeg K M w (β * δ) (β • qtilde) (β • qdtilde) =
      β ^ 2 * transformedEnergyNeg K M w δ qtilde qdtilde := by
  have hshift : β • qtilde + (β * δ) • Pi.single (0 : Fin N) (1 : ℝ) =
      β • (qtilde + δ • Pi.single 0 1) := by
    rw [smul_add, mul_smul]
  simp only [transformedEnergyNeg, hshift, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- Quadratic homogeneity of `transformedEnergyState` under scaling of $(x, v_\delta)$ by $\beta$
(Eqs. (32)–(33)). -/
public theorem transformedEnergyState_smul (K M : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (δ β : ℝ) (x : Fin N ⊕ Fin N → ℝ) :
    transformedEnergyState K M w (β * δ) (β • x) =
      β ^ 2 * transformedEnergyState K M w δ x :=
  transformedEnergyNeg_smul K M w δ β (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i))

omit [NeZero N] in
private theorem hasDerivAt_dotProduct_symm_mulVec
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B)
    {u u' : ℝ → (Fin N → ℝ)} {t : ℝ}
    (hu : ∀ s, HasDerivAt u (u' s) s) :
    HasDerivAt (fun s : ℝ ↦ dotProduct (u s) (B *ᵥ u s))
      (2 * dotProduct (u' t) (B *ᵥ u t)) t := by
  have hcoord : ∀ (i : Fin N) (s : ℝ), HasDerivAt (fun r : ℝ ↦ u r i) (u' s i) s :=
    fun i s ↦ ((hasDerivAt_pi).mp (hu s)) i
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N, u s i * (B i j * u s j))
      (∑ i : Fin N, ∑ j : Fin N, (u' t i * (B i j * u t j) + u t i * (B i j * u' t j))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hcoord i t).mul ((hcoord j t).const_mul (B i j))
  have hfun : (fun s : ℝ ↦ dotProduct (u s) (B *ᵥ u s)) =
      fun s : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N, u s i * (B i j * u s j) := by
    ext s
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hfun]
  convert hsum using 1
  have hswap : (∑ i : Fin N, ∑ j : Fin N, u t i * (B i j * u' t j)) =
      ∑ i : Fin N, ∑ j : Fin N, u' t i * (B i j * u t j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hBij : B i j = B j i := by
      have h := congrFun (congrFun hB j) i
      simpa [Matrix.transpose_apply] using h
    rw [hBij]
    ring
  simp only [Finset.sum_add_distrib, hswap, two_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]

omit [NeZero N] in
/-- Conservation of mechanical energy $\dot{E}(q(t), \dot{q}(t)) = 0$ along conservative
unforced trajectories $M \ddot{q} + K q = 0$ in the $\ominus$ subsystem when $K^\top = K$ and
$M^\top = M$ (Eq. (31)). -/
public theorem hasDerivAt_physicalLinearEnergy_eq_zero
    {K M : Matrix (Fin N) (Fin N) ℝ} (hK : Kᵀ = K) (hM : Mᵀ = M)
    {q qd qdd : ℝ → (Fin N → ℝ)} {t : ℝ}
    (hq : ∀ s, HasDerivAt q (qd s) s)
    (hqd : ∀ s, HasDerivAt qd (qdd s) s)
    (heom : M *ᵥ qdd t + K *ᵥ q t = 0) :
    HasDerivAt (fun s : ℝ ↦ physicalLinearEnergy K M (q s) (qd s)) 0 t := by
  have h1 := hasDerivAt_dotProduct_symm_mulVec hK hq (t := t)
  have h2 := hasDerivAt_dotProduct_symm_mulVec hM hqd (t := t)
  have hsum := (h1.add h2).const_mul (1 / 2 : ℝ)
  have hsymmM : dotProduct (qdd t) (M *ᵥ qd t) = dotProduct (qd t) (M *ᵥ qdd t) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]
  have hdot0 : dotProduct (qd t) (K *ᵥ q t) + dotProduct (qd t) (M *ᵥ qdd t) = 0 := by
    rw [← dotProduct_add, add_comm, heom, dotProduct_zero]
  have heq : (1 / 2 : ℝ) * (2 * dotProduct (qd t) (K *ᵥ q t) +
      2 * dotProduct (qdd t) (M *ᵥ qd t)) = 0 := by
    rw [hsymmM]
    linarith
  rw [← heq]
  exact hsum

end MechanicalEnergy

section AugmentedConeAndMIC

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- Two-segment augmented matrix-exponential map
$\exp(t^+ \tilde{A}^+) \exp(t^- \tilde{A}^-) v$ (Eqs. (33)–(36)). -/
public noncomputable def augmentedTwoSegmentMap
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (t_neg t_pos : ℝ) (v : Fin n ⊕ Unit → ℝ) : Fin n ⊕ Unit → ℝ :=
  (NormedSpace.exp (t_pos • augmentedStateMatrix A_pos b) *
    NormedSpace.exp (t_neg • augmentedStateMatrix A_neg b)) *ᵥ v

omit [NeZero n] in
/-- Degree-$1$ homogeneity of `augmentedTwoSegmentMap` for all $\beta \in \mathbb{R}$
(Eq. (34)). -/
public theorem augmentedTwoSegmentMap_smul
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (t_neg t_pos β : ℝ) (v : Fin n ⊕ Unit → ℝ) :
    augmentedTwoSegmentMap A_neg A_pos b t_neg t_pos (β • v) =
      β • augmentedTwoSegmentMap A_neg A_pos b t_neg t_pos v := by
  simp [augmentedTwoSegmentMap, Matrix.mulVec_smul]

omit [NeZero n] in
/-- Explicit expansion of `augmentedTwoSegmentMap` on `Sum.elim x (fun _ ↦ v_δ)` via Saad's
$\varphi_1$ identity (Eq. (36)): the lower coordinate remains $v_\delta$ and the upper $n$
coordinates follow the two-segment affine flow. -/
public theorem augmentedTwoSegmentMap_apply_elim
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (t_neg t_pos v_δ : ℝ) (x : Fin n → ℝ) :
    augmentedTwoSegmentMap A_neg A_pos b t_neg t_pos (Sum.elim x (fun _ ↦ v_δ)) =
      Sum.elim
        (NormedSpace.exp (t_pos • A_pos) *ᵥ
            (NormedSpace.exp (t_neg • A_neg) *ᵥ x +
              (t_neg • Matrix.phiOne (t_neg • A_neg)) *ᵥ (v_δ • b)) +
          (t_pos • Matrix.phiOne (t_pos • A_pos)) *ᵥ (v_δ • b))
        (fun _ ↦ v_δ) := by
  rw [augmentedTwoSegmentMap, ← Matrix.mulVec_mulVec,
    exp_augmentedStateMatrix_mulVec_elim A_neg b x v_δ t_neg,
    exp_augmentedStateMatrix_mulVec_elim A_pos b _ v_δ t_pos]

omit [NeZero n] in
/-- Block expansion of $\exp(t^+ \tilde{A}^+) \exp(t^- \tilde{A}^-) v - v$, showing that its
last coordinate vanishes identically (Eq. (36)). -/
public theorem augmentedTwoSegmentMap_sub_self_elim
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (t_neg t_pos v_δ : ℝ) (x : Fin n → ℝ) :
    augmentedTwoSegmentMap A_neg A_pos b t_neg t_pos (Sum.elim x (fun _ ↦ v_δ)) -
        Sum.elim x (fun _ ↦ v_δ) =
      Sum.elim
        (NormedSpace.exp (t_pos • A_pos) *ᵥ
            (NormedSpace.exp (t_neg • A_neg) *ᵥ x +
              (t_neg • Matrix.phiOne (t_neg • A_neg)) *ᵥ (v_δ • b)) +
          (t_pos • Matrix.phiOne (t_pos • A_pos)) *ᵥ (v_δ • b) - x)
        0 := by
  rw [augmentedTwoSegmentMap_apply_elim]
  ext i
  cases i <;> simp

/-- Residual of the $(n+4)$-dimensional augmented invariant cone system (Eq. (33)):
$$F(v, t^-, t^+, \alpha, a) =
\begin{pmatrix}
e^{t^+ \tilde{A}^+(\alpha)} e^{t^- \tilde{A}^-(\alpha)} v - v \\
\hat{e}_1^\top e^{t^- \tilde{A}^-(\alpha)} v \\
\hat{e}_1^\top v \\
\tilde{E}(v) - a
\end{pmatrix}.$$ -/
public noncomputable def augmentedInvConeResidual
    (A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (Etilde : (Fin n ⊕ Unit → ℝ) → ℝ)
    (v : Fin n ⊕ Unit → ℝ) (t_neg t_pos α a : ℝ) :
    (Fin n ⊕ Unit → ℝ) × ℝ × ℝ × ℝ :=
  (augmentedTwoSegmentMap (A_neg α) (A_pos α) b t_neg t_pos v - v,
   (NormedSpace.exp (t_neg • augmentedStateMatrix (A_neg α) b) *ᵥ v) (Sum.inl 0),
   v (Sum.inl 0),
   Etilde v - a)

/-- Characterization of zeros of the augmented invariant cone residual (Eq. (33)). -/
public theorem augmentedInvConeResidual_eq_zero_iff
    {A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {Etilde : (Fin n ⊕ Unit → ℝ) → ℝ}
    {v : Fin n ⊕ Unit → ℝ} {t_neg t_pos α a : ℝ} :
    augmentedInvConeResidual A_neg A_pos b Etilde v t_neg t_pos α a = 0 ↔
      augmentedTwoSegmentMap (A_neg α) (A_pos α) b t_neg t_pos v = v ∧
      (NormedSpace.exp (t_neg • augmentedStateMatrix (A_neg α) b) *ᵥ v) (Sum.inl 0) = 0 ∧
      v (Sum.inl 0) = 0 ∧
      Etilde v = a := by
  simp only [augmentedInvConeResidual, Prod.mk_eq_zero, sub_eq_zero]

/-- Constrained augmented invariant cone condition (Eq. (35)): $F(v, t^-, t^+, \alpha, a) = 0$
together with the gap constraint $\hat{e}_{n+1}^\top v = \delta$. -/
public def IsConstrainedAugmentedCone
    (A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (Etilde : (Fin n ⊕ Unit → ℝ) → ℝ) (δ : ℝ)
    (v : Fin n ⊕ Unit → ℝ) (t_neg t_pos α a : ℝ) : Prop :=
  augmentedInvConeResidual A_neg A_pos b Etilde v t_neg t_pos α a = 0 ∧
    augStateGap v = δ

/-- Residual of the $(n+3)$-dimensional modified invariant cone (MIC) system (Eq. (37)):
$$F_{\mathrm{MIC}}(x_0, t^-, t^+, \alpha, a) =
\begin{bmatrix}
[I_n \;\; 0]\, e^{t^+ \tilde{A}^+(\alpha)} e^{t^- \tilde{A}^-(\alpha)}
  \binom{x_0}{\delta} - x_0 \\
e_1^\top x_0 \\
e_1^\top [I_n \;\; 0]\, e^{t^- \tilde{A}^-(\alpha)} \binom{x_0}{\delta} \\
\tilde{E}(x_0, \delta) - a
\end{bmatrix}.$$ -/
public noncomputable def modifiedInvConeResidual
    (A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (Etilde : (Fin n ⊕ Unit → ℝ) → ℝ) (δ : ℝ)
    (x₀ : Fin n → ℝ) (t_neg t_pos α a : ℝ) :
    (Fin n → ℝ) × ℝ × ℝ × ℝ :=
  (augStateProj (augmentedTwoSegmentMap (A_neg α) (A_pos α) b t_neg t_pos (augState x₀ δ)) - x₀,
   x₀ 0,
   (augStateProj (NormedSpace.exp (t_neg • augmentedStateMatrix (A_neg α) b) *ᵥ
     augState x₀ δ)) 0,
   Etilde (augState x₀ δ) - a)

/-- Characterization of zeros of the modified invariant cone residual (Eq. (37)). -/
public theorem modifiedInvConeResidual_eq_zero_iff
    {A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {Etilde : (Fin n ⊕ Unit → ℝ) → ℝ} {δ : ℝ}
    {x₀ : Fin n → ℝ} {t_neg t_pos α a : ℝ} :
    modifiedInvConeResidual A_neg A_pos b Etilde δ x₀ t_neg t_pos α a = 0 ↔
      augStateProj (augmentedTwoSegmentMap (A_neg α) (A_pos α) b t_neg t_pos
        (augState x₀ δ)) = x₀ ∧
      x₀ 0 = 0 ∧
      (augStateProj (NormedSpace.exp (t_neg • augmentedStateMatrix (A_neg α) b) *ᵥ
        augState x₀ δ)) 0 = 0 ∧
      Etilde (augState x₀ δ) = a := by
  simp only [modifiedInvConeResidual, Prod.mk_eq_zero, sub_eq_zero]

/-- Gap-length scaling along an augmented invariant cone ray (Eq. (34)): if $v_s$ satisfies the
periodicity and switching-hyperplane conditions of Eq. (33) with $v_{\delta,s} \neq 0$, then
scaling by $\beta^* = \delta / v_{\delta,s}$ produces $\hat{v}_p = \beta^* v_s$ satisfying those
conditions with gap coordinate $\delta$ (and $\beta^* > 0$ when $\delta > 0$ and
$v_{\delta,s} > 0$). -/
public theorem augmentedInvConeResidual_scale_to_gap
    {A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {v_s : Fin n ⊕ Unit → ℝ} {t_neg t_pos α δ : ℝ}
    (hper : augmentedTwoSegmentMap (A_neg α) (A_pos α) b t_neg t_pos v_s = v_s)
    (hcross : (NormedSpace.exp (t_neg • augmentedStateMatrix (A_neg α) b) *ᵥ v_s)
      (Sum.inl 0) = 0)
    (hstart : v_s (Sum.inl 0) = 0)
    (hvδ : augStateGap v_s ≠ 0) :
    let β_star : ℝ := δ / augStateGap v_s
    let v_hat : Fin n ⊕ Unit → ℝ := β_star • v_s
    augStateGap v_hat = δ ∧
    augmentedTwoSegmentMap (A_neg α) (A_pos α) b t_neg t_pos v_hat = v_hat ∧
    (NormedSpace.exp (t_neg • augmentedStateMatrix (A_neg α) b) *ᵥ v_hat) (Sum.inl 0) = 0 ∧
    v_hat (Sum.inl 0) = 0 ∧
    (0 < δ → 0 < augStateGap v_s → 0 < β_star) := by
  intro β_star v_hat
  refine ⟨?_, ?_, ?_, ?_, fun hδ hvs ↦ div_pos hδ hvs⟩
  · simp only [v_hat, β_star, augStateGap, Pi.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ δ hvδ
  · simp [v_hat, augmentedTwoSegmentMap_smul, hper]
  · simp [v_hat, Matrix.mulVec_smul, hcross]
  · simp [v_hat, hstart]

/-- Equivalence between the constrained augmented invariant cone problem (Eq. (35)) and the
$(n+3)$-dimensional modified invariant cone formulation (Eq. (37)). -/
public theorem constrainedAugmented_iff_modifiedInvCone
    {A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {Etilde : (Fin n ⊕ Unit → ℝ) → ℝ} {δ : ℝ}
    {v : Fin n ⊕ Unit → ℝ} {t_neg t_pos α a : ℝ} :
    IsConstrainedAugmentedCone A_neg A_pos b Etilde δ v t_neg t_pos α a ↔
      augStateGap v = δ ∧
        modifiedInvConeResidual A_neg A_pos b Etilde δ (augStateProj v) t_neg t_pos α a = 0 := by
  rw [IsConstrainedAugmentedCone, augmentedInvConeResidual_eq_zero_iff,
    modifiedInvConeResidual_eq_zero_iff]
  constructor
  · rintro ⟨⟨hper, hcross, hstart, henergy⟩, hgap⟩
    have hv_eq : augState (augStateProj v) δ = v := by
      rw [← hgap, augState_proj_gap]
    refine ⟨hgap, ?_, hstart, ?_, ?_⟩
    · rw [hv_eq, hper]
    · rw [hv_eq]
      exact hcross
    · rw [hv_eq]
      exact henergy
  · rintro ⟨hgap, hper_proj, hstart, hcross_proj, henergy⟩
    have hv_eq : augState (augStateProj v) δ = v := by
      rw [← hgap, augState_proj_gap]
    have hper : augmentedTwoSegmentMap (A_neg α) (A_pos α) b t_neg t_pos v = v := by
      rw [← hv_eq]
      ext i
      cases i with
      | inl i => exact congrFun hper_proj i
      | inr u =>
        cases u
        have hlast := congrFun (augmentedTwoSegmentMap_apply_elim (A_neg α) (A_pos α) b
          t_neg t_pos δ (augStateProj v)) (Sum.inr ())
        simpa [augState] using hlast
    refine ⟨⟨hper, ?_, hstart, ?_⟩, hgap⟩
    · rw [← hv_eq]
      exact hcross_proj
    · rw [← hv_eq]
      exact henergy

/-- Specialization of `constrainedAugmented_iff_modifiedInvCone` to an augmented vector
`augState x₀ δ` (Eqs. (35), (37)). -/
public theorem augmentedInvCone_augState_iff_modifiedInvCone
    {A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {Etilde : (Fin n ⊕ Unit → ℝ) → ℝ} {δ : ℝ}
    {x₀ : Fin n → ℝ} {t_neg t_pos α a : ℝ} :
    augmentedInvConeResidual A_neg A_pos b Etilde (augState x₀ δ) t_neg t_pos α a = 0 ↔
      modifiedInvConeResidual A_neg A_pos b Etilde δ x₀ t_neg t_pos α a = 0 := by
  have h := constrainedAugmented_iff_modifiedInvCone
    (A_neg := A_neg) (A_pos := A_pos) (b := b) (Etilde := Etilde) (δ := δ)
    (v := augState x₀ δ) (t_neg := t_neg) (t_pos := t_pos) (α := α) (a := a)
  simpa [IsConstrainedAugmentedCone] using h

omit [NeZero n] in
/-- Closed-form two-segment affine trajectory of the autonomous inhomogeneous system
$\dot{x} = A^\pm x + \delta b$ switching at $t_1$ (Eqs. (27), (36)–(37)). -/
public noncomputable def piecewiseInhomogTrajectory
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (δ : ℝ)
    (x₀ : Fin n → ℝ) (t₀ t₁ t : ℝ) : Fin n → ℝ :=
  if t ≤ t₁ then
    NormedSpace.exp ((t - t₀) • A_neg) *ᵥ x₀ +
      ((t - t₀) • Matrix.phiOne ((t - t₀) • A_neg)) *ᵥ (δ • b)
  else
    NormedSpace.exp ((t - t₁) • A_pos) *ᵥ
        (NormedSpace.exp ((t₁ - t₀) • A_neg) *ᵥ x₀ +
          ((t₁ - t₀) • Matrix.phiOne ((t₁ - t₀) • A_neg)) *ᵥ (δ • b)) +
      ((t - t₁) • Matrix.phiOne ((t - t₁) • A_pos)) *ᵥ (δ • b)

omit [NeZero n] in
/-- Initial condition $x(t_0) = x_0$ when $t_0 \le t_1$. -/
public theorem piecewiseInhomogTrajectory_at_t₀
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (δ : ℝ)
    (x₀ : Fin n → ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    piecewiseInhomogTrajectory A_neg A_pos b δ x₀ t₀ t₁ t₀ = x₀ := by
  simp [piecewiseInhomogTrajectory, ht]

omit [NeZero n] in
/-- State at the switching instant $t_1$ (Eq. (37)). -/
public theorem piecewiseInhomogTrajectory_at_t₁
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (δ : ℝ)
    (x₀ : Fin n → ℝ) (t₀ t₁ : ℝ) :
    piecewiseInhomogTrajectory A_neg A_pos b δ x₀ t₀ t₁ t₁ =
      augStateProj (NormedSpace.exp ((t₁ - t₀) • augmentedStateMatrix A_neg b) *ᵥ
        augState x₀ δ) := by
  rw [piecewiseInhomogTrajectory, ite_eq_left_iff.mpr fun h ↦ absurd (le_refl t₁) h,
    augState, exp_augmentedStateMatrix_mulVec_elim]
  rfl

omit [NeZero n] in
/-- State at the end of the second segment $t_0 + t^- + t^+$ for $t^+ > 0$ (Eq. (37)). -/
public theorem piecewiseInhomogTrajectory_at_sum
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (δ : ℝ)
    (x₀ : Fin n → ℝ) (t₀ t_neg : ℝ) {t_pos : ℝ} (ht_pos : 0 < t_pos) :
    piecewiseInhomogTrajectory A_neg A_pos b δ x₀ t₀ (t₀ + t_neg) (t₀ + t_neg + t_pos) =
      augStateProj (augmentedTwoSegmentMap A_neg A_pos b t_neg t_pos (augState x₀ δ)) := by
  have hgt : ¬(t₀ + t_neg + t_pos ≤ t₀ + t_neg) := by linarith
  rw [piecewiseInhomogTrajectory, ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
    add_sub_cancel_left, add_sub_cancel_left, augState, augmentedTwoSegmentMap_apply_elim]
  rfl

/-- Periodic orbit closure of the modified invariant cone formulation (Section 4, Eq. (37)):
every solution $(x_0, t^-, t^+, \alpha, a)$ of `modifiedInvConeResidual = 0` with $t^- \ge 0$ and
$t^+ > 0$ generates a two-segment affine trajectory starting on $\Sigma$ at $t = 0$, crossing
$\Sigma$ at $t = t^-$, and returning to $x_0$ at $t = t^- + t^+$. -/
public theorem modifiedInvCone_periodic_orbit_closure
    {A_neg A_pos : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {Etilde : (Fin n ⊕ Unit → ℝ) → ℝ} {δ : ℝ}
    {x₀ : Fin n → ℝ} {t_neg t_pos α a : ℝ}
    (hmic : modifiedInvConeResidual A_neg A_pos b Etilde δ x₀ t_neg t_pos α a = 0)
    (ht_neg : 0 ≤ t_neg) (ht_pos : 0 < t_pos) :
    let traj := piecewiseInhomogTrajectory (A_neg α) (A_pos α) b δ x₀ 0 t_neg
    traj 0 = x₀ ∧ x₀ 0 = 0 ∧ (traj t_neg) 0 = 0 ∧ traj (t_neg + t_pos) = x₀ := by
  intro traj
  obtain ⟨hper, hstart, hcross, _⟩ := modifiedInvConeResidual_eq_zero_iff.mp hmic
  refine ⟨piecewiseInhomogTrajectory_at_t₀ _ _ b δ x₀ ht_neg, hstart, ?_, ?_⟩
  · have ht1 := piecewiseInhomogTrajectory_at_t₁ (A_neg α) (A_pos α) b δ x₀ 0 t_neg
    rw [sub_zero] at ht1
    simpa [traj, ht1] using hcross
  · have hsum := piecewiseInhomogTrajectory_at_sum (A_neg α) (A_pos α) b δ x₀ 0 t_neg ht_pos
    rw [zero_add] at hsum
    simpa [traj, hsum] using hper

end AugmentedConeAndMIC

section MonodromyAndStability

variable {n : ℕ}

/-- Fundamental matrix exponential ODE $\frac{\mathrm{d}}{\mathrm{d}t}\exp(t A) = A \exp(t A)$
with $\exp(0 \cdot A) = I$ (Subsection 4.1, Eq. (38)). -/
public theorem hasDerivAt_exp_state (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t ∧
      NormedSpace.exp ((0 : ℝ) • A) = 1 :=
  ⟨open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const' A t, by simp⟩

/-- State-space monodromy matrix
$\Phi_{\mathrm{state}} = e^{t^+ A^+} e^{t^- A^-} \in \mathbb{R}^{n \times n}$
(Subsection 4.1, Eqs. (38)–(40)). -/
public noncomputable def stateMonodromyMatrix
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (t_neg t_pos : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t_pos • A_pos) * NormedSpace.exp (t_neg • A_neg)

/-- Augmented monodromy matrix
$\Phi = e^{t^+ \tilde{A}^+} e^{t^- \tilde{A}^-} \in \mathbb{R}^{(n+1) \times (n+1)}$
(Subsection 4.1, Eq. (40)). -/
public noncomputable def augmentedMonodromyMatrix
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (t_neg t_pos : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  NormedSpace.exp (t_pos • augmentedStateMatrix A_pos b) *
    NormedSpace.exp (t_neg • augmentedStateMatrix A_neg b)

/-- Action of `augmentedMonodromyMatrix` coincides with `augmentedTwoSegmentMap`
(Eqs. (33), (40)). -/
public theorem augmentedMonodromyMatrix_mulVec_eq
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (t_neg t_pos : ℝ) (v : Fin n ⊕ Unit → ℝ) :
    augmentedMonodromyMatrix A_neg A_pos b t_neg t_pos *ᵥ v =
      augmentedTwoSegmentMap A_neg A_pos b t_neg t_pos v := by
  rw [augmentedMonodromyMatrix, augmentedTwoSegmentMap]

/-- Block upper-triangular decomposition of the augmented monodromy matrix (Eq. (40)):
$$\Phi = e^{t^+ \tilde{A}^+} e^{t^- \tilde{A}^-} =
\begin{pmatrix}
e^{t^+ A^+} e^{t^- A^-} & e^{t^+ A^+} (t^- \varphi_1(t^- A^-) b) + t^+ \varphi_1(t^+ A^+) b \\
0^\top & 1
\end{pmatrix}.$$ -/
public theorem augmentedMonodromyMatrix_eq_fromBlocks
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (t_neg t_pos : ℝ) :
    augmentedMonodromyMatrix A_neg A_pos b t_neg t_pos =
      Matrix.fromBlocks
        (stateMonodromyMatrix A_neg A_pos t_neg t_pos)
        (NormedSpace.exp (t_pos • A_pos) *
            (t_neg • (Matrix.phiOne (t_neg • A_neg) * Matrix.replicateCol Unit b)) +
          t_pos • (Matrix.phiOne (t_pos • A_pos) * Matrix.replicateCol Unit b))
        0 1 := by
  rw [augmentedMonodromyMatrix, exp_augmentedStateMatrix_eq, exp_augmentedStateMatrix_eq,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_one,
    stateMonodromyMatrix]

/-- Determinant identity $\det(\Phi) = \det(e^{t^+ A^+} e^{t^- A^-})$ showing that augmenting
the state space with $v_\delta$ preserves the determinant of the monodromy matrix and contributes a
trivial unit Floquet multiplier $\lambda = 1$ (Subsection 4.1, Eq. (40)). -/
public theorem det_augmentedMonodromyMatrix
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (t_neg t_pos : ℝ) :
    (augmentedMonodromyMatrix A_neg A_pos b t_neg t_pos).det =
      (stateMonodromyMatrix A_neg A_pos t_neg t_pos).det := by
  rw [augmentedMonodromyMatrix_eq_fromBlocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one]

end MonodromyAndStability

end Papers.arxiv_2407_16096
