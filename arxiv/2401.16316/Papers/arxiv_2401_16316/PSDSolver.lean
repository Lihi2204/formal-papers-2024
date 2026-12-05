module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v1),
   https://arxiv.org/abs/2401.16316v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.VariationalFormulation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Preconditioned Steepest Descent Solver, Energy Descent, and Coercivity

Preconditioner operator $A_h$ (Equation (3.10)), $A_h$-inner product and norm (Equation (3.9)),
dual norm $\|\delta_\phi J_h(\phi)\|_*$, Algorithm 1 (`alg:psd`, Equations (3.11)--(3.13)), unique
solvability and optimality of the one-dimensional PSD line search (Remark 3.3), steepest-descent
characterization (Lemma 4.1), energy descent (Corollary 4.2), and $A_h$-coercivity of
$\delta_\phi J_h$ (Lemma 4.3).

## Main declarations

- `Papers.arxiv_2401_16316.precondOp`, `Papers.arxiv_2401_16316.precondInner`,
  `Papers.arxiv_2401_16316.precondNorm`, `Papers.arxiv_2401_16316.psdDualNorm`:
  preconditioner operator $A_h$, induced inner product and norm on
  $\mathring{\mathcal{C}}_{\mathrm{per}}$, and dual norm $\|\cdot\|_*$.
- `Papers.arxiv_2401_16316.precondInv`, `Papers.arxiv_2401_16316.psdSearchDir`:
  inverse preconditioner $A_h^{-1}$ and PSD search direction $d_n$.
- `Papers.arxiv_2401_16316.exists_unique_psdStep`, `Papers.arxiv_2401_16316.psdAlpha`,
  `Papers.arxiv_2401_16316.psdStep`, `Papers.arxiv_2401_16316.psdIter`:
  exact 1D line-search optimality (Remark 3.3) and PSD iteration sequence $\{\phi^{(n)}\}$.
- `Papers.arxiv_2401_16316.psdDualNorm_eq_precondNorm`,
  `Papers.arxiv_2401_16316.psdFirstVar_psdSearchDir_eq`: steepest-descent identity
  (Lemma 4.1).
- `Papers.arxiv_2401_16316.psdIter_energy_antitone`: monotone energy descent along PSD
  iterations (Corollary 4.2).
- `Papers.arxiv_2401_16316.psdLowerConst`,
  `Papers.arxiv_2401_16316.psdFirstVar_sub_mul_ge_precondNorm`: $A_h$-coercivity lower bound
  (Lemma 4.3).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Sections 3 and 4:
  `\label{eq:nsdd-def}`, `\label{lem:lemma4}`.

## Formalization notes

- Lemma 4.3 states $\langle \delta_\phi J_h(u) - \delta_\phi J_h(v),
  u - v \rangle \ge C_{\mathrm{LB}} \|u - v\|_{A_h}^2$ for $u, v \in
  \mathring{\mathcal{C}}_{\mathrm{per}}$; here we state it under the natural domain
  hypotheses $|u_p| < 1$, $|v_p| < 1$, and $u - v \in \mathring{\mathcal{C}}_{\mathrm{per}}$
  (allowing translates in $W_h = \phi^k + \mathring{\mathcal{C}}_{\mathrm{per}}$), together with
  the specialization to `MeanZeroGrid`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open Finset

/-- Mean-zero property of the discrete Laplacian $\Delta_h u$. -/
lemma gridMean_discreteLaplacian_eq_zero {N : ℕ} [NeZero N] (u : GridFun N) :
    gridMean (discreteLaplacian u) = 0 :=
  gridMean_discreteLaplacian u

/-- Preconditioner linear operator $A_h \psi = (-\Delta_h)^{-1} \psi + \Delta t\,\psi -
\varepsilon^2 \Delta t\,\Delta_h \psi$ on $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def precondOp {N : ℕ} [NeZero N] (ε dt : ℝ) : MeanZeroGrid N →ₗ[ℝ] MeanZeroGrid N where
  toFun ψ :=
    ⟨(weightedInvElliptic (unitEdgeCoeff N) ψ).1 + dt • ψ.1 -
        (ε ^ 2 * dt) • discreteLaplacian ψ.1, by
      rw [mem_meanZeroGrid_iff, gridMean_sub, gridMean_add, gridMean_smul, gridMean_smul,
        (mem_meanZeroGrid_iff _).mp (weightedInvElliptic (unitEdgeCoeff N) ψ).2,
        (mem_meanZeroGrid_iff _).mp ψ.2, gridMean_discreteLaplacian]
      ring⟩
  map_add' ψ₁ ψ₂ := by
    ext p
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_add, discreteLaplacian_add]
    ring
  map_smul' c ψ := by
    ext p
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, RingHom.id_apply, map_smul, discreteLaplacian_smul]
    ring

lemma precondOp_val {N : ℕ} [NeZero N] (ε dt : ℝ) (ψ : MeanZeroGrid N) :
    (precondOp ε dt ψ).1 =
      (weightedInvElliptic (unitEdgeCoeff N) ψ).1 + dt • ψ.1 -
        (ε ^ 2 * dt) • discreteLaplacian ψ.1 := by
  unfold precondOp; rfl

@[simp]
lemma precondOp_apply {N : ℕ} [NeZero N] (ε dt : ℝ) (ψ : MeanZeroGrid N) (p : GridIdx N) :
    (precondOp ε dt ψ).1 p =
      (weightedInvElliptic (unitEdgeCoeff N) ψ).1 p + dt * ψ.1 p -
        (ε ^ 2 * dt) * discreteLaplacian ψ.1 p := by
  unfold precondOp; rfl

/-- Inner product induced by the preconditioner $A_h$ on $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def precondInner {N : ℕ} [NeZero N] (ε dt : ℝ) (u v : MeanZeroGrid N) : ℝ :=
  hMinusOneInner u v + dt * cellInner u.1 v.1 +
    ε ^ 2 * dt * edgeInner (discreteGrad u.1) (discreteGrad v.1)

lemma precondInner_def {N : ℕ} [NeZero N] (ε dt : ℝ) (u v : MeanZeroGrid N) :
    precondInner ε dt u v =
      hMinusOneInner u v + dt * cellInner u.1 v.1 +
        ε ^ 2 * dt * edgeInner (discreteGrad u.1) (discreteGrad v.1) := by
  unfold precondInner; rfl

lemma precondInner_symm {N : ℕ} [NeZero N] (ε dt : ℝ) (u v : MeanZeroGrid N) :
    precondInner ε dt u v = precondInner ε dt v u := by
  rw [precondInner_def, precondInner_def, hMinusOneInner_comm, cellInner_comm,
    edgeInner_grad_comm]

@[simp]
lemma precondInner_add_left {N : ℕ} [NeZero N] (ε dt : ℝ) (u v w : MeanZeroGrid N) :
    precondInner ε dt (u + v) w = precondInner ε dt u w + precondInner ε dt v w := by
  simp only [precondInner_def, hMinusOneInner_add_left, Submodule.coe_add, cellInner_add_left,
    edgeInner_grad_add_left]
  ring

@[simp]
lemma precondInner_add_right {N : ℕ} [NeZero N] (ε dt : ℝ) (u v w : MeanZeroGrid N) :
    precondInner ε dt u (v + w) = precondInner ε dt u v + precondInner ε dt u w := by
  rw [precondInner_symm, precondInner_add_left, precondInner_symm ε dt v u,
    precondInner_symm ε dt w u]

@[simp]
lemma precondInner_smul_left {N : ℕ} [NeZero N] (ε dt c : ℝ) (u v : MeanZeroGrid N) :
    precondInner ε dt (c • u) v = c * precondInner ε dt u v := by
  simp only [precondInner_def, hMinusOneInner_smul_left, Submodule.coe_smul_of_tower,
    cellInner_smul_left, edgeInner_grad_smul_left]
  ring

@[simp]
lemma precondInner_smul_right {N : ℕ} [NeZero N] (ε dt c : ℝ) (u v : MeanZeroGrid N) :
    precondInner ε dt u (c • v) = c * precondInner ε dt u v := by
  rw [precondInner_symm, precondInner_smul_left, precondInner_symm]

@[simp]
lemma precondInner_neg_left {N : ℕ} [NeZero N] (ε dt : ℝ) (u v : MeanZeroGrid N) :
    precondInner ε dt (-u) v = -precondInner ε dt u v := by
  rw [← neg_one_smul ℝ u, precondInner_smul_left]
  ring

@[simp]
lemma precondInner_neg_right {N : ℕ} [NeZero N] (ε dt : ℝ) (u v : MeanZeroGrid N) :
    precondInner ε dt u (-v) = -precondInner ε dt u v := by
  rw [← neg_one_smul ℝ v, precondInner_smul_right]
  ring

@[simp]
lemma precondInner_sub_left {N : ℕ} [NeZero N] (ε dt : ℝ) (u v w : MeanZeroGrid N) :
    precondInner ε dt (u - v) w = precondInner ε dt u w - precondInner ε dt v w := by
  rw [sub_eq_add_neg, precondInner_add_left, precondInner_neg_left, sub_eq_add_neg]

@[simp]
lemma precondInner_sub_right {N : ℕ} [NeZero N] (ε dt : ℝ) (u v w : MeanZeroGrid N) :
    precondInner ε dt u (v - w) = precondInner ε dt u v - precondInner ε dt u w := by
  rw [sub_eq_add_neg, precondInner_add_right, precondInner_neg_right, sub_eq_add_neg]

@[simp]
lemma precondInner_zero_left {N : ℕ} [NeZero N] (ε dt : ℝ) (v : MeanZeroGrid N) :
    precondInner ε dt 0 v = 0 := by
  rw [← zero_smul ℝ (0 : MeanZeroGrid N), precondInner_smul_left, zero_mul]

@[simp]
lemma precondInner_zero_right {N : ℕ} [NeZero N] (ε dt : ℝ) (u : MeanZeroGrid N) :
    precondInner ε dt u 0 = 0 := by
  rw [precondInner_symm, precondInner_zero_left]

lemma precondInner_self_nonneg {N : ℕ} [NeZero N] (ε : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (u : MeanZeroGrid N) :
    0 ≤ precondInner ε dt u u := by
  rw [precondInner_def]
  have h1 : 0 ≤ hMinusOneInner u u := hMinusOneInner_self_nonneg u
  have h2 : 0 ≤ dt * cellInner u.1 u.1 := mul_nonneg hdt (cellInner_self_nonneg u.1)
  have h3 : 0 ≤ ε ^ 2 * dt * edgeInner (discreteGrad u.1) (discreteGrad u.1) := by
    rw [← sq_gradNorm]
    exact mul_nonneg (mul_nonneg (sq_nonneg ε) hdt) (sq_nonneg _)
  linarith

lemma cellInner_precondOp_eq {N : ℕ} [NeZero N] (ε dt : ℝ) (u v : MeanZeroGrid N) :
    cellInner (precondOp ε dt u).1 v.1 = precondInner ε dt u v := by
  rw [precondOp_val, cellInner_sub_left, cellInner_add_left, cellInner_smul_left,
    cellInner_smul_left, cellInner_comm (weightedInvElliptic (unitEdgeCoeff N) u).1 v.1,
    ← hMinusOneInner_eq_cellInner, hMinusOneInner_comm,
    cellInner_comm (discreteLaplacian u.1) v.1, inner_discreteLaplacian_eq_neg,
    edgeInner_grad_comm, precondInner_def]
  ring

/-- Preconditioner norm $\|u\|_{A_h} = \sqrt{\langle A_h u, u \rangle}$ on
$\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def precondNorm {N : ℕ} [NeZero N] (ε dt : ℝ) (u : MeanZeroGrid N) : ℝ :=
  Real.sqrt (precondInner ε dt u u)

lemma precondNorm_def {N : ℕ} [NeZero N] (ε dt : ℝ) (u : MeanZeroGrid N) :
    precondNorm ε dt u = Real.sqrt (precondInner ε dt u u) := by
  unfold precondNorm; rfl

lemma precondNorm_nonneg {N : ℕ} [NeZero N] (ε dt : ℝ) (u : MeanZeroGrid N) :
    0 ≤ precondNorm ε dt u :=
  Real.sqrt_nonneg _

@[simp]
lemma sq_precondNorm {N : ℕ} [NeZero N] (ε : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (u : MeanZeroGrid N) :
    (precondNorm ε dt u) ^ 2 = precondInner ε dt u u :=
  Real.sq_sqrt (precondInner_self_nonneg ε hdt u)

lemma sq_precondNorm_eq {N : ℕ} [NeZero N] (ε : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (u : MeanZeroGrid N) :
    (precondNorm ε dt u) ^ 2 =
      hMinusOneSq u.1 + dt * (l2Norm u.1) ^ 2 + ε ^ 2 * dt * (gradNorm u.1) ^ 2 := by
  rw [sq_precondNorm ε hdt, precondInner_def, hMinusOneSq_eq_sq_norm, sq_hMinusOneNorm,
    sq_l2Norm, sq_gradNorm]

lemma abs_precondInner_le {N : ℕ} [NeZero N] (ε : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (u v : MeanZeroGrid N) :
    |precondInner ε dt u v| ≤ precondNorm ε dt u * precondNorm ε dt v := by
  let a := precondInner ε dt v v
  let b := precondInner ε dt u v
  let c := precondInner ε dt u u
  have ha : 0 ≤ a := precondInner_self_nonneg ε hdt v
  have hc : 0 ≤ c := precondInner_self_nonneg ε hdt u
  have hsq : b ^ 2 ≤ c * a := by
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hb0 : b = 0 := by
        by_contra hb_ne
        let t : ℝ := -(c + 1) / (2 * b)
        have hnonneg : 0 ≤ precondInner ε dt (u + t • v) (u + t • v) :=
          precondInner_self_nonneg ε hdt (u + t • v)
        have hexp : precondInner ε dt (u + t • v) (u + t • v) =
            c + 2 * t * b + t ^ 2 * a := by
          simp only [precondInner_add_left, precondInner_add_right, precondInner_smul_left,
            precondInner_smul_right, precondInner_symm ε dt v u, a, b, c]
          ring
        rw [hexp, ← ha0, mul_zero, add_zero] at hnonneg
        have hcancel : 2 * t * b = -(c + 1) := by
          dsimp [t]
          field_simp [hb_ne]
        linarith
      rw [hb0, sq, zero_mul]
      exact mul_nonneg hc ha
    · have hnonneg : 0 ≤ precondInner ε dt (a • u - b • v) (a • u - b • v) :=
        precondInner_self_nonneg ε hdt _
      have hexp : precondInner ε dt (a • u - b • v) (a • u - b • v) =
          a * (a * c - b ^ 2) := by
        simp only [precondInner_sub_left, precondInner_sub_right, precondInner_smul_left,
          precondInner_smul_right, precondInner_symm ε dt v u, a, b, c]
        ring
      rw [hexp] at hnonneg
      have hfac := nonneg_of_mul_nonneg_right hnonneg ha_pos
      linarith
  have hsq_abs : |b| ^ 2 ≤ (precondNorm ε dt u * precondNorm ε dt v) ^ 2 := by
    rw [sq_abs, mul_pow, sq_precondNorm ε hdt, sq_precondNorm ε hdt]
    exact hsq
  nlinarith [abs_nonneg b, precondNorm_nonneg ε dt u, precondNorm_nonneg ε dt v,
    mul_nonneg (precondNorm_nonneg ε dt u) (precondNorm_nonneg ε dt v)]

lemma precondNorm_pos_of_ne_zero {N : ℕ} [NeZero N] (ε : ℝ) {dt : ℝ} (hdt : 0 < dt)
    {u : MeanZeroGrid N} (hu : u ≠ 0) :
    0 < precondNorm ε dt u := by
  rw [precondNorm_def, Real.sqrt_pos, precondInner_def]
  have h1 : 0 ≤ hMinusOneInner u u := hMinusOneInner_self_nonneg u
  have h3 : 0 ≤ ε ^ 2 * dt * edgeInner (discreteGrad u.1) (discreteGrad u.1) := by
    rw [← sq_gradNorm]
    exact mul_nonneg (mul_nonneg (sq_nonneg ε) (le_of_lt hdt)) (sq_nonneg _)
  have hu1 : u.1 ≠ 0 := fun h ↦ hu (Subtype.ext h)
  have hcell_pos : 0 < cellInner u.1 u.1 :=
    lt_of_le_of_ne (cellInner_self_nonneg u.1)
      (Ne.symm (mt (cellInner_self_eq_zero_iff u.1).mp hu1))
  have h2 : 0 < dt * cellInner u.1 u.1 := mul_pos hdt hcell_pos
  linarith

lemma precondNorm_eq_zero_iff {N : ℕ} [NeZero N] (ε : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (u : MeanZeroGrid N) :
    precondNorm ε dt u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    exact ne_of_gt (precondNorm_pos_of_ne_zero ε hdt hu) h
  · rintro rfl
    rw [precondNorm_def, precondInner_zero_left, Real.sqrt_zero]

/-- Dual norm $\|\delta_\phi J_h(u)\|_*$ with respect to the preconditioner norm $\|\cdot\|_{A_h}$
on $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def psdDualNorm {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) : ℝ :=
  sSup {r : ℝ | ∃ v : MeanZeroGrid N,
    r = |psdFirstVar θ₀ ε dt uPrev u v.1| / precondNorm ε dt v}

lemma psdDualNorm_def {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) :
    psdDualNorm θ₀ ε dt uPrev u =
      sSup {r : ℝ | ∃ v : MeanZeroGrid N,
        r = |psdFirstVar θ₀ ε dt uPrev u v.1| / precondNorm ε dt v} := by
  unfold psdDualNorm; rfl

lemma precondOp_injective {N : ℕ} [NeZero N] (ε : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    Function.Injective (precondOp (N := N) ε dt) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have h0 : cellInner (precondOp ε dt u).1 u.1 = 0 := by
    rw [hu, ZeroMemClass.coe_zero, cellInner_zero_left]
  rw [cellInner_precondOp_eq, ← sq_precondNorm ε (le_of_lt hdt)] at h0
  exact (precondNorm_eq_zero_iff ε hdt u).mp (sq_eq_zero_iff.mp h0)

/-- Linear equivalence $A_h : \mathring{\mathcal{C}}_{\mathrm{per}} \simeqₗ[\mathbb{R}]
\mathring{\mathcal{C}}_{\mathrm{per}}$ for $\Delta t > 0$. -/
def precondEquiv {N : ℕ} [NeZero N] (ε dt : ℝ) (hdt : 0 < dt) :
    MeanZeroGrid N ≃ₗ[ℝ] MeanZeroGrid N :=
  LinearEquiv.ofBijective (precondOp ε dt)
    ⟨precondOp_injective ε hdt,
      LinearMap.injective_iff_surjective.mp (precondOp_injective ε hdt)⟩

/-- Inverse preconditioner $A_h^{-1}$ on $\mathring{\mathcal{C}}_{\mathrm{per}}$ for $\Delta t > 0$,
extended by $0$ otherwise. -/
def precondInv {N : ℕ} [NeZero N] (ε dt : ℝ) : MeanZeroGrid N →ₗ[ℝ] MeanZeroGrid N :=
  if hdt : 0 < dt then (precondEquiv ε dt hdt).symm.toLinearMap else 0

lemma precondOp_precondInv {N : ℕ} [NeZero N] {ε dt : ℝ} (hdt : 0 < dt)
    (w : MeanZeroGrid N) :
    precondOp ε dt (precondInv ε dt w) = w := by
  unfold precondInv
  split_ifs
  exact (precondEquiv ε dt hdt).apply_symm_apply w

lemma precondInv_precondOp {N : ℕ} [NeZero N] {ε dt : ℝ} (hdt : 0 < dt)
    (w : MeanZeroGrid N) :
    precondInv ε dt (precondOp ε dt w) = w := by
  unfold precondInv
  split_ifs
  exact (precondEquiv ε dt hdt).symm_apply_apply w

/-- Preconditioned steepest descent search direction $d_n = A_h^{-1} (f - \mathcal{N}_h(u))$
projected onto $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def psdSearchDir {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) : MeanZeroGrid N :=
  precondInv ε dt (toMeanZero (fun p ↦ θ₀ * dt * uPrev p - nonlinearOp ε dt uPrev u p))

lemma psdSearchDir_def {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) :
    psdSearchDir θ₀ ε dt uPrev u =
      precondInv ε dt (toMeanZero (fun p ↦ θ₀ * dt * uPrev p - nonlinearOp ε dt uPrev u p)) := by
  unfold psdSearchDir; rfl

lemma precondOp_psdSearchDir {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    (θ₀ ε : ℝ) (uPrev u : GridFun N) :
    precondOp ε dt (psdSearchDir θ₀ ε dt uPrev u) =
      toMeanZero (fun p ↦ θ₀ * dt * uPrev p - nonlinearOp ε dt uPrev u p) := by
  rw [psdSearchDir_def, precondOp_precondInv hdt]

lemma precondInner_psdSearchDir {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    (θ₀ ε : ℝ) (uPrev u : GridFun N) (v : MeanZeroGrid N) :
    precondInner ε dt (psdSearchDir θ₀ ε dt uPrev u) v =
      -psdFirstVar θ₀ ε dt uPrev u v.1 := by
  rw [← cellInner_precondOp_eq, precondOp_psdSearchDir hdt]
  let w : GridFun N := fun p ↦ θ₀ * dt * uPrev p - nonlinearOp ε dt uPrev u p
  have hcell : cellInner (toMeanZero w).1 v.1 = cellInner w v.1 := by
    have heq : (toMeanZero w).1 = w - fun _ ↦ gridMean w :=
      funext fun p ↦ toMeanZero_apply w p
    rw [heq, cellInner_sub_left,
      @cellInner_const_meanZero _ _ (fun _ ↦ gridMean w) (fun _ _ ↦ rfl) v, sub_zero]
  change cellInner (toMeanZero w).1 v.1 = _
  rw [hcell, psdFirstVar_eq_cellInner_nonlinearOp]
  have hneg : w = -(fun p ↦ nonlinearOp ε dt uPrev u p - θ₀ * dt * uPrev p) := by
    ext p; dsimp [w]; simp
  rw [hneg, cellInner_neg_left]

lemma psdFirstVar_line_expand {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N)
    (d : MeanZeroGrid N) (t : ℝ) :
    psdFirstVar θ₀ ε dt uPrev (u + t • d.1) d.1 =
      psdFirstVar θ₀ ε dt uPrev u d.1 +
        t * (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2) +
        dt * (cellInner (fun p ↦ floryHugginsDeriv (u p + t * d.1 p)) d.1 -
          cellInner (fun p ↦ floryHugginsDeriv (u p)) d.1) := by
  have hw : toMeanZero ((u + t • d.1) - uPrev) = toMeanZero (u - uPrev) + t • d := by
    ext p
    have hdmean : gridMean d.1 = 0 := (mem_meanZeroGrid_iff d.1).mp d.2
    have hsub : (u + t • d.1) - uPrev = (u - uPrev) + t • d.1 := by
      ext q; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [toMeanZero_apply, hsub, gridMean_add, gridMean_smul, hdmean, mul_zero, add_zero,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : cellInner (weightedInvElliptic (unitEdgeCoeff N)
      (toMeanZero ((u + t • d.1) - uPrev))).1 d.1 =
      cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u - uPrev))).1 d.1 +
        t * hMinusOneInner d d := by
    rw [hw, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
      cellInner_add_left, cellInner_smul_left,
      cellInner_comm (weightedInvElliptic (unitEdgeCoeff N) d).1 d.1,
      ← hMinusOneInner_eq_cellInner]
  have h2 : edgeInner (discreteGrad (u + t • d.1)) (discreteGrad d.1) =
      edgeInner (discreteGrad u) (discreteGrad d.1) + t * (gradNorm d.1) ^ 2 := by
    rw [edgeInner_grad_add_left, edgeInner_grad_smul_left, sq_gradNorm]
  rw [psdFirstVar_def, psdFirstVar_def, h1, h2]
  have hfh : (fun p ↦ floryHugginsDeriv ((u + t • d.1) p)) =
      fun p ↦ floryHugginsDeriv (u p + t * d.1 p) := by
    ext p; simp
  rw [hfh]
  ring

private lemma gradNorm_pos_of_ne_zero {N : ℕ} [NeZero N] {d : MeanZeroGrid N} (hd : d ≠ 0) :
    0 < gradNorm d.1 := by
  by_contra hle
  have hint := l2Norm_le_sqrt_hMinusOne_mul_grad d
  rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle), mul_zero] at hint
  have hl0 : l2Norm d.1 = 0 := le_antisymm hint (l2Norm_nonneg d.1)
  have hsq0 : cellInner d.1 d.1 = 0 := by
    rw [← sq_l2Norm, hl0]; norm_num
  exact hd (Subtype.ext ((cellInner_self_eq_zero_iff d.1).mp hsq0))

/-- Remark 3.3: Existence, uniqueness, positivity, and 1D global optimality of the PSD line-search
step size $\bar{\alpha}$ whenever $d \ne 0$. -/
theorem exists_unique_psdStep {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev u : GridFun N} (hu : ∀ p, |u p| < 1) (hadm : inAdmissibleSet uPrev u)
    (hd : psdSearchDir θ₀ ε dt uPrev u ≠ 0) :
    ∃! α : ℝ, 0 < α ∧
      (∀ p, |u p + α * (psdSearchDir θ₀ ε dt uPrev u).1 p| < 1) ∧
      psdFirstVar θ₀ ε dt uPrev (u + α • (psdSearchDir θ₀ ε dt uPrev u).1)
        (psdSearchDir θ₀ ε dt uPrev u).1 = 0 ∧
      (∀ t : ℝ, (∀ p, |u p + t * (psdSearchDir θ₀ ε dt uPrev u).1 p| ≤ 1) →
        psdEnergy θ₀ ε dt uPrev (u + α • (psdSearchDir θ₀ ε dt uPrev u).1) ≤
          psdEnergy θ₀ ε dt uPrev (u + t • (psdSearchDir θ₀ ε dt uPrev u).1)) := by
  let d := psdSearchDir θ₀ ε dt uPrev u
  have hd_ne : d ≠ 0 := hd
  let g : ℝ → ℝ := fun t ↦ psdFirstVar θ₀ ε dt uPrev (u + t • d.1) d.1
  have hg0 : g 0 < 0 := by
    have h0 : g 0 = -(precondNorm ε dt d) ^ 2 := by
      have hpre := precondInner_psdSearchDir hdt θ₀ ε uPrev u d
      dsimp [g, d] at hpre ⊢
      rw [zero_smul, add_zero, sq_precondNorm ε (le_of_lt hdt)]
      linarith
    rw [h0]
    have hpos := precondNorm_pos_of_ne_zero ε hdt hd_ne
    nlinarith
  have huniq : ∀ α₁ α₂ : ℝ,
      (∀ p, |u p + α₁ * d.1 p| < 1) → g α₁ = 0 →
      (∀ p, |u p + α₂ * d.1 p| < 1) → g α₂ = 0 → α₁ = α₂ := by
    intro α₁ α₂ h₁ hg₁ h₂ hg₂
    have hcell_sub : cellInner (fun p ↦ floryHugginsDeriv (u p + α₁ * d.1 p)) d.1 -
        cellInner (fun p ↦ floryHugginsDeriv (u p + α₂ * d.1 p)) d.1 =
        cellInner (fun p ↦ floryHugginsDeriv (u p + α₁ * d.1 p) -
          floryHugginsDeriv (u p + α₂ * d.1 p)) d.1 := by
      rw [cellInner_def, cellInner_def, cellInner_def, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hdiff : g α₁ - g α₂ =
        (α₁ - α₂) * (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2) +
          dt * cellInner (fun p ↦ floryHugginsDeriv (u p + α₁ * d.1 p) -
            floryHugginsDeriv (u p + α₂ * d.1 p)) d.1 := by
      dsimp [g]
      rw [psdFirstVar_line_expand, psdFirstVar_line_expand, ← hcell_sub]
      ring
    have hmul0 : (α₁ - α₂) * (g α₁ - g α₂) = 0 := by rw [hg₁, hg₂, sub_self, mul_zero]
    rw [hdiff] at hmul0
    have hfh_nn : 0 ≤ dt * ((α₁ - α₂) *
        cellInner (fun p ↦ floryHugginsDeriv (u p + α₁ * d.1 p) -
          floryHugginsDeriv (u p + α₂ * d.1 p)) d.1) := by
      refine mul_nonneg (le_of_lt hdt) ?_
      rw [cellInner_def, mul_left_comm, Finset.mul_sum]
      refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ ?_)
      have hp1 := abs_lt.mp (h₁ p)
      have hp2 := abs_lt.mp (h₂ p)
      have hsub := floryHugginsDeriv_sub_mul_ge hp1.1 hp1.2 hp2.1 hp2.2
      have heq : (α₁ - α₂) *
          ((floryHugginsDeriv (u p + α₁ * d.1 p) -
            floryHugginsDeriv (u p + α₂ * d.1 p)) * d.1 p) =
          (floryHugginsDeriv (u p + α₁ * d.1 p) - floryHugginsDeriv (u p + α₂ * d.1 p)) *
            ((u p + α₁ * d.1 p) - (u p + α₂ * d.1 p)) := by ring
      linarith
    have hgrad_pos : 0 < hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2 := by
      have h1 : 0 ≤ hMinusOneInner d d := hMinusOneInner_self_nonneg d
      have h2 : 0 < ε ^ 2 * dt * (gradNorm d.1) ^ 2 :=
        mul_pos (mul_pos (sq_pos_of_pos hε) hdt) (sq_pos_of_pos (gradNorm_pos_of_ne_zero hd_ne))
      linarith
    have hsq_le : (α₁ - α₂) ^ 2 * (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2) ≤ 0 := by
      nlinarith
    have hsq0 : (α₁ - α₂) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < (α₁ - α₂) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      linarith [mul_pos hpos hgrad_pos]
    linarith [sq_eq_zero_iff.mp hsq0]
  let Spos : Finset (GridIdx N) := Finset.univ.filter (fun p ↦ d.1 p ≠ 0)
  have hSpos : Spos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hd_ne
    ext p
    by_contra hp
    have hmem : p ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty p hmem
  let upper : GridIdx N → ℝ := fun p ↦
    if 0 < d.1 p then (1 - u p) / d.1 p else (1 + u p) / (-d.1 p)
  have hupper_pos : ∀ p ∈ Spos, 0 < upper p := by
    intro p hp
    have hd_p : d.1 p ≠ 0 := (Finset.mem_filter.mp hp).2
    have hup := abs_lt.mp (hu p)
    dsimp [upper]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · exact div_pos (by linarith) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hd_p))
  let αmax : ℝ := Spos.inf' hSpos upper
  have hαmax_pos : 0 < αmax := (Finset.lt_inf'_iff hSpos).mpr hupper_pos
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hSpos upper
  have hp₀_ne : d.1 p₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
  have hbox_open : ∀ t : ℝ, 0 ≤ t → t < αmax → ∀ p, |u p + t * d.1 p| < 1 := by
    intro t ht0 htmax p
    have hup := abs_lt.mp (hu p)
    by_cases hdp : d.1 p = 0
    · simpa [hdp] using hu p
    · have hp_mem : p ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hdp⟩
      have ht_up : t < upper p := lt_of_lt_of_le htmax (Finset.inf'_le upper hp_mem)
      dsimp [upper] at ht_up
      split_ifs at ht_up with hpos
      · rw [lt_div_iff₀ hpos] at ht_up
        exact abs_lt.mpr ⟨by nlinarith, by linarith⟩
      · have hneg : d.1 p < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdp
        rw [lt_div_iff₀ (neg_pos.mpr hneg)] at ht_up
        exact abs_lt.mpr ⟨by linarith, by nlinarith⟩
  have hmono_term : ∀ (p : GridIdx N) {t : ℝ}, 0 ≤ t → t < αmax →
      floryHugginsDeriv (u p) * d.1 p ≤ floryHugginsDeriv (u p + t * d.1 p) * d.1 p := by
    intro p t ht0 htmax
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · have hpt := abs_lt.mp (hbox_open t ht0 htmax p)
      have hpu := abs_lt.mp (hu p)
      have hmul := floryHugginsDeriv_sub_mul_ge hpt.1 hpt.2 hpu.1 hpu.2
      have heq : (floryHugginsDeriv (u p + t * d.1 p) - floryHugginsDeriv (u p)) *
          ((u p + t * d.1 p) - u p) =
          t * ((floryHugginsDeriv (u p + t * d.1 p) - floryHugginsDeriv (u p)) * d.1 p) := by
        ring
      rw [heq] at hmul
      linarith [nonneg_of_mul_nonneg_right hmul ht_pos]
  have hh2_pos : 0 < (meshSize N) ^ 2 := sq_pos_of_pos (meshSize_pos N)
  have hc_pos : 0 < dt * (meshSize N) ^ 2 := mul_pos hdt hh2_pos
  have hdp₀_abs : 0 < |d.1 p₀| := abs_pos.mpr hp₀_ne
  let L : ℝ := min (1 + u p₀) (1 - u p₀)
  have hL_pos : 0 < L := by
    have hpu₀ := abs_lt.mp (hu p₀)
    exact lt_min (by linarith) (by linarith)
  let B : ℝ := |g 0| + 1
  let M : ℝ := Real.log L -
    (B / (dt * (meshSize N) ^ 2) + |floryHugginsDeriv (u p₀) * d.1 p₀|) / |d.1 p₀|
  let δ : ℝ := min (αmax / 2) (Real.exp M / (2 * |d.1 p₀|))
  have hδ_pos : 0 < δ := lt_min (half_pos hαmax_pos) (div_pos (Real.exp_pos _) (by positivity))
  let t₁ : ℝ := αmax - δ
  have ht₁_pos : 0 < t₁ := by
    have : δ ≤ αmax / 2 := min_le_left _ _
    linarith
  have ht₁_lt : t₁ < αmax := by linarith
  have hp₀_blowup : B < dt * (meshSize N) ^ 2 *
      (floryHugginsDeriv (u p₀ + t₁ * d.1 p₀) * d.1 p₀ - floryHugginsDeriv (u p₀) * d.1 p₀) := by
    have hδ_exp : δ * |d.1 p₀| < Real.exp M := by
      have h1 : δ ≤ Real.exp M / (2 * |d.1 p₀|) := min_le_right _ _
      have h2 : δ * |d.1 p₀| ≤ (Real.exp M / (2 * |d.1 p₀|)) * |d.1 p₀| :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hdp₀_abs)
      have h3 : (Real.exp M / (2 * |d.1 p₀|)) * |d.1 p₀| = Real.exp M / 2 := by
        field_simp [ne_of_gt hdp₀_abs]
      linarith [Real.exp_pos M]
    have hlog_δ : Real.log (δ * |d.1 p₀|) < M := by
      calc Real.log (δ * |d.1 p₀|) < Real.log (Real.exp M) :=
            Real.log_lt_log (mul_pos hδ_pos hdp₀_abs) hδ_exp
        _ = M := Real.log_exp M
    have hlog_dif : (B / (dt * (meshSize N) ^ 2) +
        |floryHugginsDeriv (u p₀) * d.1 p₀|) / |d.1 p₀| <
        Real.log L - Real.log (δ * |d.1 p₀|) := by
      dsimp [M] at hlog_δ; linarith
    have hfh_lower : Real.log L - Real.log (δ * |d.1 p₀|) ≤
        floryHugginsDeriv (u p₀ + t₁ * d.1 p₀) * (d.1 p₀ / |d.1 p₀|) := by
      have hαmax_eq : αmax = upper p₀ := hp₀_eq
      dsimp [upper] at hαmax_eq
      split_ifs at hαmax_eq with hpos
      · have heq_m : 1 - (u p₀ + t₁ * d.1 p₀) = δ * |d.1 p₀| := by
          have hup_eq : αmax * d.1 p₀ = 1 - u p₀ := by
            rw [hαmax_eq, div_mul_cancel₀ _ (ne_of_gt hpos)]
          rw [abs_of_pos hpos]
          dsimp [t₁]; linarith
        have hge_p : L ≤ 1 + (u p₀ + t₁ * d.1 p₀) :=
          le_trans (min_le_left _ _) (by nlinarith [ht₁_pos, hpos])
        have hlog1 : Real.log L ≤ Real.log (1 + (u p₀ + t₁ * d.1 p₀)) :=
          Real.log_le_log hL_pos hge_p
        have hdiv1 : d.1 p₀ / |d.1 p₀| = 1 := by rw [abs_of_pos hpos, div_self (ne_of_gt hpos)]
        rw [hdiv1, mul_one, floryHugginsDeriv_def, heq_m]
        linarith
      · have hneg : d.1 p₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp₀_ne
        have hpos' : 0 < -d.1 p₀ := neg_pos.mpr hneg
        have heq_p : 1 + (u p₀ + t₁ * d.1 p₀) = δ * |d.1 p₀| := by
          have hup_eq : αmax * (-d.1 p₀) = 1 + u p₀ := by
            rw [hαmax_eq, div_mul_cancel₀ _ (ne_of_gt hpos')]
          rw [abs_of_neg hneg]
          dsimp [t₁]; linarith
        have hge_m : L ≤ 1 - (u p₀ + t₁ * d.1 p₀) :=
          le_trans (min_le_right _ _) (by nlinarith [ht₁_pos, hneg])
        have hlog1 : Real.log L ≤ Real.log (1 - (u p₀ + t₁ * d.1 p₀)) :=
          Real.log_le_log hL_pos hge_m
        have hdiv1 : d.1 p₀ / |d.1 p₀| = -1 := by
          rw [abs_of_neg hneg, div_neg, div_self hp₀_ne]
        rw [hdiv1, mul_neg_one, floryHugginsDeriv_def, heq_p]
        linarith
    have hmul_abs := mul_lt_mul_of_pos_right (lt_of_lt_of_le hlog_dif hfh_lower) hdp₀_abs
    rw [div_mul_cancel₀ _ (ne_of_gt hdp₀_abs), mul_assoc, div_mul_cancel₀ _ (ne_of_gt hdp₀_abs)]
      at hmul_abs
    have hdiff_gt : B / (dt * (meshSize N) ^ 2) <
        floryHugginsDeriv (u p₀ + t₁ * d.1 p₀) * d.1 p₀ - floryHugginsDeriv (u p₀) * d.1 p₀ := by
      linarith [le_abs_self (floryHugginsDeriv (u p₀) * d.1 p₀)]
    have hmul_c := mul_lt_mul_of_pos_left hdiff_gt hc_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at hmul_c
  have hg_t₁ : 0 < g t₁ := by
    have hlin_nn : 0 ≤ t₁ * (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2) := by
      have h1 : 0 ≤ hMinusOneInner d d := hMinusOneInner_self_nonneg d
      have h2 : 0 ≤ ε ^ 2 * dt * (gradNorm d.1) ^ 2 := by positivity
      exact mul_nonneg (le_of_lt ht₁_pos) (add_nonneg h1 h2)
    have hsum_ge : floryHugginsDeriv (u p₀ + t₁ * d.1 p₀) * d.1 p₀ -
        floryHugginsDeriv (u p₀) * d.1 p₀ ≤
        ∑ p : GridIdx N, (floryHugginsDeriv (u p + t₁ * d.1 p) * d.1 p -
          floryHugginsDeriv (u p) * d.1 p) :=
      Finset.single_le_sum (fun p _ ↦ sub_nonneg.mpr (hmono_term p (le_of_lt ht₁_pos) ht₁_lt))
        (Finset.mem_univ p₀)
    have hcell_ge : dt * (meshSize N) ^ 2 *
        (floryHugginsDeriv (u p₀ + t₁ * d.1 p₀) * d.1 p₀ -
          floryHugginsDeriv (u p₀) * d.1 p₀) ≤
        dt * (cellInner (fun p ↦ floryHugginsDeriv (u p + t₁ * d.1 p)) d.1 -
          cellInner (fun p ↦ floryHugginsDeriv (u p)) d.1) := by
      rw [cellInner_def, cellInner_def, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hc_pos)
    have hexp : g t₁ = g 0 + t₁ * (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2) +
        dt * (cellInner (fun p ↦ floryHugginsDeriv (u p + t₁ * d.1 p)) d.1 -
          cellInner (fun p ↦ floryHugginsDeriv (u p)) d.1) := by
      dsimp [g]
      simpa using psdFirstVar_line_expand θ₀ ε dt uPrev u d t₁
    linarith [neg_abs_le (g 0)]
  have hg_cont : ContinuousOn g (Set.Icc 0 t₁) := by
    have hg_eq : g = fun t ↦
        g 0 + t * (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2) +
          dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N,
            (floryHugginsDeriv (u p + t * d.1 p) * d.1 p)) -
          dt * cellInner (fun p ↦ floryHugginsDeriv (u p)) d.1 := by
      ext t
      dsimp [g]
      rw [psdFirstVar_line_expand, cellInner_def (fun p ↦ floryHugginsDeriv (u p + t * d.1 p))]
      simp only [zero_smul, add_zero]
      ring
    rw [hg_eq]
    have hsum_cont : ContinuousOn
        (fun t ↦ ∑ p : GridIdx N, floryHugginsDeriv (u p + t * d.1 p) * d.1 p)
        (Set.Icc 0 t₁) := by
      have hterm : ∀ p : GridIdx N, ContinuousOn
          (fun t ↦ floryHugginsDeriv (u p + t * d.1 p) * d.1 p) (Set.Icc 0 t₁) := by
        intro p
        refine ContinuousOn.mul ?_ continuousOn_const
        have hlog1 : ContinuousOn (fun t ↦ Real.log (1 + (u p + t * d.1 p))) (Set.Icc 0 t₁) := by
          refine ContinuousOn.log (by fun_prop) fun t ht ↦ ne_of_gt ?_
          have hpt := abs_lt.mp (hbox_open t ht.1 (lt_of_le_of_lt ht.2 ht₁_lt) p)
          linarith
        have hlog2 : ContinuousOn (fun t ↦ Real.log (1 - (u p + t * d.1 p))) (Set.Icc 0 t₁) := by
          refine ContinuousOn.log (by fun_prop) fun t ht ↦ ne_of_gt ?_
          have hpt := abs_lt.mp (hbox_open t ht.1 (lt_of_le_of_lt ht.2 ht₁_lt) p)
          linarith
        have hfh_eq : (fun t ↦ floryHugginsDeriv (u p + t * d.1 p)) =
            fun t ↦ Real.log (1 + (u p + t * d.1 p)) - Real.log (1 - (u p + t * d.1 p)) := by
          ext t; exact floryHugginsDeriv_def _
        rw [hfh_eq]
        exact hlog1.sub hlog2
      intro t ht
      induction (Finset.univ : Finset (GridIdx N)) using Finset.induction_on with
      | empty => simp [continuousWithinAt_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a t ht).add ih
    exact (((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).add
      (continuousOn_const.mul (continuousOn_const.mul hsum_cont))).sub continuousOn_const)
  obtain ⟨α, hα_mem, hα_zero⟩ :=
    intermediate_value_Icc (le_of_lt ht₁_pos) hg_cont ⟨le_of_lt hg0, le_of_lt hg_t₁⟩
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_mem.1 with h0 | hpos
    · rw [← h0] at hα_zero
      linarith
    · exact hpos
  have hα_bnd : ∀ p, |u p + α * d.1 p| < 1 :=
    hbox_open α hα_mem.1 (lt_of_le_of_lt hα_mem.2 ht₁_lt)
  have hα_min : ∀ t : ℝ, (∀ p, |u p + t * d.1 p| ≤ 1) →
      psdEnergy θ₀ ε dt uPrev (u + α • d.1) ≤ psdEnergy θ₀ ε dt uPrev (u + t • d.1) := by
    intro t ht
    have hα_adm : inAdmissibleSet uPrev (u + α • d.1) := by
      rw [inAdmissibleSet_iff] at hadm ⊢
      have heq : (u + α • d.1) - uPrev = (u - uPrev) + α • d.1 := by ext p; simp; ring
      rw [heq, gridMean_add, gridMean_smul, hadm, (mem_meanZeroGrid_iff d.1).mp d.2,
        mul_zero, add_zero]
    have ht_adm : inAdmissibleSet uPrev (u + t • d.1) := by
      rw [inAdmissibleSet_iff] at hadm ⊢
      have heq : (u + t • d.1) - uPrev = (u - uPrev) + t • d.1 := by ext p; simp; ring
      rw [heq, gridMean_add, gridMean_smul, hadm, (mem_meanZeroGrid_iff d.1).mp d.2,
        mul_zero, add_zero]
    have hsub := psdEnergy_sub_ge_firstVar (θ₀ := θ₀) (ε := ε) (le_of_lt hdt)
      ht_adm hα_adm ht hα_bnd
    have hdiff : (u + t • d.1) - (u + α • d.1) = (t - α) • d.1 := by
      ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hvar0 : psdFirstVar θ₀ ε dt uPrev (u + α • d.1) ((u + t • d.1) - (u + α • d.1)) = 0 := by
      rw [hdiff, psdFirstVar_def, cellInner_smul_right, cellInner_smul_right,
        cellInner_smul_right, edgeInner_grad_smul_right]
      have h0 : psdFirstVar θ₀ ε dt uPrev (u + α • d.1) d.1 = 0 := hα_zero
      rw [psdFirstVar_def] at h0
      calc _ = (t - α) *
            (cellInner (weightedInvElliptic (unitEdgeCoeff N)
              (toMeanZero ((u + α • d.1) - uPrev))).1 d.1 +
              dt * cellInner (fun p ↦ floryHugginsDeriv ((u + α • d.1) p)) d.1 +
              ε ^ 2 * dt * edgeInner (discreteGrad (u + α • d.1)) (discreteGrad d.1) -
              cellInner (fun p ↦ θ₀ * dt * uPrev p) d.1) := by ring
        _ = (t - α) * 0 := by rw [h0]
        _ = 0 := mul_zero _
    linarith
  refine ⟨α, ⟨hα_pos, hα_bnd, hα_zero, hα_min⟩,
    fun β ⟨_, hβ_bnd, hβ_zero, _⟩ ↦ huniq β α hβ_bnd hβ_zero hα_bnd hα_zero⟩

/-- Line-search step size $\bar{\alpha}$ for one PSD iteration (zero when $d_n = 0$). -/
def psdAlpha {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) : ℝ :=
  @dite ℝ
    (0 < ε ∧ 0 < dt ∧ (∀ p, |u p| < 1) ∧ inAdmissibleSet uPrev u ∧
      psdSearchDir θ₀ ε dt uPrev u ≠ 0)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_unique_psdStep h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists)
    (fun _ ↦ 0)

private lemma psdAlpha_eq_choose {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev u : GridFun N} (hu : ∀ p, |u p| < 1) (hadm : inAdmissibleSet uPrev u)
    (hd : psdSearchDir θ₀ ε dt uPrev u ≠ 0) :
    psdAlpha θ₀ ε dt uPrev u =
      Classical.choose (exists_unique_psdStep hε hdt hu hadm hd).exists := by
  classical
  unfold psdAlpha
  split_ifs with h
  · rfl
  · exact absurd ⟨hε, hdt, hu, hadm, hd⟩ h

/-- One step of the preconditioned steepest descent algorithm: $\phi^{(n+1)} = \phi^{(n)} +
\bar{\alpha} d_n$. -/
def psdStep {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) : GridFun N :=
  u + psdAlpha θ₀ ε dt uPrev u • (psdSearchDir θ₀ ε dt uPrev u).1

lemma psdStep_def {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) :
    psdStep θ₀ ε dt uPrev u =
      u + psdAlpha θ₀ ε dt uPrev u • (psdSearchDir θ₀ ε dt uPrev u).1 := by
  unfold psdStep; rfl

@[simp]
lemma psdStep_apply {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) (p : GridIdx N) :
    psdStep θ₀ ε dt uPrev u p =
      u p + psdAlpha θ₀ ε dt uPrev u * (psdSearchDir θ₀ ε dt uPrev u).1 p := by
  unfold psdStep; rfl

/-- Sequence $\{\phi^{(n)}\}$ generated by the PSD algorithm starting from $\phi^{(0)} = \phi^k$. -/
def psdIter {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev : GridFun N) : ℕ → GridFun N
  | 0 => uPrev
  | n + 1 => psdStep θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n)

@[simp]
lemma psdIter_zero {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev : GridFun N) :
    psdIter θ₀ ε dt uPrev 0 = uPrev := by
  unfold psdIter; rfl

@[simp]
lemma psdIter_succ {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev : GridFun N) (n : ℕ) :
    psdIter θ₀ ε dt uPrev (n + 1) = psdStep θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n) := by
  conv_lhs => unfold psdIter

lemma psdStep_inAdmissibleSet {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) {uPrev u : GridFun N}
    (hadm : inAdmissibleSet uPrev u) :
    inAdmissibleSet uPrev (psdStep θ₀ ε dt uPrev u) := by
  rw [inAdmissibleSet_iff] at hadm ⊢
  unfold psdStep
  have heq : (u + psdAlpha θ₀ ε dt uPrev u • (psdSearchDir θ₀ ε dt uPrev u).1) - uPrev =
      (u - uPrev) + psdAlpha θ₀ ε dt uPrev u • (psdSearchDir θ₀ ε dt uPrev u).1 := by
    ext p; simp; ring
  rw [heq, gridMean_add, gridMean_smul, hadm,
    (mem_meanZeroGrid_iff _).mp (psdSearchDir θ₀ ε dt uPrev u).2, mul_zero, add_zero]

lemma psdStep_linfNorm_lt_one {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev u : GridFun N} (hu : ∀ p, |u p| < 1) (hadm : inAdmissibleSet uPrev u) :
    ∀ p, |psdStep θ₀ ε dt uPrev u p| < 1 := by
  unfold psdStep
  by_cases hd : psdSearchDir θ₀ ε dt uPrev u = 0
  · simp [hd, hu]
  · rw [psdAlpha_eq_choose hε hdt hu hadm hd]
    exact (Classical.choose_spec
      (exists_unique_psdStep hε hdt hu hadm hd).exists).2.1

lemma psdStep_zero_deriv {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev u : GridFun N} (hu : ∀ p, |u p| < 1) (hadm : inAdmissibleSet uPrev u) :
    psdFirstVar θ₀ ε dt uPrev (psdStep θ₀ ε dt uPrev u)
      (psdSearchDir θ₀ ε dt uPrev u).1 = 0 := by
  unfold psdStep
  by_cases hd : psdSearchDir θ₀ ε dt uPrev u = 0
  · have h0 := precondInner_psdSearchDir hdt θ₀ ε uPrev u 0
    rw [precondInner_zero_right] at h0
    have hvar0 : psdFirstVar θ₀ ε dt uPrev u 0 = 0 := by
      change psdFirstVar θ₀ ε dt uPrev u (0 : MeanZeroGrid N).1 = 0
      linarith
    simp [hd, hvar0]
  · rw [psdAlpha_eq_choose hε hdt hu hadm hd]
    exact (Classical.choose_spec
      (exists_unique_psdStep hε hdt hu hadm hd).exists).2.2.1

lemma psdAlpha_pos {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev u : GridFun N} (hu : ∀ p, |u p| < 1) (hadm : inAdmissibleSet uPrev u)
    (hd : psdSearchDir θ₀ ε dt uPrev u ≠ 0) :
    0 < psdAlpha θ₀ ε dt uPrev u := by
  rw [psdAlpha_eq_choose hε hdt hu hadm hd]
  exact (Classical.choose_spec
    (exists_unique_psdStep hε hdt hu hadm hd).exists).1

lemma psdStep_isMin {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev u : GridFun N} (hu : ∀ p, |u p| < 1) (hadm : inAdmissibleSet uPrev u)
    {t : ℝ} (ht : ∀ p, |u p + t * (psdSearchDir θ₀ ε dt uPrev u).1 p| ≤ 1) :
    psdEnergy θ₀ ε dt uPrev (psdStep θ₀ ε dt uPrev u) ≤
      psdEnergy θ₀ ε dt uPrev (u + t • (psdSearchDir θ₀ ε dt uPrev u).1) := by
  unfold psdStep
  by_cases hd : psdSearchDir θ₀ ε dt uPrev u = 0
  · simp [hd]
  · rw [psdAlpha_eq_choose hε hdt hu hadm hd]
    exact (Classical.choose_spec
      (exists_unique_psdStep hε hdt hu hadm hd).exists).2.2.2 t ht

lemma psdIter_inAdmissibleSet {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev : GridFun N) (n : ℕ) :
    inAdmissibleSet uPrev (psdIter θ₀ ε dt uPrev n) := by
  induction n with
  | zero =>
    rw [psdIter_zero, inAdmissibleSet_iff, sub_self, gridMean_zero]
  | succ k ih =>
    rw [psdIter_succ]
    exact psdStep_inAdmissibleSet θ₀ ε dt ih

lemma psdIter_linfNorm_lt_one {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev : GridFun N} (huPrev : ∀ p, |uPrev p| < 1) (n : ℕ) :
    ∀ p, |psdIter θ₀ ε dt uPrev n p| < 1 := by
  induction n with
  | zero =>
    rw [psdIter_zero]
    exact huPrev
  | succ k ih =>
    rw [psdIter_succ]
    exact psdStep_linfNorm_lt_one hε hdt ih (psdIter_inAdmissibleSet θ₀ ε dt uPrev k)

lemma psdIter_step_zero_deriv {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev : GridFun N} (huPrev : ∀ p, |uPrev p| < 1) (n : ℕ) :
    psdFirstVar θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev (n + 1))
      (psdSearchDir θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n)).1 = 0 := by
  rw [psdIter_succ]
  exact psdStep_zero_deriv hε hdt (psdIter_linfNorm_lt_one hε hdt huPrev n)
    (psdIter_inAdmissibleSet θ₀ ε dt uPrev n)

lemma psdIter_step_isMin {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev : GridFun N} (huPrev : ∀ p, |uPrev p| < 1) (n : ℕ) {t : ℝ}
    (ht : ∀ p, |psdIter θ₀ ε dt uPrev n p +
      t * (psdSearchDir θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n)).1 p| ≤ 1) :
    psdEnergy θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev (n + 1)) ≤
      psdEnergy θ₀ ε dt uPrev
        (psdIter θ₀ ε dt uPrev n +
          t • (psdSearchDir θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n)).1) := by
  rw [psdIter_succ]
  exact psdStep_isMin hε hdt (psdIter_linfNorm_lt_one hε hdt huPrev n)
    (psdIter_inAdmissibleSet θ₀ ε dt uPrev n) ht

/-- Lemma 4.1: The dual norm $\|\delta_\phi J_h(u)\|_*$ equals the $A_h$-norm of the search
direction $d = A_h^{-1}(f - \mathcal{N}_h(u))$. -/
theorem psdDualNorm_eq_precondNorm {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    (θ₀ ε : ℝ) (uPrev u : GridFun N) :
    psdDualNorm θ₀ ε dt uPrev u = precondNorm ε dt (psdSearchDir θ₀ ε dt uPrev u) := by
  let d := psdSearchDir θ₀ ε dt uPrev u
  let S : Set ℝ := {r : ℝ | ∃ v : MeanZeroGrid N,
    r = |psdFirstVar θ₀ ε dt uPrev u v.1| / precondNorm ε dt v}
  change sSup S = precondNorm ε dt d
  have hbdd : ∀ r ∈ S, r ≤ precondNorm ε dt d := by
    rintro r ⟨v, rfl⟩
    by_cases hv : v = 0
    · subst hv
      simp [precondNorm_def]
    · have hv_pos : 0 < precondNorm ε dt v := precondNorm_pos_of_ne_zero ε hdt hv
      have hcs : |psdFirstVar θ₀ ε dt uPrev u v.1| ≤ precondNorm ε dt d * precondNorm ε dt v := by
        have heq := precondInner_psdSearchDir hdt θ₀ ε uPrev u v
        have habs : |psdFirstVar θ₀ ε dt uPrev u v.1| = |precondInner ε dt d v| := by
          rw [heq, abs_neg]
        rw [habs]
        exact abs_precondInner_le ε (le_of_lt hdt) d v
      exact (div_le_iff₀ hv_pos).mpr hcs
  have hmem : precondNorm ε dt d ∈ S := by
    by_cases hd : d = 0
    · refine ⟨0, ?_⟩
      have h0 : psdFirstVar θ₀ ε dt uPrev u (0 : MeanZeroGrid N).1 = 0 := by
        have h := precondInner_psdSearchDir hdt θ₀ ε uPrev u 0
        rw [precondInner_zero_right] at h
        linarith
      rw [h0, abs_zero, zero_div, hd, precondNorm_def, precondInner_zero_left, Real.sqrt_zero]
    · refine ⟨d, ?_⟩
      have hd_pos : 0 < precondNorm ε dt d := precondNorm_pos_of_ne_zero ε hdt hd
      have hvar : psdFirstVar θ₀ ε dt uPrev u d.1 = -(precondNorm ε dt d) ^ 2 := by
        have h := precondInner_psdSearchDir hdt θ₀ ε uPrev u d
        rw [← sq_precondNorm ε (le_of_lt hdt)] at h
        linarith
      rw [hvar, abs_neg, abs_of_nonneg (sq_nonneg _), sq,
        mul_div_cancel_right₀ _ (ne_of_gt hd_pos)]
  exact le_antisymm (csSup_le ⟨precondNorm ε dt d, hmem⟩ hbdd)
    (le_csSup ⟨precondNorm ε dt d, hbdd⟩ hmem)

/-- Lemma 4.1: Steepest descent identity $\delta_\phi J_h(u)(d) = -\|d\|_{A_h}^2 =
-\|\delta_\phi J_h(u)\|_* \|d\|_{A_h}$. -/
theorem psdFirstVar_psdSearchDir_eq {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    (θ₀ ε : ℝ) (uPrev u : GridFun N) :
    psdFirstVar θ₀ ε dt uPrev u (psdSearchDir θ₀ ε dt uPrev u).1 =
      -(precondNorm ε dt (psdSearchDir θ₀ ε dt uPrev u)) ^ 2 ∧
    psdFirstVar θ₀ ε dt uPrev u (psdSearchDir θ₀ ε dt uPrev u).1 =
      -(psdDualNorm θ₀ ε dt uPrev u) * precondNorm ε dt (psdSearchDir θ₀ ε dt uPrev u) := by
  have h1 : psdFirstVar θ₀ ε dt uPrev u (psdSearchDir θ₀ ε dt uPrev u).1 =
      -(precondNorm ε dt (psdSearchDir θ₀ ε dt uPrev u)) ^ 2 := by
    have h := precondInner_psdSearchDir hdt θ₀ ε uPrev u (psdSearchDir θ₀ ε dt uPrev u)
    rw [← sq_precondNorm ε (le_of_lt hdt)] at h
    linarith
  refine ⟨h1, ?_⟩
  rw [h1, psdDualNorm_eq_precondNorm hdt, sq]
  ring

lemma abs_psdFirstVar_le_psdDualNorm {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    (θ₀ ε : ℝ) (uPrev u : GridFun N) (v : MeanZeroGrid N) :
    |psdFirstVar θ₀ ε dt uPrev u v.1| ≤
      psdDualNorm θ₀ ε dt uPrev u * precondNorm ε dt v := by
  rw [psdDualNorm_eq_precondNorm hdt]
  have heq := precondInner_psdSearchDir hdt θ₀ ε uPrev u v
  have habs : |psdFirstVar θ₀ ε dt uPrev u v.1| =
      |precondInner ε dt (psdSearchDir θ₀ ε dt uPrev u) v| := by
    rw [heq, abs_neg]
  rw [habs]
  exact abs_precondInner_le ε (le_of_lt hdt) (psdSearchDir θ₀ ε dt uPrev u) v

/-- Corollary 4.2: Energy dissipation along the PSD iteration sequence:
$J_h(\phi^{(n+1)}) \le J_h(\phi^{(n)})$. -/
theorem psdIter_energy_antitone {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev : GridFun N} (huPrev : ∀ p, |uPrev p| < 1) (n : ℕ) :
    psdEnergy θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev (n + 1)) ≤
      psdEnergy θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n) := by
  have hmin := psdIter_step_isMin (θ₀ := θ₀) hε hdt huPrev n (t := 0) (fun p ↦ by
    simpa using le_of_lt (psdIter_linfNorm_lt_one hε hdt huPrev n p))
  simpa using hmin

/-- Interpolation-AM-GM bound $2 \varepsilon \sqrt{\Delta t} \|w\|_2^2 \le \|w\|_{-1,h}^2 +
\varepsilon^2 \Delta t \|\nabla_h w\|_2^2$ on $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
lemma two_mul_eps_sqrt_dt_mul_l2Norm_sq_le {N : ℕ} [NeZero N] {ε dt : ℝ} (hε : 0 ≤ ε)
    (hdt : 0 ≤ dt) (w : MeanZeroGrid N) :
    2 * ε * Real.sqrt dt * (l2Norm w.1) ^ 2 ≤
      hMinusOneInner w w + ε ^ 2 * dt * (gradNorm w.1) ^ 2 := by
  have hint := l2Norm_le_sqrt_hMinusOne_mul_grad w
  have hsq_sqrt : ∀ x : ℝ, ((Real.sqrt x) ^ 2) ^ 2 ≤ x ^ 2 := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [Real.sq_sqrt hx]
    · rw [Real.sqrt_eq_zero_of_nonpos hx]
      nlinarith [sq_nonneg x]
  have hl2_sq : (l2Norm w.1) ^ 2 ≤
      (Real.sqrt (hMinusOneNorm w)) ^ 2 * (Real.sqrt (gradNorm w.1)) ^ 2 := by
    have hmul := mul_self_le_mul_self (l2Norm_nonneg w.1) hint
    linarith [show (Real.sqrt (hMinusOneNorm w) * Real.sqrt (gradNorm w.1)) *
        (Real.sqrt (hMinusOneNorm w) * Real.sqrt (gradNorm w.1)) =
        (Real.sqrt (hMinusOneNorm w)) ^ 2 * (Real.sqrt (gradNorm w.1)) ^ 2 by ring,
      show l2Norm w.1 * l2Norm w.1 = (l2Norm w.1) ^ 2 by ring]
  have hl2_four : (l2Norm w.1) ^ 4 ≤ hMinusOneInner w w * (gradNorm w.1) ^ 2 := by
    have hnn1 : 0 ≤ (l2Norm w.1) ^ 2 := sq_nonneg _
    have hmul := mul_self_le_mul_self hnn1 hl2_sq
    have h1 := hsq_sqrt (hMinusOneNorm w)
    have h2 := hsq_sqrt (gradNorm w.1)
    have hprod := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    rw [sq_hMinusOneNorm w] at hprod
    nlinarith [show ((l2Norm w.1) ^ 2) * ((l2Norm w.1) ^ 2) = (l2Norm w.1) ^ 4 by ring,
      show ((Real.sqrt (hMinusOneNorm w)) ^ 2 * (Real.sqrt (gradNorm w.1)) ^ 2) *
        ((Real.sqrt (hMinusOneNorm w)) ^ 2 * (Real.sqrt (gradNorm w.1)) ^ 2) =
        ((Real.sqrt (hMinusOneNorm w)) ^ 2) ^ 2 * ((Real.sqrt (gradNorm w.1)) ^ 2) ^ 2 by ring]
  let A := hMinusOneInner w w
  let B := ε ^ 2 * dt * (gradNorm w.1) ^ 2
  let L := ε * Real.sqrt dt * (l2Norm w.1) ^ 2
  have hA : 0 ≤ A := hMinusOneInner_self_nonneg w
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (sq_nonneg ε) hdt) (sq_nonneg _)
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hε (Real.sqrt_nonneg dt)) (sq_nonneg _)
  have hL_sq : L ^ 2 ≤ A * B := by
    have hmul := mul_le_mul_of_nonneg_left hl2_four (mul_nonneg (sq_nonneg ε) hdt)
    have hsq_dt : (Real.sqrt dt) ^ 2 = dt := Real.sq_sqrt hdt
    calc L ^ 2 = ε ^ 2 * (Real.sqrt dt) ^ 2 * (l2Norm w.1) ^ 4 := by dsimp [L]; ring
      _ = ε ^ 2 * dt * (l2Norm w.1) ^ 4 := by rw [hsq_dt]
      _ ≤ ε ^ 2 * dt * (A * (gradNorm w.1) ^ 2) := hmul
      _ = A * B := by dsimp [B]; ring
  nlinarith [sq_nonneg (A - B)]

/-- Lower coercivity constant $C_{\mathrm{LB}} = \min\{\frac{1}{2}, \varepsilon \Delta t^{-1/2}\}$
from Lemma 4.3. -/
def psdLowerConst (ε dt : ℝ) : ℝ :=
  min (1 / 2 : ℝ) (ε * (Real.sqrt dt)⁻¹)

lemma psdLowerConst_def (ε dt : ℝ) :
    psdLowerConst ε dt = min (1 / 2 : ℝ) (ε * (Real.sqrt dt)⁻¹) := by
  unfold psdLowerConst; rfl

lemma psdLowerConst_pos {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt) :
    0 < psdLowerConst ε dt := by
  rw [psdLowerConst_def]
  exact lt_min (by norm_num) (mul_pos hε (inv_pos.mpr (Real.sqrt_pos.mpr hdt)))

/-- Lemma 4.3: Coercivity lower bound $\langle \delta_\phi J_h(u) - \delta_\phi J_h(v),
u - v \rangle \ge C_{\mathrm{LB}} \|u - v\|_{A_h}^2$ for $u, v \in \mathcal{C}_{\mathrm{per}}$
with $|u_p|, |v_p| < 1$ and $\overline{u - v} = 0$. -/
theorem psdFirstVar_sub_mul_ge_precondNorm {N : ℕ} [NeZero N] {ε dt : ℝ} (hε : 0 ≤ ε)
    (hdt : 0 < dt) (θ₀ : ℝ) (uPrev : GridFun N) {u v : GridFun N}
    (hmean : gridMean (u - v) = 0) (hu : ∀ p, |u p| < 1) (hv : ∀ p, |v p| < 1) :
    psdLowerConst ε dt * (precondNorm ε dt ⟨u - v, (mem_meanZeroGrid_iff _).mpr hmean⟩) ^ 2 ≤
      psdFirstVar θ₀ ε dt uPrev u (u - v) - psdFirstVar θ₀ ε dt uPrev v (u - v) := by
  let w : MeanZeroGrid N := ⟨u - v, (mem_meanZeroGrid_iff _).mpr hmean⟩
  have hw_eq : toMeanZero (u - uPrev) - toMeanZero (v - uPrev) = w := by
    ext p
    simp only [Submodule.coe_sub, toMeanZero_apply, Pi.sub_apply, w]
    have hgm : gridMean (u - uPrev) - gridMean (v - uPrev) = gridMean (u - v) := by
      rw [← gridMean_sub]
      congr 1
      ext q; simp
    linarith [hmean]
  have hdiff : psdFirstVar θ₀ ε dt uPrev u (u - v) - psdFirstVar θ₀ ε dt uPrev v (u - v) =
      hMinusOneInner w w +
        dt * cellInner (fun p ↦ floryHugginsDeriv (u p) - floryHugginsDeriv (v p)) w.1 +
        ε ^ 2 * dt * (gradNorm w.1) ^ 2 := by
    have hinv : cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u - uPrev))).1 w.1 -
        cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (v - uPrev))).1 w.1 =
        hMinusOneInner w w := by
      rw [← cellInner_sub_left, ← Submodule.coe_sub, ← map_sub, hw_eq, cellInner_comm,
        ← hMinusOneInner_eq_cellInner]
    have hlog : cellInner (fun p ↦ floryHugginsDeriv (u p)) w.1 -
        cellInner (fun p ↦ floryHugginsDeriv (v p)) w.1 =
        cellInner (fun p ↦ floryHugginsDeriv (u p) - floryHugginsDeriv (v p)) w.1 := by
      rw [cellInner_def, cellInner_def, cellInner_def, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hgrad : edgeInner (discreteGrad u) (discreteGrad w.1) -
        edgeInner (discreteGrad v) (discreteGrad w.1) = (gradNorm w.1) ^ 2 := by
      have hw1 : w.1 = u - v := rfl
      rw [← edgeInner_grad_sub_left, ← hw1, sq_gradNorm]
    rw [psdFirstVar_def, psdFirstVar_def]
    change _ = _
    linear_combination hinv + dt * hlog + (ε ^ 2 * dt) * hgrad
  have hlog_nn : 0 ≤ dt * cellInner (fun p ↦ floryHugginsDeriv (u p) -
      floryHugginsDeriv (v p)) w.1 := by
    refine mul_nonneg (le_of_lt hdt) ?_
    rw [cellInner_def]
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ ?_)
    have hpu := abs_lt.mp (hu p)
    have hpv := abs_lt.mp (hv p)
    exact floryHugginsDeriv_sub_mul_ge hpu.1 hpu.2 hpv.1 hpv.2
  have hamgm := two_mul_eps_sqrt_dt_mul_l2Norm_sq_le hε (le_of_lt hdt) w
  have h1_le : psdLowerConst ε dt * hMinusOneInner w w ≤ (1 / 2 : ℝ) * hMinusOneInner w w :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (hMinusOneInner_self_nonneg w)
  have h2_le : psdLowerConst ε dt * (dt * (l2Norm w.1) ^ 2) ≤
      ε * Real.sqrt dt * (l2Norm w.1) ^ 2 := by
    have hc : psdLowerConst ε dt * dt ≤ ε * Real.sqrt dt := by
      have hmin : psdLowerConst ε dt ≤ ε * (Real.sqrt dt)⁻¹ := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt hdt)
      have hrt : Real.sqrt dt ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdt)
      have heq : ε * (Real.sqrt dt)⁻¹ * dt = ε * Real.sqrt dt := by
        field_simp [hrt]
        rw [Real.sq_sqrt (le_of_lt hdt)]
      linarith
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg (l2Norm w.1))
    linarith
  have h3_le : psdLowerConst ε dt * (ε ^ 2 * dt * (gradNorm w.1) ^ 2) ≤
      (1 / 2 : ℝ) * ε ^ 2 * dt * (gradNorm w.1) ^ 2 := by
    have hnn : 0 ≤ ε ^ 2 * dt * (gradNorm w.1) ^ 2 := by positivity
    have hmin : psdLowerConst ε dt ≤ 1 / 2 := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hmin hnn
    linarith
  change psdLowerConst ε dt * (precondNorm ε dt w) ^ 2 ≤ _
  rw [sq_precondNorm_eq ε (le_of_lt hdt), hMinusOneSq_eq_sq_norm, sq_hMinusOneNorm, hdiff]
  linarith

/-- Specialization of Lemma 4.3 to elements of `MeanZeroGrid`. -/
theorem psdFirstVar_sub_mul_ge_precondNorm_meanZero {N : ℕ} [NeZero N] {ε dt : ℝ} (hε : 0 ≤ ε)
    (hdt : 0 < dt) (θ₀ : ℝ) (uPrev : GridFun N) {u v : MeanZeroGrid N}
    (hu : ∀ p, |u.1 p| < 1) (hv : ∀ p, |v.1 p| < 1) :
    psdLowerConst ε dt * (precondNorm ε dt (u - v)) ^ 2 ≤
      psdFirstVar θ₀ ε dt uPrev u.1 (u.1 - v.1) - psdFirstVar θ₀ ε dt uPrev v.1 (u.1 - v.1) := by
  have hmean : gridMean (u.1 - v.1) = 0 := (mem_meanZeroGrid_iff _).mp (u - v).2
  exact psdFirstVar_sub_mul_ge_precondNorm hε hdt θ₀ uPrev hmean hu hv

end Papers.arxiv_2401_16316
