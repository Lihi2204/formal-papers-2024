module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ParabolicViscosity.Semijet
public import PaperLib.Topology.Semicontinuity.Envelope
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Complex.Euclidean.Plane
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Core PDE Definitions for Obstacle Mean Curvature Flow

Core PDE operators, semicontinuous envelopes, viscosity solution definitions, class `K_a`, open
and closed geometric evolutions, and set limits for Kuniyasu Misu, *"A game-theoretic approach to
the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow equation"*
(`arXiv:2403.00358`).

## Main declarations

* `euc2EquivComplex`, `perp2`: canonical isometric identification of `EuclideanSpace ℝ (Fin 2)`
  with `ℂ` and 90-degree planar rotation.
* `mcfOp`, `mcfOpUpper`, `mcfOpLower`: level-set mean curvature flow operator `F(p, X)` and its
  upper and lower semicontinuous envelopes `F^*`, `F_*`.
* `timeUscEnv`, `timeLscEnv`, `fUscEnv`, `fLscEnv`: space-time and forcing semicontinuous
  envelopes.
* `IsViscositySubsol`, `IsViscositySupersol`, `IsViscositySol`: viscosity solutions to the
  two-sided obstacle problem (`def:vis` / `(2.1)`).
* `InKa`, `InitialPlateau`, `IsOpenEvolution`, `IsClosedEvolution`: class `K_a` and geometric
  open/closed evolutions (`def:evolution`).
* `limsupSets`, `liminfSets`: asymptotic upper and lower set limits.

## Source correspondence

* `0_main.tex`:
  - `(1.2)`, `(1.3)`, `(2.1)`–`(2.3)`: `mcfOp`, `InitialPlateau`, `InKa`, `limsupSets`,
    `liminfSets`.
  - `\label{def:vis}`: `IsViscositySubsol`, `IsViscositySupersol`, `IsViscositySol`.
  - `\label{def:evolution}`: `IsOpenEvolution`, `IsClosedEvolution`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Matrix Metric Set Topology
open scoped MatrixOrder RealInnerProductSpace

/-! ### Planar Isometries and Rotations -/

/-- Canonical linear isometry equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℂ`. -/
def euc2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' c x := by apply Complex.ext <;> simp
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' x := by
    change ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring

@[simp]
theorem euc2EquivComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euc2EquivComplex x = ⟨x 0, x 1⟩ := by
  rw [euc2EquivComplex]; rfl

@[simp]
theorem euc2EquivComplex_symm_apply (z : ℂ) :
    euc2EquivComplex.symm z = !₂[z.re, z.im] := by
  rw [euc2EquivComplex]; rfl

/-- Counterclockwise 90-degree rotation `(p₀, p₁) ↦ (-p₁, p₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def perp2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-v 1, v 0]

@[simp]
theorem perp2_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : perp2 v 0 = -v 1 := by
  rw [perp2]; rfl

@[simp]
theorem perp2_apply_one (v : EuclideanSpace ℝ (Fin 2)) : perp2 v 1 = v 0 := by
  rw [perp2]; rfl

@[simp]
theorem perp2_neg (v : EuclideanSpace ℝ (Fin 2)) : perp2 (-v) = -perp2 v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem perp2_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : perp2 (c • v) = c • perp2 v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem perp2_perp2 (v : EuclideanSpace ℝ (Fin 2)) : perp2 (perp2 v) = -v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem inner_perp2_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪perp2 v, v⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    perp2_apply_zero, perp2_apply_one]
  ring

@[simp]
theorem inner_self_perp2 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perp2 v⟫ = 0 := by
  rw [real_inner_comm, inner_perp2_self]

@[simp]
theorem norm_perp2 (v : EuclideanSpace ℝ (Fin 2)) : ‖perp2 v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, perp2_apply_zero, perp2_apply_one, neg_sq]
  ring

theorem orthonormal_fin1_iff {d : ℕ} (v : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    Orthonormal ℝ v ↔ ‖v 0‖ = 1 := by
  refine ⟨fun hv ↦ hv.1 0, fun hv ↦ ⟨fun i ↦ by fin_cases i; exact hv, ?_⟩⟩
  intro i j hij; fin_cases i; fin_cases j; exact (hij rfl).elim

/-! ### Level-Set Mean Curvature Flow Operator and Envelopes -/

/-- Level-set mean curvature flow operator
`F(p, X) = -Tr((I - (p ⊗ p) / |p|^2) * X)` for `p ≠ 0`, and `0` at `p = 0`. -/
def mcfOp {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if p = 0 then 0
  else -((1 - (‖p‖ ^ 2)⁻¹ • Matrix.vecMulVec p.ofLp p.ofLp) * X).trace

theorem mcfOp_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOp p X =
      if p = 0 then 0
      else -((1 - (‖p‖ ^ 2)⁻¹ • Matrix.vecMulVec p.ofLp p.ofLp) * X).trace := by
  rw [mcfOp]

@[simp]
theorem mcfOp_zero {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOp (0 : EuclideanSpace ℝ (Fin d)) X = 0 := by
  rw [mcfOp_def, ite_eq_left_iff]
  intro h; exact (h rfl).elim

theorem mcfOp_of_ne_zero {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ 0)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOp p X = -((1 - (‖p‖ ^ 2)⁻¹ • Matrix.vecMulVec p.ofLp p.ofLp) * X).trace := by
  rw [mcfOp_def, ite_eq_right_iff]
  intro h; exact (hp h).elim

private lemma trace_proj_mul_eq_unit {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin d) (Fin d) ℝ) :
    ((1 - (‖p‖ ^ 2)⁻¹ • Matrix.vecMulVec p.ofLp p.ofLp) * X).trace =
      ((1 - Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp) * X).trace := by
  have h1 : (‖p‖ ^ 2)⁻¹ • Matrix.vecMulVec p.ofLp p.ofLp =
      Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, WithLp.ofLp_smul,
      Pi.smul_apply]
    ring
  rw [h1]

theorem mcfOp_eq_unit {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ 0)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOp p X = -((1 - Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp) * X).trace := by
  rw [mcfOp_of_ne_zero hp, trace_proj_mul_eq_unit]

theorem mcfOp_neg {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOp (-p) (-X) = -mcfOp p X := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hp' : -p ≠ 0 := neg_ne_zero.mpr hp
    rw [mcfOp_of_ne_zero hp, mcfOp_of_ne_zero hp']
    have hv : Matrix.vecMulVec (-p).ofLp (-p).ofLp = Matrix.vecMulVec p.ofLp p.ofLp := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [norm_neg, hv, Matrix.mul_neg, Matrix.trace_neg]

theorem mcfOp_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOp (c • p) (c • X) = c * mcfOp p X := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hcp : c • p ≠ 0 := smul_ne_zero hc.ne' hp
    rw [mcfOp_eq_unit hp, mcfOp_eq_unit hcp]
    have hunit : ‖c • p‖⁻¹ • (c • p) = ‖p‖⁻¹ • p := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
      congr 1; field_simp [hc.ne']
    rw [hunit, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring

private lemma proj_matrix_isSymm {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp).IsSymm := by
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, hij, eq_comm, mul_comm]

private lemma proj_matrix_idemp {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1) :
    (1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * (1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) =
      1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp := by
  have hdot : ξ.ofLp ⬝ᵥ ξ.ofLp = 1 := by
    have hsq : ‖ξ‖ ^ 2 = 1 := by rw [hξ, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec, hdot,
    one_smul, one_mul]
  abel

private lemma proj_trace_mul_nonneg {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    0 ≤ ((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * M).trace := by
  set P := 1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp
  have hP_symm : P.IsSymm := proj_matrix_isSymm ξ
  have hP_id : P * P = P := proj_matrix_idemp hξ
  have htr : (P * M).trace = (P * M * P).trace := by
    calc (P * M).trace = ((P * P) * M).trace := by rw [hP_id]
      _ = (P * (P * M)).trace := by rw [Matrix.mul_assoc]
      _ = ((P * M) * P).trace := Matrix.trace_mul_comm P (P * M)
  have hconj : (P * M * P).PosSemidef := by
    have h := hM.mul_mul_conjTranspose_same P
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm.eq, Matrix.mul_assoc] using h
  rw [htr]
  exact hconj.trace_nonneg

theorem mcfOp_anti {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hXY : X ≤ Y) : mcfOp p Y ≤ mcfOp p X := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [mcfOp_eq_unit hp, mcfOp_eq_unit hp, neg_le_neg_iff]
    have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
    have hdiff : ((1 - Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp) * (Y - X)).trace =
        ((1 - Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp) * Y).trace -
          ((1 - Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp) * X).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    have hpos := proj_trace_mul_nonneg hunit (Matrix.le_iff.mp hXY)
    linarith

theorem mcfOp_fin2 {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    mcfOp p X = -((perp2 (‖p‖⁻¹ • p)).ofLp ⬝ᵥ (X *ᵥ (perp2 (‖p‖⁻¹ • p)).ofLp)) := by
  rw [mcfOp_eq_unit hp, neg_inj]
  set e := ‖p‖⁻¹ • p
  have he : e.ofLp 0 * e.ofLp 0 + e.ofLp 1 * e.ofLp 1 = 1 := by
    have hnorm : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
    have hsq : ‖e‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two] at hsq
    exact hsq
  have h0 : 1 - e.ofLp 0 * e.ofLp 0 = e.ofLp 1 * e.ofLp 1 := by linarith
  have h1 : 1 - e.ofLp 1 * e.ofLp 1 = e.ofLp 0 * e.ofLp 0 := by linarith
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Fin.sum_univ_two, dotProduct, Matrix.mulVec, perp2_apply_zero,
    perp2_apply_one, Fin.isValue]
  norm_num
  rw [h0, h1]
  ring

/-- Upper semicontinuous envelope `F^*(p, X)` of `mcfOp` relative to `{q ≠ 0} ×ˢ Set.univ`. -/
def mcfOpUpper {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  uscEnvelope ({q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ)
    (Function.uncurry (mcfOp (d := d))) (p, X)

/-- Lower semicontinuous envelope `F_*(p, X)` of `mcfOp` relative to `{q ≠ 0} ×ˢ Set.univ`. -/
def mcfOpLower {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  lscEnvelope ({q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ)
    (Function.uncurry (mcfOp (d := d))) (p, X)

theorem mcfOpUpper_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOpUpper p X =
      uscEnvelope ({q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ)
        (Function.uncurry (mcfOp (d := d))) (p, X) := by
  rw [mcfOpUpper]

theorem mcfOpLower_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOpLower p X =
      lscEnvelope ({q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ)
        (Function.uncurry (mcfOp (d := d))) (p, X) := by
  rw [mcfOpLower]

private lemma mcfOp_continuousAt {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ 0)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    ContinuousAt (Function.uncurry (mcfOp (d := d))) (p, X) := by
  have hev : (fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦ mcfOp q.1 q.2) =ᶠ[
      𝓝 (p, X)] fun q ↦
      -((1 - (‖q.1‖ ^ 2)⁻¹ • Matrix.vecMulVec q.1.ofLp q.1.ofLp) * q.2).trace := by
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ | q.1 ≠ 0} :=
      isOpen_ne.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact mcfOp_of_ne_zero hq q.2
  refine ContinuousAt.congr ?_ hev.symm
  have hc_norm : ContinuousAt (fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      (‖q.1‖ ^ 2)⁻¹) (p, X) :=
    ((continuous_fst.norm.pow 2).continuousAt).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  have hc_mat : Continuous (fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.vecMulVec q.1.ofLp q.1.ofLp) := by
    change Continuous (fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      fun i j ↦ q.1.ofLp i * q.1.ofLp j)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hc_i : Continuous (fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
        q.1.ofLp i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
    have hc_j : Continuous (fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
        q.1.ofLp j) := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
    exact hc_i.mul hc_j
  have hc_prod : ContinuousAt (fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      (1 - (‖q.1‖ ^ 2)⁻¹ • Matrix.vecMulVec q.1.ofLp q.1.ofLp) * q.2) (p, X) :=
    (continuousAt_const.sub (hc_norm.smul hc_mat.continuousAt)).mul continuous_snd.continuousAt
  have hc_sum : ∀ s : Finset (Fin d),
      Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ∑ i ∈ s, M i i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((continuous_apply i).comp (continuous_apply i :
        Continuous (fun M : Fin d → Fin d → ℝ ↦ M i))).add ih
  have hc_tr : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) := hc_sum Finset.univ
  exact (hc_tr.continuousAt.comp hc_prod).neg

private lemma mcfOp_abs_le {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    |mcfOp p X| ≤ 2 * ∑ i, ∑ j, |X i j| := by
  by_cases hp : p = 0
  · subst hp
    rw [mcfOp_zero, abs_zero]
    positivity
  · rw [mcfOp_eq_unit hp, abs_neg]
    set e := ‖p‖⁻¹ • p
    have hnorm : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
    have he_le : ∀ i, |e i| ≤ 1 := fun i ↦ by
      simpa [hnorm] using PiLp.norm_apply_le e i
    calc |((1 - Matrix.vecMulVec e.ofLp e.ofLp) * X).trace|
        = |∑ i, ∑ j, (1 - Matrix.vecMulVec e.ofLp e.ofLp) i j * X j i| := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ ≤ ∑ i, ∑ j, |(1 - Matrix.vecMulVec e.ofLp e.ofLp) i j * X j i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, 2 * |X j i| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          have h2 : |Matrix.vecMulVec e.ofLp e.ofLp i j| ≤ 1 := by
            rw [Matrix.vecMulVec_apply, abs_mul]
            nlinarith [he_le i, he_le j, abs_nonneg (e i), abs_nonneg (e j)]
          calc |(1 - Matrix.vecMulVec e.ofLp e.ofLp) i j|
              ≤ |(1 : Matrix (Fin d) (Fin d) ℝ) i j| + |Matrix.vecMulVec e.ofLp e.ofLp i j| :=
                abs_sub _ _
            _ ≤ 1 + 1 := add_le_add h1 h2
            _ = 2 := by norm_num
      _ = 2 * ∑ i, ∑ j, |X i j| := by
          simp only [← Finset.mul_sum]
          rw [Finset.sum_comm]

private lemma isOpen_matrixBall {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    IsOpen {Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j, |Y i j - X i j| < η} := by
  have : {Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j, |Y i j - X i j| < η} =
      ⋂ (i : Fin d) (j : Fin d), {Y | |Y i j - X i j| < η} := by ext Y; simp
  rw [this]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  have hc : Continuous (fun Y : Matrix (Fin d) (Fin d) ℝ ↦ Y i j) :=
    (continuous_apply j).comp (continuous_apply i : Continuous (fun Y : Fin d → Fin d → ℝ ↦ Y i))
  exact isOpen_lt (hc.sub continuous_const).abs continuous_const

private lemma isLocallyBoundedOn_mcfOp {d : ℕ} :
    IsLocallyBoundedOn (Function.uncurry (mcfOp (d := d)))
      ({q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ) := by
  intro ⟨p, X⟩ _
  refine ⟨Set.univ ×ˢ {Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j, |Y i j - X i j| < 1}, ?_,
    2 * ∑ i, ∑ j, (|X i j| + 1), ?_⟩
  · rw [nhds_prod_eq]
    refine Filter.prod_mem_prod Filter.univ_mem
      ((isOpen_matrixBall X 1).mem_nhds fun i j ↦ ?_)
    simp
  · rintro ⟨q, Y⟩ ⟨⟨_, hY⟩, _⟩
    rw [Real.norm_eq_abs]
    refine (mcfOp_abs_le q Y).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := hY i j
    calc |Y i j| = |(Y i j - X i j) + X i j| := by ring_nf
      _ ≤ |Y i j - X i j| + |X i j| := abs_add_le _ _
      _ ≤ |X i j| + 1 := by linarith

private lemma dense_nonzero_prod {d : ℕ} (hd : 1 ≤ d) :
    Dense ({q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ
      (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ))) := by
  have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ EuclideanSpace.single ⟨0, hd⟩ 1 := by
    intro heq
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) heq
    simp at this
  have hd_space : Dense {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} := by
    rw [dense_iff_closure_eq]
    refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
    by_cases hx : x = 0
    · subst hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      let y : EuclideanSpace ℝ (Fin d) := (ε / 2) • EuclideanSpace.single ⟨0, hd⟩ 1
      have hy_ne : y ≠ 0 := smul_ne_zero (half_pos hε).ne' hne.symm
      refine ⟨y, hy_ne, ?_⟩
      simpa [y, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hε).le] using
        half_lt_self hε
    · exact subset_closure hx
  exact hd_space.prod dense_univ

private lemma bddAbove_mcfOp_ball {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    let W₀ : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
      Set.univ ×ˢ {Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j, |Y i j - X i j| < 1}
    let S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
      {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
    BddAbove (Function.uncurry (mcfOp (d := d)) '' (W₀ ∩ S)) := by
  refine ⟨2 * ∑ i, ∑ j, (|X i j| + 1), ?_⟩
  rintro r ⟨⟨q, Y⟩, ⟨⟨_, hY⟩, _⟩, rfl⟩
  refine (le_abs_self _).trans ((mcfOp_abs_le q Y).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc |Y i j| = |(Y i j - X i j) + X i j| := by ring_nf
    _ ≤ |Y i j - X i j| + |X i j| := abs_add_le _ _
    _ ≤ |X i j| + 1 := by linarith [hY i j]

private lemma bddBelow_mcfOp_ball {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    let W₀ : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
      Set.univ ×ˢ {Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j, |Y i j - X i j| < 1}
    let S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
      {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
    BddBelow (Function.uncurry (mcfOp (d := d)) '' (W₀ ∩ S)) := by
  refine ⟨-(2 * ∑ i, ∑ j, (|X i j| + 1)), ?_⟩
  rintro r ⟨⟨q, Y⟩, ⟨⟨_, hY⟩, _⟩, rfl⟩
  have hsum : ∑ i, ∑ j, |Y i j| ≤ ∑ i, ∑ j, (|X i j| + 1) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc |Y i j| = |(Y i j - X i j) + X i j| := by ring_nf
      _ ≤ |Y i j - X i j| + |X i j| := abs_add_le _ _
      _ ≤ |X i j| + 1 := by linarith [hY i j]
  have habs : |mcfOp q Y| ≤ 2 * ∑ i, ∑ j, (|X i j| + 1) :=
    (mcfOp_abs_le q Y).trans (mul_le_mul_of_nonneg_left hsum zero_le_two)
  exact (neg_le_neg habs).trans (neg_abs_le _)

private lemma uscNbhdSet_mcfOp_nonempty {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin d) (Fin d) ℝ) :
    (uscNbhdSet ({q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ)
      (Function.uncurry (mcfOp (d := d))) (p, X)).Nonempty :=
  ⟨Set.univ ×ˢ {Y | ∀ i j, |Y i j - X i j| < 1}, isOpen_univ.prod (isOpen_matrixBall X 1),
    ⟨trivial, fun i j ↦ by simp⟩, bddAbove_mcfOp_ball X⟩

private lemma lscNbhdSet_mcfOp_nonempty {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin d) (Fin d) ℝ) :
    (lscNbhdSet ({q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ)
      (Function.uncurry (mcfOp (d := d))) (p, X)).Nonempty :=
  ⟨Set.univ ×ˢ {Y | ∀ i j, |Y i j - X i j| < 1}, isOpen_univ.prod (isOpen_matrixBall X 1),
    ⟨trivial, fun i j ↦ by simp⟩, bddBelow_mcfOp_ball X⟩

private lemma bddBelow_image_sSup_uscNbhdSet_mcfOp {d : ℕ} (hd : 1 ≤ d)
    (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    let S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
      {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
    BddBelow ((fun V ↦ sSup (Function.uncurry (mcfOp (d := d)) '' (V ∩ S))) ''
      uscNbhdSet S (Function.uncurry (mcfOp (d := d))) (p, X)) := by
  set S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
  let W₀ : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    Set.univ ×ˢ {Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j, |Y i j - X i j| < 1}
  have hW₀_open : IsOpen W₀ := isOpen_univ.prod (isOpen_matrixBall X 1)
  have hW₀_mem : (p, X) ∈ W₀ := ⟨trivial, fun i j ↦ by simp⟩
  obtain ⟨m, hm⟩ := bddBelow_mcfOp_ball X
  refine ⟨m, ?_⟩
  rintro r ⟨V, ⟨hV_open, hpV, hV_bdd⟩, rfl⟩
  obtain ⟨q₀, ⟨hqV, hqW₀⟩, hqS⟩ :=
    (dense_nonzero_prod hd).inter_open_nonempty (V ∩ W₀) (hV_open.inter hW₀_open)
      ⟨(p, X), hpV, hW₀_mem⟩
  exact (hm ⟨q₀, ⟨hqW₀, hqS⟩, rfl⟩).trans (le_csSup hV_bdd ⟨q₀, ⟨hqV, hqS⟩, rfl⟩)

theorem mcfOpUpper_of_ne_zero {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ 0)
    (X : Matrix (Fin d) (Fin d) ℝ) : mcfOpUpper p X = mcfOp p X := by
  set S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
  have hmem : (p, X) ∈ S := ⟨hp, trivial⟩
  have hle : mcfOp p X ≤ mcfOpUpper p X :=
    le_uscEnvelope isLocallyBoundedOn_mcfOp hmem
  refine le_antisymm ?_ hle
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.mp
    (((mcfOp_continuousAt hp X).tendsto) (Metric.ball_mem_nhds (mcfOp p X) hε))
  have hU_lt : ∀ q Y, (q, Y) ∈ U → |mcfOp q Y - mcfOp p X| < ε := fun q Y hqU ↦ by
    simpa [Function.uncurry_apply_pair, Metric.mem_ball, Real.dist_eq] using hU_sub hqU
  have hbdd : BddAbove (Function.uncurry (mcfOp (d := d)) '' (U ∩ S)) := by
    refine ⟨mcfOp p X + ε, ?_⟩
    rintro r ⟨⟨q, Y⟩, ⟨hqU, _⟩, rfl⟩
    dsimp only [Function.uncurry]
    linarith [(abs_lt.mp (hU_lt q Y hqU)).2]
  have hsup := uscEnvelope_le_sSup (u := Function.uncurry (mcfOp (d := d))) (s := S) hmem
    ⟨hU_open, hpU, hbdd⟩
  refine hsup.trans (csSup_le ⟨mcfOp p X, (p, X), ⟨hpU, hmem⟩, rfl⟩ ?_)
  rintro r ⟨⟨q, Y⟩, ⟨hqU, _⟩, rfl⟩
  dsimp only [Function.uncurry]
  linarith [(abs_lt.mp (hU_lt q Y hqU)).2]

theorem mcfOpLower_of_ne_zero {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ 0)
    (X : Matrix (Fin d) (Fin d) ℝ) : mcfOpLower p X = mcfOp p X := by
  set S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
  have hmem : (p, X) ∈ S := ⟨hp, trivial⟩
  have hle : mcfOpLower p X ≤ mcfOp p X :=
    lscEnvelope_le isLocallyBoundedOn_mcfOp hmem
  refine le_antisymm hle ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.mp
    (((mcfOp_continuousAt hp X).tendsto) (Metric.ball_mem_nhds (mcfOp p X) hε))
  have hU_lt : ∀ q Y, (q, Y) ∈ U → |mcfOp q Y - mcfOp p X| < ε := fun q Y hqU ↦ by
    simpa [Function.uncurry_apply_pair, Metric.mem_ball, Real.dist_eq] using hU_sub hqU
  have hbdd : BddBelow (Function.uncurry (mcfOp (d := d)) '' (U ∩ S)) := by
    refine ⟨mcfOp p X - ε, ?_⟩
    rintro r ⟨⟨q, Y⟩, ⟨hqU, _⟩, rfl⟩
    dsimp only [Function.uncurry]
    linarith [(abs_lt.mp (hU_lt q Y hqU)).1]
  have hinf := sInf_le_lscEnvelope (u := Function.uncurry (mcfOp (d := d))) (s := S) hmem
    ⟨hU_open, hpU, hbdd⟩
  have hle_inf : mcfOp p X - ε ≤ sInf (Function.uncurry (mcfOp (d := d)) '' (U ∩ S)) := by
    refine le_csInf ⟨mcfOp p X, (p, X), ⟨hpU, hmem⟩, rfl⟩ ?_
    rintro r ⟨⟨q, Y⟩, ⟨hqU, _⟩, rfl⟩
    dsimp only [Function.uncurry]
    linarith [(abs_lt.mp (hU_lt q Y hqU)).1]
  rw [mcfOpLower_def]
  linarith

theorem mcfOpLower_le_mcfOpUpper {d : ℕ} (hd : 1 ≤ d)
    (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOpLower p X ≤ mcfOpUpper p X := by
  set S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
  have hdense := dense_nonzero_prod hd
  rw [mcfOpLower_def, mcfOpUpper_def, lscEnvelope_apply, uscEnvelope_apply]
  refine csSup_le ((lscNbhdSet_mcfOp_nonempty p X).image _) ?_
  rintro r₁ ⟨V₁, ⟨hV₁_open, hpV₁, hbdd₁⟩, rfl⟩
  refine le_csInf ((uscNbhdSet_mcfOp_nonempty p X).image _) ?_
  rintro r₂ ⟨V₂, ⟨hV₂_open, hpV₂, hbdd₂⟩, rfl⟩
  obtain ⟨⟨q, Y⟩, ⟨hq₁, hq₂⟩, hqS⟩ :=
    hdense.inter_open_nonempty (V₁ ∩ V₂) (hV₁_open.inter hV₂_open) ⟨(p, X), hpV₁, hpV₂⟩
  exact (csInf_le hbdd₁ ⟨(q, Y), ⟨hq₁, hqS⟩, rfl⟩).trans
    (le_csSup hbdd₂ ⟨(q, Y), ⟨hq₂, hqS⟩, rfl⟩)

theorem mcfOpLower_neg {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOpLower (-p) (-X) = -mcfOpUpper p X := by
  set S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
  set negH : Homeomorph (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
      (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) := Homeomorph.neg _
  rw [mcfOpLower_def, mcfOpUpper_def, lscEnvelope_apply, uscEnvelope_apply, ← neg_eq_iff_eq_neg,
    ← Real.sInf_neg]
  congr 1
  ext r
  simp only [Set.mem_neg, mem_image, mem_lscNbhdSet_iff, mem_uscNbhdSet_iff]
  constructor
  · rintro ⟨U, ⟨hU_open, hnegU, hU_bel⟩, hUr⟩
    refine ⟨negH '' U, ⟨negH.isOpen_image.mpr hU_open, ⟨(-p, -X), hnegU, by simp [negH]⟩, ?_⟩, ?_⟩
    · obtain ⟨m, hm⟩ := hU_bel
      refine ⟨-m, ?_⟩
      rintro z ⟨⟨q, Y⟩, ⟨⟨⟨q', Y'⟩, hqU, hqeq⟩, hqS⟩, rfl⟩
      have hq1 : q = -q' := (congrArg Prod.fst hqeq).symm
      have hq2 : Y = -Y' := (congrArg Prod.snd hqeq).symm
      have hq'S : (q', Y') ∈ S := ⟨by simpa [S, hq1] using hqS.1, trivial⟩
      have hmin : m ≤ mcfOp q' Y' := hm ⟨(q', Y'), ⟨hqU, hq'S⟩, rfl⟩
      rw [Function.uncurry_apply_pair, hq1, hq2, mcfOp_neg]
      linarith
    · rw [← neg_eq_iff_eq_neg, ← Real.sSup_neg] at hUr
      rw [← hUr]
      congr 1
      ext y
      simp only [Set.mem_neg, mem_image, Prod.exists]
      constructor
      · rintro ⟨q, Y, ⟨⟨⟨q', Y'⟩, hqU, hqeq⟩, hqS⟩, hy⟩
        have hq1 : q = -q' := (congrArg Prod.fst hqeq).symm
        have hq2 : Y = -Y' := (congrArg Prod.snd hqeq).symm
        refine ⟨q', Y', ⟨hqU, by simpa [S, hq1] using hqS.1, trivial⟩, ?_⟩
        simp only [Function.uncurry_apply_pair, hq1, hq2, mcfOp_neg] at hy ⊢; linarith
      · rintro ⟨q, Y, ⟨hqU, hqS⟩, hy⟩
        refine ⟨-q, -Y, ⟨⟨(q, Y), hqU, rfl⟩, by simpa [S] using hqS.1, trivial⟩, ?_⟩
        simp only [Function.uncurry_apply_pair, mcfOp_neg] at hy ⊢; linarith
  · rintro ⟨V, ⟨hV_open, hpV, hV_abv⟩, rfl⟩
    refine ⟨negH '' V, ⟨negH.isOpen_image.mpr hV_open, ⟨(p, X), hpV, rfl⟩, ?_⟩, ?_⟩
    · obtain ⟨M, hM⟩ := hV_abv
      refine ⟨-M, ?_⟩
      rintro z ⟨⟨q, Y⟩, ⟨⟨⟨q', Y'⟩, hqV, hqeq⟩, hqS⟩, rfl⟩
      have hq1 : q = -q' := (congrArg Prod.fst hqeq).symm
      have hq2 : Y = -Y' := (congrArg Prod.snd hqeq).symm
      have hmax : mcfOp q' Y' ≤ M :=
        hM ⟨(q', Y'), ⟨hqV, by simpa [S, hq1] using hqS.1, trivial⟩, rfl⟩
      simp only [Function.uncurry_apply_pair, hq1, hq2, mcfOp_neg]
      linarith
    · rw [← Real.sInf_neg]
      congr 1
      ext y
      simp only [Set.mem_neg, mem_image, Prod.exists]
      constructor
      · rintro ⟨q, Y, ⟨⟨⟨q', Y'⟩, hqV, hqeq⟩, hqS⟩, hy⟩
        have hq1 : q = -q' := (congrArg Prod.fst hqeq).symm
        have hq2 : Y = -Y' := (congrArg Prod.snd hqeq).symm
        refine ⟨q', Y', ⟨hqV, by simpa [S, hq1] using hqS.1, trivial⟩, ?_⟩
        dsimp only [Function.uncurry] at hy ⊢
        rw [hq1, hq2, mcfOp_neg] at hy
        linarith
      · rintro ⟨q, Y, ⟨hqV, hqS⟩, hy⟩
        refine ⟨-q, -Y, ⟨⟨(q, Y), hqV, rfl⟩, by simpa [S] using hqS.1, trivial⟩, ?_⟩
        dsimp only [Function.uncurry] at hy ⊢
        rw [mcfOp_neg]
        linarith

theorem mcfOpUpper_neg {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOpUpper (-p) (-X) = -mcfOpLower p X := by
  have h := mcfOpLower_neg (-p) (-X)
  rw [neg_neg, neg_neg] at h
  linarith

theorem mcfOpUpper_zero_eq_sSup {d : ℕ} (hd : 1 ≤ d) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOpUpper 0 X =
      sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
        -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * X).trace) '' {ξ | ‖ξ‖ = 1}) := by
  set S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
  set Sph : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ‖ξ‖ = 1}
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * X).trace
  have hSph_ne : Sph.Nonempty := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [Sph]⟩
  have hSph_bdd : BddAbove (g '' Sph) := by
    refine ⟨2 * ∑ i, ∑ j, |X i j|, ?_⟩
    rintro r ⟨ξ, hξ, rfl⟩
    have hξ0 : ξ ≠ 0 := fun h ↦ by simp [Sph, h] at hξ
    have hEq : g ξ = mcfOp ξ X := by
      rw [mcfOp_eq_unit hξ0, show ‖ξ‖⁻¹ • ξ = ξ by simp [show ‖ξ‖ = 1 from hξ]]
    rw [hEq]
    exact (le_abs_self _).trans (mcfOp_abs_le ξ X)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set N : ℕ := d * d + 1
    set η : ℝ := ε / (2 * N)
    have hη : 0 < η := by positivity
    let U : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
      Set.univ ×ˢ {Y | ∀ i j, |Y i j - X i j| < η}
    have hU_open : IsOpen U := isOpen_univ.prod (isOpen_matrixBall X η)
    have hU_mem : (0, X) ∈ U := ⟨trivial, fun i j ↦ by simpa using hη⟩
    have hU_le : ∀ r ∈ Function.uncurry (mcfOp (d := d)) '' (U ∩ S), r ≤ sSup (g '' Sph) + ε := by
      rintro r ⟨⟨q, Y⟩, ⟨⟨_, hY⟩, hq, _⟩, rfl⟩
      set e := ‖q‖⁻¹ • q
      have he : e ∈ Sph := by
        simp [Sph, e, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
      have hdiff : |mcfOp q Y - g e| ≤ 2 * ∑ i, ∑ j, |Y i j - X i j| := by
        rw [mcfOp_eq_unit hq]
        have he0 : e ≠ 0 := fun h ↦ by simp [Sph, h] at he
        have hsub : -((1 - Matrix.vecMulVec e.ofLp e.ofLp) * Y).trace - g e = mcfOp e (Y - X) := by
          rw [mcfOp_eq_unit he0, show ‖e‖⁻¹ • e = e by simp [show ‖e‖ = 1 from he]]
          dsimp only [g]
          rw [Matrix.mul_sub, Matrix.trace_sub]
          ring
        rw [hsub]
        exact mcfOp_abs_le e (Y - X)
      have hsum_le : ∑ i : Fin d, ∑ j : Fin d, |Y i j - X i j| ≤ (d : ℝ) * d * η := by
        calc ∑ i : Fin d, ∑ j : Fin d, |Y i j - X i j|
            ≤ ∑ _i : Fin d, ∑ _j : Fin d, η :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hY i j).le
          _ = (d : ℝ) * d * η := by simp [Finset.sum_const, Finset.card_univ]; ring
      have h2_le : 2 * ∑ i : Fin d, ∑ j : Fin d, |Y i j - X i j| ≤ ε := by
        calc 2 * ∑ i : Fin d, ∑ j : Fin d, |Y i j - X i j|
            ≤ 2 * ((d : ℝ) * d * η) := mul_le_mul_of_nonneg_left hsum_le zero_le_two
          _ ≤ ε := by
              have hN : (d : ℝ) * d ≤ N := by norm_cast; exact Nat.le_succ _
              have hN0 : (N : ℝ) ≠ 0 := by positivity
              have hηeq : 2 * (N : ℝ) * η = ε := by simp only [η]; field_simp [hN0]
              nlinarith
      dsimp only [Function.uncurry]
      linarith [(abs_sub_le_iff.mp hdiff).1, le_csSup hSph_bdd ⟨e, he, rfl⟩]
    have hU_bdd : BddAbove (Function.uncurry (mcfOp (d := d)) '' (U ∩ S)) :=
      ⟨sSup (g '' Sph) + ε, hU_le⟩
    obtain ⟨q₀, hq₀U, hq₀S⟩ :=
      (dense_nonzero_prod hd).inter_open_nonempty U hU_open ⟨(0, X), hU_mem⟩
    rw [mcfOpUpper_def, uscEnvelope_apply]
    refine (csInf_le (bddBelow_image_sSup_uscNbhdSet_mcfOp hd 0 X)
      ⟨U, ⟨hU_open, hU_mem, hU_bdd⟩, rfl⟩).trans ?_
    exact csSup_le ⟨Function.uncurry (mcfOp (d := d)) q₀, q₀, ⟨hq₀U, hq₀S⟩, rfl⟩ hU_le
  · refine csSup_le (hSph_ne.image g) ?_
    rintro r ⟨ξ, hξ, rfl⟩
    rw [mcfOpUpper_def, uscEnvelope_apply]
    refine le_csInf ((uscNbhdSet_mcfOp_nonempty 0 X).image _) ?_
    rintro s ⟨V, ⟨hV_open, hpV, hV_bdd⟩, rfl⟩
    have ht_lim : Tendsto (fun t : ℝ ↦ (t • ξ, X)) (𝓝[>] 0) (𝓝 (0, X)) := by
      have h1 : Tendsto (fun t : ℝ ↦ t • ξ) (𝓝[>] 0) (𝓝 ((0 : ℝ) • ξ)) :=
        (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [zero_smul] at h1
      exact h1.prodMk_nhds tendsto_const_nhds
    obtain ⟨t, htV, ht_pos⟩ :=
      ((ht_lim.eventually (hV_open.mem_nhds hpV)).and self_mem_nhdsWithin).exists
    have hξ0 : ξ ≠ 0 := fun h ↦ by simp [Sph, h] at hξ
    have htξ0 : t • ξ ≠ 0 := smul_ne_zero (ne_of_gt ht_pos) hξ0
    have hunit : ‖t • ξ‖⁻¹ • (t • ξ) = ξ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), show ‖ξ‖ = 1 from hξ, mul_one,
        smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    have hmcf : mcfOp (t • ξ) X = g ξ := by rw [mcfOp_eq_unit htξ0, hunit]
    exact hmcf.symm.trans_le (le_csSup hV_bdd ⟨(t • ξ, X), ⟨htV, htξ0, trivial⟩, rfl⟩)

theorem mcfOpLower_zero_eq_sInf {d : ℕ} (hd : 1 ≤ d) (X : Matrix (Fin d) (Fin d) ℝ) :
    mcfOpLower 0 X =
      sInf ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
        -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * X).trace) '' {ξ | ‖ξ‖ = 1}) := by
  have h1 := mcfOpUpper_zero_eq_sSup hd (-X)
  have h2 := mcfOpUpper_neg (0 : EuclideanSpace ℝ (Fin d)) X
  rw [neg_zero] at h2
  have h3 : mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) X = -mcfOpUpper 0 (-X) := by linarith
  rw [h3, h1, ← Real.sInf_neg]
  congr 1
  ext r
  simp only [Set.mem_neg, mem_image]
  constructor
  · rintro ⟨ξ, hξ, hEq⟩
    refine ⟨ξ, hξ, ?_⟩
    rw [Matrix.mul_neg, Matrix.trace_neg] at hEq
    linarith
  · rintro ⟨ξ, hξ, hEq⟩
    refine ⟨ξ, hξ, ?_⟩
    rw [Matrix.mul_neg, Matrix.trace_neg]
    linarith

theorem mcfOpUpper_zero_fin2 (X : Matrix (Fin 2) (Fin 2) ℝ) :
    mcfOpUpper 0 X =
      sSup ((fun ζ : EuclideanSpace ℝ (Fin 2) ↦ -(ζ.ofLp ⬝ᵥ (X *ᵥ ζ.ofLp))) '' {ζ | ‖ζ‖ = 1}) := by
  rw [mcfOpUpper_zero_eq_sSup (by norm_num) X]
  congr 1
  ext r
  simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨perp2 ξ, by simpa [norm_perp2] using hξ, ?_⟩
    have hξ0 : ξ ≠ 0 := fun h ↦ by simp [h] at hξ
    have hunit : ‖ξ‖⁻¹ • ξ = ξ := by simp [hξ]
    have h := mcfOp_fin2 hξ0 X
    rw [mcfOp_eq_unit hξ0, hunit] at h
    exact h.symm
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨-perp2 ζ, by simpa [norm_perp2] using hζ, ?_⟩
    have hne : -perp2 ζ ≠ 0 := fun h ↦ by
      have h0 : ‖-perp2 ζ‖ = 0 := by rw [h, norm_zero]
      rw [norm_neg, norm_perp2, hζ] at h0
      norm_num at h0
    have hunit : ‖-perp2 ζ‖⁻¹ • (-perp2 ζ) = -perp2 ζ := by
      simp [norm_neg, norm_perp2, hζ]
    have h := mcfOp_fin2 hne X
    rw [mcfOp_eq_unit hne, hunit, perp2_neg, perp2_perp2, neg_neg] at h
    exact h

theorem mcfOpLower_zero_fin2 (X : Matrix (Fin 2) (Fin 2) ℝ) :
    mcfOpLower 0 X =
      sInf ((fun ζ : EuclideanSpace ℝ (Fin 2) ↦ -(ζ.ofLp ⬝ᵥ (X *ᵥ ζ.ofLp))) '' {ζ | ‖ζ‖ = 1}) := by
  have h1 := mcfOpUpper_zero_fin2 (-X)
  have h2 := mcfOpUpper_neg (0 : EuclideanSpace ℝ (Fin 2)) X
  rw [neg_zero] at h2
  have h3 : mcfOpLower (0 : EuclideanSpace ℝ (Fin 2)) X = -mcfOpUpper 0 (-X) := by linarith
  rw [h3, h1, ← Real.sInf_neg]
  congr 1
  ext r
  simp only [Set.mem_neg, mem_image, Set.mem_ofPred_eq, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  constructor
  · rintro ⟨ζ, hζ, hEq⟩; exact ⟨ζ, hζ, by linarith⟩
  · rintro ⟨ζ, hζ, hEq⟩; exact ⟨ζ, hζ, by linarith⟩

theorem mcfOpUpper_anti {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d))
    {X Y : Matrix (Fin d) (Fin d) ℝ} (hXY : X ≤ Y) : mcfOpUpper p Y ≤ mcfOpUpper p X := by
  by_cases hp : p = 0
  · subst hp
    rw [mcfOpUpper_zero_eq_sSup hd Y, mcfOpUpper_zero_eq_sSup hd X]
    have hSph_ne : ({ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ = 1}).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
    have hSph_bdd : BddAbove ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
        -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * X).trace) '' {ξ | ‖ξ‖ = 1}) := by
      refine ⟨2 * ∑ i, ∑ j, |X i j|, ?_⟩
      rintro r ⟨ξ, hξ, rfl⟩
      rw [Set.mem_ofPred_eq] at hξ
      have hξ0 : ξ ≠ 0 := fun h ↦ by simp [h] at hξ
      have hunit : ‖ξ‖⁻¹ • ξ = ξ := by simp [hξ]
      have hEq : -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * X).trace = mcfOp ξ X := by
        rw [mcfOp_eq_unit hξ0, hunit]
      dsimp only
      rw [hEq]
      exact (le_abs_self _).trans (mcfOp_abs_le ξ X)
    refine csSup_le (hSph_ne.image _) ?_
    rintro r ⟨ξ, hξ, rfl⟩
    have hle : -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * Y).trace ≤
        -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * X).trace := by
      have hpos := proj_trace_mul_nonneg hξ (Matrix.le_iff.mp hXY)
      rw [Matrix.mul_sub, Matrix.trace_sub] at hpos
      linarith
    exact hle.trans (le_csSup hSph_bdd ⟨ξ, hξ, rfl⟩)
  · rw [mcfOpUpper_of_ne_zero hp Y, mcfOpUpper_of_ne_zero hp X]
    exact mcfOp_anti p hXY

theorem mcfOpLower_anti {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d))
    {X Y : Matrix (Fin d) (Fin d) ℝ} (hXY : X ≤ Y) : mcfOpLower p Y ≤ mcfOpLower p X := by
  have h1 := mcfOpUpper_anti hd (-p) (neg_le_neg hXY)
  have hY : mcfOpLower p Y = -mcfOpUpper (-p) (-Y) := by
    linarith [mcfOpUpper_neg p Y, mcfOpLower_neg (-p) (-Y)]
  have hX : mcfOpLower p X = -mcfOpUpper (-p) (-X) := by
    linarith [mcfOpUpper_neg p X, mcfOpLower_neg (-p) (-X)]
  linarith

theorem upperSemicontinuous_mcfOpUpper {d : ℕ} (hd : 1 ≤ d) :
    UpperSemicontinuous (Function.uncurry (mcfOpUpper (d := d))) := by
  intro ⟨p, X⟩ c hc
  set S : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} ×ˢ Set.univ
  let W₀ : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    Set.univ ×ˢ {Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j, |Y i j - X i j| < 1}
  have hW₀_open : IsOpen W₀ := isOpen_univ.prod (isOpen_matrixBall X 1)
  have hW₀_mem : (p, X) ∈ W₀ := ⟨trivial, fun i j ↦ by simp⟩
  have hne : ((fun V ↦ sSup (Function.uncurry (mcfOp (d := d)) '' (V ∩ S))) ''
      uscNbhdSet S (Function.uncurry (mcfOp (d := d))) (p, X)).Nonempty :=
    (uscNbhdSet_mcfOp_nonempty p X).image _
  obtain ⟨r, ⟨V, ⟨hV_open, hpV, hV_bdd⟩, rfl⟩, hrc⟩ :=
    (csInf_lt_iff (bddBelow_image_sSup_uscNbhdSet_mcfOp hd p X) hne).mp hc
  filter_upwards [(hV_open.inter hW₀_open).mem_nhds ⟨hpV, hW₀_mem⟩] with ⟨q, Y⟩ ⟨hqV, _⟩
  change mcfOpUpper q Y < c
  rw [mcfOpUpper_def, uscEnvelope_apply]
  refine (csInf_le (bddBelow_image_sSup_uscNbhdSet_mcfOp hd q Y)
    ⟨V, ⟨hV_open, hqV, hV_bdd⟩, rfl⟩).trans_lt hrc

theorem lowerSemicontinuous_mcfOpLower {d : ℕ} (hd : 1 ≤ d) :
    LowerSemicontinuous (Function.uncurry (mcfOpLower (d := d))) := by
  intro ⟨p, X⟩ a ha
  have husc := upperSemicontinuous_mcfOpUpper hd (-p, -X) (-a) (by
    change mcfOpUpper (-p) (-X) < -a
    rw [mcfOpUpper_neg]
    have ha' : a < mcfOpLower p X := ha
    linarith)
  have hneg : Tendsto (fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦ (-q.1, -q.2))
      (𝓝 (p, X)) (𝓝 (-p, -X)) :=
    (continuous_fst.neg.prodMk continuous_snd.neg).continuousAt.tendsto
  refine (hneg.eventually husc).mono fun q hq ↦ ?_
  change a < mcfOpLower q.1 q.2
  change mcfOpUpper (-q.1) (-q.2) < -a at hq
  rw [mcfOpUpper_neg] at hq
  linarith

/-! ### Space-Time Semicontinuous Envelopes and Viscosity Solutions (`def:vis`) -/

/-- Upper semicontinuous envelope `u^*` of `u : ℝ^d → ℝ → ℝ` on `ℝ^d × [0, ∞)`. -/
def timeUscEnv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  uscEnvelope (Set.univ ×ˢ Set.Ici (0 : ℝ)) (Function.uncurry u) (x, t)

/-- Lower semicontinuous envelope `u_*` of `u : ℝ^d → ℝ → ℝ` on `ℝ^d × [0, ∞)`. -/
def timeLscEnv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  lscEnvelope (Set.univ ×ˢ Set.Ici (0 : ℝ)) (Function.uncurry u) (x, t)

/-- Upper semicontinuous envelope `f^*` of a spatial forcing function `f : ℝ^d → ℝ`. -/
def fUscEnv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uscEnvelope Set.univ f x

/-- Lower semicontinuous envelope `f_*` of a spatial forcing function `f : ℝ^d → ℝ`. -/
def fLscEnv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lscEnvelope Set.univ f x

theorem timeUscEnv_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeUscEnv u x t =
      uscEnvelope (Set.univ ×ˢ Set.Ici (0 : ℝ)) (Function.uncurry u) (x, t) := by
  rw [timeUscEnv]

theorem timeLscEnv_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeLscEnv u x t =
      lscEnvelope (Set.univ ×ˢ Set.Ici (0 : ℝ)) (Function.uncurry u) (x, t) := by
  rw [timeLscEnv]

theorem fUscEnv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : fUscEnv f x = uscEnvelope Set.univ f x := by
  rw [fUscEnv]

theorem fLscEnv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : fLscEnv f x = lscEnvelope Set.univ f x := by
  rw [fLscEnv]

theorem timeUscEnv_neg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeUscEnv (fun y s ↦ -u y s) x t = -timeLscEnv u x t := by
  have hfn : Function.uncurry (fun y s ↦ -u y s) = -Function.uncurry u := by ext ⟨y, s⟩; rfl
  simp only [timeUscEnv, timeLscEnv, hfn, uscEnvelope_neg]

theorem timeLscEnv_neg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeLscEnv (fun y s ↦ -u y s) x t = -timeUscEnv u x t := by
  have hfn : Function.uncurry (fun y s ↦ -u y s) = -Function.uncurry u := by ext ⟨y, s⟩; rfl
  simp only [timeUscEnv, timeLscEnv, hfn, lscEnvelope_neg]

theorem fUscEnv_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fUscEnv (-f) x = -fLscEnv f x := uscEnvelope_neg Set.univ f x

theorem fLscEnv_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fLscEnv (-f) x = -fUscEnv f x := lscEnvelope_neg Set.univ f x

theorem timeUscEnv_eq_self_of_continuousOn {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t) :
    timeUscEnv u x t = u x t := by
  have hu_loc : IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
    intro ⟨y, s⟩ hy
    have hball : Metric.ball (u y s) (1 : ℝ) ∈ 𝓝 (u y s) := Metric.ball_mem_nhds (u y s) one_pos
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((hu (y, s) hy).tendsto hball))
    refine ⟨U, hU_open.mem_nhds hyU, |u y s| + 1, ?_⟩
    rintro ⟨z, r⟩ ⟨hzU, hzr⟩
    have hlt : |u z r - u y s| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hU_sub hzU hzr
    rw [Real.norm_eq_abs]
    dsimp only [Function.uncurry]
    linarith [(abs_sub_abs_le_abs_sub (u z r) (u y s)).trans_lt hlt]
  exact (uscEnvelope_eqOn_iff_upperSemicontinuousOn hu_loc).mpr hu.upperSemicontinuousOn
    ⟨trivial, ht⟩

theorem timeLscEnv_eq_self_of_continuousOn {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t) :
    timeLscEnv u x t = u x t := by
  have h := timeUscEnv_eq_self_of_continuousOn (u := fun y s ↦ -u y s) (x := x) hu.neg ht
  have := timeUscEnv_neg u x t
  linarith

/-- Spatial Hessian matrix `(Matrix.toEuclideanCLM.symm (TauCeti.hessianOperator ...))` of `φ`. -/
def spaceHess {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator (fun y ↦ φ y t₀) x₀)

/-- Viscosity subsolution to the two-sided obstacle problem `(2.1)` (`def:vis` part 1). -/
def IsViscositySubsol {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
  (∀ x, ∀ t > 0, ψMinus x ≤ timeUscEnv u x t ∧ timeUscEnv u x t ≤ ψPlus x) ∧
  (∀ x, timeUscEnv u x 0 ≤ u0 x) ∧
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ, ContDiff ℝ ⊤ (Function.uncurry φ) →
    ∀ x₀, ∀ t₀ > 0,
      IsLocalMaxOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ timeUscEnv u q.1 q.2 - φ q.1 q.2)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) →
      ψMinus x₀ < timeUscEnv u x₀ t₀ →
      deriv (fun s ↦ φ x₀ s) t₀ - ν * ‖gradient (fun y ↦ φ y t₀) x₀‖ +
        mcfOpLower (gradient (fun y ↦ φ y t₀) x₀) (spaceHess φ x₀ t₀) ≤ fUscEnv f x₀

/-- Viscosity supersolution to the two-sided obstacle problem `(2.1)` (`def:vis` part 2). -/
def IsViscositySupersol {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
  (∀ x, ∀ t > 0, ψMinus x ≤ timeLscEnv u x t ∧ timeLscEnv u x t ≤ ψPlus x) ∧
  (∀ x, u0 x ≤ timeLscEnv u x 0) ∧
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ, ContDiff ℝ ⊤ (Function.uncurry φ) →
    ∀ x₀, ∀ t₀ > 0,
      IsLocalMinOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ timeLscEnv u q.1 q.2 - φ q.1 q.2)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) →
      timeLscEnv u x₀ t₀ < ψPlus x₀ →
      fLscEnv f x₀ ≤
        deriv (fun s ↦ φ x₀ s) t₀ - ν * ‖gradient (fun y ↦ φ y t₀) x₀‖ +
          mcfOpUpper (gradient (fun y ↦ φ y t₀) x₀) (spaceHess φ x₀ t₀)

/-- Viscosity solution to the two-sided obstacle problem `(2.1)` (`def:vis` part 3). -/
def IsViscositySol {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  IsViscositySubsol ν ψMinus ψPlus u0 f u ∧ IsViscositySupersol ν ψMinus ψPlus u0 f u

theorem spaceHess_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    spaceHess φ x₀ t₀ =
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (TauCeti.hessianOperator (fun y ↦ φ y t₀) x₀) := by
  rw [spaceHess]

theorem isViscositySubsol_iff {d : ℕ} {ν : ℝ}
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsViscositySubsol ν ψMinus ψPlus u0 f u ↔
      IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
      (∀ x, ∀ t > 0, ψMinus x ≤ timeUscEnv u x t ∧ timeUscEnv u x t ≤ ψPlus x) ∧
      (∀ x, timeUscEnv u x 0 ≤ u0 x) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ, ContDiff ℝ ⊤ (Function.uncurry φ) →
        ∀ x₀, ∀ t₀ > 0,
          IsLocalMaxOn
            (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ timeUscEnv u q.1 q.2 - φ q.1 q.2)
            (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) →
          ψMinus x₀ < timeUscEnv u x₀ t₀ →
          deriv (fun s ↦ φ x₀ s) t₀ - ν * ‖gradient (fun y ↦ φ y t₀) x₀‖ +
            mcfOpLower (gradient (fun y ↦ φ y t₀) x₀) (spaceHess φ x₀ t₀) ≤
              fUscEnv f x₀ :=
  Iff.rfl

theorem isViscositySupersol_iff {d : ℕ} {ν : ℝ}
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsViscositySupersol ν ψMinus ψPlus u0 f u ↔
      IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
      (∀ x, ∀ t > 0, ψMinus x ≤ timeLscEnv u x t ∧ timeLscEnv u x t ≤ ψPlus x) ∧
      (∀ x, u0 x ≤ timeLscEnv u x 0) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ, ContDiff ℝ ⊤ (Function.uncurry φ) →
        ∀ x₀, ∀ t₀ > 0,
          IsLocalMinOn
            (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ timeLscEnv u q.1 q.2 - φ q.1 q.2)
            (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) →
          timeLscEnv u x₀ t₀ < ψPlus x₀ →
          fLscEnv f x₀ ≤
            deriv (fun s ↦ φ x₀ s) t₀ - ν * ‖gradient (fun y ↦ φ y t₀) x₀‖ +
              mcfOpUpper (gradient (fun y ↦ φ y t₀) x₀) (spaceHess φ x₀ t₀) :=
  Iff.rfl

theorem isViscositySol_iff {d : ℕ} {ν : ℝ}
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsViscositySol ν ψMinus ψPlus u0 f u ↔
      IsViscositySubsol ν ψMinus ψPlus u0 f u ∧
        IsViscositySupersol ν ψMinus ψPlus u0 f u :=
  Iff.rfl

private lemma deriv_neg_fun (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ -g s) t = -deriv g t := by
  change deriv (-g) t = -deriv g t
  exact deriv.neg

private lemma gradient_neg_fun {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ -g y) x = -gradient g x := by
  change gradient (-g) x = -gradient g x
  simp only [gradient, show fderiv ℝ (-g) x = -fderiv ℝ g x from fderiv_neg, map_neg]

private lemma spaceHess_neg_fun {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    spaceHess (fun y s ↦ -φ y s) x₀ t₀ = -spaceHess φ x₀ t₀ := by
  dsimp only [spaceHess]
  rw [← map_neg]
  congr 1
  change TauCeti.hessianOperator (-fun y ↦ φ y t₀) x₀ =
    -TauCeti.hessianOperator (fun y ↦ φ y t₀) x₀
  ext v i
  have hfd : fderiv ℝ (fderiv ℝ (-fun y ↦ φ y t₀)) x₀ =
      -fderiv ℝ (fderiv ℝ (fun y ↦ φ y t₀)) x₀ := by
    rw [show fderiv ℝ (-fun y ↦ φ y t₀) = -fderiv ℝ (fun y ↦ φ y t₀) from
      funext fun _ ↦ fderiv_neg, fderiv_neg]
  simp only [TauCeti.hessianOperator_eq_continuousLinearMapOfBilin, hfd, neg_apply]
  have hlin : (InnerProductSpace.continuousLinearMapOfBilin
      (-fderiv ℝ (fderiv ℝ (fun y ↦ φ y t₀)) x₀)) v =
      -(InnerProductSpace.continuousLinearMapOfBilin
        (fderiv ℝ (fderiv ℝ (fun y ↦ φ y t₀)) x₀) v) := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    ext w
    simp [InnerProductSpace.continuousLinearMapOfBilin]
  rw [hlin]

theorem isViscositySupersol_iff_neg {d : ℕ} {ν : ℝ}
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsViscositySupersol ν ψMinus ψPlus u0 f u ↔
      IsViscositySubsol (-ν) (-ψPlus) (-ψMinus) (-u0) (-f) (fun y s ↦ -u y s) := by
  constructor
  · rintro ⟨hbdd, h1, h2, h3⟩
    have hbdd_neg :
        IsLocallyBoundedOn (Function.uncurry (fun y s ↦ -u y s))
          (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
      have hfn : Function.uncurry (fun y s ↦ -u y s) = -Function.uncurry u := by
        ext ⟨y, s⟩; rfl
      exact hfn ▸ hbdd.neg
    refine ⟨hbdd_neg, fun x t ht ↦ ?_, fun x ↦ ?_, fun φ hφ x₀ t₀ ht₀ hmax hstrict ↦ ?_⟩
    · rw [timeUscEnv_neg]
      dsimp only [Pi.neg_apply]
      obtain ⟨ha, hb⟩ := h1 x t ht
      exact ⟨by linarith, by linarith⟩
    · rw [timeUscEnv_neg]; exact neg_le_neg (h2 x)
    · have hmin : IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ timeLscEnv u q.1 q.2 - (-φ q.1 q.2))
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) := by
        rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
        rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
        refine hmax.mono fun q hq hqS ↦ ?_
        have h1 := hq hqS
        simp only [timeUscEnv_neg] at h1
        linarith
      have hstr : timeLscEnv u x₀ t₀ < ψPlus x₀ := by
        simp only [timeUscEnv_neg, Pi.neg_apply] at hstrict; linarith
      have hineq := h3 (fun y s ↦ -φ y s) hφ.neg x₀ t₀ ht₀ hmin hstr
      rw [deriv_neg_fun, gradient_neg_fun, spaceHess_neg_fun, norm_neg, mcfOpUpper_neg] at hineq
      have hf_eq : fUscEnv (-f) x₀ = -fLscEnv f x₀ := fUscEnv_neg f x₀
      rw [hf_eq]
      linarith
  · rintro ⟨hbdd, h1, h2, h3⟩
    have hbdd_u :
        IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
      have hfn : Function.uncurry u = -Function.uncurry (fun y s ↦ -u y s) := by
        ext ⟨y, s⟩; exact (neg_neg (u y s)).symm
      exact hfn ▸ hbdd.neg
    refine ⟨hbdd_u, fun x t ht ↦ ?_, fun x ↦ ?_, fun φ hφ x₀ t₀ ht₀ hmin hstrict ↦ ?_⟩
    · have h1x := h1 x t ht
      rw [timeUscEnv_neg] at h1x
      simp only [Pi.neg_apply] at h1x
      exact ⟨by linarith, by linarith⟩
    · have h2x := h2 x
      rw [timeUscEnv_neg] at h2x
      simp only [Pi.neg_apply] at h2x
      linarith
    · have hmax : IsLocalMaxOn
          (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
            timeUscEnv (fun y s ↦ -u y s) q.1 q.2 - (-φ q.1 q.2))
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) := by
        rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
        rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
        refine hmin.mono fun q hq hqS ↦ ?_
        have hq' := hq hqS
        simp only [timeUscEnv_neg]
        linarith
      have hstr : (-ψPlus) x₀ < timeUscEnv (fun y s ↦ -u y s) x₀ t₀ := by
        simp only [timeUscEnv_neg, Pi.neg_apply]; linarith
      have hineq := h3 (fun y s ↦ -φ y s) hφ.neg x₀ t₀ ht₀ hmax hstr
      rw [deriv_neg_fun, gradient_neg_fun, spaceHess_neg_fun, norm_neg, mcfOpLower_neg] at hineq
      have hf_eq : fUscEnv (-f) x₀ = -fLscEnv f x₀ := fUscEnv_neg f x₀
      rw [hf_eq] at hineq
      linarith

example :
    ¬ IsViscositySubsol (d := 1) 0 (-1) 1 0 0
        (fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ t⁻¹) ∧
      ¬ IsViscositySupersol (d := 1) 0 (-1) 1 0 0
        (fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ -(t⁻¹)) := by
  have hnot_bdd :
      ¬ IsLocallyBoundedOn
          (Function.uncurry (fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ t⁻¹))
          (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
    intro hbdd
    apply not_isLocallyBoundedOn_inv_Ici
    intro t ht
    obtain ⟨U, hU, M, hM⟩ := hbdd ((0 : EuclideanSpace ℝ (Fin 1)), t) ⟨trivial, ht⟩
    have hpre : (fun s : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin 1)), s)) ⁻¹' U ∈ 𝓝 t :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hU
    refine ⟨_, hpre, M, fun s hs ↦ ?_⟩
    exact hM ((0 : EuclideanSpace ℝ (Fin 1)), s) ⟨hs.1, trivial, hs.2⟩
  refine ⟨fun hsub ↦ hnot_bdd hsub.1, fun hsup ↦ hnot_bdd ?_⟩
  have hfn :
      Function.uncurry (fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ t⁻¹) =
        -Function.uncurry (fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ -(t⁻¹)) := by
    ext ⟨_, s⟩; exact (neg_neg s⁻¹).symm
  exact hfn ▸ hsup.1.neg

/-! ### Class `K_a`, Open/Closed Evolutions (`def:evolution`), and Set Limits -/

/-- The class `K_a(ℝ^d × [0, ∞))` of continuous functions taking constant value `a` outside a
cylinder `B_R(0) × [0, T]` on each finite time horizon `[0, T]`. -/
def InKa {d : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
    ∀ T > 0, ∃ R > 0, ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u x t = a

/-- Standing plateau condition `(1.3)` on initial data `u₀`:
`a < 0` and `u₀ = a` outside `B_R(0)`. -/
def InitialPlateau {d : ℕ} (a : ℝ) (u0 : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  a < 0 ∧ ∃ R > 0, ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R → u0 x = a

/-- Open evolution `{D_t}_{t ≥ 0}` of `(2.2)` with initial open set `D₀` and obstacles
`O₋, O₊` (`def:evolution` part 1). -/
def IsOpenEvolution {d : ℕ} (ν : ℝ)
    (D0 OMinus OPlus : Set (EuclideanSpace ℝ (Fin d)))
    (D : ℝ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  D 0 = D0 ∧
    ∃ (a : ℝ) (ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
      (∃ C, LipschitzWith C ψMinus) ∧ (∃ C, LipschitzWith C ψPlus) ∧
      Continuous u0 ∧ InitialPlateau a u0 ∧ (∀ x, ψMinus x ≤ ψPlus x) ∧
      InKa a u ∧ IsViscositySol ν ψMinus ψPlus u0 0 u ∧
      OMinus = {x | 0 < ψMinus x} ∧ OPlus = {x | 0 < ψPlus x} ∧
      ∀ t ≥ 0, D t = {x | 0 < u x t}

/-- Closed evolution `{E_t}_{t ≥ 0}` of `(2.3)` with initial closed set `E₀` and obstacles
`C₋, C₊` (`def:evolution` part 2). -/
def IsClosedEvolution {d : ℕ} (ν : ℝ)
    (E0 CMinus CPlus : Set (EuclideanSpace ℝ (Fin d)))
    (E : ℝ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  E 0 = E0 ∧
    ∃ (a : ℝ) (ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
      (∃ C, LipschitzWith C ψMinus) ∧ (∃ C, LipschitzWith C ψPlus) ∧
      Continuous u0 ∧ InitialPlateau a u0 ∧ (∀ x, ψMinus x ≤ ψPlus x) ∧
      InKa a u ∧ IsViscositySol ν ψMinus ψPlus u0 0 u ∧
      CMinus = {x | 0 ≤ ψMinus x} ∧ CPlus = {x | 0 ≤ ψPlus x} ∧
      ∀ t ≥ 0, E t = {x | 0 ≤ u x t}

theorem inKa_iff {d : ℕ} {a : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    InKa a u ↔
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
        ∀ T > 0, ∃ R > 0, ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R →
          ∀ t ∈ Set.Icc (0 : ℝ) T, u x t = a :=
  Iff.rfl

theorem initialPlateau_iff {d : ℕ} {a : ℝ} {u0 : EuclideanSpace ℝ (Fin d) → ℝ} :
    InitialPlateau a u0 ↔
      a < 0 ∧ ∃ R > 0, ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R → u0 x = a :=
  Iff.rfl

theorem isOpenEvolution_iff {d : ℕ} {ν : ℝ}
    {D0 OMinus OPlus : Set (EuclideanSpace ℝ (Fin d))}
    {D : ℝ → Set (EuclideanSpace ℝ (Fin d))} :
    IsOpenEvolution ν D0 OMinus OPlus D ↔
      D 0 = D0 ∧
        ∃ (a : ℝ) (ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ)
          (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
          (∃ C, LipschitzWith C ψMinus) ∧ (∃ C, LipschitzWith C ψPlus) ∧
          Continuous u0 ∧ InitialPlateau a u0 ∧ (∀ x, ψMinus x ≤ ψPlus x) ∧
          InKa a u ∧ IsViscositySol ν ψMinus ψPlus u0 0 u ∧
          OMinus = {x | 0 < ψMinus x} ∧ OPlus = {x | 0 < ψPlus x} ∧
          ∀ t ≥ 0, D t = {x | 0 < u x t} :=
  Iff.rfl

theorem isClosedEvolution_iff {d : ℕ} {ν : ℝ}
    {E0 CMinus CPlus : Set (EuclideanSpace ℝ (Fin d))}
    {E : ℝ → Set (EuclideanSpace ℝ (Fin d))} :
    IsClosedEvolution ν E0 CMinus CPlus E ↔
      E 0 = E0 ∧
        ∃ (a : ℝ) (ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ)
          (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
          (∃ C, LipschitzWith C ψMinus) ∧ (∃ C, LipschitzWith C ψPlus) ∧
          Continuous u0 ∧ InitialPlateau a u0 ∧ (∀ x, ψMinus x ≤ ψPlus x) ∧
          InKa a u ∧ IsViscositySol ν ψMinus ψPlus u0 0 u ∧
          CMinus = {x | 0 ≤ ψMinus x} ∧ CPlus = {x | 0 ≤ ψPlus x} ∧
          ∀ t ≥ 0, E t = {x | 0 ≤ u x t} :=
  Iff.rfl

theorem IsOpenEvolution.isOpen {d : ℕ} {ν : ℝ}
    {D0 OMinus OPlus : Set (EuclideanSpace ℝ (Fin d))}
    {D : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpenEvolution ν D0 OMinus OPlus D) {t : ℝ} (ht : 0 ≤ t) :
    IsOpen (D t) := by
  rcases hD with ⟨_, a, ψMinus, ψPlus, u0, u, _, _, _, _, _, hKa, _, _, _, hDt⟩
  rw [hDt t ht]
  have hc : Continuous (fun x ↦ u x t) :=
    hKa.1.comp_continuous (continuous_id.prodMk continuous_const) fun x ↦ ⟨trivial, ht⟩
  exact isOpen_lt continuous_const hc

theorem IsClosedEvolution.isClosed {d : ℕ} {ν : ℝ}
    {E0 CMinus CPlus : Set (EuclideanSpace ℝ (Fin d))}
    {E : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsClosedEvolution ν E0 CMinus CPlus E) {t : ℝ} (ht : 0 ≤ t) :
    IsClosed (E t) := by
  rcases hE with ⟨_, a, ψMinus, ψPlus, u0, u, _, _, _, _, _, hKa, _, _, _, hEt⟩
  rw [hEt t ht]
  have hc : Continuous (fun x ↦ u x t) :=
    hKa.1.comp_continuous (continuous_id.prodMk continuous_const) fun x ↦ ⟨trivial, ht⟩
  exact isClosed_le continuous_const hc

private lemma viscositySol_obstacle_bounds {d : ℕ} {ν a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hKa : InKa a u) (hsol : IsViscositySol ν ψMinus ψPlus u0 0 u)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    ψMinus x ≤ u x t ∧ u x t ≤ ψPlus x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have ht_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hu_lim : Tendsto (fun k : ℕ ↦ u x ((k : ℝ) + 1)⁻¹) atTop (𝓝 (u x 0)) := by
      change Tendsto (Function.uncurry u ∘ fun k : ℕ ↦ (x, ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 (Function.uncurry u (x, 0)))
      refine (hKa.1 (x, 0) ⟨trivial, le_rfl⟩).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.prodMk_nhds ht_lim, Eventually.of_forall fun k ↦ ?_⟩
      exact ⟨trivial, show (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ by positivity⟩
    have hstep : ∀ k : ℕ, ψMinus x ≤ u x ((k : ℝ) + 1)⁻¹ ∧ u x ((k : ℝ) + 1)⁻¹ ≤ ψPlus x := by
      intro k
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have h1 := hsol.1.2.1 x _ hpos
      have h2 := hsol.2.2.1 x _ hpos
      rw [timeUscEnv_eq_self_of_continuousOn hKa.1 hpos.le] at h1
      rw [timeLscEnv_eq_self_of_continuousOn hKa.1 hpos.le] at h2
      exact ⟨h1.1, h2.2⟩
    exact ⟨ge_of_tendsto hu_lim (Eventually.of_forall fun k ↦ (hstep k).1),
      le_of_tendsto hu_lim (Eventually.of_forall fun k ↦ (hstep k).2)⟩
  · have h1 := hsol.1.2.1 x t ht_pos
    rw [timeUscEnv_eq_self_of_continuousOn hKa.1 ht] at h1
    exact h1

theorem IsOpenEvolution.subset_obstacles {d : ℕ} {ν : ℝ}
    {D0 OMinus OPlus : Set (EuclideanSpace ℝ (Fin d))}
    {D : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpenEvolution ν D0 OMinus OPlus D) {t : ℝ} (ht : 0 ≤ t) :
    OMinus ⊆ D t ∧ D t ⊆ OPlus := by
  rcases hD with ⟨_, a, ψMinus, ψPlus, u0, u, _, _, _, _, _, hKa, hsol, hOM, hOP, hDt⟩
  rw [hDt t ht, hOM, hOP]
  exact ⟨fun x hx ↦ lt_of_lt_of_le hx (viscositySol_obstacle_bounds hKa hsol x ht).1,
    fun x hx ↦ lt_of_lt_of_le hx (viscositySol_obstacle_bounds hKa hsol x ht).2⟩

theorem IsClosedEvolution.subset_obstacles {d : ℕ} {ν : ℝ}
    {E0 CMinus CPlus : Set (EuclideanSpace ℝ (Fin d))}
    {E : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsClosedEvolution ν E0 CMinus CPlus E) {t : ℝ} (ht : 0 ≤ t) :
    CMinus ⊆ E t ∧ E t ⊆ CPlus := by
  rcases hE with ⟨_, a, ψMinus, ψPlus, u0, u, _, _, _, _, _, hKa, hsol, hCM, hCP, hEt⟩
  rw [hEt t ht, hCM, hCP]
  exact ⟨fun x hx ↦ le_trans hx (viscositySol_obstacle_bounds hKa hsol x ht).1,
    fun x hx ↦ le_trans hx (viscositySol_obstacle_bounds hKa hsol x ht).2⟩

/-- Asymptotic upper limit of a time-indexed set family `⋂ τ > 0, ⋃ t > τ, D t`. -/
def limsupSets {X : Type*} (D : ℝ → Set X) : Set X :=
  ⋂ τ > (0 : ℝ), ⋃ t > τ, D t

/-- Asymptotic lower limit of a time-indexed set family `⋃ τ > 0, ⋂ t > τ, D t`. -/
def liminfSets {X : Type*} (D : ℝ → Set X) : Set X :=
  ⋃ τ > (0 : ℝ), ⋂ t > τ, D t

theorem limsupSets_def {X : Type*} (D : ℝ → Set X) :
    limsupSets D = ⋂ τ > (0 : ℝ), ⋃ t > τ, D t := by rfl

theorem liminfSets_def {X : Type*} (D : ℝ → Set X) :
    liminfSets D = ⋃ τ > (0 : ℝ), ⋂ t > τ, D t := by rfl

theorem liminfSets_subset_limsupSets {X : Type*} (D : ℝ → Set X) :
    liminfSets D ⊆ limsupSets D := by
  intro x hx
  simp only [liminfSets, mem_iUnion] at hx
  obtain ⟨τ₁, _, hτ₁⟩ := hx
  simp only [limsupSets, mem_iInter]
  intro τ₂ _
  simp only [mem_iUnion]
  refine ⟨max τ₁ τ₂ + 1, lt_of_le_of_lt (le_max_right _ _) (lt_add_one _), ?_⟩
  exact (mem_iInter₂.mp hτ₁) (max τ₁ τ₂ + 1) (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))

theorem limsupSets_mono {X : Type*} {D₁ D₂ : ℝ → Set X}
    (h : ∀ t > 0, D₁ t ⊆ D₂ t) : limsupSets D₁ ⊆ limsupSets D₂ := by
  intro x hx
  simp only [limsupSets, mem_iInter, mem_iUnion] at hx ⊢
  intro τ hτ
  obtain ⟨t, ht, hxt⟩ := hx τ hτ
  exact ⟨t, ht, h t (hτ.trans ht) hxt⟩

theorem liminfSets_mono {X : Type*} {D₁ D₂ : ℝ → Set X}
    (h : ∀ t > 0, D₁ t ⊆ D₂ t) : liminfSets D₁ ⊆ liminfSets D₂ := by
  intro x hx
  simp only [liminfSets, mem_iUnion, mem_iInter] at hx ⊢
  obtain ⟨τ, hτ, hxτ⟩ := hx
  exact ⟨τ, hτ, fun t ht ↦ h t (hτ.trans ht) (hxτ t ht)⟩

theorem limsupSets_eq_filter_limsup {X : Type*} (D : ℝ → Set X) :
    limsupSets D = Filter.limsup D atTop := by
  ext x
  simp only [limsupSets, mem_iInter, mem_iUnion, Filter.limsup_eq_iInf_iSup,
    iInf_eq_iInter, iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, Filter.mem_atTop_sets]
  constructor
  · rintro h s ⟨a, ha⟩
    have hτ : (0 : ℝ) < max a 1 := lt_of_lt_of_le zero_lt_one (le_max_right a 1)
    obtain ⟨t, ht, hxt⟩ := h (max a 1) hτ
    exact ⟨t, ha t (le_trans (le_max_left a 1) ht.le), hxt⟩
  · intro h τ _
    obtain ⟨t, ht, hxt⟩ := h (Set.Ici (τ + 1)) ⟨τ + 1, fun _ hb ↦ hb⟩
    exact ⟨t, lt_of_lt_of_le (lt_add_one τ) ht, hxt⟩

theorem liminfSets_eq_filter_liminf {X : Type*} (D : ℝ → Set X) :
    liminfSets D = Filter.liminf D atTop := by
  ext x
  simp only [liminfSets, mem_iUnion, mem_iInter, Filter.liminf_eq_iSup_iInf,
    iInf_eq_iInter, iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, Filter.mem_atTop_sets]
  constructor
  · rintro ⟨τ, _, hτ⟩
    refine ⟨Set.Ici (τ + 1), ⟨τ + 1, fun _ hb ↦ hb⟩, fun t ht ↦ ?_⟩
    exact hτ t (lt_of_lt_of_le (lt_add_one τ) ht)
  · rintro ⟨s, ⟨a, ha⟩, hs⟩
    refine ⟨max a 1, lt_of_lt_of_le zero_lt_one (le_max_right a 1), fun t ht ↦ ?_⟩
    exact hs t (ha t (le_trans (le_max_left a 1) ht.le))

end Papers.arxiv_2403_00358
