module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2404_10159.ReducedPNModels

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hybrid DG/FV Method in 1D Slab Geometry (Section 4)

Formalizes the 1D slab geometry hybrid DG/FV scheme of Section 4 (`sec:err_ana_hybrid`,
`asymp.tex:423-544`) of `arXiv:2404.10159v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **1D Periodic Mesh & Moment Projections**: uniform $M$-cell partition of $[0, 1)$, reference
   coordinate $\xi_i$, $\mathbb{P}_1/\mathbb{P}_0$ state `Hybrid1DState`, and exact interval
   integration of `\eqref{added3}` yielding `\eqref{eq:conservation_law_slab}` and the slope
   equation.
2. **1D Fromm Reconstruction & $|\mathbf{B}|$**: periodic Fromm edge traces, averages, and jumps
   `\eqref{eq:fromm_1d}`, interface compatibility, weighted spectral $|\mathbf{B}|$, and
   `not_posDef_absSlabFluxMat_even` refuting strict positive definiteness at `asymp.tex:468` for
   all even $N = 2k$.
3. **Problem 4.1 (`\eqref{eq:rte_dg_mixed_1d}`)**: `literalProblem4_1_nonunique` refuting
   uniqueness of the literally printed summed Problem 4.1 (`asymp.tex:527-540`), cellwise repair
   `IsRepairedProblem4_1Solution`, periodic conservation, and a concrete nonzero `∃! u` witness.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped Matrix Real RealInnerProductSpace

namespace Papers.arxiv_2404_10159

/-! ### Section 1: 1D Periodic Mesh, $\mathbb{P}_1/\mathbb{P}_0$ State, and Moment Projections -/

section OneDMeshAndProjections

/-- Uniform 1D mesh step size $h = 1 / M$. -/
def meshStep1D (M : ℕ) : ℝ := 1 / (M : ℝ)

lemma meshStep1D_def (M : ℕ) : meshStep1D M = 1 / (M : ℝ) := by rfl

theorem meshStep1D_pos {M : ℕ} (hM : 0 < M) : 0 < meshStep1D M := by
  rw [meshStep1D_def]; positivity

/-- Left endpoint $z_{i-1/2} = i h$ of cell $I_i$. -/
def cellLeft1D (M : ℕ) (i : Fin M) : ℝ := (i.1 : ℝ) * meshStep1D M

lemma cellLeft1D_def (M : ℕ) (i : Fin M) : cellLeft1D M i = (i.1 : ℝ) * meshStep1D M := by rfl

/-- Right endpoint $z_{i+1/2} = (i + 1) h$ of cell $I_i$. -/
def cellRight1D (M : ℕ) (i : Fin M) : ℝ := ((i.1 : ℝ) + 1) * meshStep1D M

lemma cellRight1D_def (M : ℕ) (i : Fin M) :
    cellRight1D M i = ((i.1 : ℝ) + 1) * meshStep1D M := by rfl

/-- Cell midpoint $z_i = (i + 1/2) h$ of cell $I_i$. -/
def cellCenter1D (M : ℕ) (i : Fin M) : ℝ := ((i.1 : ℝ) + 1 / 2) * meshStep1D M

lemma cellCenter1D_def (M : ℕ) (i : Fin M) :
    cellCenter1D M i = ((i.1 : ℝ) + 1 / 2) * meshStep1D M := by rfl

theorem cellRight1D_sub_cellLeft1D (M : ℕ) (i : Fin M) :
    cellRight1D M i - cellLeft1D M i = meshStep1D M := by
  rw [cellRight1D_def, cellLeft1D_def]; ring

/-- Reference coordinate $\xi_i(z) = 2 (z - z_i) / h \in [-1, 1]$ on cell $I_i$. -/
def xi1D (M : ℕ) (i : Fin M) (z : ℝ) : ℝ := 2 * (z - cellCenter1D M i) / meshStep1D M

lemma xi1D_def (M : ℕ) (i : Fin M) :
    xi1D M i = fun z ↦ 2 * (z - cellCenter1D M i) / meshStep1D M := by rfl

@[simp] theorem xi1D_apply (M : ℕ) (i : Fin M) (z : ℝ) :
    xi1D M i z = 2 * (z - cellCenter1D M i) / meshStep1D M := by rfl

theorem xi1D_cellLeft {M : ℕ} (hM : 0 < M) (i : Fin M) :
    xi1D M i (cellLeft1D M i) = -1 := by
  have hh : meshStep1D M ≠ 0 := (meshStep1D_pos hM).ne'
  rw [xi1D_apply, cellLeft1D_def, cellCenter1D_def]; field_simp [hh]; ring

theorem xi1D_cellRight {M : ℕ} (hM : 0 < M) (i : Fin M) :
    xi1D M i (cellRight1D M i) = 1 := by
  have hh : meshStep1D M ≠ 0 := (meshStep1D_pos hM).ne'
  rw [xi1D_apply, cellRight1D_def, cellCenter1D_def]; field_simp [hh]; ring

theorem hasDerivAt_xi1D (M : ℕ) (i : Fin M) (z : ℝ) :
    HasDerivAt (xi1D M i) (2 / meshStep1D M) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t - cellCenter1D M i)) 2 z := by
    simpa using ((hasDerivAt_id z).sub_const (cellCenter1D M i)).const_mul 2
  simpa [xi1D_def] using h1.div_const (meshStep1D M)

theorem deriv_xi1D (M : ℕ) (i : Fin M) (z : ℝ) :
    deriv (xi1D M i) z = 2 / meshStep1D M :=
  (hasDerivAt_xi1D M i z).deriv

@[fun_prop] theorem continuous_xi1D (M : ℕ) (i : Fin M) : Continuous (xi1D M i) := by
  rw [xi1D_def]; fun_prop

theorem integral_one_cell1D (M : ℕ) (i : Fin M) :
    ∫ _z in cellLeft1D M i..cellRight1D M i, (1 : ℝ) = meshStep1D M := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, cellRight1D_sub_cellLeft1D]

theorem integral_xi1D_cell1D {M : ℕ} (hM : 0 < M) (i : Fin M) :
    ∫ z in cellLeft1D M i..cellRight1D M i, xi1D M i z = 0 := by
  have hh : meshStep1D M ≠ 0 := (meshStep1D_pos hM).ne'
  have hF : ∀ z ∈ Set.uIcc (cellLeft1D M i) (cellRight1D M i),
      HasDerivAt (fun t ↦ (meshStep1D M / 4) * xi1D M i t ^ 2) (xi1D M i z) z := fun z _ ↦ by
    convert ((hasDerivAt_xi1D M i z).pow 2).const_mul (meshStep1D M / 4) using 1
    field_simp [hh]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_xi1D M i).intervalIntegrable _ _), xi1D_cellRight hM, xi1D_cellLeft hM]; ring

theorem integral_xi1D_sq_cell1D {M : ℕ} (hM : 0 < M) (i : Fin M) :
    ∫ z in cellLeft1D M i..cellRight1D M i, xi1D M i z ^ 2 = meshStep1D M / 3 := by
  have hh : meshStep1D M ≠ 0 := (meshStep1D_pos hM).ne'
  have hG : ∀ z ∈ Set.uIcc (cellLeft1D M i) (cellRight1D M i),
      HasDerivAt (fun t ↦ (meshStep1D M / 6) * xi1D M i t ^ 3) (xi1D M i z ^ 2) z :=
    fun z _ ↦ by
      convert ((hasDerivAt_xi1D M i z).pow 3).const_mul (meshStep1D M / 6) using 1
      field_simp [hh]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (((continuous_xi1D M i).pow 2).intervalIntegrable _ _),
    xi1D_cellRight hM, xi1D_cellLeft hM]; ring

/-- Discrete 1D hybrid $\mathbb{P}_1 \times \mathbb{P}_0^N$ state with cell averages
$\overline{\mathbf{u}}_i \in \mathbb{R}^{N+1}$ and $\ell = 0$ linear slopes $\widetilde{u}_{0,i}$.
-/
@[ext]
structure Hybrid1DState (M N : ℕ) where
  /-- Cell average moments $\overline{\mathbf{u}}_i \in \mathbb{R}^{N+1}$ on cell $i$. -/
  uBar : Fin M → Fin (N + 1) → ℝ
  /-- Linear slope $\widetilde{u}_{0,i}$ of the $\ell = 0$ moment on cell $i$. -/
  uTilde0 : Fin M → ℝ

instance instZeroHybrid1DState {M N : ℕ} : Zero (Hybrid1DState M N) := ⟨⟨0, 0⟩⟩
@[simp] lemma uBar_zero {M N : ℕ} : (0 : Hybrid1DState M N).uBar = 0 := by rfl
@[simp] lemma uTilde0_zero {M N : ℕ} : (0 : Hybrid1DState M N).uTilde0 = 0 := by rfl

/-- Cellwise polynomial representation `\eqref{eq:u0_linear}` on cell $I_i$: $\mathbb{P}_1$ in
$\ell = 0$ and $\mathbb{P}_0$ in $\ell \ge 1$. -/
def evalCell1D {M N : ℕ} (u : Hybrid1DState M N) (i : Fin M) (z : ℝ)
    (ℓ : Fin (N + 1)) : ℝ :=
  u.uBar i ℓ + if ℓ.1 = 0 then u.uTilde0 i * xi1D M i z else 0

lemma evalCell1D_def {M N : ℕ} (u : Hybrid1DState M N) (i : Fin M) (z : ℝ) (ℓ : Fin (N + 1)) :
    evalCell1D u i z ℓ =
      u.uBar i ℓ + if ℓ.1 = 0 then u.uTilde0 i * xi1D M i z else 0 := by rfl

@[simp] theorem evalCell1D_apply {M N : ℕ} (u : Hybrid1DState M N) (i : Fin M) (z : ℝ)
    (ℓ : Fin (N + 1)) :
    evalCell1D u i z ℓ =
      u.uBar i ℓ + if ℓ.1 = 0 then u.uTilde0 i * xi1D M i z else 0 := by rfl

theorem cellAvg_evalCell1D {M N : ℕ} (hM : 0 < M) (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) :
    (meshStep1D M)⁻¹ * ∫ z in cellLeft1D M i..cellRight1D M i, evalCell1D u i z ℓ =
      u.uBar i ℓ := by
  have hh : meshStep1D M ≠ 0 := (meshStep1D_pos hM).ne'
  by_cases h0 : ℓ.1 = 0
  · have h1 : IntervalIntegrable (fun _z : ℝ ↦ u.uBar i ℓ) volume
        (cellLeft1D M i) (cellRight1D M i) := continuous_const.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun z : ℝ ↦ u.uTilde0 i * xi1D M i z) volume
        (cellLeft1D M i) (cellRight1D M i) :=
      (continuous_const.mul (continuous_xi1D M i)).intervalIntegrable _ _
    simp only [evalCell1D_def, h0, ↓reduceIte]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_xi1D_cell1D hM,
      cellRight1D_sub_cellLeft1D, smul_eq_mul]
    field_simp [hh]; ring
  · simp only [evalCell1D_def, h0, ↓reduceIte, add_zero, intervalIntegral.integral_const,
      cellRight1D_sub_cellLeft1D, smul_eq_mul]
    field_simp [hh]

theorem cellSlope_evalCell1D_zero {M N : ℕ} (hM : 0 < M) (u : Hybrid1DState M N) (i : Fin M) :
    (3 / meshStep1D M) * ∫ z in cellLeft1D M i..cellRight1D M i, xi1D M i z * evalCell1D u i z 0 =
      u.uTilde0 i := by
  have hh : meshStep1D M ≠ 0 := (meshStep1D_pos hM).ne'
  have hfun : (fun z : ℝ ↦ xi1D M i z * evalCell1D u i z 0) =
      fun z : ℝ ↦ u.uBar i 0 * xi1D M i z + u.uTilde0 i * xi1D M i z ^ 2 := by
    ext z; rw [evalCell1D_apply]; simp; ring
  have h1 : IntervalIntegrable (fun z : ℝ ↦ u.uBar i 0 * xi1D M i z) volume
      (cellLeft1D M i) (cellRight1D M i) :=
    (continuous_const.mul (continuous_xi1D M i)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun z : ℝ ↦ u.uTilde0 i * xi1D M i z ^ 2) volume
      (cellLeft1D M i) (cellRight1D M i) :=
    (continuous_const.mul ((continuous_xi1D M i).pow 2)).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_xi1D_cell1D hM, integral_xi1D_sq_cell1D hM]
  field_simp [hh]; ring

/-- Cell average $\frac{1}{h} \int_{I_i} g(z)\,\mathrm{d}z$ of a periodic function on $[0, 1)$. -/
def cellAvg1D (M : ℕ) (g : UnitAddCircle → ℝ) (i : Fin M) : ℝ :=
  (meshStep1D M)⁻¹ * ∫ z in cellLeft1D M i..cellRight1D M i, g (z : UnitAddCircle)

lemma cellAvg1D_def (M : ℕ) (g : UnitAddCircle → ℝ) (i : Fin M) :
    cellAvg1D M g i =
      (meshStep1D M)⁻¹ * ∫ z in cellLeft1D M i..cellRight1D M i, g (z : UnitAddCircle) := by rfl

/-- Cell slope moment $\frac{3}{h} \int_{I_i} \xi_i(z) g(z)\,\mathrm{d}z$ on $[0, 1)$. -/
def cellSlope1D (M : ℕ) (g : UnitAddCircle → ℝ) (i : Fin M) : ℝ :=
  (3 / meshStep1D M) *
    ∫ z in cellLeft1D M i..cellRight1D M i, xi1D M i z * g (z : UnitAddCircle)

lemma cellSlope1D_def (M : ℕ) (g : UnitAddCircle → ℝ) (i : Fin M) :
    cellSlope1D M g i = (3 / meshStep1D M) *
      ∫ z in cellLeft1D M i..cellRight1D M i, xi1D M i z * g (z : UnitAddCircle) := by rfl

theorem hasDerivAt_comp_addCircle {v : UnitAddCircle → ℝ}
    (hv : ∀ z : UnitAddCircle, DifferentiableAt ℝ (fun t : ℝ ↦ v (z + (t : UnitAddCircle))) 0)
    (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ v (s : UnitAddCircle)) (circleDeriv v (x : UnitAddCircle)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ v ((x : UnitAddCircle) + (t : UnitAddCircle)))
      (circleDeriv v (x : UnitAddCircle)) (x - x) := by
    rw [sub_self, circleDeriv_def]; exact (hv (x : UnitAddCircle)).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ s - x) 1 x := by simpa using (hasDerivAt_id x).sub_const x
  have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - x) x hd hlin
  convert hcomp using 1
  · ext s; simp only [Function.comp_def]; congr 1; rw [← QuotientAddGroup.mk_add]; congr 1; ring
  · ring

/-- Exact cell-average integral projection of `\eqref{added3}` (`IsSteady1DPNSolution`) over
$I_i$, deriving `\eqref{eq:conservation_law_slab}` (`asymp.tex:463-473`). -/
theorem integral_isSteady1DPNSolution_cellAvg {M N : ℕ} (i : Fin M) {ε σ_t σ_a : ℝ}
    {f u : UnitAddCircle → Fin (N + 1) → ℝ}
    (hsol : IsSteady1DPNSolution N ε (fun _ ↦ σ_t) (fun _ ↦ σ_a) f u)
    (hdu_int : ∀ ℓ, IntervalIntegrable
      (fun z : ℝ ↦ circleDeriv (fun z' ↦ u z' ℓ) (z : UnitAddCircle)) volume
      (cellLeft1D M i) (cellRight1D M i))
    (hu_cont : ∀ ℓ, Continuous (fun z : ℝ ↦ u (z : UnitAddCircle) ℓ)) :
    (1 / meshStep1D M) •
        ((slabFluxMatB N).mulVec (u (cellRight1D M i : UnitAddCircle)) -
          (slabFluxMatB N).mulVec (u (cellLeft1D M i : UnitAddCircle))) +
      (ε * σ_a) • (fun ℓ ↦ cellAvg1D M (fun z ↦ u z ℓ) i) +
      (σ_t / ε - ε * σ_a) • (slabMatR N).mulVec (fun ℓ ↦ cellAvg1D M (fun z ↦ u z ℓ) i) =
    ε • (fun ℓ ↦ cellAvg1D M (fun z ↦ f z ℓ) i) := by
  rw [isSteady1DPNSolution_iff] at hsol; obtain ⟨hdiff, hpde⟩ := hsol
  have hu_int (ℓ : Fin (N + 1)) : IntervalIntegrable (fun z : ℝ ↦ u (z : UnitAddCircle) ℓ)
      volume (cellLeft1D M i) (cellRight1D M i) := (hu_cont ℓ).intervalIntegrable _ _
  ext ℓ
  have hpoint (z : ℝ) :
      ((slabFluxMatB N).mulVec (fun k ↦ circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle)) ℓ +
        (ε * σ_a) * u (z : UnitAddCircle) ℓ +
        (σ_t / ε - ε * σ_a) * ((slabMatR N).mulVec (u (z : UnitAddCircle)) ℓ)) =
      ε * f (z : UnitAddCircle) ℓ := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hpde (z : UnitAddCircle)) ℓ
  have hint_lhs : IntervalIntegrable
      (fun z : ℝ ↦ ∑ k : Fin (N + 1),
        slabFluxMatB N ℓ k * circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle))
      volume (cellLeft1D M i) (cellRight1D M i) := by
    convert IntervalIntegrable.sum Finset.univ
      (fun k _ ↦ (hdu_int k).const_mul (slabFluxMatB N ℓ k)) using 1
    ext z; simp [Finset.sum_apply]
  have hint_ua := (hu_int ℓ).const_mul (ε * σ_a)
  have hint_R0 : IntervalIntegrable
      (fun z : ℝ ↦ ∑ k : Fin (N + 1), slabMatR N ℓ k * u (z : UnitAddCircle) k)
      volume (cellLeft1D M i) (cellRight1D M i) := by
    convert IntervalIntegrable.sum Finset.univ
      (fun k _ ↦ (hu_int k).const_mul (slabMatR N ℓ k)) using 1
    ext z; simp [Finset.sum_apply]
  have hint_R := hint_R0.const_mul (σ_t / ε - ε * σ_a)
  have hI := intervalIntegral.integral_congr (a := cellLeft1D M i) (b := cellRight1D M i)
    (μ := volume) fun z _ ↦ hpoint z
  simp only [Matrix.mulVec, dotProduct] at hI
  rw [intervalIntegral.integral_add (hint_lhs.add hint_ua) hint_R,
    intervalIntegral.integral_add hint_lhs hint_ua,
    intervalIntegral.integral_finsetSum (fun k _ ↦ (hdu_int k).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ ↦ (hu_int k).const_mul _),
    intervalIntegral.integral_const_mul] at hI
  have hftc (k : Fin (N + 1)) :
      ∫ z in cellLeft1D M i..cellRight1D M i,
        slabFluxMatB N ℓ k * circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle) =
      slabFluxMatB N ℓ k * (u (cellRight1D M i : UnitAddCircle) k -
        u (cellLeft1D M i : UnitAddCircle) k) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hasDerivAt_comp_addCircle (fun z' ↦ hdiff z' k) z) (hdu_int k)]
  simp_rw [hftc, intervalIntegral.integral_const_mul] at hI
  have hlhs :
      (((1 / meshStep1D M) •
          ((slabFluxMatB N).mulVec (u (cellRight1D M i : UnitAddCircle)) -
            (slabFluxMatB N).mulVec (u (cellLeft1D M i : UnitAddCircle))) +
        (ε * σ_a) • (fun ℓ ↦ cellAvg1D M (fun z ↦ u z ℓ) i) +
        (σ_t / ε - ε * σ_a) • (slabMatR N).mulVec (fun ℓ ↦ cellAvg1D M (fun z ↦ u z ℓ) i)) ℓ) =
      (meshStep1D M)⁻¹ *
        ((∑ k : Fin (N + 1), slabFluxMatB N ℓ k *
            (u (cellRight1D M i : UnitAddCircle) k - u (cellLeft1D M i : UnitAddCircle) k) +
          ε * σ_a * ∫ z in cellLeft1D M i..cellRight1D M i, u (z : UnitAddCircle) ℓ) +
          (σ_t / ε - ε * σ_a) * ∑ k : Fin (N + 1), slabMatR N ℓ k *
            ∫ z in cellLeft1D M i..cellRight1D M i, u (z : UnitAddCircle) k) := by
    have hsplit : (∑ k : Fin (N + 1), slabFluxMatB N ℓ k *
        (u (cellRight1D M i : UnitAddCircle) k - u (cellLeft1D M i : UnitAddCircle) k)) =
        (∑ k : Fin (N + 1), slabFluxMatB N ℓ k * u (cellRight1D M i : UnitAddCircle) k) -
        (∑ k : Fin (N + 1), slabFluxMatB N ℓ k * u (cellLeft1D M i : UnitAddCircle) k) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hR_pull : (∑ k : Fin (N + 1), slabMatR N ℓ k *
        ((meshStep1D M)⁻¹ * ∫ z in cellLeft1D M i..cellRight1D M i, u (z : UnitAddCircle) k)) =
        (meshStep1D M)⁻¹ * ∑ k : Fin (N + 1), slabMatR N ℓ k *
          ∫ z in cellLeft1D M i..cellRight1D M i, u (z : UnitAddCircle) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      cellAvg1D_def, one_div]
    rw [hsplit, hR_pull]; ring
  rw [hlhs, hI]
  simp only [Pi.smul_apply, smul_eq_mul, cellAvg1D_def]; ring

/-- Exact $\xi_i$-moment integral projection (`3 h⁻¹ ∫_{I_i} \xi_i ·`) of the $\ell = 0$ component
of `\eqref{added3}`, deriving the $\widetilde{u}_{0,i}$ equation (`asymp.tex:479-499`). -/
theorem integral_isSteady1DPNSolution_xi1D_zero {M N : ℕ} (hM : 0 < M) (i : Fin M)
    {ε σ_t σ_a : ℝ} {f u : UnitAddCircle → Fin (N + 1) → ℝ}
    (hsol : IsSteady1DPNSolution N ε (fun _ ↦ σ_t) (fun _ ↦ σ_a) f u)
    (hdu_int : ∀ ℓ, IntervalIntegrable
      (fun z : ℝ ↦ circleDeriv (fun z' ↦ u z' ℓ) (z : UnitAddCircle)) volume
      (cellLeft1D M i) (cellRight1D M i))
    (hu_cont : ∀ ℓ, Continuous (fun z : ℝ ↦ u (z : UnitAddCircle) ℓ)) :
    (3 / meshStep1D M) *
        (((slabFluxMatB N).mulVec (u (cellRight1D M i : UnitAddCircle))) 0 +
          ((slabFluxMatB N).mulVec (u (cellLeft1D M i : UnitAddCircle))) 0) -
      (6 / meshStep1D M) *
        ((slabFluxMatB N).mulVec (fun ℓ ↦ cellAvg1D M (fun z ↦ u z ℓ) i)) 0 +
      ε * σ_a * cellSlope1D M (fun z ↦ u z 0) i =
    ε * cellSlope1D M (fun z ↦ f z 0) i := by
  rw [isSteady1DPNSolution_iff] at hsol; obtain ⟨hdiff, hpde⟩ := hsol
  have hpoint (z : ℝ) :
      (∑ k : Fin (N + 1), slabFluxMatB N 0 k *
          (xi1D M i z * circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle))) +
        (ε * σ_a) * (xi1D M i z * u (z : UnitAddCircle) 0) =
      ε * (xi1D M i z * f (z : UnitAddCircle) 0) := by
    have hp := congrFun (hpde (z : UnitAddCircle)) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      slabMatR_apply, Fin.val_zero, ↓reduceIte, ite_self, zero_mul, Finset.sum_const_zero,
      mul_zero, add_zero] at hp
    have hsum : (∑ k : Fin (N + 1), slabFluxMatB N 0 k *
        (xi1D M i z * circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle))) =
        xi1D M i z * ∑ k : Fin (N + 1),
          slabFluxMatB N 0 k * circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; linear_combination xi1D M i z * hp
  have hibp_int (k : Fin (N + 1)) : IntervalIntegrable
      (fun z : ℝ ↦ xi1D M i z * circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle)) volume
      (cellLeft1D M i) (cellRight1D M i) := by
    simpa only [mul_comm] using (hdu_int k).mul_continuousOn (continuous_xi1D M i).continuousOn
  have hua_int : IntervalIntegrable (fun z : ℝ ↦ xi1D M i z * u (z : UnitAddCircle) 0) volume
      (cellLeft1D M i) (cellRight1D M i) :=
    ((continuous_xi1D M i).mul (hu_cont 0)).intervalIntegrable _ _
  have hI := intervalIntegral.integral_congr (a := cellLeft1D M i) (b := cellRight1D M i)
    (μ := volume) fun z _ ↦ hpoint z
  have hsum_int : IntervalIntegrable
      (fun z : ℝ ↦ ∑ k : Fin (N + 1),
        slabFluxMatB N 0 k * (xi1D M i z * circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle)))
      volume (cellLeft1D M i) (cellRight1D M i) := by
    convert IntervalIntegrable.sum Finset.univ
      (fun k _ ↦ (hibp_int k).const_mul (slabFluxMatB N 0 k)) using 1
    ext z; simp [Finset.sum_apply]
  rw [intervalIntegral.integral_add hsum_int (hua_int.const_mul _),
    intervalIntegral.integral_finsetSum (fun k _ ↦ (hibp_int k).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  have hibp (k : Fin (N + 1)) :
      ∫ z in cellLeft1D M i..cellRight1D M i,
        slabFluxMatB N 0 k * (xi1D M i z * circleDeriv (fun z' ↦ u z' k) (z : UnitAddCircle)) =
      slabFluxMatB N 0 k * ((u (cellRight1D M i : UnitAddCircle) k +
        u (cellLeft1D M i : UnitAddCircle) k) - 2 * cellAvg1D M (fun z ↦ u z k) i) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun z _ ↦ hasDerivAt_xi1D M i z)
      (fun z _ ↦ hasDerivAt_comp_addCircle (fun z' ↦ hdiff z' k) z)
      (continuous_const.intervalIntegrable _ _) (hdu_int k),
      xi1D_cellRight hM, xi1D_cellLeft hM, intervalIntegral.integral_const_mul, cellAvg1D_def]
    have hh : meshStep1D M ≠ 0 := (meshStep1D_pos hM).ne'
    congr 1; field_simp [hh]; ring
  simp_rw [hibp] at hI
  have hlhs :
      (3 / meshStep1D M) *
          (((slabFluxMatB N).mulVec (u (cellRight1D M i : UnitAddCircle))) 0 +
            ((slabFluxMatB N).mulVec (u (cellLeft1D M i : UnitAddCircle))) 0) -
        (6 / meshStep1D M) *
          ((slabFluxMatB N).mulVec (fun ℓ ↦ cellAvg1D M (fun z ↦ u z ℓ) i)) 0 +
        ε * σ_a * cellSlope1D M (fun z ↦ u z 0) i =
      (3 / meshStep1D M) *
        (∑ k : Fin (N + 1), slabFluxMatB N 0 k * ((u (cellRight1D M i : UnitAddCircle) k +
            u (cellLeft1D M i : UnitAddCircle) k) - 2 * cellAvg1D M (fun z ↦ u z k) i) +
          ε * σ_a * ∫ z in cellLeft1D M i..cellRight1D M i,
            xi1D M i z * u (z : UnitAddCircle) 0) := by
    have hsplit : (∑ k : Fin (N + 1), slabFluxMatB N 0 k * ((u (cellRight1D M i : UnitAddCircle) k +
          u (cellLeft1D M i : UnitAddCircle) k) - 2 * cellAvg1D M (fun z ↦ u z k) i)) =
        (∑ k : Fin (N + 1), slabFluxMatB N 0 k * u (cellRight1D M i : UnitAddCircle) k) +
        (∑ k : Fin (N + 1), slabFluxMatB N 0 k * u (cellLeft1D M i : UnitAddCircle) k) -
        2 * (∑ k : Fin (N + 1), slabFluxMatB N 0 k * cellAvg1D M (fun z ↦ u z k) i) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    simp only [Matrix.mulVec, dotProduct, cellSlope1D_def]
    rw [hsplit]; ring
  rw [hlhs, hI]
  simp only [cellSlope1D_def]; ring

end OneDMeshAndProjections

/-! ### Section 2: 1D Fromm Reconstruction `\eqref{eq:fromm_1d}` and Matrix $|\mathbf{B}|$ -/

section Fromm1DAndAbsB

/-- Left interface value $a^-_{i+1/2} = a_i + \frac{a_{i+1} - a_{i-1}}{4}$ (`asymp.tex:508`). -/
def frommMinus1D {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) : ℝ :=
  a i + (a (i + 1) - a (i - 1)) / 4

/-- Right interface value $a^+_{i+1/2} = a_{i+1} - \frac{a_{i+2} - a_i}{4}$ (`asymp.tex:509`). -/
def frommPlus1D {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) : ℝ :=
  a (i + 1) - (a (i + 2) - a i) / 4

/-- Fromm interface average $\avg{a}_{i+1/2}$ (`asymp.tex:514`). -/
def frommAvg1D {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) : ℝ :=
  (frommPlus1D a i + frommMinus1D a i) / 2

/-- Fromm right-face jump $[\![a]\!]_{i+1/2}$ (`asymp.tex:517`). -/
def frommJumpRight1D {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) : ℝ :=
  frommPlus1D a i - frommMinus1D a i

/-- Fromm left-face jump $[\![a]\!]_{i-1/2}$ (`asymp.tex:520`), oriented outward-minus-inward for
cell $i$. -/
def frommJumpLeft1D {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) : ℝ :=
  frommMinus1D a (i - 1) - frommPlus1D a (i - 1)

lemma frommMinus1D_def {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommMinus1D a i = a i + (a (i + 1) - a (i - 1)) / 4 := by rfl

lemma frommPlus1D_def {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommPlus1D a i = a (i + 1) - (a (i + 2) - a i) / 4 := by rfl

lemma frommAvg1D_def {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommAvg1D a i = (frommPlus1D a i + frommMinus1D a i) / 2 := by rfl

lemma frommJumpRight1D_def {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommJumpRight1D a i = frommPlus1D a i - frommMinus1D a i := by rfl

lemma frommJumpLeft1D_def {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommJumpLeft1D a i = frommMinus1D a (i - 1) - frommPlus1D a (i - 1) := by rfl

/-- Exact 4-point stencil `\eqref{eq:fromm_1d}` (`asymp.tex:514`) for `frommAvg1D`. -/
theorem frommAvg1D_eq {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommAvg1D a i = (-a (i + 2) + 5 * a (i + 1) + 5 * a i - a (i - 1)) / 8 := by
  rw [frommAvg1D_def, frommPlus1D_def, frommMinus1D_def]; ring

/-- Exact 4-point stencil `\eqref{eq:fromm_1d}` (`asymp.tex:517`) for `frommJumpRight1D`. -/
theorem frommJumpRight1D_eq {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommJumpRight1D a i = (-a (i + 2) + 3 * a (i + 1) - 3 * a i + a (i - 1)) / 4 := by
  rw [frommJumpRight1D_def, frommPlus1D_def, frommMinus1D_def]; ring

/-- Interface antisymmetry: cell-$i$ left jump equals minus cell-$(i-1)$ right jump. -/
theorem frommJumpLeft1D_eq_neg_frommJumpRight1D {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommJumpLeft1D a i = -frommJumpRight1D a (i - 1) := by
  rw [frommJumpLeft1D_def, frommJumpRight1D_def]; ring

/-- Exact 4-point stencil `\eqref{eq:fromm_1d}` (`asymp.tex:520`) for `frommJumpLeft1D`. -/
theorem frommJumpLeft1D_eq {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    frommJumpLeft1D a i = (a (i + 1) - 3 * a i + 3 * a (i - 1) - a (i - 2)) / 4 := by
  rw [frommJumpLeft1D_eq_neg_frommJumpRight1D, frommJumpRight1D_eq]
  have htwo : (2 : Fin M) = 1 + 1 := Fin.ext (by
    change (2 : ℕ) % M = ((1 : ℕ) % M + (1 : ℕ) % M) % M; rw [← Nat.add_mod])
  have h1 : (i - 1) + 2 = i + 1 := by rw [htwo]; abel
  have h2 : (i - 1) + 1 = i := by abel
  have h3 : (i - 1) - 1 = i - 2 := by rw [htwo]; abel
  rw [h1, h2, h3]; ring

/-- Interface average compatibility at $z_{i-1/2}$. -/
theorem frommAvg1D_left_eq {M : ℕ} [NeZero M] (a : Fin M → ℝ) (i : Fin M) :
    (frommMinus1D a (i - 1) + frommPlus1D a (i - 1)) / 2 = frommAvg1D a (i - 1) := by
  rw [frommAvg1D_def, add_comm]

/-- Left trace $\mathbf{u}^-_{i+1/2}$ of a 1D hybrid state ($\mathbb{P}_1$ for $\ell = 0$, Fromm
for $\ell > 0$). -/
def hybrid1DTraceMinusRight {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) : ℝ :=
  if ℓ.1 = 0 then u.uBar i 0 + u.uTilde0 i else frommMinus1D (fun k ↦ u.uBar k ℓ) i

/-- Right trace $\mathbf{u}^+_{i+1/2}$ of a 1D hybrid state ($\mathbb{P}_1$ for $\ell = 0$, Fromm
for $\ell > 0$). -/
def hybrid1DTracePlusRight {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) : ℝ :=
  if ℓ.1 = 0 then u.uBar (i + 1) 0 - u.uTilde0 (i + 1) else frommPlus1D (fun k ↦ u.uBar k ℓ) i

/-- Right-face average $\avg{\mathbf{u}^h}_{i+1/2}$ for `Hybrid1DState`. -/
def hybrid1DAvgRight {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) : ℝ :=
  (hybrid1DTracePlusRight u i ℓ + hybrid1DTraceMinusRight u i ℓ) / 2

/-- Right-face jump $[\![\mathbf{u}^h]\!]_{i+1/2}$ for `Hybrid1DState`. -/
def hybrid1DJumpRight {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) : ℝ :=
  hybrid1DTracePlusRight u i ℓ - hybrid1DTraceMinusRight u i ℓ

/-- Left-face average $\avg{\mathbf{u}^h}_{i-1/2} = \avg{\mathbf{u}^h}_{(i-1)+1/2}$. -/
def hybrid1DAvgLeft {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) : ℝ :=
  hybrid1DAvgRight u (i - 1) ℓ

/-- Left-face jump $[\![\mathbf{u}^h]\!]_{i-1/2} = -[\![\mathbf{u}^h]\!]_{(i-1)+1/2}$. -/
def hybrid1DJumpLeft {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) : ℝ :=
  -hybrid1DJumpRight u (i - 1) ℓ

lemma hybrid1DTraceMinusRight_def {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) :
    hybrid1DTraceMinusRight u i ℓ =
      if ℓ.1 = 0 then u.uBar i 0 + u.uTilde0 i else frommMinus1D (fun k ↦ u.uBar k ℓ) i := by
  rfl

lemma hybrid1DTracePlusRight_def {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) :
    hybrid1DTracePlusRight u i ℓ =
      if ℓ.1 = 0 then u.uBar (i + 1) 0 - u.uTilde0 (i + 1)
      else frommPlus1D (fun k ↦ u.uBar k ℓ) i := by rfl

lemma hybrid1DAvgRight_def {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) :
    hybrid1DAvgRight u i ℓ =
      (hybrid1DTracePlusRight u i ℓ + hybrid1DTraceMinusRight u i ℓ) / 2 := by rfl

lemma hybrid1DJumpRight_def {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    (ℓ : Fin (N + 1)) :
    hybrid1DJumpRight u i ℓ =
      hybrid1DTracePlusRight u i ℓ - hybrid1DTraceMinusRight u i ℓ := by rfl

@[simp] theorem hybrid1DAvgLeft_apply {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M) :
    hybrid1DAvgLeft u i = hybrid1DAvgRight u (i - 1) := by rfl

@[simp] theorem hybrid1DJumpLeft_apply {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M) :
    hybrid1DJumpLeft u i = -hybrid1DJumpRight u (i - 1) := by rfl

theorem hybrid1DAvgRight_of_pos {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    {ℓ : Fin (N + 1)} (hℓ : 0 < ℓ.1) :
    hybrid1DAvgRight u i ℓ = frommAvg1D (fun k ↦ u.uBar k ℓ) i := by
  simp [hybrid1DAvgRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def,
    frommAvg1D_def, hℓ.ne']

theorem hybrid1DJumpRight_of_pos {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    {ℓ : Fin (N + 1)} (hℓ : 0 < ℓ.1) :
    hybrid1DJumpRight u i ℓ = frommJumpRight1D (fun k ↦ u.uBar k ℓ) i := by
  simp [hybrid1DJumpRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def,
    frommJumpRight1D_def, hℓ.ne']

theorem hybrid1DJumpLeft_of_pos {M N : ℕ} [NeZero M] (u : Hybrid1DState M N) (i : Fin M)
    {ℓ : Fin (N + 1)} (hℓ : 0 < ℓ.1) :
    hybrid1DJumpLeft u i ℓ = frommJumpLeft1D (fun k ↦ u.uBar k ℓ) i := by
  rw [hybrid1DJumpLeft_apply, Pi.neg_apply, hybrid1DJumpRight_of_pos u (i - 1) hℓ,
    frommJumpLeft1D_eq_neg_frommJumpRight1D]

/-- Spectral matrix absolute value $|A| = U\,\mathrm{diag}(|\lambda_a|)\,U^*$ of a real
symmetric matrix $A$. -/
def symmMatrixAbs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) : Matrix n n ℝ :=
  Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (Matrix.IsHermitian.eigenvectorUnitary hA)
    (Matrix.diagonal fun a ↦ |Matrix.IsHermitian.eigenvalues hA a|)

lemma symmMatrixAbs_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) :
    symmMatrixAbs A hA =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (Matrix.IsHermitian.eigenvectorUnitary hA)
        (Matrix.diagonal fun a ↦ |Matrix.IsHermitian.eigenvalues hA a|) := by rfl

/-- If a real symmetric matrix satisfies $(A^2)^2 = c A^2$ with $c > 0$, then $|A| =
(\sqrt{c})^{-1} A^2$. -/
theorem symmMatrixAbs_eq_inv_sqrt_smul_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 < c)
    (hpow : (A * A) * (A * A) = c • (A * A)) :
    symmMatrixAbs A hA = (Real.sqrt c)⁻¹ • (A * A) := by
  let U := Matrix.IsHermitian.eigenvectorUnitary hA
  let eig := Matrix.IsHermitian.eigenvalues hA
  have hspec : A = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal (RCLike.ofReal ∘ eig)) :=
    Matrix.IsHermitian.spectral_theorem hA
  have hsq : A * A = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun a ↦ eig a ^ 2) := by
    conv_lhs => rw [hspec]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1; ext a; simp [eig, sq, RCLike.ofReal_real_eq_id]
  have hpow_diag : Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun a ↦ eig a ^ 4) =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun a ↦ c * eig a ^ 2) := by
    have hlhs : Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun a ↦ eig a ^ 4) =
        (A * A) * (A * A) := by
      rw [hsq, ← map_mul, Matrix.diagonal_mul_diagonal]; congr 2; ext a; ring
    have hrhs : Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun a ↦ c * eig a ^ 2) =
        c • (A * A) := by
      rw [hsq, ← map_smul]; congr 1; ext i j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hlhs, hrhs, hpow]
  have heig_pow (a) : eig a ^ 4 = c * eig a ^ 2 := by
    simpa [Matrix.diagonal_apply] using congrArg (fun M ↦ M a a)
      ((Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U).injective hpow_diag)
  have hdiag_abs : (Matrix.diagonal fun a ↦ |eig a|) =
      (Real.sqrt c)⁻¹ • (Matrix.diagonal fun a ↦ eig a ^ 2) := by
    ext a b; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rcases mul_eq_zero.mp (show eig a ^ 2 * (eig a ^ 2 - c) = 0 by linarith [heig_pow a]) with
        h0 | hc_eq
      · simp [sq_eq_zero_iff.mp h0]
      · have hsq_c : eig a ^ 2 = c := sub_eq_zero.mp hc_eq
        have hpos_r : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
        rw [← Real.sqrt_sq_eq_abs, hsq_c]
        calc Real.sqrt c = (Real.sqrt c)⁻¹ * (Real.sqrt c * Real.sqrt c) := by
              field_simp [hpos_r.ne']
          _ = (Real.sqrt c)⁻¹ * c := by rw [Real.mul_self_sqrt hc.le]
    · simp
  rw [symmMatrixAbs_def]
  change Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun a ↦ |eig a|) = _
  rw [hdiag_abs, map_smul, ← hsq]

/-- Any eigenvector $A v = \mu v$ of a real symmetric matrix satisfies $|A| v = |\mu| v$. -/
theorem symmMatrixAbs_mulVec_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {v : n → ℝ} {μ : ℝ} (hv : A.mulVec v = μ • v) :
    (symmMatrixAbs A hA).mulVec v = |μ| • v := by
  let U := Matrix.IsHermitian.eigenvectorUnitary hA
  let eig := Matrix.IsHermitian.eigenvalues hA
  let Us : Matrix n n ℝ := star (U : Matrix n n ℝ)
  let y : n → ℝ := Us.mulVec v
  have hspec : A = (U : Matrix n n ℝ) * Matrix.diagonal eig * Us := by
    have h := Matrix.IsHermitian.spectral_theorem hA
    simpa [U, eig, Us, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using h
  have hU_mul : (U : Matrix n n ℝ) * Us = 1 := by simp [Us]
  have hUs_mul : Us * (U : Matrix n n ℝ) = 1 := by simp [Us]
  have hAy : (Matrix.diagonal eig).mulVec y = μ • y := by
    have h1 : (U : Matrix n n ℝ).mulVec ((Matrix.diagonal eig).mulVec y) =
        (U : Matrix n n ℝ).mulVec (μ • y) := by
      calc (U : Matrix n n ℝ).mulVec ((Matrix.diagonal eig).mulVec y)
          = ((U : Matrix n n ℝ) * Matrix.diagonal eig * Us).mulVec v := by
            simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = A.mulVec v := by rw [← hspec]
        _ = μ • v := hv
        _ = ((U : Matrix n n ℝ) * Us).mulVec (μ • v) := by rw [hU_mul, Matrix.one_mulVec]
        _ = (U : Matrix n n ℝ).mulVec (μ • y) := by
            simp only [y, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    have h2 := congrArg (Us.mulVec ·) h1
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUs_mul, Matrix.one_mul,
      Matrix.one_mulVec] using h2
  have hy_abs : (Matrix.diagonal fun a ↦ |eig a|).mulVec y = |μ| • y := by
    ext a
    have ha := congrFun hAy a
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at ha ⊢
    by_cases hya : y a = 0
    · simp [hya]
    · have heig : eig a = μ := mul_right_cancel₀ hya ha
      rw [heig]
  rw [symmMatrixAbs_def]
  change ((U : Matrix n n ℝ) * (Matrix.diagonal fun a ↦ |eig a|) * Us).mulVec v = |μ| • v
  calc ((U : Matrix n n ℝ) * (Matrix.diagonal fun a ↦ |eig a|) * Us).mulVec v
      = (U : Matrix n n ℝ).mulVec ((Matrix.diagonal fun a ↦ |eig a|).mulVec y) := by
        simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (U : Matrix n n ℝ).mulVec (|μ| • y) := by rw [hy_abs]
    _ = |μ| • v := by simp only [y, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU_mul,
        Matrix.one_mulVec]

/-- Any kernel vector $A v = 0$ of a real symmetric matrix satisfies $|A| v = 0$. -/
theorem symmMatrixAbs_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {v : n → ℝ} (hv : A.mulVec v = 0) :
    (symmMatrixAbs A hA).mulVec v = 0 := by
  simpa using symmMatrixAbs_mulVec_eigenvector hA (by simpa using hv : A.mulVec v = (0 : ℝ) • v)

/-- Symmetrizing Legendre weight $W = \mathrm{diag}(\sqrt{2\ell + 1})$ for `slabFluxMatB N`. -/
def slabWeightDiag (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun ℓ ↦ Real.sqrt (2 * (ℓ.1 : ℝ) + 1)

/-- Inverse Legendre weight $W^{-1} = \mathrm{diag}((2\ell + 1)^{-1/2})$. -/
def slabWeightDiagInv (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun ℓ ↦ (Real.sqrt (2 * (ℓ.1 : ℝ) + 1))⁻¹

/-- Symmetrized 1D slab flux matrix $W \mathbf{B} W^{-1}$. -/
def symmSlabFluxMatB (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  slabWeightDiag N * slabFluxMatB N * slabWeightDiagInv N

private lemma slabWeightDiag_mul_inv (N : ℕ) : slabWeightDiag N * slabWeightDiagInv N = 1 := by
  ext i j; simp only [slabWeightDiag, slabWeightDiagInv, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  · rfl

private lemma slabWeightDiagInv_mul_self (N : ℕ) : slabWeightDiagInv N * slabWeightDiag N = 1 := by
  ext i j; simp only [slabWeightDiag, slabWeightDiagInv, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  · rfl

/-- `symmSlabFluxMatB N` is symmetric for every $N$. -/
theorem isSymm_symmSlabFluxMatB (N : ℕ) : (symmSlabFluxMatB N).IsSymm := by
  have hsd (a sx sy x y : ℝ) (hsx : sx ≠ 0) (hsy : sy ≠ 0) (hx : sx * sx = x) (hy : sy * sy = y) :
      sx * (a / x) * sy⁻¹ = sy * (a / y) * sx⁻¹ := by rw [← hx, ← hy]; field_simp [hsx, hsy]
  ext i j
  simp only [Matrix.transpose_apply, symmSlabFluxMatB, slabWeightDiag, slabWeightDiagInv,
    Matrix.diagonal_mul, Matrix.mul_diagonal, slabFluxMatB_apply]
  by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1
  · omega
  · simp only [h1, h2, ↓reduceIte, add_zero, zero_add]; rw [← h1]; push_cast
    exact hsd ((i.1 : ℝ) + 1) _ _ _ _ (Real.sqrt_pos.mpr (by positivity)).ne'
      (Real.sqrt_pos.mpr (by positivity)).ne'
      (Real.mul_self_sqrt (by positivity)) (Real.mul_self_sqrt (by positivity))
  · simp only [h1, h2, ↓reduceIte, add_zero, zero_add]; rw [← h2]; push_cast
    exact (hsd ((j.1 : ℝ) + 1) _ _ _ _ (Real.sqrt_pos.mpr (by positivity)).ne'
      (Real.sqrt_pos.mpr (by positivity)).ne'
      (Real.mul_self_sqrt (by positivity)) (Real.mul_self_sqrt (by positivity))).symm
  · simp [h1, h2]

/-- Weighted spectral absolute value $|\mathbf{B}| = W^{-1} |W \mathbf{B} W^{-1}| W$ for the 1D
slab flux matrix (`asymp.tex:468`). -/
def absSlabFluxMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  slabWeightDiagInv N * symmMatrixAbs (symmSlabFluxMatB N) (isSymm_symmSlabFluxMatB N) *
    slabWeightDiag N

lemma absSlabFluxMat_def (N : ℕ) :
    absSlabFluxMat N =
      slabWeightDiagInv N * symmMatrixAbs (symmSlabFluxMatB N) (isSymm_symmSlabFluxMatB N) *
        slabWeightDiag N := by rfl

/-- In the 1D $P_1$ case, $|\mathbf{B}| = \frac{1}{\sqrt{3}} \mathbf{I}_2$. -/
theorem absSlabFluxMat_one_eq :
    absSlabFluxMat 1 = (Real.sqrt 3)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hB2 : slabFluxMatB 1 * slabFluxMatB 1 = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [Matrix.mul_apply, slabFluxMatB_one_eq]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ]
  have hsq : symmSlabFluxMatB 1 * symmSlabFluxMatB 1 =
      (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hmid : symmSlabFluxMatB 1 * symmSlabFluxMatB 1 =
        slabWeightDiag 1 * (slabFluxMatB 1 * slabFluxMatB 1) * slabWeightDiagInv 1 := by
      simp only [symmSlabFluxMatB, Matrix.mul_assoc]; congr 2
      rw [← Matrix.mul_assoc (slabWeightDiagInv 1), slabWeightDiagInv_mul_self, Matrix.one_mul]
    rw [hmid, hB2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, slabWeightDiag_mul_inv]
  have hpow : (symmSlabFluxMatB 1 * symmSlabFluxMatB 1) *
      (symmSlabFluxMatB 1 * symmSlabFluxMatB 1) =
      (1 / 3 : ℝ) • (symmSlabFluxMatB 1 * symmSlabFluxMatB 1) := by
    rw [hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
  have habs := symmMatrixAbs_eq_inv_sqrt_smul_sq (isSymm_symmSlabFluxMatB 1)
    (by norm_num : (0 : ℝ) < 1 / 3) hpow
  have hc : (Real.sqrt (1 / 3 : ℝ))⁻¹ * (1 / 3 : ℝ) = (Real.sqrt 3)⁻¹ := by
    have h13 : Real.sqrt (1 / 3 : ℝ) = (Real.sqrt 3)⁻¹ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [h13, inv_inv]; field_simp [hs3]; linarith
  rw [absSlabFluxMat_def, habs, hsq, smul_smul, hc, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, slabWeightDiagInv_mul_self]

private def slabEvenKerSeq : ℕ → ℝ
  | 0 => 1
  | m + 1 => -(((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * slabEvenKerSeq m)

/-- Refutation of strict positive definiteness for the 1D dissipation matrix $|\mathbf{B}|$
(`asymp.tex:468`, "where $\mathbf{D} = |\mathbf{B}|$ is a positive definite matrix"): for every
even $N = 2k$, $|\mathbf{B}|$ has a nontrivial kernel vector (`v ≠ 0`, $|\mathbf{B}|\mathbf{v} = 0$,
and $\mathbf{v}^\top |\mathbf{B}| \mathbf{v} = 0$), so $|\mathbf{B}|$ is singular and not positive
definite. -/
theorem not_posDef_absSlabFluxMat_even (k : ℕ) :
    (∃ v : Fin (2 * k + 1) → ℝ, v ≠ 0 ∧
      (absSlabFluxMat (2 * k)).mulVec v = 0 ∧
      dotProduct v ((absSlabFluxMat (2 * k)).mulVec v) = 0) ∧
    ¬ (absSlabFluxMat (2 * k)).PosDef := by
  let v : Fin (2 * k + 1) → ℝ := fun ℓ ↦
    if ℓ.1 % 2 = 0 then slabEvenKerSeq (ℓ.1 / 2) else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    simp only [v, Fin.val_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div, slabEvenKerSeq,
      Pi.zero_apply] at h00
    norm_num at h00
  have hB_ker : (slabFluxMatB (2 * k)).mulVec v = 0 := by
    ext ℓ
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hpar : ℓ.1 % 2 = 0
    · refine Finset.sum_eq_zero fun ℓ' _ ↦ ?_
      rw [slabFluxMatB_apply]
      by_cases h1 : ℓ.1 + 1 = ℓ'.1 <;> by_cases h2 : ℓ'.1 + 1 = ℓ.1
      · omega
      · have hmod : ℓ'.1 % 2 = 1 := by omega
        simp [v, hmod]
      · have hmod : ℓ'.1 % 2 = 1 := by omega
        simp [v, hmod]
      · simp [h1, h2]
    · have hodd : ℓ.1 % 2 = 1 := by omega
      let m : ℕ := ℓ.1 / 2
      have hm_eq : ℓ.1 = 2 * m + 1 := by omega
      have h_prev_lt : ℓ.1 - 1 < 2 * k + 1 := by omega
      have h_next_lt : ℓ.1 + 1 < 2 * k + 1 := by omega
      let jPrev : Fin (2 * k + 1) := ⟨ℓ.1 - 1, h_prev_lt⟩
      let jNext : Fin (2 * k + 1) := ⟨ℓ.1 + 1, h_next_lt⟩
      have hne : jPrev ≠ jNext := fun h ↦ by
        have := congrArg Fin.val h; dsimp [jPrev, jNext] at this; omega
      have hsplit (ℓ' : Fin (2 * k + 1)) :
          slabFluxMatB (2 * k) ℓ ℓ' * v ℓ' =
            (if ℓ' = jPrev then ((ℓ.1 : ℝ) / (2 * (ℓ.1 : ℝ) + 1)) * v jPrev else 0) +
            (if ℓ' = jNext then (((ℓ.1 : ℝ) + 1) / (2 * (ℓ.1 : ℝ) + 1)) * v jNext else 0) := by
        rw [slabFluxMatB_apply]
        by_cases hp : ℓ' = jPrev
        · have hv1 : jPrev.1 + 1 = ℓ.1 := by dsimp [jPrev]; omega
          have hv2 : ℓ.1 + 1 ≠ jPrev.1 := by dsimp [jPrev]; omega
          rw [hp]; simp [hne, hv1, hv2]
        · by_cases hn : ℓ' = jNext
          · have hv1 : ℓ.1 + 1 = jNext.1 := rfl
            have hv2 : jNext.1 + 1 ≠ ℓ.1 := by dsimp [jNext]; omega
            rw [hn]; simp [hne.symm, hv1, hv2]
          · have h1 : ℓ.1 + 1 ≠ ℓ'.1 := fun h ↦ hn (Fin.ext (by simp [jNext, h]))
            have h2 : ℓ'.1 + 1 ≠ ℓ.1 := fun h ↦ hp (Fin.ext (by simp [jPrev]; omega))
            simp [hp, hn, h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
      have hv_prev : v jPrev = slabEvenKerSeq m := by
        have hp_mod : jPrev.1 % 2 = 0 := by dsimp [jPrev]; omega
        have hp_div : jPrev.1 / 2 = m := by dsimp [jPrev]; omega
        simp [v, hp_mod, hp_div]
      have hv_next : v jNext = slabEvenKerSeq (m + 1) := by
        have hn_mod : jNext.1 % 2 = 0 := by dsimp [jNext]; omega
        have hn_div : jNext.1 / 2 = m + 1 := by dsimp [jNext]; omega
        simp [v, hn_mod, hn_div]
      rw [hv_prev, hv_next, hm_eq, slabEvenKerSeq]
      have hden1 : (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hden2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp [hden1, hden2]; ring
  have hsymm_ker :
      (symmSlabFluxMatB (2 * k)).mulVec ((slabWeightDiag (2 * k)).mulVec v) = 0 := by
    rw [Matrix.mulVec_mulVec, symmSlabFluxMatB, Matrix.mul_assoc, slabWeightDiagInv_mul_self,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hB_ker, Matrix.mulVec_zero]
  have habs_ker : (absSlabFluxMat (2 * k)).mulVec v = 0 := by
    rw [absSlabFluxMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      symmMatrixAbs_mulVec_eq_zero (isSymm_symmSlabFluxMatB (2 * k)) hsymm_ker, Matrix.mulVec_zero]
  refine ⟨⟨v, hv_ne, habs_ker, by rw [habs_ker, dotProduct_zero]⟩, fun hpd ↦ ?_⟩
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  rw [habs_ker, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end Fromm1DAndAbsB

/-! ### Section 3: Problem 4.1 (`\eqref{eq:rte_dg_mixed_1d}`), Non-Uniqueness Erratum, and Repair
-/

section Problem4_1

/-- Right numerical flux $\overrightarrow{\mathbf{B}\mathbf{u}}_{i+1/2}$ on cell $i$. -/
def cellRightFlux1D {M N : ℕ} [NeZero M] (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Hybrid1DState M N) (i : Fin M) : Fin (N + 1) → ℝ :=
  (slabFluxMatB N).mulVec (hybrid1DAvgRight u i) - ((1 / 2 : ℝ) • D.mulVec (hybrid1DJumpRight u i))

/-- Left numerical flux $\overrightarrow{\mathbf{B}\mathbf{u}}_{i-1/2}$ on cell $i$. -/
def cellLeftFlux1D {M N : ℕ} [NeZero M] (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Hybrid1DState M N) (i : Fin M) : Fin (N + 1) → ℝ :=
  (slabFluxMatB N).mulVec (hybrid1DAvgLeft u i) + ((1 / 2 : ℝ) • D.mulVec (hybrid1DJumpLeft u i))

lemma cellRightFlux1D_def {M N : ℕ} [NeZero M] (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Hybrid1DState M N) (i : Fin M) :
    cellRightFlux1D D u i = (slabFluxMatB N).mulVec (hybrid1DAvgRight u i) -
      ((1 / 2 : ℝ) • D.mulVec (hybrid1DJumpRight u i)) := by rfl

lemma cellLeftFlux1D_def {M N : ℕ} [NeZero M] (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Hybrid1DState M N) (i : Fin M) :
    cellLeftFlux1D D u i = (slabFluxMatB N).mulVec (hybrid1DAvgLeft u i) +
      ((1 / 2 : ℝ) • D.mulVec (hybrid1DJumpLeft u i)) := by rfl

theorem cellLeftFlux1D_eq_right_pred {M N : ℕ} [NeZero M]
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Hybrid1DState M N) (i : Fin M) :
    cellLeftFlux1D D u i = cellRightFlux1D D u (i - 1) := by
  ext ℓ
  simp only [cellLeftFlux1D_def, cellRightFlux1D_def, hybrid1DAvgLeft_apply,
    hybrid1DJumpLeft_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec_neg, Pi.neg_apply]; ring

/-- Literal summed Problem 4.1 (`asymp.tex:527-540`, `\eqref{eq:rte_dg_mixed_1d}`), summing the
cellwise 1D hybrid equations over all `i : Fin M`. -/
def IsLiteralProblem4_1Solution (M N : ℕ) [NeZero M] (ε σ_t σ_a : ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (fBar : Fin M → Fin (N + 1) → ℝ) (fTilde0 : Fin M → ℝ) (u : Hybrid1DState M N) : Prop :=
  (∑ i : Fin M,
    ((1 / meshStep1D M) • (cellRightFlux1D D u i - cellLeftFlux1D D u i) +
      (ε * σ_a) • u.uBar i + (σ_t / ε - ε * σ_a) • (slabMatR N).mulVec (u.uBar i)) =
    ∑ i : Fin M, ε • fBar i) ∧
  (∑ i : Fin M,
    ((3 / meshStep1D M) * ((cellRightFlux1D D u i) 0 + (cellLeftFlux1D D u i) 0) -
      (6 / meshStep1D M) * ((slabFluxMatB N).mulVec (u.uBar i)) 0 +
      ε * σ_a * u.uTilde0 i +
      (σ_t / ε - ε * σ_a) * ((slabMatR N).mulVec (Pi.single 0 (u.uTilde0 i))) 0) =
    ∑ i : Fin M, ε * fTilde0 i)

lemma isLiteralProblem4_1Solution_iff {M N : ℕ} [NeZero M] {ε σ_t σ_a : ℝ}
    {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {fBar : Fin M → Fin (N + 1) → ℝ} {fTilde0 : Fin M → ℝ} {u : Hybrid1DState M N} :
    IsLiteralProblem4_1Solution M N ε σ_t σ_a D fBar fTilde0 u ↔
      (∑ i : Fin M,
        ((1 / meshStep1D M) • (cellRightFlux1D D u i - cellLeftFlux1D D u i) +
          (ε * σ_a) • u.uBar i + (σ_t / ε - ε * σ_a) • (slabMatR N).mulVec (u.uBar i)) =
        ∑ i : Fin M, ε • fBar i) ∧
      (∑ i : Fin M,
        ((3 / meshStep1D M) * ((cellRightFlux1D D u i) 0 + (cellLeftFlux1D D u i) 0) -
          (6 / meshStep1D M) * ((slabFluxMatB N).mulVec (u.uBar i)) 0 +
          ε * σ_a * u.uTilde0 i +
          (σ_t / ε - ε * σ_a) * ((slabMatR N).mulVec (Pi.single 0 (u.uTilde0 i))) 0) =
        ∑ i : Fin M, ε * fTilde0 i) := Iff.rfl

/-- Erratum witness (`asymp.tex:527-540`): summing the cellwise equations over `i : Fin M` destroys
uniqueness; on `M = 2, N = 1, ε = 1/2, σ_t = 2, σ_a = 1, f = 0`, both `0` and the nonzero
alternating mode-0 state satisfy `IsLiteralProblem4_1Solution`. -/
theorem literalProblem4_1_nonunique :
    let fBar : Fin 2 → Fin 2 → ℝ := 0
    let fTilde0 : Fin 2 → ℝ := 0
    let uAlt : Hybrid1DState 2 1 :=
      { uBar := fun i ℓ ↦ if ℓ.1 = 0 then (if i = 0 then 1 else -1) else 0
        uTilde0 := 0 }
    IsLiteralProblem4_1Solution 2 1 (1 / 2) 2 1 (absSlabFluxMat 1) fBar fTilde0 uAlt ∧
      IsLiteralProblem4_1Solution 2 1 (1 / 2) 2 1 (absSlabFluxMat 1) fBar fTilde0 0 ∧
      uAlt ≠ 0 ∧
      ¬ ∃! u : Hybrid1DState 2 1,
        IsLiteralProblem4_1Solution 2 1 (1 / 2) 2 1 (absSlabFluxMat 1) fBar fTilde0 u := by
  intro fBar fTilde0 uAlt
  have hu_ne : uAlt ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun s : Hybrid1DState 2 1 ↦ s.uBar 0 0) h; simp [uAlt] at h0
  have hflux0 (i : Fin 2) : cellRightFlux1D (absSlabFluxMat 1) 0 i = 0 := by
    have havg : hybrid1DAvgRight (0 : Hybrid1DState 2 1) i = 0 := by
      ext ℓ; simp [hybrid1DAvgRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def,
        frommPlus1D_def, frommMinus1D_def]
    have hjmp : hybrid1DJumpRight (0 : Hybrid1DState 2 1) i = 0 := by
      ext ℓ; simp [hybrid1DJumpRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def,
        frommPlus1D_def, frommMinus1D_def]
    simp [cellRightFlux1D_def, havg, hjmp]
  have hzero : IsLiteralProblem4_1Solution 2 1 (1 / 2) 2 1 (absSlabFluxMat 1) fBar fTilde0 0 := by
    rw [isLiteralProblem4_1Solution_iff]; simp [cellLeftFlux1D_eq_right_pred, hflux0, fBar, fTilde0]
  have halt : IsLiteralProblem4_1Solution 2 1 (1 / 2) 2 1 (absSlabFluxMat 1) fBar fTilde0 uAlt := by
    rw [isLiteralProblem4_1Solution_iff]
    have htele : ∑ i : Fin 2, (cellRightFlux1D (absSlabFluxMat 1) uAlt i -
        cellLeftFlux1D (absSlabFluxMat 1) uAlt i) = 0 := by
      ext ℓ
      simp only [Finset.sum_apply, cellLeftFlux1D_eq_right_pred, Fin.sum_univ_two, Pi.sub_apply,
        Pi.zero_apply, show (0 - 1 : Fin 2) = 1 from rfl, show (1 - 1 : Fin 2) = 0 from rfl]
      ring
    have hflux1 : ∑ i : Fin 2, (1 / meshStep1D 2) •
        (cellRightFlux1D (absSlabFluxMat 1) uAlt i -
          cellLeftFlux1D (absSlabFluxMat 1) uAlt i) = 0 := by
      rw [← Finset.smul_sum, htele, smul_zero]
    have hR0 (i : Fin 2) : (slabMatR 1).mulVec (uAlt.uBar i) = 0 := by
      ext ℓ; fin_cases ℓ <;> simp [Matrix.mulVec, dotProduct, uAlt]
    have huBar_sum : ∑ i : Fin 2, uAlt.uBar i = 0 := by
      rw [Fin.sum_univ_two]; ext ℓ; fin_cases ℓ <;> simp [uAlt]
    have hzero0 (i : Fin 2) : (cellRightFlux1D (absSlabFluxMat 1) uAlt i) 0 +
        (cellLeftFlux1D (absSlabFluxMat 1) uAlt i) 0 = 0 := by
      rw [cellLeftFlux1D_eq_right_pred]
      have havg1 (j : Fin 2) : hybrid1DAvgRight uAlt j 1 = 0 := by
        simp [hybrid1DAvgRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def,
          frommPlus1D_def, frommMinus1D_def, uAlt]
      have hBavg (j : Fin 2) : (slabFluxMatB 1).mulVec (hybrid1DAvgRight uAlt j) 0 = 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, havg1]
      have hJ : hybrid1DJumpRight uAlt i 0 + hybrid1DJumpRight uAlt (i - 1) 0 = 0 := by
        fin_cases i <;> simp [hybrid1DJumpRight_def, hybrid1DTracePlusRight_def,
          hybrid1DTraceMinusRight_def, uAlt]
      simp only [cellRightFlux1D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hBavg i, hBavg (i - 1), absSlabFluxMat_one_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
      linear_combination -(1 / 2 * (Real.sqrt 3)⁻¹) * hJ
    have hBbar (i : Fin 2) : ((slabFluxMatB 1).mulVec (uAlt.uBar i)) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, uAlt]
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_add_distrib, hflux1, zero_add, hR0, smul_zero, Finset.sum_const_zero,
        add_zero, ← Finset.smul_sum, huBar_sum, smul_zero, fBar]; simp
    · simp_rw [Fin.sum_univ_two, hzero0, hBbar]; simp [uAlt, fTilde0]
  refine ⟨halt, hzero, hu_ne, ?_⟩
  rintro ⟨u, _, huniq⟩; exact hu_ne ((huniq uAlt halt).trans (huniq 0 hzero).symm)

/-- Repaired cellwise Problem 4.1 (`asymp.tex:470-499`, `524-543`): the cellwise balance and
slope equations hold for every individual cell `i : Fin M`. -/
def IsRepairedProblem4_1Solution (M N : ℕ) [NeZero M] (ε σ_t σ_a : ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (fBar : Fin M → Fin (N + 1) → ℝ) (fTilde0 : Fin M → ℝ) (u : Hybrid1DState M N) : Prop :=
  ∀ i : Fin M,
    ((1 / meshStep1D M) • (cellRightFlux1D D u i - cellLeftFlux1D D u i) +
      (ε * σ_a) • u.uBar i + (σ_t / ε - ε * σ_a) • (slabMatR N).mulVec (u.uBar i) = ε • fBar i) ∧
    ((3 / meshStep1D M) * ((cellRightFlux1D D u i) 0 + (cellLeftFlux1D D u i) 0) -
      (6 / meshStep1D M) * ((slabFluxMatB N).mulVec (u.uBar i)) 0 +
      ε * σ_a * u.uTilde0 i +
      (σ_t / ε - ε * σ_a) * ((slabMatR N).mulVec (Pi.single 0 (u.uTilde0 i))) 0 = ε * fTilde0 i)

lemma isRepairedProblem4_1Solution_iff {M N : ℕ} [NeZero M] {ε σ_t σ_a : ℝ}
    {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {fBar : Fin M → Fin (N + 1) → ℝ} {fTilde0 : Fin M → ℝ} {u : Hybrid1DState M N} :
    IsRepairedProblem4_1Solution M N ε σ_t σ_a D fBar fTilde0 u ↔
      ∀ i : Fin M,
        ((1 / meshStep1D M) • (cellRightFlux1D D u i - cellLeftFlux1D D u i) +
          (ε * σ_a) • u.uBar i +
          (σ_t / ε - ε * σ_a) • (slabMatR N).mulVec (u.uBar i) = ε • fBar i) ∧
        ((3 / meshStep1D M) * ((cellRightFlux1D D u i) 0 + (cellLeftFlux1D D u i) 0) -
          (6 / meshStep1D M) * ((slabFluxMatB N).mulVec (u.uBar i)) 0 +
          ε * σ_a * u.uTilde0 i +
          (σ_t / ε - ε * σ_a) * ((slabMatR N).mulVec (Pi.single 0 (u.uTilde0 i))) 0 =
            ε * fTilde0 i) := Iff.rfl

/-- Periodic telescopic global conservation for `IsRepairedProblem4_1Solution`. -/
theorem repairedProblem4_1_conservation {M N : ℕ} [NeZero M] {ε σ_t σ_a : ℝ}
    {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {fBar : Fin M → Fin (N + 1) → ℝ} {fTilde0 : Fin M → ℝ} {u : Hybrid1DState M N}
    (hsol : IsRepairedProblem4_1Solution M N ε σ_t σ_a D fBar fTilde0 u) :
    ∑ i : Fin M, ε * σ_a * u.uBar i 0 = ∑ i : Fin M, ε * fBar i 0 := by
  have hcomp (i : Fin M) :
      (1 / meshStep1D M) * ((cellRightFlux1D D u i) 0 - (cellRightFlux1D D u (i - 1)) 0) +
        ε * σ_a * u.uBar i 0 = ε * fBar i 0 := by
    have h0 := congrFun (hsol i).1 0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cellLeftFlux1D_eq_right_pred,
      Matrix.mulVec, dotProduct, slabMatR_apply, Fin.val_zero, ↓reduceIte, ite_self, zero_mul,
      Finset.sum_const_zero, mul_zero, add_zero] at h0
    linarith
  have hsum : ∑ i : Fin M,
      ((1 / meshStep1D M) * ((cellRightFlux1D D u i) 0 - (cellRightFlux1D D u (i - 1)) 0) +
        ε * σ_a * u.uBar i 0) = ∑ i : Fin M, ε * fBar i 0 :=
    Finset.sum_congr rfl fun i _ ↦ hcomp i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hshift : ∑ i : Fin M, (cellRightFlux1D D u (i - 1)) 0 =
      ∑ i : Fin M, (cellRightFlux1D D u i) 0 :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin M)) (fun i ↦ (cellRightFlux1D D u i) 0)
  rw [hshift, sub_self, mul_zero, zero_add] at hsum
  simpa only [Finset.mul_sum] using hsum

private lemma fin2_vec_eq {a b : Fin (1 + 1) → ℝ} : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  rw [funext_iff]; exact Fin.forall_fin_two

private lemma fin11_sum_eq (f : Fin (1 + 1) → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

/-- Concrete non-degenerate unique-solution witness (`N = 1, M = 2, ε = 1/2, σ_t = 2, σ_a = 1`)
for `IsRepairedProblem4_1Solution` with nonzero source and all components non-vanishing. -/
theorem existsUnique_repairedProblem4_1_witness :
    let fBar : Fin 2 → Fin 2 → ℝ := fun i ℓ ↦ if i = 0 ∧ ℓ = 0 then 1 else 0
    let fTilde0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    ∃! u : Hybrid1DState 2 1,
      IsRepairedProblem4_1Solution 2 1 (1 / 2) 2 1 (absSlabFluxMat 1) fBar fTilde0 u ∧ u ≠ 0 := by
  intro fBar fTilde0
  set r3 : ℝ := Real.sqrt 3
  have hr3_pos : 0 < r3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : r3 * r3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr3_inv : r3⁻¹ = r3 / 3 := by
    rw [inv_eq_one_div, div_eq_div_iff hr3_pos.ne' (by norm_num)]; linarith
  have hden1 : (8 + r3 : ℝ) ≠ 0 := by positivity
  have hden2 : (r3 + 27 : ℝ) ≠ 0 := by positivity
  let a0 : ℝ := (4 + r3) / (8 + r3); let a1 : ℝ := 4 / (8 + r3)
  let b0 : ℝ := -1 / (r3 + 27); let s0 : ℝ := (r3 + 3) / (r3 + 27)
  let u0 : Hybrid1DState 2 1 :=
    { uBar := fun i ℓ ↦ if ℓ = 0 then (if i = 0 then a0 else a1) else (if i = 0 then b0 else -b0)
      uTilde0 := fun i ↦ if i = 0 then s0 else -s0 }
  have hstep2 : meshStep1D 2 = 1 / 2 := by rw [meshStep1D_def]; norm_num
  have hflux_eval (u : Hybrid1DState 2 1) (i : Fin 2) :
      cellRightFlux1D (absSlabFluxMat 1) u i 0 =
        (u.uBar i 1 + u.uBar (i + 1) 1) / 2 - (r3 / 3 / 2) *
          (u.uBar (i + 1) 0 - u.uTilde0 (i + 1) - (u.uBar i 0 + u.uTilde0 i)) ∧
      cellRightFlux1D (absSlabFluxMat 1) u i 1 =
        (u.uBar i 0 + u.uTilde0 i + u.uBar (i + 1) 0 - u.uTilde0 (i + 1)) / 6 -
          (r3 / 3 / 2) * (u.uBar (i + 1) 1 - u.uBar i 1) := by
    have hi_sym : i - 1 = i + 1 := by fin_cases i <;> decide
    have havg0 : hybrid1DAvgRight u i 0 =
        (u.uBar i 0 + u.uTilde0 i + u.uBar (i + 1) 0 - u.uTilde0 (i + 1)) / 2 := by
      simp [hybrid1DAvgRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def]; ring
    have havg1 : hybrid1DAvgRight u i 1 = (u.uBar i 1 + u.uBar (i + 1) 1) / 2 := by
      simp [hybrid1DAvgRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def,
        frommPlus1D_def, frommMinus1D_def, hi_sym]; ring
    have hjmp0 : hybrid1DJumpRight u i 0 =
        u.uBar (i + 1) 0 - u.uTilde0 (i + 1) - (u.uBar i 0 + u.uTilde0 i) := by
      simp [hybrid1DJumpRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def]
    have hjmp1 : hybrid1DJumpRight u i 1 = u.uBar (i + 1) 1 - u.uBar i 1 := by
      simp [hybrid1DJumpRight_def, hybrid1DTracePlusRight_def, hybrid1DTraceMinusRight_def,
        frommPlus1D_def, frommMinus1D_def, hi_sym]
    simp only [cellRightFlux1D_def, absSlabFluxMat_one_eq, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
      slabFluxMatB_one_eq, Matrix.cons_val_zero]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, havg0, havg1, hjmp0, hjmp1]
    have hr3_def : Real.sqrt 3 = r3 := rfl
    rw [hr3_def, hr3_inv]; constructor <;> ring
  have hm_eq (u : Hybrid1DState 2 1) :
      IsRepairedProblem4_1Solution 2 1 (1 / 2) 2 1 (absSlabFluxMat 1) fBar fTilde0 u ↔
      (2 * (r3 / 3) * (u.uBar 0 0 - u.uBar 1 0) + (1 / 2) * u.uBar 0 0 = 1 / 2 ∧
       2 * (r3 / 3) * (u.uBar 1 0 - u.uBar 0 0) + (1 / 2) * u.uBar 1 0 = 0 ∧
       (2 / 3 : ℝ) * (u.uTilde0 0 - u.uTilde0 1) + 2 * (r3 / 3) * (u.uBar 0 1 - u.uBar 1 1) +
         4 * u.uBar 0 1 = 0 ∧
       (2 / 3 : ℝ) * (u.uTilde0 1 - u.uTilde0 0) + 2 * (r3 / 3) * (u.uBar 1 1 - u.uBar 0 1) +
         4 * u.uBar 1 1 = 0 ∧
       -6 * u.uBar 0 1 + 6 * u.uBar 1 1 + 2 * r3 * (u.uTilde0 0 + u.uTilde0 1) +
         (1 / 2) * u.uTilde0 0 = 1 / 2 ∧
       -6 * u.uBar 1 1 + 6 * u.uBar 0 1 + 2 * r3 * (u.uTilde0 0 + u.uTilde0 1) +
         (1 / 2) * u.uTilde0 1 = -(1 / 2)) := by
    rw [isRepairedProblem4_1Solution_iff, Fin.forall_fin_two]
    simp only [fin2_vec_eq, cellLeftFlux1D_eq_right_pred, hstep2]
    obtain ⟨hr00, hr01⟩ := hflux_eval u 0; obtain ⟨hr10, hr11⟩ := hflux_eval u 1
    simp only [Fin.reduceAdd, Fin.reduceSub] at hr00 hr01 hr10 hr11 ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr00, hr01, hr10, hr11,
      Matrix.mulVec, dotProduct, slabFluxMatB_one_eq, slabMatR_apply, Fin.val_zero, Fin.val_one,
      fBar, fTilde0]
    simp only [fin11_sum_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    exact ⟨fun ⟨⟨⟨h00, h01⟩, h0s⟩, ⟨⟨h10, h11⟩, h1s⟩⟩ ↦
        ⟨by linarith only [h00], by linarith only [h10], by linarith only [h01],
         by linarith only [h11], by linarith only [h0s], by linarith only [h1s]⟩,
      fun ⟨h00, h01, h10, h11, hs0, hs1⟩ ↦
        ⟨⟨⟨by linarith only [h00], by linarith only [h10]⟩, by linarith only [hs0]⟩,
         ⟨⟨by linarith only [h01], by linarith only [h11]⟩, by linarith only [hs1]⟩⟩⟩
  have hu0_sol :
      IsRepairedProblem4_1Solution 2 1 (1 / 2) 2 1 (absSlabFluxMat 1) fBar fTilde0 u0 := by
    rw [hm_eq]
    have ha_sum : a0 + a1 = 1 := by dsimp [a0, a1]; field_simp [hden1]; ring
    have ha_eq : 2 * (r3 / 3) * (a0 - a1) + (1 / 2) * a0 = 1 / 2 := by
      dsimp [a0, a1]; field_simp [hden1]; linear_combination 4 * hr3_sq
    have hb_eq : (2 / 3 : ℝ) * (2 * s0) + 2 * (r3 / 3) * (2 * b0) + 4 * b0 = 0 := by
      dsimp [b0, s0]; field_simp [hden2]; ring
    have hs_eq : -12 * b0 + (1 / 2 : ℝ) * s0 = 1 / 2 := by
      dsimp [b0, s0]; field_simp [hden2]; ring
    have hu0_vals : u0.uBar 0 0 = a0 ∧ u0.uBar 1 0 = a1 ∧ u0.uBar 0 1 = b0 ∧
        u0.uBar 1 1 = -b0 ∧ u0.uTilde0 0 = s0 ∧ u0.uTilde0 1 = -s0 := by simp [u0]
    rw [hu0_vals.1, hu0_vals.2.1, hu0_vals.2.2.1, hu0_vals.2.2.2.1,
      hu0_vals.2.2.2.2.1, hu0_vals.2.2.2.2.2]
    exact ⟨ha_eq, by linarith only [ha_eq, ha_sum], by linarith only [hb_eq],
      by linarith only [hb_eq], by linarith only [hs_eq], by linarith only [hs_eq]⟩
  have hu0_ne : u0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun s : Hybrid1DState 2 1 ↦ s.uBar 0 0) h
    have hpos : 0 < a0 := by positivity
    simp [u0] at h0; linarith only [h0, hpos]
  refine ⟨u0, ⟨hu0_sol, hu0_ne⟩, fun u ⟨hsol, _⟩ ↦ ?_⟩
  have h1 := (hm_eq u).mp hsol; have h0 := (hm_eq u0).mp hu0_sol
  have da_sum : (u.uBar 0 0 - u0.uBar 0 0) + (u.uBar 1 0 - u0.uBar 1 0) = 0 := by
    linarith only [h1.1, h1.2.1, h0.1, h0.2.1]
  have da0_eq : (4 * (r3 / 3) + 1 / 2) * (u.uBar 0 0 - u0.uBar 0 0) = 0 := by
    linear_combination (h1.1 - h0.1) + (2 * (r3 / 3)) * da_sum
  have ha0 : u.uBar 0 0 = u0.uBar 0 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp da0_eq).resolve_left (by positivity))
  have ha1 : u.uBar 1 0 = u0.uBar 1 0 := by linarith only [da_sum, ha0]
  have db_sum : (u.uBar 0 1 - u0.uBar 0 1) + (u.uBar 1 1 - u0.uBar 1 1) = 0 := by
    linarith only [h1.2.2.1, h1.2.2.2.1, h0.2.2.1, h0.2.2.2.1]
  have ds_sum : (4 * r3 + 1 / 2) * ((u.uTilde0 0 - u0.uTilde0 0) +
      (u.uTilde0 1 - u0.uTilde0 1)) = 0 := by
    linear_combination (h1.2.2.2.2.1 - h0.2.2.2.2.1) + (h1.2.2.2.2.2 - h0.2.2.2.2.2)
  have ds_zero : (u.uTilde0 0 - u0.uTilde0 0) + (u.uTilde0 1 - u0.uTilde0 1) = 0 :=
    (mul_eq_zero.mp ds_sum).resolve_left (by positivity)
  have ds_rel : (u.uTilde0 0 - u0.uTilde0 0) = 24 * (u.uBar 0 1 - u0.uBar 0 1) := by
    linear_combination 2 * ((h1.2.2.2.2.1 - h0.2.2.2.2.1) - (2 * r3) * ds_zero) - 12 * db_sum
  have db0_eq : (36 + 4 * (r3 / 3)) * (u.uBar 0 1 - u0.uBar 0 1) = 0 := by
    linear_combination (h1.2.2.1 - h0.2.2.1) + (2 / 3 : ℝ) * ds_zero +
      (2 * (r3 / 3)) * db_sum - (4 / 3 : ℝ) * ds_rel
  have hb0 : u.uBar 0 1 = u0.uBar 0 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp db0_eq).resolve_left (by positivity))
  have hb1 : u.uBar 1 1 = u0.uBar 1 1 := by linarith only [db_sum, hb0]
  have hs0 : u.uTilde0 0 = u0.uTilde0 0 := by linarith only [ds_rel, hb0]
  have hs1 : u.uTilde0 1 = u0.uTilde0 1 := by linarith only [ds_zero, hs0]
  ext i ℓ
  · fin_cases i <;> fin_cases ℓ <;> assumption
  · fin_cases i <;> assumption

end Problem4_1

end Papers.arxiv_2404_10159
