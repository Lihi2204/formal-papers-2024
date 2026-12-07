module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2403_01847.MechanicalRiemann
public import Papers.arxiv_2403_01847.PhaseTransition

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DGSEM/FV Subcell Projection, Modal Spectrum, Explicit RK4 & Ghost-Fluid (`arxiv-2403.01847`)

Lean 4 formalization of the discontinuous Galerkin spectral element method (DGSEM) on 1D `[0, 1]`
and $d$-dimensional / 3D hexahedral tensor-product elements `[0, 1]^d` (and axis-aligned physical
hexahedra $\Omega^e$), conservative finite-volume (FV) subcell projection on $N_{\mathrm{FV}}^d$
subcells, shifted-Legendre modal energy decomposition, explicit fourth-order Runge–Kutta
integration (classical 4-stage RK4 + 3-register accumulating form, general Williamson `2N`
two-register low-storage RK framework, and the 5-stage 4th-order `2N` Carpenter–Kennedy scheme),
and Ghost-Fluid phase-flip conservation defect from Sections 3.1–3.2 of
Mossier–Jöns–Chiocchetti–Beck–Munz (`arXiv:2403.01847v1`).

## Main declarations

- **1D DGSEM quadrature, Lagrange reconstruction, and conservative FV subcell projection**:
  `dgPolyNodal`, `dgPolyNodal_eval_eq_nodalReconstruct`, `natDegree_dgPolyNodal_le`,
  `dgPolyNodal_eval_node`, `dg_gaussLegendre_exact_up_to`, `fvSubcellAverage`,
  `dg_fv_subcell_conservation`, `dgPolyNodal_fv_subcell_conservation`,
  `integral_shiftedLegendreReal_mul_shiftedLegendreReal_of_ne`, `shiftedLegendreModeSqNorm`,
  `shiftedLegendreModeSqNorm_pos`, `dg_modal_parseval_L2`, `modalEnergyTotal`,
  `modalEnergyTotal_pos`, `modalTruncationEnergy`, `modalTruncationRatio`, and
  `modalTruncationRatio_mem_Icc`.
- **$d$-dimensional & 3D hexahedral tensor-product DGSEM, $N_{\mathrm{FV}}^d$ subcells & modal
  spectrum**:
  `unitCube`, `tensorBox`, `fvSubcellBox`, `dgTensorPolyNodal`, `dgTensorPolyNodal_eval_node`,
  `dgTensorQuadEval`, `dg_tensor_gaussLegendre_exact`, `dgTensorPolyNodal_gaussLegendre_exact`,
  `fvTensorSubcellAverage`, `dg_tensor_fv_subcell_conservation`,
  `dgTensorPolyNodal_fv_subcell_conservation`, `dgHexahedral3D_fv_subcell_conservation`,
  `hexahedralBoxSubcellAverage`, `dg_hexahedralBox_fv_subcell_conservation`,
  `shiftedLegendreTensorModeSqNorm`, `dg_tensor_modal_parseval_L2`, `tensorModalEnergyTotal`,
  `tensorModalTruncationEnergy`, `tensorModalTruncationRatio`, and
  `tensorModalTruncationRatio_mem_Icc`.
- **Classical RK4, Williamson `2N` 5-stage Carpenter–Kennedy RK4 & Ghost-Fluid defect**:
  `rk4Tableau`, `rk4Tableau_isExplicit`, `rk4Tableau_isNodeConsistent`,
  `rk4Tableau_isOrderThree`, `rk4Tableau_orderFour_conditions`, `rk4Step_eq_stageOut`,
  `rk4AccumStep`, `rk4AccumStep_eq_rk4Step`, `twoRegisterRKStep`, `twoRegisterRKTableau`,
  `twoRegisterRKTableau_isExplicit`, `twoRegisterRKTableau_isNodeConsistent`,
  `twoRegisterRKStep_eq_stageOut`, `carpenterKennedy54A`, `carpenterKennedy54B`,
  `carpenterKennedy54Tableau`, `carpenterKennedy54Step`,
  `carpenterKennedy54Step_eq_stageOut`, `carpenterKennedy54Tableau_orderFour_residuals`,
  `ghostFluidCellChangeDefect`, `ghostFluidCellChangeDefect_mass_ne_zero`, and
  `ghostFluidCellChangeDefect_hllpMq_bridge`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`):
- **Section 3.1 (lines 381–400)**: 3D hexahedral DGSEM Lagrange polynomial representation on
  tensor-product Gauss–Legendre nodes, conservative polynomial-to-FV subcell projection on
  $N_{\mathrm{FV}}^d$ subcells ($d = 3$ for 3D hexahedral elements), shifted-Legendre modal
  spectrum indicator, and explicit fourth-order low-storage Runge–Kutta stepping (both the
  5-stage `2N` two-register Carpenter–Kennedy scheme used in FLEXI and the classical 4-stage RK4
  with 3-register accumulating realization).
- **Section 3.2 (lines 401–427)**: Ghost-Fluid interface coupling using interfacial Riemann
  states and phase-flip non-conservation defect $\mathrm{vol} \cdot (\mathbf{Q}^* -
  \mathbf{Q}_{\mathrm{old}})$ upon phase boundary motion.

## Formalization Notes

None for Sections 3.1–3.2.
-/

public section

namespace Papers.arxiv_2403_01847

open scoped Polynomial

/-! ### Section 3.1: DGSEM Quadrature, Conservative FV Subcells & Modal Spectrum -/

section DGSEMAndSubcell

/-- Element-local DG nodal polynomial reconstruction on `[0, 1]` using the `(N + 1)`
Gauss–Legendre interpolation nodes `Quadrature.gaussLegendreUnitNodes N`. -/
@[expose]
noncomputable def dgPolyNodal (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (Quadrature.gaussLegendreUnitNodes N) u

/-- Definitional equality for `dgPolyNodal`. -/
theorem dgPolyNodal_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    dgPolyNodal N u = Lagrange.interpolate Finset.univ (Quadrature.gaussLegendreUnitNodes N) u :=
  rfl

/-- Evaluation of `dgPolyNodal N u` agrees with `Lagrange.nodalReconstruct` on
`Quadrature.gaussLegendreUnitNodes N`. -/
theorem dgPolyNodal_eval_eq_nodalReconstruct (N : ℕ) (u : Fin (N + 1) → ℝ) (x : ℝ) :
    (dgPolyNodal N u).eval x =
      Lagrange.nodalReconstruct (Quadrature.gaussLegendreUnitNodes N) u x := by
  simp only [dgPolyNodal_def, Lagrange.interpolate_apply, Lagrange.nodalReconstruct_apply,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul, mul_comm]

/-- `dgPolyNodal N u` has polynomial degree at most `N`. -/
theorem natDegree_dgPolyNodal_le (N : ℕ) (u : Fin (N + 1) → ℝ) :
    (dgPolyNodal N u).natDegree ≤ N := by
  have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ)
    (r := u) (Quadrature.injective_gaussLegendreUnitNodes N).injOn
  rw [Finset.card_univ, Fintype.card_fin] at hdeg
  rcases eq_or_ne (dgPolyNodal N u) 0 with h0 | hne
  · simp [h0]
  · rw [dgPolyNodal_def] at hne ⊢
    rw [Polynomial.degree_eq_natDegree hne] at hdeg
    exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hdeg)

/-- The Gauss–Legendre nodal DG interpolant reproduces the nodal values `u j` at every
interpolation node `Quadrature.gaussLegendreUnitNodes N j`. -/
theorem dgPolyNodal_eval_node (N : ℕ) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    (dgPolyNodal N u).eval (Quadrature.gaussLegendreUnitNodes N j) = u j := by
  rw [dgPolyNodal_eval_eq_nodalReconstruct,
    Lagrange.nodalReconstruct_node (Quadrature.injective_gaussLegendreUnitNodes N)]

/-- **DG Gauss–Legendre exact quadrature**: the `(N + 1)`-point Gauss–Legendre rule on `[0, 1]`
integrates `dgPolyNodal N u` (and any polynomial product up to degree `2N + 1`) identically. -/
theorem dg_gaussLegendre_exact_up_to (N : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * N + 1) :
    (Quadrature.gaussLegendreUnitRule N).eval (fun t ↦ p.eval t) =
      ∫ t in (0 : ℝ)..1, p.eval t :=
  Quadrature.isExactOfDegree_gaussLegendreUnitRule N p hp

/-- Piecewise-constant Finite Volume (FV) subcell average on the `i`-th uniform subcell
$\left[\frac{i}{N_{\mathrm{FV}}}, \frac{i+1}{N_{\mathrm{FV}}}\right] \subset [0, 1]$ of a
function $f : \mathbb{R} \to \mathbb{R}$ (note: totalized to `0` if `N_FV = 0`; valid for
`0 < N_FV`). -/
@[expose]
noncomputable def fvSubcellAverage (N_FV : ℕ) (f : ℝ → ℝ) (i : Fin N_FV) : ℝ :=
  (N_FV : ℝ) * ∫ x in ((i : ℝ) / N_FV)..(((i : ℝ) + 1) / N_FV), f x

/-- Definitional equality for `fvSubcellAverage`. -/
theorem fvSubcellAverage_def (N_FV : ℕ) (f : ℝ → ℝ) (i : Fin N_FV) :
    fvSubcellAverage N_FV f i =
      (N_FV : ℝ) * ∫ x in ((i : ℝ) / N_FV)..(((i : ℝ) + 1) / N_FV), f x := rfl

private lemma continuous_poly_eval_dg (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (Polynomial.hasDerivAt p x).continuousAt

/-- **Conservative DG-to-FV Subcell Transformation**: for any $N_{\mathrm{FV}} \ge 1$ and any
DG polynomial `p` of degree at most $2N + 1$ (including `dgPolyNodal N u`), the sum of subcell
volumes $\frac{1}{N_{\mathrm{FV}}}$ times the FV subcell averages equals both the exact
integral over `[0, 1]` and the `(N + 1)`-point Gauss–Legendre quadrature evaluation of `p`. -/
theorem dg_fv_subcell_conservation {N N_FV : ℕ} (hFV : 0 < N_FV)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * N + 1) :
    (∑ i : Fin N_FV, (1 / (N_FV : ℝ)) * fvSubcellAverage N_FV (fun x ↦ p.eval x) i) =
      ∫ x in (0 : ℝ)..1, p.eval x ∧
      (∑ i : Fin N_FV, (1 / (N_FV : ℝ)) * fvSubcellAverage N_FV (fun x ↦ p.eval x) i) =
        (Quadrature.gaussLegendreUnitRule N).eval (fun x ↦ p.eval x) := by
  have hFV_ne : (N_FV : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFV.ne'
  have hterm : ∀ i : Fin N_FV,
      (1 / (N_FV : ℝ)) * fvSubcellAverage N_FV (fun x ↦ p.eval x) i =
        ∫ x in ((i : ℝ) / N_FV)..(((i : ℝ) + 1) / N_FV), p.eval x := fun i ↦ by
    rw [fvSubcellAverage_def]
    field_simp [hFV_ne]
  have hsum_range :
      (∑ i : Fin N_FV, ∫ x in ((i : ℝ) / N_FV)..(((i : ℝ) + 1) / N_FV), p.eval x) =
        ∑ k ∈ Finset.range N_FV,
          ∫ x in ((k : ℝ) / N_FV)..(((k : ℝ) + 1) / N_FV), p.eval x := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      ∫ x in ((k : ℝ) / N_FV)..(((k : ℝ) + 1) / N_FV), p.eval x) N_FV]
  have hsplit : ∀ m : ℕ, m ≤ N_FV →
      ∑ k ∈ Finset.range m, ∫ x in ((k : ℝ) / N_FV)..(((k : ℝ) + 1) / N_FV), p.eval x =
        ∫ x in (0 : ℝ)..((m : ℝ) / N_FV), p.eval x := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hint1 : IntervalIntegrable (fun x ↦ p.eval x) MeasureTheory.volume 0 ((k : ℝ) / N_FV) :=
        (continuous_poly_eval_dg p).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun x ↦ p.eval x) MeasureTheory.volume
          ((k : ℝ) / N_FV) (((k : ℝ) + 1) / N_FV) :=
        (continuous_poly_eval_dg p).intervalIntegrable _ _
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      simpa only [Nat.cast_succ] using hadd
  have hfull :
      (∑ i : Fin N_FV, (1 / (N_FV : ℝ)) * fvSubcellAverage N_FV (fun x ↦ p.eval x) i) =
        ∫ x in (0 : ℝ)..1, p.eval x := by
    simp_rw [hterm]
    rw [hsum_range, hsplit N_FV le_rfl, div_self hFV_ne]
  exact ⟨hfull, hfull.trans (dg_gaussLegendre_exact_up_to N hp).symm⟩

/-- Specialization of `dg_fv_subcell_conservation` to the nodal DG polynomial `dgPolyNodal N u`. -/
theorem dgPolyNodal_fv_subcell_conservation {N N_FV : ℕ} (hFV : 0 < N_FV)
    (u : Fin (N + 1) → ℝ) :
    (∑ i : Fin N_FV,
        (1 / (N_FV : ℝ)) * fvSubcellAverage N_FV (fun x ↦ (dgPolyNodal N u).eval x) i) =
      (Quadrature.gaussLegendreUnitRule N).eval (fun x ↦ (dgPolyNodal N u).eval x) :=
  (dg_fv_subcell_conservation hFV ((natDegree_dgPolyNodal_le N u).trans (by omega))).2

/-- Shifted-Legendre `L^2([0, 1])` orthogonality between distinct modes $k \ne m$ using
`Quadrature.shiftedLegendreReal`. -/
theorem integral_shiftedLegendreReal_mul_shiftedLegendreReal_of_ne {k m : ℕ} (hkm : k ≠ m) :
    ∫ x in (0 : ℝ)..1,
      (Quadrature.shiftedLegendreReal k).eval x *
        (Quadrature.shiftedLegendreReal m).eval x = 0 := by
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have hdeg : (Quadrature.shiftedLegendreReal k).natDegree < m := by
      simpa [Quadrature.natDegree_shiftedLegendreReal] using hlt
    simpa only [mul_comm] using Quadrature.integral_shiftedLegendreReal_mul_eq_zero hdeg
  · have hdeg : (Quadrature.shiftedLegendreReal m).natDegree < k := by
      simpa [Quadrature.natDegree_shiftedLegendreReal] using hgt
    exact Quadrature.integral_shiftedLegendreReal_mul_eq_zero hdeg

/-- Shifted-Legendre modal energy norm-squared weight $\|P_k\|_{L^2(0,1)}^2$. -/
@[expose]
noncomputable def shiftedLegendreModeSqNorm (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((Quadrature.shiftedLegendreReal k).eval x) ^ 2

/-- Definitional equality for `shiftedLegendreModeSqNorm`. -/
theorem shiftedLegendreModeSqNorm_def (k : ℕ) :
    shiftedLegendreModeSqNorm k =
      ∫ x in (0 : ℝ)..1, ((Quadrature.shiftedLegendreReal k).eval x) ^ 2 := rfl

/-- Positivity of `shiftedLegendreModeSqNorm k` for every mode `k : ℕ`. -/
theorem shiftedLegendreModeSqNorm_pos (k : ℕ) : 0 < shiftedLegendreModeSqNorm k := by
  rw [shiftedLegendreModeSqNorm_def]
  have hcont : Continuous (fun x : ℝ ↦ ((Quadrature.shiftedLegendreReal k).eval x) ^ 2) :=
    (continuous_poly_eval_dg _).pow 2
  have hnonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (0 : ℝ) ≤ ((Quadrature.shiftedLegendreReal k).eval x) ^ 2 :=
    fun x _ ↦ sq_nonneg _
  have hne : Quadrature.shiftedLegendreReal k ≠ 0 := Quadrature.shiftedLegendreReal_ne_zero k
  have hex : ∃ c ∈ Set.Icc (0 : ℝ) 1,
      (0 : ℝ) < ((Quadrature.shiftedLegendreReal k).eval c) ^ 2 := by
    by_contra hno
    push Not at hno
    have hroots : ∀ x ∈ Set.Icc (0 : ℝ) 1, (Quadrature.shiftedLegendreReal k).eval x = 0 := by
      intro x hx
      have hle := hno x hx
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hinf : Set.Infinite ((Quadrature.shiftedLegendreReal k).roots.toFinset : Set ℝ) := by
      have hsub : Set.Icc (0 : ℝ) 1 ⊆
          ((Quadrature.shiftedLegendreReal k).roots.toFinset : Set ℝ) := by
        intro x hx
        exact Finset.mem_coe.mpr
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots x hx)))
      exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono hsub
    exact hinf (Finset.finite_toSet _)
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const hcont.continuousOn hnonneg hex

/-- **Parseval's $L^2([0, 1])$ Orthogonality Identity for Shifted-Legendre DG Modes**: the total
$L^2([0, 1])$ energy of $u(x) = \sum_{k=0}^N \hat{u}_k P_k(x)$ splits cleanly as the weighted sum
of squared modal energies $\sum_{k=0}^N \hat{u}_k^2 \|P_k\|_{L^2(0,1)}^2$. -/
theorem dg_modal_parseval_L2 (N : ℕ) (uHat : Fin (N + 1) → ℝ) :
    ∫ x in (0 : ℝ)..1,
        (∑ k : Fin (N + 1), uHat k * (Quadrature.shiftedLegendreReal k).eval x) ^ 2 =
      ∑ k : Fin (N + 1), uHat k ^ 2 * shiftedLegendreModeSqNorm k := by
  have hfun : ∀ x : ℝ,
      (∑ k : Fin (N + 1), uHat k * (Quadrature.shiftedLegendreReal k).eval x) ^ 2 =
        ∑ k : Fin (N + 1), ∑ m : Fin (N + 1),
          (uHat k * uHat m) *
            ((Quadrature.shiftedLegendreReal k).eval x *
              (Quadrature.shiftedLegendreReal m).eval x) := fun x ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hterm_cont : ∀ k m : Fin (N + 1), Continuous fun x : ℝ ↦
      (uHat k * uHat m) * ((Quadrature.shiftedLegendreReal k).eval x *
        (Quadrature.shiftedLegendreReal m).eval x) := fun k m ↦
    continuous_const.mul ((continuous_poly_eval_dg _).mul (continuous_poly_eval_dg _))
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ by
    have hc : Continuous fun x : ℝ ↦ ∑ m : Fin (N + 1),
        (uHat k * uHat m) * ((Quadrature.shiftedLegendreReal k).eval x *
          (Quadrature.shiftedLegendreReal m).eval x) := by
      classical
      have hsub : ∀ s : Finset (Fin (N + 1)), Continuous fun x : ℝ ↦ ∑ m ∈ s,
          (uHat k * uHat m) * ((Quadrature.shiftedLegendreReal k).eval x *
            (Quadrature.shiftedLegendreReal m).eval x) := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hterm_cont k a).add ih
      exact hsub Finset.univ
    exact hc.intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun m _ ↦ (hterm_cont k m).intervalIntegrable _ _)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hzero : ∑ m ∈ Finset.univ.erase k,
      ∫ x in (0 : ℝ)..1, (uHat k * uHat m) *
        ((Quadrature.shiftedLegendreReal k).eval x *
          (Quadrature.shiftedLegendreReal m).eval x) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hne : (k : ℕ) ≠ (m : ℕ) := by
      intro heq
      exact (Finset.mem_erase.mp hm).1.symm (Fin.ext heq)
    rw [integral_shiftedLegendreReal_mul_shiftedLegendreReal_of_ne hne, mul_zero]
  rw [hzero, add_zero, intervalIntegral.integral_const_mul, shiftedLegendreModeSqNorm_def]
  simp_rw [← sq]

/-- Total DG modal energy $E_{\mathrm{tot}} = \sum_{k=0}^N \hat{u}_k^2 \|P_k\|_{L^2}^2$. -/
@[expose] noncomputable def modalEnergyTotal (N : ℕ) (uHat : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin (N + 1), uHat k ^ 2 * shiftedLegendreModeSqNorm k

/-- Highest-mode truncation energy $E_N = \hat{u}_N^2 \|P_N\|_{L^2}^2$ used by the
Mavriplis–Mossier spectral smoothness indicator. -/
@[expose] noncomputable def modalTruncationEnergy (N : ℕ) (uHat : Fin (N + 1) → ℝ) : ℝ :=
  uHat (Fin.last N) ^ 2 * shiftedLegendreModeSqNorm N

/-- Spectral modal energy ratio $\mathcal{I} = E_N / E_{\mathrm{tot}}$ (totalized to `0` if
$E_{\mathrm{tot}} = 0$). -/
@[expose] noncomputable def modalTruncationRatio (N : ℕ) (uHat : Fin (N + 1) → ℝ) : ℝ :=
  modalTruncationEnergy N uHat / modalEnergyTotal N uHat

/-- Strict positivity of total DG modal energy `modalEnergyTotal N uHat` whenever `uHat ≠ 0`. -/
theorem modalEnergyTotal_pos {N : ℕ} {uHat : Fin (N + 1) → ℝ} (hu : uHat ≠ 0) :
    0 < modalEnergyTotal N uHat := by
  obtain ⟨k, hk⟩ : ∃ k : Fin (N + 1), uHat k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hterm_nonneg : ∀ m : Fin (N + 1),
      0 ≤ uHat m ^ 2 * shiftedLegendreModeSqNorm m := fun m ↦
    mul_nonneg (sq_nonneg _) (shiftedLegendreModeSqNorm_pos m).le
  have hterm_pos : 0 < uHat k ^ 2 * shiftedLegendreModeSqNorm k :=
    mul_pos (sq_pos_of_ne_zero hk) (shiftedLegendreModeSqNorm_pos k)
  have hle : uHat k ^ 2 * shiftedLegendreModeSqNorm k ≤ modalEnergyTotal N uHat := by
    rw [modalEnergyTotal]
    exact Finset.single_le_sum (fun m _ ↦ hterm_nonneg m) (Finset.mem_univ k)
  exact lt_of_lt_of_le hterm_pos hle

/-- For any nonzero modal coefficient vector `uHat : Fin (N + 1) → ℝ` (`uHat ≠ 0`), the
truncation energy ratio lies in `[0, 1]`. -/
theorem modalTruncationRatio_mem_Icc {N : ℕ} {uHat : Fin (N + 1) → ℝ} (hu : uHat ≠ 0) :
    modalTruncationRatio N uHat ∈ Set.Icc (0 : ℝ) 1 := by
  have hterm_nonneg : ∀ k : Fin (N + 1),
      0 ≤ uHat k ^ 2 * shiftedLegendreModeSqNorm k := fun k ↦
    mul_nonneg (sq_nonneg _) (shiftedLegendreModeSqNorm_pos k).le
  have hnum_nonneg : 0 ≤ modalTruncationEnergy N uHat := by
    rw [modalTruncationEnergy]
    exact mul_nonneg (sq_nonneg _) (shiftedLegendreModeSqNorm_pos N).le
  have htot_pos : 0 < modalEnergyTotal N uHat := modalEnergyTotal_pos hu
  have hnum_le : modalTruncationEnergy N uHat ≤ modalEnergyTotal N uHat := by
    rw [modalTruncationEnergy, modalEnergyTotal]
    have hle := Finset.single_le_sum (f := fun k : Fin (N + 1) ↦
        uHat k ^ 2 * shiftedLegendreModeSqNorm k)
      (fun k _ ↦ hterm_nonneg k) (Finset.mem_univ (Fin.last N))
    simpa [Fin.val_last] using hle
  rw [modalTruncationRatio]
  exact ⟨div_nonneg hnum_nonneg htot_pos.le, (div_le_one htot_pos).mpr hnum_le⟩

end DGSEMAndSubcell

/-! ### Section 3.1: 3D / $d$-D Tensor-Product DGSEM, $N_{\mathrm{FV}}^d$ Subcells & Modal Energy -/

section TensorDGSEMAndSubcell

/-- $d$-dimensional reference hexahedral element $[0, 1]^d \subset \mathbb{R}^d$ (with $d = 3$
for 3D hexahedra $\Omega^e$). -/
@[expose]
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional equality for `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := rfl

/-- Axis-aligned $d$-dimensional hexahedral element $\Omega^e = \prod_{k=0}^{d-1} [a_k, b_k]$. -/
@[expose]
def tensorBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦ Set.Icc (a k) (b k)

/-- Definitional equality for `tensorBox`. -/
theorem tensorBox_def {d : ℕ} (a b : Fin d → ℝ) :
    tensorBox a b = Set.univ.pi (fun k ↦ Set.Icc (a k) (b k)) := rfl

/-- Uniform $h$-refined Finite Volume subcell box
$\prod_{k=0}^{d-1} \left[\frac{i_k}{N_{\mathrm{FV}}}, \frac{i_k + 1}{N_{\mathrm{FV}}}\right]
\subset [0, 1]^d$ for multi-index $i : \mathrm{Fin}\,d \to \mathrm{Fin}\,N_{\mathrm{FV}}$. -/
@[expose]
noncomputable def fvSubcellBox (d N_FV : ℕ) (i : Fin d → Fin N_FV) : Set (Fin d → ℝ) :=
  tensorBox (fun k ↦ (i k : ℝ) / N_FV) (fun k ↦ ((i k : ℝ) + 1) / N_FV)

/-- Definitional equality for `fvSubcellBox`. -/
theorem fvSubcellBox_def (d N_FV : ℕ) (i : Fin d → Fin N_FV) :
    fvSubcellBox d N_FV i =
      Set.univ.pi fun k ↦ Set.Icc ((i k : ℝ) / N_FV) (((i k : ℝ) + 1) / N_FV) := rfl

/-- $d$-dimensional tensor-product DG nodal Lagrange polynomial on $[0, 1]^d$ built from
$(N + 1)^d$ Gauss–Legendre interpolation nodes `Quadrature.gaussLegendreUnitNodes N`:
$$u_h(\mathbf{x}) = \sum_{\mathbf{i} \in \{0,\dots,N\}^d} u_{\mathbf{i}}
\prod_{k=0}^{d-1} \ell_{i_k}(x_k).$$ -/
@[expose]
noncomputable def dgTensorPolyNodal (d N : ℕ)
    (u : (Fin d → Fin (N + 1)) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d → Fin (N + 1),
    u i * ∏ k : Fin d,
      (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i k)).eval (x k)

/-- Definitional equality for `dgTensorPolyNodal`. -/
theorem dgTensorPolyNodal_def (d N : ℕ)
    (u : (Fin d → Fin (N + 1)) → ℝ) (x : Fin d → ℝ) :
    dgTensorPolyNodal d N u x =
      ∑ i : Fin d → Fin (N + 1),
        u i * ∏ k : Fin d,
          (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i k)).eval (x k) :=
  rfl

/-- The tensor-product DG nodal polynomial `dgTensorPolyNodal d N u` reproduces the nodal value
`u j` at every tensor-product Gauss–Legendre node `k ↦ gaussLegendreUnitNodes N (j k)`. -/
theorem dgTensorPolyNodal_eval_node (d N : ℕ) (u : (Fin d → Fin (N + 1)) → ℝ)
    (j : Fin d → Fin (N + 1)) :
    dgTensorPolyNodal d N u (fun k ↦ Quadrature.gaussLegendreUnitNodes N (j k)) = u j := by
  rw [dgTensorPolyNodal_def]
  have hterm : ∀ i : Fin d → Fin (N + 1),
      (u i * ∏ k : Fin d,
          (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i k)).eval
            (Quadrature.gaussLegendreUnitNodes N (j k))) =
        if i = j then u j else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      have hprod : (∏ k : Fin d,
          (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i k)).eval
            (Quadrature.gaussLegendreUnitNodes N (i k))) = 1 := by
        refine Finset.prod_eq_one fun k _ ↦ ?_
        exact Lagrange.eval_basis_self (Quadrature.injective_gaussLegendreUnitNodes N).injOn
          (Finset.mem_univ (i k))
      simp [hprod]
    · have hex : ∃ k : Fin d, i k ≠ j k := by
        by_contra h
        push Not at h
        exact hij (funext h)
      obtain ⟨k, hk⟩ := hex
      have hzero : (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i k)).eval
          (Quadrature.gaussLegendreUnitNodes N (j k)) = 0 :=
        Lagrange.eval_basis_of_ne hk (Finset.mem_univ (j k))
      have hprod : (∏ m : Fin d,
          (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i m)).eval
            (Quadrature.gaussLegendreUnitNodes N (j m))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hzero
      simp [hij, hprod]
  simp_rw [hterm]
  simp

/-- $d$-dimensional tensor-product $(N + 1)^d$-point Gauss–Legendre quadrature evaluation on
$[0, 1]^d$. -/
@[expose]
noncomputable def dgTensorQuadEval (d N : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin d → Fin (N + 1),
    (∏ k : Fin d, (Quadrature.gaussLegendreUnitRule N).weights (i k)) *
      f (fun k ↦ Quadrature.gaussLegendreUnitNodes N (i k))

/-- Definitional equality for `dgTensorQuadEval`. -/
theorem dgTensorQuadEval_def (d N : ℕ) (f : (Fin d → ℝ) → ℝ) :
    dgTensorQuadEval d N f =
      ∑ i : Fin d → Fin (N + 1),
        (∏ k : Fin d, (Quadrature.gaussLegendreUnitRule N).weights (i k)) *
          f (fun k ↦ Quadrature.gaussLegendreUnitNodes N (i k)) := rfl

private lemma integral_tensorBox_prod {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ k, a k ≤ b k)
    (g : Fin d → ℝ → ℝ) :
    ∫ x in tensorBox a b, (∏ k : Fin d, g k (x k)) =
      ∏ k : Fin d, ∫ t in a k..b k, g k t := by
  have hpi : tensorBox a b = Set.Icc a b := Set.pi_univ_Icc a b
  rw [hpi, MeasureTheory.volume_pi,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc]
  have hind : (Set.univ.pi (fun k ↦ Set.Ioc (a k) (b k))).indicator
      (fun x : Fin d → ℝ ↦ ∏ k : Fin d, g k (x k)) =
      fun x : Fin d → ℝ ↦ ∏ k : Fin d, (Set.Ioc (a k) (b k)).indicator (g k) (x k) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi (fun k ↦ Set.Ioc (a k) (b k))
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun k _ ↦ (Set.indicator_of_mem (hx k (Set.mem_univ k)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨k, hk⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)).symm
  rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc), hind]
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (hab k)]

private lemma integrableOn_tensorBox_polyProd {d : ℕ} (a b : Fin d → ℝ)
    (c : ℝ) (p : Fin d → ℝ[X]) :
    MeasureTheory.IntegrableOn
      (fun x : Fin d → ℝ ↦ c * ∏ k : Fin d, (p k).eval (x k)) (tensorBox a b) := by
  have hcont : Continuous (fun x : Fin d → ℝ ↦ c * ∏ k : Fin d, (p k).eval (x k)) := by
    refine continuous_const.mul (continuous_finsetProd Finset.univ fun k _ ↦ ?_)
    exact (continuous_poly_eval_dg (p k)).comp (continuous_apply k)
  have hcomp : IsCompact (tensorBox a b) := by
    rw [tensorBox_def, Set.pi_univ_Icc]
    exact isCompact_Icc
  exact hcont.continuousOn.integrableOn_compact hcomp

/-- **Tensor-product Gauss–Legendre exact quadrature on `[0, 1]^d`**: for any finite linear
combination of coordinatewise polynomials `p α k` of degree at most `2 * N + 1`, the
`(N + 1)^d`-point tensor-product Gauss–Legendre rule `dgTensorQuadEval d N` integrates it
identically over `unitCube d`. -/
theorem dg_tensor_gaussLegendre_exact {ι : Type*} (s : Finset ι) (d N : ℕ)
    (c : ι → ℝ) (p : ι → Fin d → ℝ[X]) (hp : ∀ α ∈ s, ∀ k : Fin d, (p α k).natDegree ≤ 2 * N + 1) :
    dgTensorQuadEval d N (fun x ↦ ∑ α ∈ s, c α * ∏ k : Fin d, (p α k).eval (x k)) =
      ∫ x in unitCube d, ∑ α ∈ s, c α * ∏ k : Fin d, (p α k).eval (x k) := by
  rw [dgTensorQuadEval_def]
  have hlhs :
      (∑ i : Fin d → Fin (N + 1),
          (∏ k : Fin d, (Quadrature.gaussLegendreUnitRule N).weights (i k)) *
            ∑ α ∈ s, c α * ∏ k : Fin d, (p α k).eval (Quadrature.gaussLegendreUnitNodes N (i k))) =
        ∑ α ∈ s, c α * ∏ k : Fin d,
          (Quadrature.gaussLegendreUnitRule N).eval (fun t ↦ (p α k).eval t) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hswap : ∀ i : Fin d → Fin (N + 1),
        (∏ k : Fin d, (Quadrature.gaussLegendreUnitRule N).weights (i k)) *
            (c α * ∏ k : Fin d, (p α k).eval (Quadrature.gaussLegendreUnitNodes N (i k))) =
          c α * ∏ k : Fin d,
            (Quadrature.gaussLegendreUnitRule N).weights (i k) *
              (p α k).eval (Quadrature.gaussLegendreUnitNodes N (i k)) := fun i ↦ by
      rw [mul_left_comm _ (c α), Finset.prod_mul_distrib]
    simp_rw [hswap, ← Finset.mul_sum, Quadrature.UnitRule.eval_apply, smul_eq_mul,
      Quadrature.gaussLegendreUnitRule_nodes]
    rw [Fintype.prod_sum]
  have hrhs :
      ∫ x in unitCube d, (∑ α ∈ s, c α * ∏ k : Fin d, (p α k).eval (x k)) =
        ∑ α ∈ s, c α * ∏ k : Fin d, ∫ t in (0 : ℝ)..1, (p α k).eval t := by
    have hcube : unitCube d = tensorBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl
    rw [hcube, MeasureTheory.integral_finsetSum _
      (fun α _ ↦ integrableOn_tensorBox_polyProd _ _ _ _)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact integral_tensorBox_prod (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun k t ↦ (p α k).eval t)
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact dg_gaussLegendre_exact_up_to N (hp α hα k)

/-- Specialization of `dg_tensor_gaussLegendre_exact` to the nodal tensor-product DG polynomial
`dgTensorPolyNodal d N u` on `[0, 1]^d`. -/
theorem dgTensorPolyNodal_gaussLegendre_exact (d N : ℕ)
    (u : (Fin d → Fin (N + 1)) → ℝ) :
    dgTensorQuadEval d N (dgTensorPolyNodal d N u) =
      ∫ x in unitCube d, dgTensorPolyNodal d N u x := by
  refine dg_tensor_gaussLegendre_exact Finset.univ d N u
    (fun i _ ↦ Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i _)) ?_
  intro i _ k
  have hdeg := Lagrange.degree_basis (s := Finset.univ)
    (Quadrature.injective_gaussLegendreUnitNodes N).injOn (Finset.mem_univ (i k))
  have hnat : (Lagrange.basis Finset.univ
      (Quadrature.gaussLegendreUnitNodes N) (i k)).natDegree ≤ N :=
    Polynomial.natDegree_le_of_degree_le (by rw [hdeg, Finset.card_univ, Fintype.card_fin]; simp)
  omega

/-- $d$-dimensional Finite Volume subcell average on the uniform subcell
`fvSubcellBox d N_FV i` of volume `1 / N_FV ^ d` (valid for `0 < N_FV`). -/
@[expose]
noncomputable def fvTensorSubcellAverage (d N_FV : ℕ) (f : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin N_FV) : ℝ :=
  (N_FV : ℝ) ^ d * ∫ x in fvSubcellBox d N_FV i, f x

/-- Definitional equality for `fvTensorSubcellAverage`. -/
theorem fvTensorSubcellAverage_def (d N_FV : ℕ) (f : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin N_FV) :
    fvTensorSubcellAverage d N_FV f i =
      (N_FV : ℝ) ^ d * ∫ x in fvSubcellBox d N_FV i, f x := rfl

/-- **Conservative $d$-Dimensional DG-to-FV Subcell Transformation**: for any dimension `d`,
subcell resolution `0 < N_FV`, and any finite sum of coordinatewise polynomials of degree at most
`2 * N + 1`, summing the $N_{\mathrm{FV}}^d$ FV subcell averages weighted by subcell volume
`1 / N_FV ^ d` reproduces both the exact integral over `[0, 1]^d` and the `(N + 1)^d`-point
tensor-product Gauss–Legendre quadrature. -/
theorem dg_tensor_fv_subcell_conservation {ι : Type*} (s : Finset ι) {d N N_FV : ℕ}
    (hFV : 0 < N_FV) (c : ι → ℝ) (p : ι → Fin d → ℝ[X])
    (hp : ∀ α ∈ s, ∀ k : Fin d, (p α k).natDegree ≤ 2 * N + 1) :
    let f : (Fin d → ℝ) → ℝ := fun x ↦ ∑ α ∈ s, c α * ∏ k : Fin d, (p α k).eval (x k)
    (∑ i : Fin d → Fin N_FV, (1 / (N_FV : ℝ) ^ d) * fvTensorSubcellAverage d N_FV f i) =
        ∫ x in unitCube d, f x ∧
      (∑ i : Fin d → Fin N_FV, (1 / (N_FV : ℝ) ^ d) * fvTensorSubcellAverage d N_FV f i) =
        dgTensorQuadEval d N f := by
  intro f
  have hFV_ne : (N_FV : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFV.ne'
  have hpow_ne : (N_FV : ℝ) ^ d ≠ 0 := pow_ne_zero d hFV_ne
  have hterm : ∀ i : Fin d → Fin N_FV,
      (1 / (N_FV : ℝ) ^ d) * fvTensorSubcellAverage d N_FV f i =
        ∫ x in fvSubcellBox d N_FV i, f x := fun i ↦ by
    rw [fvTensorSubcellAverage_def]
    field_simp [hpow_ne]
  have hsubcell_sum :
      (∑ i : Fin d → Fin N_FV, ∫ x in fvSubcellBox d N_FV i, f x) =
        ∫ x in unitCube d, f x := by
    have hsplit_i : ∀ i : Fin d → Fin N_FV,
        ∫ x in fvSubcellBox d N_FV i, f x =
          ∑ α ∈ s, c α * ∏ k : Fin d,
            ∫ t in ((i k : ℝ) / N_FV)..(((i k : ℝ) + 1) / N_FV), (p α k).eval t := by
      intro i
      dsimp only [f]
      have hbox : fvSubcellBox d N_FV i =
          tensorBox (fun k ↦ (i k : ℝ) / N_FV) (fun k ↦ ((i k : ℝ) + 1) / N_FV) := rfl
      rw [hbox, MeasureTheory.integral_finsetSum _
        (fun α _ ↦ integrableOn_tensorBox_polyProd _ _ _ _)]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      congr 1
      refine integral_tensorBox_prod _ _ (fun k ↦ ?_) (fun k t ↦ (p α k).eval t)
      have hle : (i k : ℝ) ≤ (i k : ℝ) + 1 := by linarith
      exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg N_FV)
    simp_rw [hsplit_i]
    rw [Finset.sum_comm]
    have hunit :
        ∫ x in unitCube d, f x =
          ∑ α ∈ s, c α * ∏ k : Fin d, ∫ t in (0 : ℝ)..1, (p α k).eval t := by
      dsimp only [f]
      have hcube : unitCube d = tensorBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl
      rw [hcube, MeasureTheory.integral_finsetSum _
        (fun α _ ↦ integrableOn_tensorBox_polyProd _ _ _ _)]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact integral_tensorBox_prod (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (fun k t ↦ (p α k).eval t)
    rw [hunit]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun k (m : Fin N_FV) ↦
      ∫ t in ((m : ℝ) / N_FV)..(((m : ℝ) + 1) / N_FV), (p α k).eval t)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1d := (dg_fv_subcell_conservation hFV (hp α hα k)).1
    have hterm1d : ∀ m : Fin N_FV,
        (1 / (N_FV : ℝ)) * fvSubcellAverage N_FV (fun t ↦ (p α k).eval t) m =
          ∫ t in ((m : ℝ) / N_FV)..(((m : ℝ) + 1) / N_FV), (p α k).eval t := fun m ↦ by
      rw [fvSubcellAverage_def]
      field_simp [hFV_ne]
    simp_rw [hterm1d] at h1d
    exact h1d
  have hfull :
      (∑ i : Fin d → Fin N_FV, (1 / (N_FV : ℝ) ^ d) * fvTensorSubcellAverage d N_FV f i) =
        ∫ x in unitCube d, f x := by
    simp_rw [hterm]
    exact hsubcell_sum
  exact ⟨hfull, hfull.trans (dg_tensor_gaussLegendre_exact s d N c p hp).symm⟩

/-- Specialization of `dg_tensor_fv_subcell_conservation` to `dgTensorPolyNodal d N u` on
`[0, 1]^d`. -/
theorem dgTensorPolyNodal_fv_subcell_conservation {d N N_FV : ℕ} (hFV : 0 < N_FV)
    (u : (Fin d → Fin (N + 1)) → ℝ) :
    (∑ i : Fin d → Fin N_FV,
        (1 / (N_FV : ℝ) ^ d) * fvTensorSubcellAverage d N_FV (dgTensorPolyNodal d N u) i) =
      dgTensorQuadEval d N (dgTensorPolyNodal d N u) := by
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin d → Fin (N + 1))), ∀ k : Fin d,
      (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i k)).natDegree ≤
        2 * N + 1 := by
    intro i _ k
    have hdeg := Lagrange.degree_basis (s := Finset.univ)
      (Quadrature.injective_gaussLegendreUnitNodes N).injOn (Finset.mem_univ (i k))
    have hnat : (Lagrange.basis Finset.univ
        (Quadrature.gaussLegendreUnitNodes N) (i k)).natDegree ≤ N :=
      Polynomial.natDegree_le_of_degree_le (by rw [hdeg, Finset.card_univ, Fintype.card_fin]; simp)
    omega
  exact (dg_tensor_fv_subcell_conservation Finset.univ hFV u
    (fun i _ ↦ Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes N) (i _)) hp).2

/-- **3D Hexahedral DGSEM-to-FV Subcell Conservation ($d = 3$, $N_{\mathrm{FV}}^3$ subcells)**:
on a 3D reference hexahedral element `[0, 1]^3`, summing the $N_{\mathrm{FV}}^3$ FV subcell
averages of `dgTensorPolyNodal 3 N u` weighted by subcell volume `1 / N_FV ^ 3` equals both the
3D integral over `[0, 1]^3` and the 3D `(N + 1)^3`-point Gauss–Legendre quadrature. -/
theorem dgHexahedral3D_fv_subcell_conservation {N N_FV : ℕ} (hFV : 0 < N_FV)
    (u : (Fin 3 → Fin (N + 1)) → ℝ) :
    (∑ i : Fin 3 → Fin N_FV,
        (1 / (N_FV : ℝ) ^ 3) * fvTensorSubcellAverage 3 N_FV (dgTensorPolyNodal 3 N u) i) =
        ∫ x in unitCube 3, dgTensorPolyNodal 3 N u x ∧
      (∑ i : Fin 3 → Fin N_FV,
        (1 / (N_FV : ℝ) ^ 3) * fvTensorSubcellAverage 3 N_FV (dgTensorPolyNodal 3 N u) i) =
        dgTensorQuadEval 3 N (dgTensorPolyNodal 3 N u) := by
  have hq := dgTensorPolyNodal_fv_subcell_conservation (d := 3) hFV u
  exact ⟨hq.trans (dgTensorPolyNodal_gaussLegendre_exact 3 N u), hq⟩

/-- Physical subcell average on the `i`-th uniform subcell of an axis-aligned 3D (or
$d$-dimensional) hexahedral element $\Omega^e = \prod_{k=0}^{d-1} [a_k, b_k]$ of positive cell
lengths `0 < b k - a k`. -/
@[expose] noncomputable def hexahedralBoxSubcellAverage {d : ℕ} (a b : Fin d → ℝ) (N_FV : ℕ)
    (f : (Fin d → ℝ) → ℝ) (i : Fin d → Fin N_FV) : ℝ :=
  let vol : ℝ := ∏ k : Fin d, (b k - a k)
  ((N_FV : ℝ) ^ d / vol) *
    ∫ x in tensorBox
      (fun k ↦ a k + (b k - a k) * ((i k : ℝ) / N_FV))
      (fun k ↦ a k + (b k - a k) * (((i k : ℝ) + 1) / N_FV)), f x

/-- **Conservative DG-to-FV Subcell Transformation on a Physical Hexahedral Element $\Omega^e$**:
for any $d$-dimensional axis-aligned hexahedron $\Omega^e = \prod_{k=0}^{d-1} [a_k, b_k]$
($a_k < b_k$, e.g. $d = 3$ in $\mathbb{R}^3$) and $N_{\mathrm{FV}} \ge 1$, summing subcell
volumes $\mathrm{vol}(\Omega^e) / N_{\mathrm{FV}}^d$ times the FV subcell averages equals the
exact integral over $\Omega^e$. -/
theorem dg_hexahedralBox_fv_subcell_conservation {ι : Type*} (s : Finset ι) {d N_FV : ℕ}
    (hFV : 0 < N_FV) {a b : Fin d → ℝ} (hab : ∀ k : Fin d, a k < b k)
    (c : ι → ℝ) (p : ι → Fin d → ℝ[X]) :
    let f : (Fin d → ℝ) → ℝ := fun x ↦ ∑ α ∈ s, c α * ∏ k : Fin d, (p α k).eval (x k)
    let subVol : ℝ := (∏ k : Fin d, (b k - a k)) / (N_FV : ℝ) ^ d
    (∑ i : Fin d → Fin N_FV, subVol * hexahedralBoxSubcellAverage a b N_FV f i) =
      ∫ x in tensorBox a b, f x := by
  intro f subVol
  have hFV_ne : (N_FV : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFV.ne'
  have hpow_ne : (N_FV : ℝ) ^ d ≠ 0 := pow_ne_zero d hFV_ne
  have hvol_pos : 0 < ∏ k : Fin d, (b k - a k) :=
    Finset.prod_pos fun k _ ↦ sub_pos.mpr (hab k)
  have hvol_ne : (∏ k : Fin d, (b k - a k)) ≠ 0 := hvol_pos.ne'
  have hcoeff : subVol * ((N_FV : ℝ) ^ d / ∏ k : Fin d, (b k - a k)) = 1 := by
    dsimp only [subVol]
    field_simp [hpow_ne, hvol_ne]
  have hterm : ∀ i : Fin d → Fin N_FV,
      subVol * hexahedralBoxSubcellAverage a b N_FV f i =
        ∫ x in tensorBox
          (fun k ↦ a k + (b k - a k) * ((i k : ℝ) / N_FV))
          (fun k ↦ a k + (b k - a k) * (((i k : ℝ) + 1) / N_FV)), f x := fun i ↦ by
    rw [hexahedralBoxSubcellAverage, ← mul_assoc, hcoeff, one_mul]
  simp_rw [hterm]
  have hsplit_i : ∀ i : Fin d → Fin N_FV,
      ∫ x in tensorBox
          (fun k ↦ a k + (b k - a k) * ((i k : ℝ) / N_FV))
          (fun k ↦ a k + (b k - a k) * (((i k : ℝ) + 1) / N_FV)), f x =
        ∑ α ∈ s, c α * ∏ k : Fin d,
          ∫ t in (a k + (b k - a k) * ((i k : ℝ) / N_FV))..
            (a k + (b k - a k) * (((i k : ℝ) + 1) / N_FV)), (p α k).eval t := by
    intro i
    rw [MeasureTheory.integral_finsetSum _ (fun α _ ↦ integrableOn_tensorBox_polyProd _ _ _ _)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    refine integral_tensorBox_prod _ _ (fun k ↦ ?_) (fun k t ↦ (p α k).eval t)
    have hle : (i k : ℝ) / N_FV ≤ ((i k : ℝ) + 1) / N_FV :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N_FV)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hle (sub_pos.mpr (hab k)).le) (a k)
  simp_rw [hsplit_i]
  rw [Finset.sum_comm]
  have hbox :
      ∫ x in tensorBox a b, f x =
        ∑ α ∈ s, c α * ∏ k : Fin d, ∫ t in a k..b k, (p α k).eval t := by
    rw [MeasureTheory.integral_finsetSum _ (fun α _ ↦ integrableOn_tensorBox_polyProd _ _ _ _)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact integral_tensorBox_prod a b (fun k ↦ (hab k).le) (fun k t ↦ (p α k).eval t)
  rw [hbox]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun k (m : Fin N_FV) ↦
    ∫ t in (a k + (b k - a k) * ((m : ℝ) / N_FV))..
      (a k + (b k - a k) * (((m : ℝ) + 1) / N_FV)), (p α k).eval t)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun m ↦
    ∫ t in (a k + (b k - a k) * ((m : ℝ) / N_FV))..
      (a k + (b k - a k) * (((m : ℝ) + 1) / N_FV)), (p α k).eval t) N_FV]
  have hsplit : ∀ m : ℕ, m ≤ N_FV →
      ∑ r ∈ Finset.range m,
          ∫ t in (a k + (b k - a k) * ((r : ℝ) / N_FV))..
            (a k + (b k - a k) * (((r : ℝ) + 1) / N_FV)), (p α k).eval t =
        ∫ t in a k..(a k + (b k - a k) * ((m : ℝ) / N_FV)), (p α k).eval t := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hint1 := (continuous_poly_eval_dg (p α k)).intervalIntegrable
        (μ := MeasureTheory.volume) (a k) (a k + (b k - a k) * ((r : ℝ) / N_FV))
      have hint2 := (continuous_poly_eval_dg (p α k)).intervalIntegrable
        (μ := MeasureTheory.volume) (a k + (b k - a k) * ((r : ℝ) / N_FV))
        (a k + (b k - a k) * (((r : ℝ) + 1) / N_FV))
      simpa only [Nat.cast_succ] using intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hfull := hsplit N_FV le_rfl
  rw [div_self hFV_ne, mul_one, add_sub_cancel] at hfull
  exact hfull

/-- Tensor-product shifted-Legendre modal energy norm-squared weight
$\prod_{a=0}^{d-1} \|P_{k_a}\|_{L^2(0, 1)}^2$ on $[0, 1]^d$. -/
@[expose] noncomputable def shiftedLegendreTensorModeSqNorm (d : ℕ) (k : Fin d → ℕ) : ℝ :=
  ∏ a : Fin d, shiftedLegendreModeSqNorm (k a)

/-- Positivity of `shiftedLegendreTensorModeSqNorm d k` for every multi-index `k`. -/
theorem shiftedLegendreTensorModeSqNorm_pos (d : ℕ) (k : Fin d → ℕ) :
    0 < shiftedLegendreTensorModeSqNorm d k :=
  Finset.prod_pos fun a _ ↦ shiftedLegendreModeSqNorm_pos (k a)

/-- **Parseval's $L^2([0, 1]^d)$ Orthogonality Identity for Tensor-Product DG Modes**: for any
dimension `d` (e.g. `d = 3` hexahedral elements), the $L^2([0, 1]^d)$ energy of
$u(\mathbf{x}) = \sum_{\mathbf{k} \in \{0,\dots,N\}^d} \hat{u}_{\mathbf{k}}
\prod_{a=0}^{d-1} P_{k_a}(x_a)$ equals
$\sum_{\mathbf{k}} \hat{u}_{\mathbf{k}}^2 \prod_{a=0}^{d-1} \|P_{k_a}\|_{L^2(0, 1)}^2$. -/
theorem dg_tensor_modal_parseval_L2 (d N : ℕ) (uHat : (Fin d → Fin (N + 1)) → ℝ) :
    ∫ x in unitCube d,
        (∑ k : Fin d → Fin (N + 1),
          uHat k * ∏ a : Fin d, (Quadrature.shiftedLegendreReal (k a)).eval (x a)) ^ 2 =
      ∑ k : Fin d → Fin (N + 1),
        uHat k ^ 2 * shiftedLegendreTensorModeSqNorm d (fun a ↦ (k a : ℕ)) := by
  have hfun : ∀ x : Fin d → ℝ,
      (∑ k : Fin d → Fin (N + 1),
          uHat k * ∏ a : Fin d, (Quadrature.shiftedLegendreReal (k a)).eval (x a)) ^ 2 =
        ∑ k : Fin d → Fin (N + 1), ∑ m : Fin d → Fin (N + 1),
          (uHat k * uHat m) * ∏ a : Fin d,
            ((Quadrature.shiftedLegendreReal (k a)).eval (x a) *
              (Quadrature.shiftedLegendreReal (m a)).eval (x a)) := fun x ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_mul_mul_comm, Finset.prod_mul_distrib]
  simp_rw [hfun]
  have hint_pair : ∀ k m : Fin d → Fin (N + 1),
      MeasureTheory.IntegrableOn (fun x : Fin d → ℝ ↦ (uHat k * uHat m) * ∏ a : Fin d,
        ((Quadrature.shiftedLegendreReal (k a)).eval (x a) *
          (Quadrature.shiftedLegendreReal (m a)).eval (x a))) (unitCube d) := fun k m ↦ by
    have hp := integrableOn_tensorBox_polyProd (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (uHat k * uHat m)
      (fun a ↦ Quadrature.shiftedLegendreReal (k a) * Quadrature.shiftedLegendreReal (m a))
    simpa only [unitCube_def, tensorBox_def, Polynomial.eval_mul] using hp
  have hint_row : ∀ k : Fin d → Fin (N + 1),
      MeasureTheory.IntegrableOn (fun x : Fin d → ℝ ↦ ∑ m : Fin d → Fin (N + 1),
        (uHat k * uHat m) * ∏ a : Fin d,
          ((Quadrature.shiftedLegendreReal (k a)).eval (x a) *
            (Quadrature.shiftedLegendreReal (m a)).eval (x a))) (unitCube d) := fun k ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_pair k m
  rw [MeasureTheory.integral_finsetSum _ (fun k _ ↦ hint_row k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ (fun m _ ↦ hint_pair k m)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hzero : ∑ m ∈ Finset.univ.erase k,
      ∫ x in unitCube d, (uHat k * uHat m) * ∏ a : Fin d,
        ((Quadrature.shiftedLegendreReal (k a)).eval (x a) *
          (Quadrature.shiftedLegendreReal (m a)).eval (x a)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hcube : unitCube d = tensorBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl
    rw [MeasureTheory.integral_const_mul, hcube]
    rw [integral_tensorBox_prod (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun a t ↦ (Quadrature.shiftedLegendreReal (k a)).eval t *
        (Quadrature.shiftedLegendreReal (m a)).eval t)]
    have hne : k ≠ m := (Finset.mem_erase.mp hm).1.symm
    have hex : ∃ a : Fin d, (k a : ℕ) ≠ (m a : ℕ) := by
      by_contra hall
      push Not at hall
      exact hne (funext fun a ↦ Fin.ext (hall a))
    obtain ⟨a, ha⟩ := hex
    have hfac : (∏ b : Fin d, ∫ t in (0 : ℝ)..1,
        (Quadrature.shiftedLegendreReal (k b)).eval t *
          (Quadrature.shiftedLegendreReal (m b)).eval t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a)
        (integral_shiftedLegendreReal_mul_shiftedLegendreReal_of_ne ha)
    rw [hfac, mul_zero]
  have hcube : unitCube d = tensorBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl
  rw [hzero, add_zero, MeasureTheory.integral_const_mul, hcube]
  rw [integral_tensorBox_prod (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun a t ↦ (Quadrature.shiftedLegendreReal (k a)).eval t *
      (Quadrature.shiftedLegendreReal (k a)).eval t)]
  rw [← sq, shiftedLegendreTensorModeSqNorm]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [shiftedLegendreModeSqNorm_def]
  simp_rw [← sq]

/-- Total $d$-dimensional DG modal energy on `[0, 1]^d`. -/
@[expose] noncomputable def tensorModalEnergyTotal (d N : ℕ)
    (uHat : (Fin d → Fin (N + 1)) → ℝ) : ℝ :=
  ∑ k : Fin d → Fin (N + 1),
    uHat k ^ 2 * shiftedLegendreTensorModeSqNorm d (fun a ↦ (k a : ℕ))

/-- Highest-mode shell truncation energy in `d` dimensions, summing over tensor modes having at
least one coordinate at degree `N` (used by the Mavriplis–Mossier spectral smoothness indicator
for $hp$-adaptivity and FV subcell switching). -/
@[expose] noncomputable def tensorModalTruncationEnergy (d N : ℕ)
    (uHat : (Fin d → Fin (N + 1)) → ℝ) : ℝ :=
  ∑ k : Fin d → Fin (N + 1),
    if ∃ a : Fin d, (k a : ℕ) = N then
      uHat k ^ 2 * shiftedLegendreTensorModeSqNorm d (fun a ↦ (k a : ℕ))
    else 0

/-- $d$-dimensional spectral modal energy ratio $\mathcal{I}_d = E_{\mathrm{trunc}} /
E_{\mathrm{tot}}$ (totalized to `0` if $E_{\mathrm{tot}} = 0$). -/
@[expose] noncomputable def tensorModalTruncationRatio (d N : ℕ)
    (uHat : (Fin d → Fin (N + 1)) → ℝ) : ℝ :=
  tensorModalTruncationEnergy d N uHat / tensorModalEnergyTotal d N uHat

/-- Strict positivity of `tensorModalEnergyTotal d N uHat` whenever `uHat ≠ 0`. -/
theorem tensorModalEnergyTotal_pos {d N : ℕ} {uHat : (Fin d → Fin (N + 1)) → ℝ}
    (hu : uHat ≠ 0) :
    0 < tensorModalEnergyTotal d N uHat := by
  obtain ⟨k, hk⟩ : ∃ k : Fin d → Fin (N + 1), uHat k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hnonneg : ∀ m : Fin d → Fin (N + 1),
      0 ≤ uHat m ^ 2 * shiftedLegendreTensorModeSqNorm d (fun a ↦ (m a : ℕ)) := fun m ↦
    mul_nonneg (sq_nonneg _) (shiftedLegendreTensorModeSqNorm_pos d _).le
  have hpos : 0 < uHat k ^ 2 * shiftedLegendreTensorModeSqNorm d (fun a ↦ (k a : ℕ)) :=
    mul_pos (sq_pos_of_ne_zero hk) (shiftedLegendreTensorModeSqNorm_pos d _)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun m _ ↦ hnonneg m) (Finset.mem_univ k))

/-- For any nonzero $d$-dimensional modal vector `uHat ≠ 0`, `tensorModalTruncationRatio d N uHat`
lies in `[0, 1]`. -/
theorem tensorModalTruncationRatio_mem_Icc {d N : ℕ} {uHat : (Fin d → Fin (N + 1)) → ℝ}
    (hu : uHat ≠ 0) :
    tensorModalTruncationRatio d N uHat ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg : ∀ k : Fin d → Fin (N + 1),
      0 ≤ uHat k ^ 2 * shiftedLegendreTensorModeSqNorm d (fun a ↦ (k a : ℕ)) := fun k ↦
    mul_nonneg (sq_nonneg _) (shiftedLegendreTensorModeSqNorm_pos d _).le
  have hnum_nonneg : 0 ≤ tensorModalTruncationEnergy d N uHat := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · exact hnonneg k
    · exact le_rfl
  have htot_pos : 0 < tensorModalEnergyTotal d N uHat := tensorModalEnergyTotal_pos hu
  have hnum_le : tensorModalTruncationEnergy d N uHat ≤ tensorModalEnergyTotal d N uHat := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hnonneg k
  rw [tensorModalTruncationRatio]
  exact ⟨div_nonneg hnum_nonneg htot_pos.le, (div_le_one htot_pos).mpr hnum_le⟩

end TensorDGSEMAndSubcell

/-! ### Section 3.1 & 3.2: Explicit RK4, 3-Register Accumulating Form & Ghost-Fluid Cell Flip -/

section TimeAndGhostFluid

/-- Classical explicit 4-stage, 4th-order Runge–Kutta Butcher tableau. -/
@[expose] noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | 3, 2 => 1
    | _, _ => 0
  weights := fun i ↦
    match i.1 with
    | 0 => 1 / 6
    | 1 => 1 / 3
    | 2 => 1 / 3
    | _ => 1 / 6
  nodes := fun i ↦
    match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1 / 2
    | _ => 1

/-- `rk4Tableau` is an explicit Butcher tableau (`a_{ij} = 0` for `i ≤ j`). -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]

/-- `rk4Tableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four, rk4Tableau]

/-- `rk4Tableau` satisfies all classical order-1, order-2, and order-3 Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num [rk4Tableau]

/-- `rk4Tableau` satisfies all four classical fourth-order Butcher tree conditions:
$\sum_i b_i c_i^3 = \frac{1}{4}$, $\sum_{i,j} b_i c_i a_{ij} c_j = \frac{1}{8}$,
$\sum_{i,j} b_i a_{ij} c_j^2 = \frac{1}{12}$, and
$\sum_{i,j,k} b_i a_{ij} a_{jk} c_k = \frac{1}{24}$. -/
theorem rk4Tableau_orderFour_conditions :
    (∑ i : Fin 4, rk4Tableau.weights i * rk4Tableau.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        rk4Tableau.weights i * rk4Tableau.nodes i * rk4Tableau.matrix i j *
          rk4Tableau.nodes j) = 1 / 8 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        rk4Tableau.weights i * rk4Tableau.matrix i j * rk4Tableau.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        rk4Tableau.weights i * rk4Tableau.matrix i j * rk4Tableau.matrix j k *
          rk4Tableau.nodes k) = 1 / 24 := by
  simp only [Fin.sum_univ_four]
  norm_num [rk4Tableau]

/-- The canonical explicit 4-stage RK4 step `rk4Step (fun _ ↦ f) dt 0 y` from
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour` coincides identically with
`rk4Tableau.stageOut` applied to the exact stage tuple `(Y₀, Y₁, Y₂, Y₃)`. -/
theorem rk4Step_eq_stageOut {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (y : E) :
    let Y : Fin 4 → E := fun i ↦
      match i.1 with
      | 0 => y
      | 1 => y + (dt / 2) • rk4Stage1 (fun _ ↦ f) 0 y
      | 2 => y + (dt / 2) • rk4Stage2 (fun _ ↦ f) dt 0 y
      | _ => y + dt • rk4Stage3 (fun _ ↦ f) dt 0 y
    rk4Tableau.IsStageSolution f dt y Y ∧
      rk4Step (fun _ ↦ f) dt 0 y = rk4Tableau.stageOut f dt y Y := by
  dsimp only
  constructor
  · rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    fin_cases i
    · simp only [Fin.sum_univ_four, rk4Tableau, Matrix.of_apply, zero_smul, add_zero, smul_zero]
    · simp only [Fin.sum_univ_four, rk4Tableau, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        rk4Stage1_apply, zero_smul, add_zero]
      module
    · simp only [Fin.sum_univ_four, rk4Tableau, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, rk4Stage2_apply, rk4Stage1_apply, zero_smul, add_zero, zero_add]
      module
    · simp only [Fin.sum_univ_four, rk4Tableau, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply, zero_smul, add_zero,
        zero_add, one_smul]
  · rw [rk4Step_eq_add_div_six_smul, ButcherTableau.stageOut_apply, Fin.sum_univ_four]
    simp only [rk4Tableau, Fin.val_zero, Fin.val_one, Fin.val_two,
      rk4Stage1_apply, rk4Stage2_apply, rk4Stage3_apply, rk4Stage4_apply]
    module

/-- Three-register (`3N`) accumulating form of classical 4-stage RK4 for `y' = f y`: evaluates
the four explicit RK4 stage slopes sequentially while accumulating the weighted increment `s_4`
alongside the base state `y` and current stage vector (`3` live `E`-registers). Note that by
Williamson (1980) and Kennedy–Carpenter (2003, cited in `arXiv:2403.01847v1` Section 3.1), no
4-stage 4th-order explicit RK method admits a Williamson `2N` two-register realization (true `2N`
4th-order schemes require at least 5 stages). -/
@[expose]
noncomputable def rk4AccumStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (y : E) : E :=
  let s1 := f y
  let y1 := y + (dt / 2) • s1
  let k2 := f y1
  let s2 := (1 / 6 : ℝ) • s1 + (1 / 3 : ℝ) • k2
  let y2 := y + (dt / 2) • k2
  let k3 := f y2
  let s3 := s2 + (1 / 3 : ℝ) • k3
  let y3 := y + dt • k3
  let k4 := f y3
  let s4 := s3 + (1 / 6 : ℝ) • k4
  y + dt • s4

/-- Definitional equality for `rk4AccumStep`. -/
theorem rk4AccumStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (y : E) :
    rk4AccumStep f dt y =
      let s1 := f y
      let y1 := y + (dt / 2) • s1
      let k2 := f y1
      let s2 := (1 / 6 : ℝ) • s1 + (1 / 3 : ℝ) • k2
      let y2 := y + (dt / 2) • k2
      let k3 := f y2
      let s3 := s2 + (1 / 3 : ℝ) • k3
      let y3 := y + dt • k3
      let k4 := f y3
      let s4 := s3 + (1 / 6 : ℝ) • k4
      y + dt • s4 := rfl

/-- **Algebraic Equivalence of `rk4AccumStep` and Classical `rk4Step`**: the 3-register
accumulating realization `rk4AccumStep` produces the exact same state as
`rk4Step (fun _ ↦ f) dt 0 y` (and hence `rk4Tableau.stageOut`) for every right-hand side `f`,
step size `dt`, and state `y`. -/
theorem rk4AccumStep_eq_rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (y : E) :
    rk4AccumStep f dt y = rk4Step (fun _ ↦ f) dt 0 y := by
  rw [rk4AccumStep_def, rk4Step_eq_add_div_six_smul]
  simp only [rk4Stage1_apply, rk4Stage2_apply, rk4Stage3_apply, rk4Stage4_apply]
  module

/-- Recursive `2N` two-register low-storage Runge–Kutta loop maintaining only the two live
`E`-registers `(U, dU) : E × E` (Williamson 1980 / Carpenter–Kennedy 1994). -/
@[expose]
def twoRegisterRKLoop {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (A B : Fin s → ℝ) (f : E → E) (dt : ℝ) (y : E) : ℕ → E × E
  | 0 => (y, 0)
  | n + 1 =>
    if hn : n < s then
      let st := twoRegisterRKLoop A B f dt y n
      let i : Fin s := ⟨n, hn⟩
      let dU := A i • st.2 + dt • f st.1
      (st.1 + B i • dU, dU)
    else
      twoRegisterRKLoop A B f dt y n

/-- General `s`-stage Williamson `2N` two-register low-storage Runge–Kutta step for `y' = f y`,
returning the updated state `U_s` from `(twoRegisterRKLoop A B f dt y s).1`. -/
@[expose]
def twoRegisterRKStep {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (A B : Fin s → ℝ) (f : E → E) (dt : ℝ) (y : E) : E :=
  (twoRegisterRKLoop A B f dt y s).1

/-- Definitional equality for `twoRegisterRKStep`. -/
theorem twoRegisterRKStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (A B : Fin s → ℝ) (f : E → E) (dt : ℝ) (y : E) :
    twoRegisterRKStep A B f dt y = (twoRegisterRKLoop A B f dt y s).1 := rfl

/-- Accumulating product factor `∏_{m=j+1}^n A_m` arising in the `2N` two-register
Runge–Kutta recurrence. -/
@[expose]
noncomputable def twoRegisterProdFactor {s : ℕ} (A : Fin s → ℝ) (j n : ℕ) : ℝ :=
  ∏ m : Fin s, if j < m.1 ∧ m.1 ≤ n then A m else 1

/-- Definitional equality for `twoRegisterProdFactor`. -/
theorem twoRegisterProdFactor_def {s : ℕ} (A : Fin s → ℝ) (j n : ℕ) :
    twoRegisterProdFactor A j n = ∏ m : Fin s, if j < m.1 ∧ m.1 ≤ n then A m else 1 := rfl

/-- Equivalent Butcher-matrix / weight entry `∑_{k=j}^{n-1} B_k ∏_{m=j+1}^k A_m` for a `2N`
two-register Runge–Kutta scheme `(A, B)`. -/
@[expose] noncomputable def twoRegisterCoeff {s : ℕ} (A B : Fin s → ℝ) (n j : ℕ) : ℝ :=
  ∑ k : Fin s, if j ≤ k.1 ∧ k.1 < n then B k * twoRegisterProdFactor A j k.1 else 0

/-- Equivalent explicit `s`-stage Butcher tableau associated with any `2N` two-register parameter
pair `(A, B)`. -/
@[expose] noncomputable def twoRegisterRKTableau {s : ℕ} (A B : Fin s → ℝ) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ twoRegisterCoeff A B i.1 j.1
  weights := fun j ↦ twoRegisterCoeff A B s j.1
  nodes := fun i ↦ ∑ j : Fin s, twoRegisterCoeff A B i.1 j.1

/-- `twoRegisterRKTableau A B` is always an explicit Butcher tableau (`a_{ij} = 0` for `i ≤ j`). -/
theorem twoRegisterRKTableau_isExplicit {s : ℕ} (A B : Fin s → ℝ) :
    (twoRegisterRKTableau A B).IsExplicit := by
  intro i j hij
  simp only [twoRegisterRKTableau, Matrix.of_apply, twoRegisterCoeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnot : ¬ (j.1 ≤ k.1 ∧ k.1 < i.1) := by
    have hij' : i.1 ≤ j.1 := hij
    omega
  exact ite_eq_right hnot

/-- `twoRegisterRKTableau A B` is always node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem twoRegisterRKTableau_isNodeConsistent {s : ℕ} (A B : Fin s → ℝ) :
    (twoRegisterRKTableau A B).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rfl

private lemma twoRegisterProdFactor_self {s : ℕ} (A : Fin s → ℝ) (n : ℕ) :
    twoRegisterProdFactor A n n = 1 := by
  rw [twoRegisterProdFactor]
  refine Finset.prod_eq_one fun m _ ↦ ?_
  have hnot : ¬ (n < m.1 ∧ m.1 ≤ n) := by omega
  exact ite_eq_right hnot

private lemma twoRegisterProdFactor_succ {s : ℕ} (A : Fin s → ℝ) {j n : ℕ}
    (hjn : j ≤ n) (hn : n + 1 < s) :
    twoRegisterProdFactor A j (n + 1) = A ⟨n + 1, hn⟩ * twoRegisterProdFactor A j n := by
  rw [twoRegisterProdFactor, twoRegisterProdFactor]
  let p : Fin s := ⟨n + 1, hn⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  have hp1 : (if j < p.1 ∧ p.1 ≤ n + 1 then A p else 1) = A p := by
    have hc : j < p.1 ∧ p.1 ≤ n + 1 := ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩
    exact ite_eq_left hc
  have hp0 : (if j < p.1 ∧ p.1 ≤ n then A p else 1) = 1 := by
    have hc : ¬ (j < p.1 ∧ p.1 ≤ n) := by dsimp [p]; omega
    exact ite_eq_right hc
  rw [hp1, hp0, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hne : m.1 ≠ n + 1 := fun heq ↦ (Finset.mem_erase.mp hm).1 (Fin.ext heq)
  exact if_congr (by omega) rfl rfl

private lemma twoRegisterCoeff_zero {s : ℕ} (A B : Fin s → ℝ) (j : ℕ) :
    twoRegisterCoeff A B 0 j = 0 := by
  simp [twoRegisterCoeff]

private lemma twoRegisterCoeff_succ {s : ℕ} (A B : Fin s → ℝ) {n : ℕ} (hn : n < s) (j : ℕ) :
    twoRegisterCoeff A B (n + 1) j =
      twoRegisterCoeff A B n j +
        if j ≤ n then B ⟨n, hn⟩ * twoRegisterProdFactor A j n else 0 := by
  let p : Fin s := ⟨n, hn⟩
  rw [twoRegisterCoeff, twoRegisterCoeff]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  have hp1 :
      (if j ≤ p.1 ∧ p.1 < n + 1 then B p * twoRegisterProdFactor A j p.1 else 0) =
        if j ≤ n then B p * twoRegisterProdFactor A j n else 0 := by
    dsimp [p]
    exact if_congr (by omega) rfl rfl
  have hp0 : (if j ≤ p.1 ∧ p.1 < n then B p * twoRegisterProdFactor A j p.1 else 0) = 0 := by
    dsimp [p]
    exact ite_eq_right (by omega)
  have hrest :
      (∑ k ∈ Finset.univ.erase p,
          if j ≤ k.1 ∧ k.1 < n + 1 then B k * twoRegisterProdFactor A j k.1 else 0) =
        ∑ k ∈ Finset.univ.erase p,
          if j ≤ k.1 ∧ k.1 < n then B k * twoRegisterProdFactor A j k.1 else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k.1 ≠ n := fun heq ↦ (Finset.mem_erase.mp hk).1 (Fin.ext heq)
    exact if_congr (by omega) rfl rfl
  rw [hp1, hp0, zero_add, hrest]
  ring

private lemma twoRegisterRKLoop_invariant {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (A B : Fin s → ℝ) (f : E → E) (dt : ℝ) (y : E) :
    ∀ n : ℕ, n ≤ s →
      let Y : Fin s → E := fun j ↦ (twoRegisterRKLoop A B f dt y j.1).1
      (twoRegisterRKLoop A B f dt y n).1 =
          y + dt • ∑ j : Fin s, twoRegisterCoeff A B n j.1 • f (Y j) ∧
        (∀ m : ℕ, n = m + 1 →
          (twoRegisterRKLoop A B f dt y (m + 1)).2 =
            dt • ∑ j : Fin s,
              (if j.1 ≤ m then twoRegisterProdFactor A j.1 m else 0) • f (Y j)) := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨?_, fun m hm ↦ (Nat.zero_ne_add_one m hm).elim⟩
    simp [twoRegisterRKLoop, twoRegisterCoeff_zero]
  | succ n ih =>
    obtain ⟨ihU, ihdU⟩ := ih (Nat.le_of_succ_le hn)
    have hns : n < s := hn
    have hloop :
        twoRegisterRKLoop A B f dt y (n + 1) =
          let st := twoRegisterRKLoop A B f dt y n
          let i : Fin s := ⟨n, hns⟩
          let dU := A i • st.2 + dt • f st.1
          (st.1 + B i • dU, dU) := by
      simp [twoRegisterRKLoop, hns]
    have hdU_eq :
        (twoRegisterRKLoop A B f dt y (n + 1)).2 =
          dt • ∑ j : Fin s,
            (if j.1 ≤ n then twoRegisterProdFactor A j.1 n else 0) •
              f (twoRegisterRKLoop A B f dt y j.1).1 := by
      rw [hloop]
      dsimp only
      cases n with
      | zero =>
        have h0 : (twoRegisterRKLoop A B f dt y 0).2 = 0 := by simp [twoRegisterRKLoop]
        rw [h0, smul_zero, zero_add]
        have hsum :
            (∑ j : Fin s,
                (if j.1 ≤ 0 then twoRegisterProdFactor A j.1 0 else 0) •
                  f (twoRegisterRKLoop A B f dt y j.1).1) =
              f (twoRegisterRKLoop A B f dt y 0).1 := by
          let j0 : Fin s := ⟨0, hns⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
          have hj0 :
              (if j0.1 ≤ 0 then twoRegisterProdFactor A j0.1 0 else 0) •
                  f (twoRegisterRKLoop A B f dt y j0.1).1 =
                f (twoRegisterRKLoop A B f dt y 0).1 := by
            dsimp [j0]
            simp [twoRegisterProdFactor_self]
          have hrest :
              (∑ j ∈ Finset.univ.erase j0,
                  (if j.1 ≤ 0 then twoRegisterProdFactor A j.1 0 else 0) •
                    f (twoRegisterRKLoop A B f dt y j.1).1) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne : j.1 ≠ 0 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
            have hnot : ¬ (j.1 ≤ 0) := by omega
            simp [hnot]
          rw [hj0, hrest, add_zero]
        rw [hsum]
      | succ m =>
        have hdU_prev := ihdU m rfl
        rw [hdU_prev]
        have hm_lt : m + 1 < s := hns
        let i : Fin s := ⟨m + 1, hm_lt⟩
        have hsum_split :
            (∑ j : Fin s,
                (if j.1 ≤ m + 1 then twoRegisterProdFactor A j.1 (m + 1) else 0) •
                  f (twoRegisterRKLoop A B f dt y j.1).1) =
              f (twoRegisterRKLoop A B f dt y (m + 1)).1 +
                A i • ∑ j : Fin s,
                  (if j.1 ≤ m then twoRegisterProdFactor A j.1 m else 0) •
                    f (twoRegisterRKLoop A B f dt y j.1).1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hi :
              (if i.1 ≤ m + 1 then twoRegisterProdFactor A i.1 (m + 1) else 0) •
                  f (twoRegisterRKLoop A B f dt y i.1).1 =
                f (twoRegisterRKLoop A B f dt y (m + 1)).1 := by
            dsimp [i]
            simp [twoRegisterProdFactor_self]
          have hrest :
              (∑ j ∈ Finset.univ.erase i,
                  (if j.1 ≤ m + 1 then twoRegisterProdFactor A j.1 (m + 1) else 0) •
                    f (twoRegisterRKLoop A B f dt y j.1).1) =
                A i • ∑ j : Fin s,
                  (if j.1 ≤ m then twoRegisterProdFactor A j.1 m else 0) •
                    f (twoRegisterRKLoop A B f dt y j.1).1 := by
            rw [Finset.smul_sum,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            have hi0 :
                A i • ((if i.1 ≤ m then twoRegisterProdFactor A i.1 m else 0) •
                    f (twoRegisterRKLoop A B f dt y i.1).1) = 0 := by
              have hnot : ¬ (i.1 ≤ m) := by dsimp [i]; omega
              simp [hnot]
            rw [hi0, zero_add]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j.1 ≠ m + 1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
            by_cases hjm : j.1 ≤ m
            · have hjm1 : j.1 ≤ m + 1 := by omega
              simp [hjm, hjm1, twoRegisterProdFactor_succ A hjm hm_lt, smul_smul, i]
            · have hjm1 : ¬ (j.1 ≤ m + 1) := by omega
              simp [hjm, hjm1]
          rw [hi, hrest]
        rw [hsum_split, smul_add, smul_comm (A i) dt]
        abel
    refine ⟨?_, fun m hm ↦ by cases hm; exact hdU_eq⟩
    have hU_eq : (twoRegisterRKLoop A B f dt y (n + 1)).1 =
        (twoRegisterRKLoop A B f dt y n).1 +
          B ⟨n, hns⟩ • (twoRegisterRKLoop A B f dt y (n + 1)).2 := by
      rw [hloop]
    rw [hU_eq, ihU, hdU_eq, add_assoc, smul_comm (B ⟨n, hns⟩) dt, ← smul_add]
    congr 2
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [twoRegisterCoeff_succ A B hns j.1, add_smul]
    congr 1
    by_cases hjn : j.1 ≤ n
    · simp [hjn, smul_smul]
    · simp [hjn]

/-- **Williamson `2N` Two-Register Butcher Equivalence**: for any stage count `s`, parameter
vectors `A B : Fin s → ℝ`, vector field `f : E → E`, step size `dt`, and base state `y`, the
`2N` two-register loop `twoRegisterRKStep A B f dt y` produces the exact same output as the
Butcher stage readout `(twoRegisterRKTableau A B).stageOut f dt y Y` on its exact stage solution
`Y`. -/
theorem twoRegisterRKStep_eq_stageOut {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (A B : Fin s → ℝ) (f : E → E) (dt : ℝ) (y : E) :
    let Y : Fin s → E := fun i ↦ (twoRegisterRKLoop A B f dt y i.1).1
    (twoRegisterRKTableau A B).IsStageSolution f dt y Y ∧
      twoRegisterRKStep A B f dt y = (twoRegisterRKTableau A B).stageOut f dt y Y := by
  dsimp only
  constructor
  · rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    have hinv := (twoRegisterRKLoop_invariant A B f dt y i.1 (Nat.le_of_lt i.2)).1
    simpa only [twoRegisterRKTableau, Matrix.of_apply] using hinv.symm
  · have hinv := (twoRegisterRKLoop_invariant A B f dt y s le_rfl).1
    rw [twoRegisterRKStep_def, ButcherTableau.stageOut_apply]
    simpa only [twoRegisterRKTableau] using hinv

/-- Carpenter–Kennedy (1994) 5-stage 4th-order `2N` low-storage `A` coefficients
(NASA TM-109112 Solution 3, used in FLEXI; `arXiv:2403.01847v1` Section 3.1 cites
Kennedy–Carpenter 2003). -/
@[expose] noncomputable def carpenterKennedy54A : Fin 5 → ℝ
  | 0 => 0
  | 1 => -567301805773 / 1357537059087
  | 2 => -2404267990393 / 2016746695238
  | 3 => -3550918686646 / 2091501179385
  | 4 => -1275806237668 / 842570457699

/-- Carpenter–Kennedy (1994) 5-stage 4th-order `2N` low-storage `B` coefficients
(NASA TM-109112 Solution 3). -/
@[expose] noncomputable def carpenterKennedy54B : Fin 5 → ℝ
  | 0 => 1432997174477 / 9575080441755
  | 1 => 5161836677717 / 13612068292357
  | 2 => 1720146321549 / 2090206949498
  | 3 => 3134564353537 / 4481467310338
  | 4 => 2277821191437 / 14882151754819

/-- Equivalent 5-stage explicit Butcher tableau for the Carpenter–Kennedy `2N` scheme. -/
@[expose] noncomputable def carpenterKennedy54Tableau : ButcherTableau 5 :=
  twoRegisterRKTableau carpenterKennedy54A carpenterKennedy54B

/-- Carpenter–Kennedy 5-stage 4th-order `2N` two-register low-storage step for `y' = f y`. -/
@[expose] noncomputable def carpenterKennedy54Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (y : E) : E :=
  twoRegisterRKStep carpenterKennedy54A carpenterKennedy54B f dt y

/-- `carpenterKennedy54Tableau` is an explicit 5-stage Butcher tableau. -/
theorem carpenterKennedy54Tableau_isExplicit : carpenterKennedy54Tableau.IsExplicit :=
  twoRegisterRKTableau_isExplicit carpenterKennedy54A carpenterKennedy54B

/-- `carpenterKennedy54Tableau` is node-consistent. -/
theorem carpenterKennedy54Tableau_isNodeConsistent : carpenterKennedy54Tableau.IsNodeConsistent :=
  twoRegisterRKTableau_isNodeConsistent carpenterKennedy54A carpenterKennedy54B

/-- `carpenterKennedy54Step` coincides identically with `carpenterKennedy54Tableau.stageOut` on its
exact 5-stage `IsStageSolution`. -/
theorem carpenterKennedy54Step_eq_stageOut {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (y : E) :
    let Y : Fin 5 → E :=
      fun i ↦ (twoRegisterRKLoop carpenterKennedy54A carpenterKennedy54B f dt y i.1).1
    carpenterKennedy54Tableau.IsStageSolution f dt y Y ∧
      carpenterKennedy54Step f dt y = carpenterKennedy54Tableau.stageOut f dt y Y :=
  twoRegisterRKStep_eq_stageOut carpenterKennedy54A carpenterKennedy54B f dt y

/-- **Order 1–4 Butcher Residual Verification for `carpenterKennedy54Tableau`**: the published
13-digit rational Carpenter–Kennedy (1994) Solution 3 `2N` coefficients satisfy all eight
fourth-order Butcher tree conditions with absolute residual strictly below `10⁻²⁵`. -/
theorem carpenterKennedy54Tableau_orderFour_residuals :
    |∑ i : Fin 5, carpenterKennedy54Tableau.weights i - 1| < (1 : ℝ) / 10 ^ 25 ∧
      |∑ i : Fin 5, carpenterKennedy54Tableau.weights i * carpenterKennedy54Tableau.nodes i -
          1 / 2| < (1 : ℝ) / 10 ^ 25 ∧
      |∑ i : Fin 5, carpenterKennedy54Tableau.weights i * carpenterKennedy54Tableau.nodes i ^ 2 -
          1 / 3| < (1 : ℝ) / 10 ^ 25 ∧
      |∑ i : Fin 5, ∑ j : Fin 5,
          carpenterKennedy54Tableau.weights i * carpenterKennedy54Tableau.matrix i j *
            carpenterKennedy54Tableau.nodes j - 1 / 6| < (1 : ℝ) / 10 ^ 25 ∧
      |∑ i : Fin 5, carpenterKennedy54Tableau.weights i * carpenterKennedy54Tableau.nodes i ^ 3 -
          1 / 4| < (1 : ℝ) / 10 ^ 25 ∧
      |∑ i : Fin 5, ∑ j : Fin 5,
          carpenterKennedy54Tableau.weights i * carpenterKennedy54Tableau.nodes i *
            carpenterKennedy54Tableau.matrix i j * carpenterKennedy54Tableau.nodes j -
          1 / 8| < (1 : ℝ) / 10 ^ 25 ∧
      |∑ i : Fin 5, ∑ j : Fin 5,
          carpenterKennedy54Tableau.weights i * carpenterKennedy54Tableau.matrix i j *
            carpenterKennedy54Tableau.nodes j ^ 2 - 1 / 12| < (1 : ℝ) / 10 ^ 25 ∧
      |∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          carpenterKennedy54Tableau.weights i * carpenterKennedy54Tableau.matrix i j *
            carpenterKennedy54Tableau.matrix j k * carpenterKennedy54Tableau.nodes k -
          1 / 24| < (1 : ℝ) / 10 ^ 25 := by
  simp only [carpenterKennedy54Tableau, twoRegisterRKTableau, twoRegisterCoeff,
    twoRegisterProdFactor, Fin.sum_univ_five, Fin.prod_univ_five, Matrix.of_apply,
    carpenterKennedy54A, carpenterKennedy54B]
  norm_num

/-- Ghost-Fluid cell phase-change conservation defect on a control volume of volume `vol`:
when convection of the phase interface $\Gamma$ flips a cell from old state `qOld` (associated
to the outgoing phase) to the interfacial Riemann star state `qStar` (for the incoming phase),
the per-component conservative defect is $\mathrm{vol} \cdot (\mathbf{Q}^* -
\mathbf{Q}_{\mathrm{old}})$. -/
@[expose]
def ghostFluidCellChangeDefect (vol : ℝ) (qOld qStar : NormalFluidState) : Fin 4 → ℝ :=
  fun i ↦ vol * (qStar.conservedVec i - qOld.conservedVec i)

/-- Definitional equality for `ghostFluidCellChangeDefect`. -/
theorem ghostFluidCellChangeDefect_def (vol : ℝ) (qOld qStar : NormalFluidState) (i : Fin 4) :
    ghostFluidCellChangeDefect vol qOld qStar i =
      vol * (qStar.conservedVec i - qOld.conservedVec i) := rfl

/-- Mass-conservation defect component ($i = 0$) of a Ghost-Fluid phase-change cell flip:
equals `vol * (qStar.ρ - qOld.ρ)`, which is nonzero whenever `vol ≠ 0` and the incoming star
density `qStar.ρ` differs from `qOld.ρ`. -/
theorem ghostFluidCellChangeDefect_mass_ne_zero {vol : ℝ} (hvol : vol ≠ 0)
    {qOld qStar : NormalFluidState} (hρ : qStar.ρ ≠ qOld.ρ) :
    ghostFluidCellChangeDefect vol qOld qStar 0 ≠ 0 := by
  rw [ghostFluidCellChangeDefect_def, NormalFluidState.conservedVec_def]
  exact mul_ne_zero hvol (sub_ne_zero.mpr hρ)

/-- Bridge to the interfacial `HLLP` star state: when a cell adjacent to the interface undergoes
a phase flip into the liquid phase and is populated by `hllpStarDensityLeft`, the unit-volume
mass defect is $(\dot{m}_l - \dot{m}^*) / (s^{\#} - s_l) - \rho_{\mathrm{old}}$, which is
strictly nonzero whenever `vol ≠ 0` and $\dot{m}_l - \dot{m}^* \ne \rho_{\mathrm{old}}
(s^{\#} - s_l)$. -/
theorem ghostFluidCellChangeDefect_hllpMq_bridge
    {vol ρL uL sL sSharp mDotStar qOld_ρ uOld pOld eOld jOld TOld qOld_q
      uStarL pStarL eStarL jStarL TStarL qStarL : ℝ}
    (hvol : vol ≠ 0) (hsL : sSharp ≠ sL)
    (hne : outerMassFluxLeft ρL uL sL - mDotStar ≠ qOld_ρ * (sSharp - sL)) :
    let qOld : NormalFluidState :=
      ⟨qOld_ρ, uOld, pOld, eOld, jOld, TOld, qOld_q⟩
    let qStar : NormalFluidState :=
      ⟨hllpStarDensityLeft ρL uL sL sSharp mDotStar,
        uStarL, pStarL, eStarL, jStarL, TStarL, qStarL⟩
    ghostFluidCellChangeDefect vol qOld qStar 0 =
        vol * ((outerMassFluxLeft ρL uL sL - mDotStar) / (sSharp - sL) - qOld_ρ) ∧
      ghostFluidCellChangeDefect vol qOld qStar 0 ≠ 0 := by
  dsimp only
  have hdef : ghostFluidCellChangeDefect vol
        ⟨qOld_ρ, uOld, pOld, eOld, jOld, TOld, qOld_q⟩
        ⟨hllpStarDensityLeft ρL uL sL sSharp mDotStar,
          uStarL, pStarL, eStarL, jStarL, TStarL, qStarL⟩ 0 =
      vol * ((outerMassFluxLeft ρL uL sL - mDotStar) / (sSharp - sL) - qOld_ρ) := by
    rw [ghostFluidCellChangeDefect_def, NormalFluidState.conservedVec_def,
      NormalFluidState.conservedVec_def, hllpStarDensityLeft_def]
  refine ⟨hdef, ?_⟩
  rw [hdef]
  apply mul_ne_zero hvol
  intro hsub
  have hdiv : (outerMassFluxLeft ρL uL sL - mDotStar) / (sSharp - sL) = qOld_ρ :=
    sub_eq_zero.mp hsub
  have hdiff : sSharp - sL ≠ 0 := sub_ne_zero.mpr hsL
  exact hne ((div_eq_iff hdiff).mp hdiv)

end TimeAndGhostFluid

end Papers.arxiv_2403_01847
