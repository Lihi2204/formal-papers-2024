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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DGSEM/FV Subcell Projection, Modal Spectrum, Explicit RK4 & Ghost-Fluid (`arxiv-2403.01847`)

Lean 4 formalization of the discontinuous Galerkin spectral element method (DGSEM) with
conservative finite-volume (FV) subcell projection, shifted-Legendre modal energy decomposition,
explicit fourth-order Runge–Kutta integration (classical Butcher tableau, all four order-4 tree
conditions, `rk4Step` bridge, and 3-register accumulating realization), and Ghost-Fluid phase-flip
conservation defect from Sections 3.1–3.2 of Mossier–Jöns–Chiocchetti–Beck–Munz
(`arXiv:2403.01847v1`).

## Main declarations

- **DGSEM quadrature, Lagrange reconstruction, and conservative FV subcell projection**:
  `dgPolyNodal`, `dgPolyNodal_eval_eq_nodalReconstruct`, `natDegree_dgPolyNodal_le`,
  `dgPolyNodal_eval_node`, `dg_gaussLegendre_exact_up_to`, `fvSubcellAverage`,
  `dg_fv_subcell_conservation`, `dgPolyNodal_fv_subcell_conservation`,
  `integral_shiftedLegendreReal_mul_shiftedLegendreReal_of_ne`, `shiftedLegendreModeSqNorm`,
  `shiftedLegendreModeSqNorm_pos`, `dg_modal_parseval_L2`, `modalEnergyTotal`,
  `modalEnergyTotal_pos`, `modalTruncationEnergy`, `modalTruncationRatio`, and
  `modalTruncationRatio_mem_Icc`.
- **Classical RK4, 4th-order Butcher checks, 3-register equivalence & Ghost-Fluid defect**:
  `rk4Tableau`, `rk4Tableau_isExplicit`, `rk4Tableau_isNodeConsistent`,
  `rk4Tableau_isOrderThree`, `rk4Tableau_orderFour_conditions`, `rk4Step_eq_stageOut`,
  `rk4AccumStep`, `rk4AccumStep_def`, `rk4AccumStep_eq_rk4Step`,
  `ghostFluidCellChangeDefect`, `ghostFluidCellChangeDefect_mass_ne_zero`, and
  `ghostFluidCellChangeDefect_hllpMq_bridge`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`):
- **Section 3.1 (lines 381–400)**: DGSEM Lagrange polynomial representation on Gauss–Legendre
  nodes (`Quadrature.gaussLegendreUnitNodes`, `Lagrange.nodalReconstruct`), conservative
  polynomial-to-FV subcell projection on $N_{\mathrm{FV}}$ subcells, shifted-Legendre modal
  spectrum indicator, and explicit fourth-order Runge–Kutta stepping (note: the paper cites
  `\cite{Kennedy2003}` for low-storage explicit RK stepping; here we formalize classical 4-stage
  RK4 via `rk4Step` from `PaperLib.Analysis.Numerical.RungeKuttaFour` and its 3-register
  accumulating form `rk4AccumStep`, as genuine Williamson `2N` two-register 4th-order explicit RK
  methods require at least 5 stages).
- **Section 3.2 (lines 401–427)**: Ghost-Fluid interface coupling using interfacial Riemann
  states and phase-flip non-conservation defect $\mathrm{vol} \cdot (\mathbf{Q}^* -
  \mathbf{Q}_{\mathrm{old}})$ upon phase boundary motion.

## Formalization Notes

None for Sections 3.1–3.2.
-/

@[expose] public section

namespace Papers.arxiv_2403_01847

open scoped Polynomial

/-! ### Section 3.1: DGSEM Quadrature, Conservative FV Subcells & Modal Spectrum -/

section DGSEMAndSubcell

/-- Element-local DG nodal polynomial reconstruction on `[0, 1]` using the `(N + 1)`
Gauss–Legendre interpolation nodes `Quadrature.gaussLegendreUnitNodes N`. -/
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
noncomputable def modalEnergyTotal (N : ℕ) (uHat : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin (N + 1), uHat k ^ 2 * shiftedLegendreModeSqNorm k

/-- Highest-mode truncation energy $E_N = \hat{u}_N^2 \|P_N\|_{L^2}^2$ used by the
Mavriplis–Mossier spectral smoothness indicator. -/
noncomputable def modalTruncationEnergy (N : ℕ) (uHat : Fin (N + 1) → ℝ) : ℝ :=
  uHat (Fin.last N) ^ 2 * shiftedLegendreModeSqNorm N

/-- Spectral modal energy ratio $\mathcal{I} = E_N / E_{\mathrm{tot}}$ (totalized to `0` if
$E_{\mathrm{tot}} = 0$). -/
noncomputable def modalTruncationRatio (N : ℕ) (uHat : Fin (N + 1) → ℝ) : ℝ :=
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

/-! ### Section 3.1 & 3.2: Explicit RK4, 3-Register Accumulating Form & Ghost-Fluid Cell Flip -/

section TimeAndGhostFluid

/-- Classical explicit 4-stage, 4th-order Runge–Kutta Butcher tableau. -/
noncomputable def rk4Tableau : ButcherTableau 4 where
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
`PaperLib.Analysis.Numerical.RungeKuttaFour` coincides identically with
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
Williamson (1980) and Kennedy–Carpenter (`arXiv:2403.01847v1` cites `\cite{Kennedy2003}`), no
4-stage 4th-order explicit RK method admits a Williamson `2N` two-register realization (true `2N`
4th-order schemes require at least 5 stages). -/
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

/-- Ghost-Fluid cell phase-change conservation defect on a control volume of volume `vol`:
when convection of the phase interface $\Gamma$ flips a cell from old state `qOld` (associated
to the outgoing phase) to the interfacial Riemann star state `qStar` (for the incoming phase),
the per-component conservative defect is $\mathrm{vol} \cdot (\mathbf{Q}^* -
\mathbf{Q}_{\mathrm{old}})$. -/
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
