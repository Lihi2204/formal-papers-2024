module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.SchemeSeparation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Geometric Iteration Convergence of the Preconditioned Steepest Descent Solver

Establishes the discrete energy-error coercivity lower bound (4.29), the $O(\Delta t^2)$ initial
energy error bound, and the main geometric iterate convergence result of Theorem 4.9
(`\label{theorem:convergence-num-error}`, Equations (4.24)--(4.26)) for the preconditioned
steepest descent (PSD) solver, together with the standard-Lean-axioms disproof of the literal
constant $\ln(4 \epsilon_0^{-1})$ in Equation (4.10) and non-vacuity and
double-well equilibrium witnesses for the standing PDE hypotheses.

## Main declarations

- `Papers.arxiv_2401_16316.psdEnergy_sub_ge_norms`: discrete energy-error coercivity lower
  bound (4.29).
- `Papers.arxiv_2401_16316.psdEnergy_init_sub_sol_le_sq`: quadratic initial PSD energy bound
  $e_0 \le C_E \Delta t^2$.
- `Papers.arxiv_2401_16316.psd_iterate_convergence`: geometric convergence of the PSD iterate
  errors $q_n = \phi^{(n)} - \phi^{k+1}$ in $\nabla_h$, $H_h^{-1}$, and $H_h^1$ norms
  (Theorem 4.9 / Equations (4.24)--(4.26)).
- `Papers.arxiv_2401_16316.eq410_literal_counterexample`: mean-zero counterexample refuting the
  literal constant $\ln(4 \epsilon_0^{-1})$ in Equation (4.10) (`\label{a priori-2}`; sharp
  repair $\ln(8 \epsilon_0^{-1})$ in `abs_floryHugginsDeriv_le_of_sep`).
- `Papers.arxiv_2401_16316.standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2401_16316.doubleWell_equilibrium_witness`, and
  `Papers.arxiv_2401_16316.no_nonzero_equilibrium_of_le_two`: joint non-vacuity and
  double-well uniform equilibrium analysis (Section 1 / Section 5.2).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2):
  Section 1 (uniform equilibrium equation), Section 4, and
  Section 5.2 (double-well equilibria for $\theta_0 = 3$).

## Formalization notes

- Equation (4.10) (`\label{a priori-2}`, `psd_final.tex:803`) asserts
  $\|\ln((1+\phi)/(1-\phi))\|_\infty \le \ln(4 \epsilon_0^{-1})$ under $1 \pm \phi \ge
  \epsilon_0 / 4$; `eq410_literal_counterexample` refutes this bound for $\epsilon_0 = 1/2$ and
  mean-zero $\phi = \pm 7/8$, while `abs_floryHugginsDeriv_le_of_sep` proves the sharp bound
  $\ln(8 \epsilon_0^{-1})$.
- Section 1 (`psd_final.tex:166`) asserts existence of a nontrivial spatially uniform equilibrium
  $\phi_* \in (0, 1)$ of $\ln((1+\phi)/(1-\phi)) - \theta_0 \phi = 0$ for all $\theta_0 > 1$;
  under the Flory--Huggins normalization (1.1), this holds for $\theta_0 > 2$
  (`doubleWell_equilibrium_witness`) and fails for $\theta_0 \le 2$
  (`no_nonzero_equilibrium_of_le_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter Finset

/-! ### 1. Discrete Energy Coercivity Lower Bound (4.29) and Initial Energy Estimate -/

/-- Equation (4.29): quadratic coercivity lower bound for the PSD energy error: for any
admissible $u \in W_h$ with $|u_p| \le 1$ and critical point $\phi \in W_h$ with $|\phi_p| < 1$,
$\frac{1}{2}\|u - \phi\|_{-1,h}^2 + \frac{\varepsilon^2 \Delta t}{2}\|\nabla_h(u - \phi)\|_2^2
\le J_h(u) - J_h(\phi)$. -/
theorem psdEnergy_sub_ge_norms {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hdt : 0 ≤ dt)
    {uPrev u φ : GridFun N} (huW : inAdmissibleSet uPrev u) (hφW : inAdmissibleSet uPrev φ)
    (hu : ∀ p, |u p| ≤ 1) (hφ : ∀ p, |φ p| < 1)
    (hcrit : ∀ v : MeanZeroGrid N, psdFirstVar θ₀ ε dt uPrev φ v.1 = 0) :
    ∃ hmean : gridMean (u - φ) = 0,
      (1 / 2 : ℝ) * (hMinusOneNorm ⟨u - φ, (mem_meanZeroGrid_iff _).mpr hmean⟩) ^ 2 +
        (ε ^ 2 * dt / 2) * (gradNorm (u - φ)) ^ 2 ≤
        psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ := by
  have huMean : gridMean (u - uPrev) = 0 := (inAdmissibleSet_iff uPrev u).mp huW
  have hφMean : gridMean (φ - uPrev) = 0 := (inAdmissibleSet_iff uPrev φ).mp hφW
  have hmean : gridMean (u - φ) = 0 := by
    have heq : u - φ = (u - uPrev) - (φ - uPrev) := by ext p; simp
    rw [heq, gridMean_sub, huMean, hφMean, sub_self]
  refine ⟨hmean, ?_⟩
  let wu : MeanZeroGrid N := ⟨u - uPrev, (mem_meanZeroGrid_iff _).mpr huMean⟩
  let wφ : MeanZeroGrid N := ⟨φ - uPrev, (mem_meanZeroGrid_iff _).mpr hφMean⟩
  let wq : MeanZeroGrid N := ⟨u - φ, (mem_meanZeroGrid_iff _).mpr hmean⟩
  have hwu_toMean : toMeanZero (u - uPrev) = wu :=
    Subtype.ext (toMeanZero_val_of_mean_zero huMean)
  have hwu_split : wu = wφ + wq := by ext p; simp [wu, wφ, wq]
  have hwφ_toMean : toMeanZero (φ - uPrev) = wφ :=
    Subtype.ext (toMeanZero_val_of_mean_zero hφMean)
  have h1 : (1 / 2 : ℝ) * hMinusOneSq (u - uPrev) - (1 / 2 : ℝ) * hMinusOneSq (φ - uPrev) =
      cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (φ - uPrev))).1 (u - φ) +
        (1 / 2 : ℝ) * (hMinusOneNorm wq) ^ 2 := by
    have hwu_sq : hMinusOneSq (u - uPrev) = hMinusOneInner wu wu := by
      rw [hMinusOneSq_def, hwu_toMean]
    have hwφ_sq : hMinusOneSq (φ - uPrev) = hMinusOneInner wφ wφ := by
      rw [hMinusOneSq_def, hwφ_toMean]
    have hsym : hMinusOneInner wφ wq =
        cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (φ - uPrev))).1 (u - φ) := by
      rw [hwφ_toMean, hMinusOneInner_comm, hMinusOneInner_eq_cellInner, cellInner_comm]
    rw [hwu_sq, hwφ_sq, hwu_split, hMinusOneInner_add_left, hMinusOneInner_add_right,
      hMinusOneInner_add_right, hMinusOneInner_comm wq wφ, sq_hMinusOneNorm, hsym]
    ring
  have h2 : dt * cellInner (fun p ↦ floryHugginsDeriv (φ p)) (u - φ) ≤
      dt * cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) -
        dt * cellInner (fun p ↦ floryHugginsPotential (φ p)) (fun _ ↦ 1) := by
    have hle := cellInner_le_cellInner_of_nonneg
      (u := fun p ↦ floryHugginsDeriv (φ p) * (u p - φ p))
      (v := fun p ↦ floryHugginsPotential (u p) - floryHugginsPotential (φ p))
      (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) fun p ↦ by
        have hup := abs_le.mp (hu p)
        have hφp := abs_lt.mp (hφ p)
        exact floryHugginsPotential_sub_ge hup.1 hup.2 hφp.1 hφp.2
    have hleft : cellInner (fun p ↦ floryHugginsDeriv (φ p)) (u - φ) =
        cellInner (fun p ↦ floryHugginsDeriv (φ p) * (u p - φ p)) (fun _ ↦ 1) := by
      rw [cellInner_def, cellInner_def]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by simp [mul_one]
    have hright : cellInner (fun p ↦ floryHugginsPotential (u p) - floryHugginsPotential (φ p))
        (fun _ ↦ 1) =
        cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) -
          cellInner (fun p ↦ floryHugginsPotential (φ p)) (fun _ ↦ 1) := by
      rw [← cellInner_sub_left]; rfl
    have hle' : cellInner (fun p ↦ floryHugginsDeriv (φ p)) (u - φ) ≤
        cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) -
          cellInner (fun p ↦ floryHugginsPotential (φ p)) (fun _ ↦ 1) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle' hdt
    linarith
  have h3 : (ε ^ 2 * dt / 2) * (gradNorm u) ^ 2 - (ε ^ 2 * dt / 2) * (gradNorm φ) ^ 2 =
      ε ^ 2 * dt * edgeInner (discreteGrad φ) (discreteGrad (u - φ)) +
        (ε ^ 2 * dt / 2) * (gradNorm (u - φ)) ^ 2 := by
    have hu_split : u = φ + (u - φ) := (add_sub_cancel φ u).symm
    have hgrad : (gradNorm u) ^ 2 - (gradNorm φ) ^ 2 =
        2 * edgeInner (discreteGrad φ) (discreteGrad (u - φ)) + (gradNorm (u - φ)) ^ 2 := by
      rw [sq_gradNorm, sq_gradNorm, sq_gradNorm]
      conv_lhs => rw [hu_split]
      simp only [edgeInner_grad_add_left, edgeInner_grad_add_right]
      rw [edgeInner_grad_comm (u - φ) φ]
      ring
    linear_combination (ε ^ 2 * dt / 2) * hgrad
  have h4 : cellInner (fun p ↦ θ₀ * dt * uPrev p) u -
      cellInner (fun p ↦ θ₀ * dt * uPrev p) φ =
      cellInner (fun p ↦ θ₀ * dt * uPrev p) (u - φ) :=
    (cellInner_sub_right _ u φ).symm
  have hcrit0 : psdFirstVar θ₀ ε dt uPrev φ (u - φ) = 0 := hcrit wq
  rw [psdFirstVar_def] at hcrit0
  rw [psdEnergy_def, psdEnergy_def]
  linarith

private lemma floryHugginsDeriv_hasDerivAt_local {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt floryHugginsDeriv (floryHugginsSecondDeriv s) s := by
  have heq : floryHugginsDeriv = fun x ↦ Real.log (1 + x) - Real.log (1 - x) :=
    funext floryHugginsDeriv_def
  rw [heq, floryHugginsSecondDeriv_def]
  have hp : 0 < 1 + s := by linarith
  have hm : 0 < 1 - s := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
  convert (ha.log hp.ne').sub (hb.log hm.ne') using 1
  field_simp [hp.ne', hm.ne']
  ring

private lemma abs_floryHugginsDeriv_sub_le_of_sep {ε₀ a b : ℝ} (hε₀ : 0 < ε₀)
    (ha : ε₀ / 2 ≤ 1 + a ∧ ε₀ / 2 ≤ 1 - a) (hb : ε₀ / 2 ≤ 1 + b ∧ ε₀ / 2 ≤ 1 - b) :
    |floryHugginsDeriv a - floryHugginsDeriv b| ≤ (8 * ε₀⁻¹) * |a - b| := by
  let K : Set ℝ := Icc (-1 + ε₀ / 4) (1 - ε₀ / 4)
  have ha_mem : a ∈ K := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb_mem : b ∈ K := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hderiv : ∀ x ∈ K, HasDerivAt floryHugginsDeriv (floryHugginsSecondDeriv x) x :=
    fun x hx ↦ floryHugginsDeriv_hasDerivAt_local (by linarith [hx.1]) (by linarith [hx.2])
  have hbd : ∀ x ∈ K, |floryHugginsSecondDeriv x| ≤ 8 * ε₀⁻¹ := fun x hx ↦ by
    have hpos : 0 < floryHugginsSecondDeriv x :=
      floryHugginsSecondDeriv_pos (by linarith [hx.1]) (by linarith [hx.2])
    rw [abs_of_pos hpos]
    exact floryHugginsSecondDeriv_le_eight_inv hε₀ (by linarith [hx.1]) (by linarith [hx.2])
  rcases lt_trichotomy b a with hba | rfl | hab
  · have hcont : ContinuousOn floryHugginsDeriv (Icc b a) := fun x hx ↦
      (hderiv x ⟨le_trans hb_mem.1 hx.1, le_trans hx.2 ha_mem.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope floryHugginsDeriv floryHugginsSecondDeriv
      hba hcont fun x hx ↦ hderiv x ⟨le_trans hb_mem.1 hx.1.le, le_trans hx.2.le ha_mem.2⟩
    have hpos : 0 < a - b := sub_pos.mpr hba
    have hq : |floryHugginsDeriv a - floryHugginsDeriv b| =
        |floryHugginsSecondDeriv ξ| * |a - b| := by
      rw [← div_mul_cancel₀ (floryHugginsDeriv a - floryHugginsDeriv b) hpos.ne',
        hξ_eq, abs_mul, abs_of_pos hpos]
    rw [hq]
    exact mul_le_mul_of_nonneg_right
      (hbd ξ ⟨le_trans hb_mem.1 hξ.1.le, le_trans hξ.2.le ha_mem.2⟩) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn floryHugginsDeriv (Icc a b) := fun x hx ↦
      (hderiv x ⟨le_trans ha_mem.1 hx.1, le_trans hx.2 hb_mem.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope floryHugginsDeriv floryHugginsSecondDeriv
      hab hcont fun x hx ↦ hderiv x ⟨le_trans ha_mem.1 hx.1.le, le_trans hx.2.le hb_mem.2⟩
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hq : |floryHugginsDeriv a - floryHugginsDeriv b| =
        |floryHugginsSecondDeriv ξ| * |a - b| := by
      rw [abs_sub_comm (floryHugginsDeriv a), abs_sub_comm a b,
        ← div_mul_cancel₀ (floryHugginsDeriv b - floryHugginsDeriv a) hpos.ne',
        hξ_eq, abs_mul, abs_of_pos hpos]
    rw [hq]
    exact mul_le_mul_of_nonneg_right
      (hbd ξ ⟨le_trans ha_mem.1 hξ.1.le, le_trans hξ.2.le hb_mem.2⟩) (abs_nonneg _)

/-- Quadratic initial PSD energy error bound: for $e_0 = J_h(\phi^k) - J_h(\phi^{k+1})$, under
strict separation $1 \pm \phi^m \ge \epsilon_0 / 2$ and the single-step increment bounds of
`convexSplittingSeq_diff_bounds`, $e_0 \le C_E \Delta t^2$ with $C_E > 0$ independent of
$k, h, \Delta t$. -/
theorem psdEnergy_init_sub_sol_le_sq {θ₀ ε T ε₀ C_L C_U : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hε₀ : 0 < ε₀) (hCL : 0 < C_L) {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) (hsep : HasStrictSeparation T ε₀ Φ) :
    ∃ (K₀ : ℕ) (C_E : ℝ), 0 < C_E ∧ ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt →
      C_L * meshSize (2 * K + 1) ≤ dt → dt ≤ C_U * meshSize (2 * K + 1) →
      ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) * dt ≤ T) →
        let N : ℕ := 2 * K + 1
        let φ := convexSplittingSeq θ₀ ε dt (gridSample (N := N) (fourierProj K 4 (Φ 0)))
        psdEnergy θ₀ ε dt (φ k) (φ k) - psdEnergy θ₀ ε dt (φ k) (φ (k + 1)) ≤ C_E * dt ^ 2 := by
  obtain ⟨K_sep, hsep_seq⟩ :=
    convexSplittingSeq_strict_separation hε hT hε₀ hCL hR hd hpde hsep
  obtain ⟨K_diff, C_d1, C_d2, C_d3, hCd1, hCd2, hCd3, hdiff_bd⟩ :=
    convexSplittingSeq_diff_bounds (C_U := C_U) hε hT hε₀ hCL hR hd hpde hsep
  let target_h : ℝ := min 1 (1 / max C_U 1)
  have htarget_pos : 0 < target_h := by positivity
  obtain ⟨K_mesh, hK_mesh_lt⟩ := exists_nat_one_div_lt htarget_pos
  let K₀ : ℕ := max (max K_sep K_diff) K_mesh
  let C_E : ℝ :=
    C_d1 ^ 2 + 16 * ε₀⁻¹ * C_d2 ^ 2 * (1 + C_L⁻¹) + 2 * ε ^ 2 * C_d3 ^ 2 * (1 + C_L⁻¹) + 1
  refine ⟨K₀, C_E, by positivity, fun K hK dt hdt hlinL hlinU k hk1 ↦ ?_⟩
  have hK_sep : K ≥ K_sep := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_diff : K ≥ K_diff := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK_mesh : K ≥ K_mesh := (le_max_right _ _).trans hK
  intro N φ
  let h : ℝ := meshSize N
  have hh_pos : 0 < h := meshSize_pos N
  have hh_lt : h < target_h := by
    have hm1 : h ≤ 1 / ((K_mesh : ℝ) + 1) := by
      rw [show h = meshSize (2 * K + 1) from rfl, meshSize_eq, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (by omega : K_mesh + 1 ≤ 2 * K + 1)
    exact hm1.trans_lt hK_mesh_lt
  have hh1 : h ≤ 1 := hh_lt.le.trans (min_le_left _ _)
  have hdt1 : dt ≤ 1 := by
    have hmax_pos : 0 < max C_U 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc dt ≤ C_U * h := hlinU
      _ ≤ max C_U 1 * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le
      _ ≤ max C_U 1 * (1 / max C_U 1) :=
          mul_le_mul_of_nonneg_left (hh_lt.le.trans (min_le_right _ _)) hmax_pos.le
      _ = 1 := mul_one_div_cancel hmax_pos.ne'
  have hk_T : (k : ℝ) * dt ≤ T := by
    have hle : (k : ℝ) * dt ≤ ((k + 1 : ℕ) : ℝ) * dt :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hdt.le
    exact hle.trans hk1
  have hsep_k : ∀ p, ε₀ / 2 ≤ 1 + φ k p ∧ ε₀ / 2 ≤ 1 - φ k p :=
    hsep_seq K hK_sep hdt hlinL hlinU k hk_T
  have hsep_k1 : ∀ p, ε₀ / 2 ≤ 1 + φ (k + 1) p ∧ ε₀ / 2 ≤ 1 - φ (k + 1) p :=
    hsep_seq K hK_sep hdt hlinL hlinU (k + 1) hk1
  have hk_lt1 : ∀ p, |φ k p| < 1 := fun p ↦
    abs_lt.mpr ⟨by linarith [(hsep_k p).1], by linarith [(hsep_k p).2]⟩
  have hk1_lt1 : ∀ p, |φ (k + 1) p| < 1 := fun p ↦
    abs_lt.mpr ⟨by linarith [(hsep_k1 p).1], by linarith [(hsep_k1 p).2]⟩
  have hmean0 : |gridMean (gridSample (N := N) (fourierProj K 4 (Φ 0)))| < 1 := by
    have h0_lt1 : ∀ p, |gridSample (N := N) (fourierProj K 4 (Φ 0)) p| < 1 := fun p ↦ by
      have hs := hsep_seq K hK_sep hdt hlinL hlinU 0 (by simp [hT.le]) p
      rw [convexSplittingSeq_zero] at hs
      exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (abs_gridMean_le_l2Norm _).trans_lt
      ((l2Norm_le_linfNorm _).trans_lt ((linfNorm_lt_iff _).mpr h0_lt1))
  have hstep_k : IsConvexSplittingStep θ₀ ε dt (φ k) (φ (k + 1)) :=
    (convexSplittingSeq_step hε hdt hmean0 k).1
  obtain ⟨hadm_k1, hcrit_k1⟩ := (isConvexSplittingStep_iff_psdFirstVar_zero hdt.ne').mp hstep_k
  have hadm_k : inAdmissibleSet (φ k) (φ k) := by
    rw [inAdmissibleSet_iff, sub_self, gridMean_zero]
  have hconv := psdEnergy_sub_ge_firstVar (θ₀ := θ₀) (ε := ε) hdt.le hadm_k1 hadm_k
    (fun p ↦ le_of_lt (hk1_lt1 p)) hk_lt1
  have he_le_first : psdEnergy θ₀ ε dt (φ k) (φ k) - psdEnergy θ₀ ε dt (φ k) (φ (k + 1)) ≤
      psdFirstVar θ₀ ε dt (φ k) (φ k) (φ k - φ (k + 1)) := by
    have hneg : psdFirstVar θ₀ ε dt (φ k) (φ k) (φ (k + 1) - φ k) =
        -psdFirstVar θ₀ ε dt (φ k) (φ k) (φ k - φ (k + 1)) := by
      have heq : φ (k + 1) - φ k = (-1 : ℝ) • (φ k - φ (k + 1)) := by ext p; simp
      rw [heq, psdFirstVar_def, psdFirstVar_def, cellInner_smul_right, cellInner_smul_right,
        cellInner_smul_right, edgeInner_grad_smul_right]
      ring
    linarith
  obtain ⟨hm_diff, hm1_diff, hl2_diff, hgrad_diff⟩ :=
    hdiff_bd K hK_diff hdt hlinL hlinU k hk1
  let diff := φ (k + 1) - φ k
  let diffMZ : MeanZeroGrid N := ⟨diff, (mem_meanZeroGrid_iff _).mpr hm_diff⟩
  have hneg_diff : φ k - φ (k + 1) = -diff := by ext p; simp [diff]
  have hcrit_neg : psdFirstVar θ₀ ε dt (φ k) (φ (k + 1)) (φ k - φ (k + 1)) = 0 := by
    have hm_neg : gridMean (φ k - φ (k + 1)) = 0 := by
      rw [hneg_diff, show -diff = (-1 : ℝ) • diff from by ext p; simp, gridMean_smul, hm_diff,
        mul_zero]
    exact hcrit_k1 ⟨φ k - φ (k + 1), (mem_meanZeroGrid_iff _).mpr hm_neg⟩
  have he_expand : psdFirstVar θ₀ ε dt (φ k) (φ k) (φ k - φ (k + 1)) -
        psdFirstVar θ₀ ε dt (φ k) (φ (k + 1)) (φ k - φ (k + 1)) =
      (hMinusOneNorm diffMZ) ^ 2 +
        dt * cellInner (fun p ↦ floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p))
          (φ k - φ (k + 1)) +
        ε ^ 2 * dt * (gradNorm diff) ^ 2 := by
    have hz_inv : toMeanZero (φ k - φ k) = 0 := by
      ext p; simp [gridMean_zero]
    have hdiff_to : toMeanZero (φ (k + 1) - φ k) = diffMZ :=
      Subtype.ext (toMeanZero_val_of_mean_zero hm_diff)
    have ht1 : cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (φ k - φ k))).1
          (φ k - φ (k + 1)) -
        cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (φ (k + 1) - φ k))).1
          (φ k - φ (k + 1)) = (hMinusOneNorm diffMZ) ^ 2 := by
      rw [hz_inv, map_zero, ZeroMemClass.coe_zero, cellInner_zero_left, zero_sub, hdiff_to,
        hneg_diff, cellInner_neg_right, neg_neg, cellInner_comm]
      change cellInner diffMZ.1 (weightedInvElliptic (unitEdgeCoeff N) diffMZ).1 =
        (hMinusOneNorm diffMZ) ^ 2
      rw [← hMinusOneInner_eq_cellInner, sq_hMinusOneNorm]
    have ht2 : cellInner (fun p ↦ floryHugginsDeriv (φ k p)) (φ k - φ (k + 1)) -
        cellInner (fun p ↦ floryHugginsDeriv (φ (k + 1) p)) (φ k - φ (k + 1)) =
        cellInner (fun p ↦ floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p))
          (φ k - φ (k + 1)) :=
      (cellInner_sub_left _ _ _).symm
    have ht3 : edgeInner (discreteGrad (φ k)) (discreteGrad (φ k - φ (k + 1))) -
        edgeInner (discreteGrad (φ (k + 1))) (discreteGrad (φ k - φ (k + 1))) =
        (gradNorm diff) ^ 2 := by
      rw [← edgeInner_grad_sub_left, hneg_diff, edgeInner_grad_neg_left,
        edgeInner_grad_neg_right, neg_neg, sq_gradNorm]
    rw [psdFirstVar_def, psdFirstVar_def]
    linear_combination ht1 + dt * ht2 + (ε ^ 2 * dt) * ht3
  have hfh_term : cellInner (fun p ↦ floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p))
      (φ k - φ (k + 1)) ≤ (8 * ε₀⁻¹) * (l2Norm diff) ^ 2 := by
    have hpt : ∀ p : GridIdx N,
        (floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p)) * (φ k p - φ (k + 1) p) ≤
          (8 * ε₀⁻¹) * (diff p * diff p) := fun p ↦ by
      have hlip := abs_floryHugginsDeriv_sub_le_of_sep hε₀ (hsep_k p) (hsep_k1 p)
      have h1 : (floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p)) *
          (φ k p - φ (k + 1) p) ≤
          |floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p)| *
            |φ k p - φ (k + 1) p| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 := mul_le_mul_of_nonneg_right hlip (abs_nonneg (φ k p - φ (k + 1) p))
      have hsq_eq : |φ k p - φ (k + 1) p| * |φ k p - φ (k + 1) p| = diff p * diff p := by
        rw [← sq, sq_abs]
        change (φ k p - φ (k + 1) p) ^ 2 = (φ (k + 1) p - φ k p) * (φ (k + 1) p - φ k p)
        ring
      have h2' : |floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p)| *
          |φ k p - φ (k + 1) p| ≤ (8 * ε₀⁻¹) * (diff p * diff p) := by
        calc |floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p)| *
              |φ k p - φ (k + 1) p|
            ≤ (8 * ε₀⁻¹ * |φ k p - φ (k + 1) p|) * |φ k p - φ (k + 1) p| := h2
          _ = (8 * ε₀⁻¹) * (|φ k p - φ (k + 1) p| * |φ k p - φ (k + 1) p|) := by ring
          _ = (8 * ε₀⁻¹) * (diff p * diff p) := by rw [hsq_eq]
      exact h1.trans h2'
    rw [cellInner_def, sq_l2Norm, cellInner_def]
    calc (meshSize N) ^ 2 * ∑ p : GridIdx N,
          (floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p)) * (φ k - φ (k + 1)) p
        ≤ (meshSize N) ^ 2 * ∑ p : GridIdx N, (8 * ε₀⁻¹) * (diff p * diff p) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (sq_nonneg _)
      _ = (8 * ε₀⁻¹) * ((meshSize N) ^ 2 * ∑ p : GridIdx N, diff p * diff p) := by
          rw [← Finset.mul_sum]; ring
  have h_le_dt : h ≤ C_L⁻¹ * dt := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀' hCL).mpr hlinL
  have hl2_sq : (l2Norm diff) ^ 2 ≤ 2 * C_d2 ^ 2 * (1 + C_L⁻¹) * dt := by
    have hsq1 := pow_le_pow_left₀ (l2Norm_nonneg _) hl2_diff 2
    have hpow1 : (dt ^ (3 / 4 : ℝ)) ^ 2 = dt ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (dt ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hdt.le]
      congr 1; norm_num
    have hpow2 : (h ^ (7 / 4 : ℝ)) ^ 2 = h ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (h ^ (7 / 4 : ℝ)) 2, ← Real.rpow_mul hh_pos.le]
      congr 1; norm_num
    have hdt_32 : dt ^ (3 / 2 : ℝ) ≤ dt := by
      calc dt ^ (3 / 2 : ℝ) ≤ dt ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hdt hdt1 (by norm_num)
        _ = dt := Real.rpow_one dt
    have hh_72 : h ^ (7 / 2 : ℝ) ≤ C_L⁻¹ * dt := by
      have h1 : h ^ (7 / 2 : ℝ) ≤ h ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
      rw [Real.rpow_one] at h1
      exact h1.trans h_le_dt
    have hsum_sq : (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) ^ 2 ≤
        2 * ((dt ^ (3 / 4 : ℝ)) ^ 2 + (h ^ (7 / 4 : ℝ)) ^ 2) := by
      linarith only [sq_nonneg (dt ^ (3 / 4 : ℝ) - h ^ (7 / 4 : ℝ))]
    have hsq2 : (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) ^ 2 ≤ 2 * (1 + C_L⁻¹) * dt := by
      rw [hpow1, hpow2] at hsum_sq
      linarith only [hsum_sq, hdt_32, hh_72]
    calc (l2Norm diff) ^ 2 ≤ (C_d2 * (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ))) ^ 2 := hsq1
      _ = C_d2 ^ 2 * (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) ^ 2 := by ring
      _ ≤ C_d2 ^ 2 * (2 * (1 + C_L⁻¹) * dt) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
      _ = 2 * C_d2 ^ 2 * (1 + C_L⁻¹) * dt := by ring
  have hgrad_sq : (gradNorm diff) ^ 2 ≤ 2 * C_d3 ^ 2 * (1 + C_L⁻¹) * dt := by
    have hsq1 := pow_le_pow_left₀ (gradNorm_nonneg _) hgrad_diff 2
    have hpow1 : (dt ^ (1 / 2 : ℝ)) ^ 2 = dt := by
      rw [← Real.rpow_natCast (dt ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hdt.le]
      norm_num
    have hpow2 : (h ^ (3 / 2 : ℝ)) ^ 2 = h ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast (h ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hh_pos.le]
      norm_num
    have hh_3 : h ^ (3 : ℝ) ≤ C_L⁻¹ * dt := by
      have h1 : h ^ (3 : ℝ) ≤ h ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
      rw [Real.rpow_one] at h1
      exact h1.trans h_le_dt
    have hsum_sq : (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) ^ 2 ≤
        2 * ((dt ^ (1 / 2 : ℝ)) ^ 2 + (h ^ (3 / 2 : ℝ)) ^ 2) := by
      linarith only [sq_nonneg (dt ^ (1 / 2 : ℝ) - h ^ (3 / 2 : ℝ))]
    have hsq2 : (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) ^ 2 ≤ 2 * (1 + C_L⁻¹) * dt := by
      rw [hpow1, hpow2] at hsum_sq
      linarith only [hsum_sq, hh_3]
    calc (gradNorm diff) ^ 2 ≤ (C_d3 * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ))) ^ 2 := hsq1
      _ = C_d3 ^ 2 * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) ^ 2 := by ring
      _ ≤ C_d3 ^ 2 * (2 * (1 + C_L⁻¹) * dt) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
      _ = 2 * C_d3 ^ 2 * (1 + C_L⁻¹) * dt := by ring
  have hm1_sq : (hMinusOneNorm diffMZ) ^ 2 ≤ C_d1 ^ 2 * dt ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (hMinusOneNorm_nonneg _) hm1_diff 2
    exact hsq1.trans_eq (by ring)
  have ht2_dt : dt * cellInner (fun p ↦ floryHugginsDeriv (φ k p) - floryHugginsDeriv (φ (k + 1) p))
      (φ k - φ (k + 1)) ≤ (16 * ε₀⁻¹ * C_d2 ^ 2 * (1 + C_L⁻¹)) * dt ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (hfh_term.trans (mul_le_mul_of_nonneg_left hl2_sq (by positivity))) hdt.le
    linarith only [hmul]
  have ht3_dt : ε ^ 2 * dt * (gradNorm diff) ^ 2 ≤
      (2 * ε ^ 2 * C_d3 ^ 2 * (1 + C_L⁻¹)) * dt ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ ε ^ 2 * dt)
    linarith only [hmul]
  have hce_le : psdFirstVar θ₀ ε dt (φ k) (φ k) (φ k - φ (k + 1)) ≤ C_E * dt ^ 2 := by
    have h0_nn : 0 ≤ dt ^ 2 := sq_nonneg dt
    dsimp [C_E]
    linarith only [he_expand, hcrit_neg, hm1_sq, ht2_dt, ht3_dt, h0_nn]
  exact he_le_first.trans hce_le

/-! ### 2. Geometric Iterate Convergence Theorem (Theorem 4.9) -/

private lemma rpow_one_half_div_one_eighth_le {h r : ℝ} (hh : 0 < h)
    (hr : 0 < r) (hr1 : r ≤ 1) (hhr : h ≤ r ^ 3) :
    Real.sqrt h / h ^ (1 / 8 : ℝ) ≤ r := by
  have h1 : Real.sqrt h / h ^ (1 / 8 : ℝ) = h ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hh]
    congr 1; norm_num
  have hpow38 : (h ^ (3 / 8 : ℝ)) ^ 8 = h ^ 3 := by
    rw [← Real.rpow_natCast (h ^ (3 / 8 : ℝ)) 8, ← Real.rpow_mul hh.le]
    norm_num
  have h3_le : h ^ 3 ≤ r ^ 8 := by
    calc h ^ 3 ≤ (r ^ 3) ^ 3 := pow_le_pow_left₀ hh.le hhr 3
      _ = r ^ 9 := by ring
      _ = r ^ 8 * r := by ring
      _ ≤ r ^ 8 * 1 := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr.le 8)
      _ = r ^ 8 := mul_one _
  rw [h1]
  exact le_of_pow_le_pow_left₀ (by norm_num) hr.le (hpow38.symm ▸ h3_le)

/-- Theorem 4.9 (`\label{theorem:convergence-num-error}`, Equations (4.24)--(4.26)):
under regularity $\Phi \in \mathcal{R}$, strict separation $1 \pm \Phi \ge \epsilon_0$, and a linear
mesh-time refinement $C_L h \le \Delta t \le C_U h$ with $h, \Delta t$ sufficiently small, the PSD
iterate errors $q_n = \phi^{(n)} - \phi^{k+1}$ converge geometrically at rate
$\rho = 1 - (2 C_{\mathrm{UB}} C_{\mathrm{D2}})^{-1} \in (0, 1)$ in the $\nabla_h$, $H_h^{-1}$,
and $H_h^1$ norms. -/
theorem psd_iterate_convergence {θ₀ ε T ε₀ C_L C_U : ℝ} (hθ₀ : 0 < θ₀) (hε : 0 < ε) (hT : 0 < T)
    (hε₀ : 0 < ε₀) (hCL : 0 < C_L) {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) (hsep : HasStrictSeparation T ε₀ Φ) :
    ∃ (K₀ : ℕ) (C_R : ℝ), 0 < C_R ∧
      (∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt → C_L * meshSize (2 * K + 1) ≤ dt →
        dt ≤ C_U * meshSize (2 * K + 1) → ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) * dt ≤ T) →
          let N : ℕ := 2 * K + 1
          let φ := convexSplittingSeq θ₀ ε dt (gridSample (N := N) (fourierProj K 4 (Φ 0)))
          rkQuantity θ₀ ε (φ k) (φ (k + 1)) ≤
            C_R * (dt ^ (1 / 2 : ℝ) + (meshSize N) ^ (3 / 2 : ℝ))) ∧
      ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt → C_L * meshSize (2 * K + 1) ≤ dt →
        dt ≤ C_U * meshSize (2 * K + 1) → ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) * dt ≤ T) →
          let N : ℕ := 2 * K + 1
          let φ := convexSplittingSeq θ₀ ε dt (gridSample (N := N) (fourierProj K 4 (Φ 0)))
          let iter := psdIter θ₀ ε dt (φ k)
          let q : ℕ → GridFun N := fun n ↦ iter n - φ (k + 1)
          let ρ : ℝ := psdContractionRate ε₀ ε dt
          1 / (2 * psdUpperConst ε dt * psdSecondVarConst ε₀ ε dt) < 1 ∧
          ∀ n : ℕ, ∃ hqm : gridMean (q n) = 0,
            (gradNorm (q n)) ^ 2 ≤
              (2 * C_R / ε ^ 2) * ρ ^ n * (dt ^ (1 / 2 : ℝ) + (meshSize N) ^ (3 / 2 : ℝ)) ∧
            (hMinusOneNorm ⟨q n, (mem_meanZeroGrid_iff _).mpr hqm⟩) ^ 2 ≤
              ρ ^ n * (dt ^ (3 / 2 : ℝ) + (meshSize N) ^ (3 / 2 : ℝ)) ∧
            (h1Norm (q n)) ^ 2 ≤
              ((ε ^ 2 + 2 * C_R) / (2 * ε ^ 2)) * ρ ^ n *
                (dt ^ (1 / 2 : ℝ) + (meshSize N) ^ (3 / 2 : ℝ)) := by
  obtain ⟨K_rk, C_R, hCR_pos, hrk⟩ := rkQuantity_bound hθ₀ hε hT hε₀ hCL hR hd hpde hsep
  obtain ⟨K_sep, hsep_seq⟩ :=
    convexSplittingSeq_strict_separation hε hT hε₀ hCL hR hd hpde hsep
  obtain ⟨K_init, C_E, hCE_pos, hinit⟩ :=
    psdEnergy_init_sub_sol_le_sq hε hT hε₀ hCL hR hd hpde hsep
  let M_inv : ℝ := invConst (1 / 8 : ℝ)
  have hMinv : 0 < M_inv := invConst_pos (by norm_num)
  let B_sep : ℝ := M_inv * Real.sqrt (2 * C_E / ε ^ 2) * Real.sqrt (max C_U 1) + 1
  have hBsep_pos : 0 < B_sep := by positivity
  let r : ℝ := min 1 (ε₀ / (4 * B_sep))
  have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  let dt_cap : ℝ := min 1 (min (1 / (2 * C_E)) (min (C_R / C_E) ((ε ^ 2 + 2 * C_R) / (5 * C_E))))
  have hdt_cap_pos : 0 < dt_cap := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  let target_h : ℝ := min (r ^ 3) (dt_cap ^ 2 / max C_U 1)
  have htarget_pos : 0 < target_h := by positivity
  obtain ⟨K_mesh, hK_mesh_lt⟩ := exists_nat_one_div_lt htarget_pos
  let K₀ : ℕ := max (max K_rk K_sep) (max K_init K_mesh)
  refine ⟨K₀, C_R, hCR_pos,
    fun K hK dt hdt hlinL hlinU k hk1 ↦
      hrk K (((le_max_left _ _).trans (le_max_left _ _)).trans hK) hdt hlinL hlinU k hk1,
    fun K hK dt hdt hlinL hlinU k hk1 ↦ ?_⟩
  have hK_rk : K ≥ K_rk := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_sep : K ≥ K_sep := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK_init : K ≥ K_init := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK_mesh : K ≥ K_mesh := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  intro N φ iter q ρ
  let h : ℝ := meshSize N
  have hh_pos : 0 < h := meshSize_pos N
  have hh_lt : h < target_h := by
    have hm1 : h ≤ 1 / ((K_mesh : ℝ) + 1) := by
      rw [show h = meshSize (2 * K + 1) from rfl, meshSize_eq, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (by omega : K_mesh + 1 ≤ 2 * K + 1)
    exact hm1.trans_lt hK_mesh_lt
  have hh_le_r3 : h ≤ r ^ 3 := hh_lt.le.trans (min_le_left _ _)
  have hrt_inv : Real.sqrt h / h ^ (1 / 8 : ℝ) ≤ r :=
    rpow_one_half_div_one_eighth_le hh_pos hr_pos hr_le1 hh_le_r3
  have hdt_rt_le : Real.sqrt dt ≤ dt_cap := by
    have hmax_pos : 0 < max C_U 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hdt_le : dt ≤ dt_cap ^ 2 := by
      calc dt ≤ C_U * h := hlinU
        _ ≤ max C_U 1 * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le
        _ ≤ max C_U 1 * (dt_cap ^ 2 / max C_U 1) :=
            mul_le_mul_of_nonneg_left (hh_lt.le.trans (min_le_right _ _)) hmax_pos.le
        _ = dt_cap ^ 2 := mul_div_cancel₀ _ hmax_pos.ne'
    rw [← Real.sqrt_sq hdt_cap_pos.le]
    exact Real.sqrt_le_sqrt hdt_le
  have hdt1 : dt ≤ 1 := by
    have h1 : Real.sqrt dt ≤ 1 := hdt_rt_le.trans (min_le_left _ _)
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg dt) h1 2
    rwa [Real.sq_sqrt hdt.le, one_pow] at h2
  have hrate := psdContractionRate_pos_and_lt_one hε₀ hε hdt
  have hrate_nonneg : 0 ≤ ρ := hrate.1.le
  refine ⟨by
    have hpos := hrate.1
    rw [psdContractionRate_def] at hpos
    linarith only [hpos], ?_⟩
  have hk_T : (k : ℝ) * dt ≤ T := by
    have hle : (k : ℝ) * dt ≤ ((k + 1 : ℕ) : ℝ) * dt :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hdt.le
    exact hle.trans hk1
  have hsep_k : ∀ p, ε₀ / 2 ≤ 1 + φ k p ∧ ε₀ / 2 ≤ 1 - φ k p :=
    hsep_seq K hK_sep hdt hlinL hlinU k hk_T
  have hsep_k1 : ∀ p, ε₀ / 2 ≤ 1 + φ (k + 1) p ∧ ε₀ / 2 ≤ 1 - φ (k + 1) p :=
    hsep_seq K hK_sep hdt hlinL hlinU (k + 1) hk1
  have hφk_lt1 : ∀ p, |φ k p| < 1 := fun p ↦
    abs_lt.mpr ⟨by linarith [(hsep_k p).1], by linarith [(hsep_k p).2]⟩
  have hφk1_lt1 : ∀ p, |φ (k + 1) p| < 1 := fun p ↦
    abs_lt.mpr ⟨by linarith [(hsep_k1 p).1], by linarith [(hsep_k1 p).2]⟩
  have hmean0 : |gridMean (gridSample (N := N) (fourierProj K 4 (Φ 0)))| < 1 := by
    have h0_lt1 : ∀ p, |gridSample (N := N) (fourierProj K 4 (Φ 0)) p| < 1 := fun p ↦ by
      have hs := hsep_seq K hK_sep hdt hlinL hlinU 0 (by simp [hT.le]) p
      rw [convexSplittingSeq_zero] at hs
      exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (abs_gridMean_le_l2Norm _).trans_lt
      ((l2Norm_le_linfNorm _).trans_lt ((linfNorm_lt_iff _).mpr h0_lt1))
  have hstep_k : IsConvexSplittingStep θ₀ ε dt (φ k) (φ (k + 1)) :=
    (convexSplittingSeq_step hε hdt hmean0 k).1
  obtain ⟨hφk1_adm, hφk1_crit⟩ := (isConvexSplittingStep_iff_psdFirstVar_zero hdt.ne').mp hstep_k
  have he0_le : psdEnergy θ₀ ε dt (φ k) (φ k) - psdEnergy θ₀ ε dt (φ k) (φ (k + 1)) ≤
      C_E * dt ^ 2 :=
    hinit K hK_init hdt hlinL hlinU k hk1
  have he_anti : ∀ m : ℕ, psdEnergy θ₀ ε dt (φ k) (iter m) ≤
      psdEnergy θ₀ ε dt (φ k) (φ k) := fun m ↦ by
    induction m with
    | zero => simp [iter, psdIter_zero]
    | succ j ih =>
      exact (psdIter_energy_antitone hε hdt hφk_lt1 j).trans ih
  have hm_norm_lb : ∀ m : ℕ, ∃ hm_q : gridMean (q m) = 0,
      (1 / 2 : ℝ) * (hMinusOneNorm ⟨q m, (mem_meanZeroGrid_iff _).mpr hm_q⟩) ^ 2 +
        (ε ^ 2 * dt / 2) * (gradNorm (q m)) ^ 2 ≤
        psdEnergy θ₀ ε dt (φ k) (iter m) - psdEnergy θ₀ ε dt (φ k) (φ (k + 1)) := fun m ↦
    psdEnergy_sub_ge_norms hdt.le (psdIter_inAdmissibleSet θ₀ ε dt (φ k) m) hφk1_adm
      (fun p ↦ le_of_lt (psdIter_linfNorm_lt_one hε hdt hφk_lt1 m p)) hφk1_lt1 hφk1_crit
  have hsep_iter : ∀ m : ℕ, ∀ p : GridIdx N, ε₀ / 4 ≤ 1 + iter m p ∧ ε₀ / 4 ≤ 1 - iter m p := by
    intro m p
    obtain ⟨hm_q, hlb⟩ := hm_norm_lb m
    have he_m : psdEnergy θ₀ ε dt (φ k) (iter m) - psdEnergy θ₀ ε dt (φ k) (φ (k + 1)) ≤
        C_E * dt ^ 2 := by
      linarith [he_anti m, he0_le]
    have hgrad_sq : (gradNorm (q m)) ^ 2 ≤ (2 * C_E / ε ^ 2) * dt := by
      have hh_nn : 0 ≤ (1 / 2 : ℝ) *
          (hMinusOneNorm ⟨q m, (mem_meanZeroGrid_iff _).mpr hm_q⟩) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have h1 : (ε ^ 2 * dt / 2) * (gradNorm (q m)) ^ 2 ≤ C_E * dt ^ 2 := by linarith
      have hden : 0 < ε ^ 2 * dt / 2 := by positivity
      have h2 : (gradNorm (q m)) ^ 2 ≤ (C_E * dt ^ 2) / (ε ^ 2 * dt / 2) :=
        (le_div_iff₀' hden).mpr h1
      have h3 : (C_E * dt ^ 2) / (ε ^ 2 * dt / 2) = (2 * C_E / ε ^ 2) * dt := by
        field_simp [hε.ne', hdt.ne']
      exact h2.trans_eq h3
    have hgrad_le : gradNorm (q m) ≤ Real.sqrt (2 * C_E / ε ^ 2) * Real.sqrt dt := by
      have hrhs_nn : 0 ≤ Real.sqrt (2 * C_E / ε ^ 2) * Real.sqrt dt := by positivity
      have hsq : (gradNorm (q m)) ^ 2 ≤ (Real.sqrt (2 * C_E / ε ^ 2) * Real.sqrt dt) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hdt.le]
        exact hgrad_sq
      rw [← Real.sqrt_sq (gradNorm_nonneg _), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq
    let qMZ : MeanZeroGrid N := ⟨q m, (mem_meanZeroGrid_iff _).mpr hm_q⟩
    have hinv := linfNorm_le_inv_gradNorm (δ₀ := 1 / 8) (by norm_num) qMZ
    have hdt_le_h : Real.sqrt dt ≤ Real.sqrt (max C_U 1) * Real.sqrt h := by
      have hCU : dt ≤ max C_U 1 * h :=
        hlinU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le)
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hCU
    have hpow_pos : 0 < h ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hh_pos _
    have hlinf : linfNorm (q m) ≤ ε₀ / 4 := by
      have h1 : linfNorm (q m) ≤
          M_inv * Real.sqrt (2 * C_E / ε ^ 2) * (Real.sqrt dt / h ^ (1 / 8 : ℝ)) := by
        calc linfNorm (q m) ≤ M_inv * gradNorm (q m) / h ^ (1 / 8 : ℝ) := hinv
          _ ≤ M_inv * (Real.sqrt (2 * C_E / ε ^ 2) * Real.sqrt dt) / h ^ (1 / 8 : ℝ) := by
              gcongr
          _ = M_inv * Real.sqrt (2 * C_E / ε ^ 2) * (Real.sqrt dt / h ^ (1 / 8 : ℝ)) := by ring
      have h2 : Real.sqrt dt / h ^ (1 / 8 : ℝ) ≤ Real.sqrt (max C_U 1) * r := by
        calc Real.sqrt dt / h ^ (1 / 8 : ℝ)
            ≤ (Real.sqrt (max C_U 1) * Real.sqrt h) / h ^ (1 / 8 : ℝ) :=
              div_le_div_of_nonneg_right hdt_le_h hpow_pos.le
          _ = Real.sqrt (max C_U 1) * (Real.sqrt h / h ^ (1 / 8 : ℝ)) := by ring
          _ ≤ Real.sqrt (max C_U 1) * r := mul_le_mul_of_nonneg_left hrt_inv (Real.sqrt_nonneg _)
      have h3 : M_inv * Real.sqrt (2 * C_E / ε ^ 2) * (Real.sqrt (max C_U 1) * r) ≤ ε₀ / 4 := by
        have hr_bd : r ≤ ε₀ / (4 * B_sep) := min_le_right _ _
        have hB_le : M_inv * Real.sqrt (2 * C_E / ε ^ 2) * Real.sqrt (max C_U 1) ≤ B_sep := by
          dsimp [B_sep]; linarith
        calc M_inv * Real.sqrt (2 * C_E / ε ^ 2) * (Real.sqrt (max C_U 1) * r)
            = (M_inv * Real.sqrt (2 * C_E / ε ^ 2) * Real.sqrt (max C_U 1)) * r := by ring
          _ ≤ B_sep * (ε₀ / (4 * B_sep)) :=
              mul_le_mul hB_le hr_bd hr_pos.le hBsep_pos.le
          _ = ε₀ / 4 := by field_simp [hBsep_pos.ne']
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)
    have hpt : |iter m p - φ (k + 1) p| ≤ ε₀ / 4 := (abs_apply_le_linfNorm (q m) p).trans hlinf
    have habs := abs_le.mp hpt
    exact ⟨by linarith [(hsep_k1 p).1, habs.1], by linarith [(hsep_k1 p).2, habs.2]⟩
  intro n
  obtain ⟨hqm, hlb⟩ := hm_norm_lb n
  refine ⟨hqm, ?_⟩
  have he_n : psdEnergy θ₀ ε dt (φ k) (iter n) - psdEnergy θ₀ ε dt (φ k) (φ (k + 1)) ≤
      ρ ^ n * (C_E * dt ^ 2) := by
    have hconv := psd_energy_convergence hε hdt hε₀ hφk1_adm hφk1_lt1 hφk1_crit hφk_lt1 n
      (fun m _ p ↦ hsep_iter m p)
    exact hconv.trans (mul_le_mul_of_nonneg_left he0_le (pow_nonneg hrate_nonneg n))
  have hcomb : (1 / 2 : ℝ) * (hMinusOneNorm ⟨q n, (mem_meanZeroGrid_iff _).mpr hqm⟩) ^ 2 +
      (ε ^ 2 * dt / 2) * (gradNorm (q n)) ^ 2 ≤ ρ ^ n * (C_E * dt ^ 2) :=
    hlb.trans he_n
  have hdt_half : Real.sqrt dt = dt ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow dt
  have hdt_32 : dt ^ (3 / 2 : ℝ) = dt * dt ^ (1 / 2 : ℝ) := by
    calc dt ^ (3 / 2 : ℝ) = dt ^ ((1 : ℝ) + 1 / 2) := by congr 1; norm_num
      _ = dt ^ (1 : ℝ) * dt ^ (1 / 2 : ℝ) := Real.rpow_add hdt 1 (1 / 2)
      _ = dt * dt ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
  have hdt_sq_eq : dt ^ 2 = (dt ^ (1 / 2 : ℝ)) * dt ^ (3 / 2 : ℝ) := by
    have hsq_half : dt ^ (1 / 2 : ℝ) * dt ^ (1 / 2 : ℝ) = dt := by
      rw [← hdt_half, Real.mul_self_sqrt hdt.le]
    calc dt ^ 2 = dt * dt := sq dt
      _ = (dt ^ (1 / 2 : ℝ) * dt ^ (1 / 2 : ℝ)) * dt := by rw [hsq_half]
      _ = dt ^ (1 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) := by rw [hdt_32]; ring
  have h1 : (gradNorm (q n)) ^ 2 ≤ (2 * C_E / ε ^ 2) * ρ ^ n * dt := by
    have hh_nn : 0 ≤ (1 / 2 : ℝ) *
        (hMinusOneNorm ⟨q n, (mem_meanZeroGrid_iff _).mpr hqm⟩) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have ha : (ε ^ 2 * dt / 2) * (gradNorm (q n)) ^ 2 ≤ ρ ^ n * (C_E * dt ^ 2) := by linarith
    have hden : 0 < ε ^ 2 * dt / 2 := by positivity
    have hb := (le_div_iff₀' hden).mpr ha
    have hc : (ρ ^ n * (C_E * dt ^ 2)) / (ε ^ 2 * dt / 2) = (2 * C_E / ε ^ 2) * ρ ^ n * dt := by
      field_simp [hε.ne', hdt.ne']
    exact hb.trans_eq hc
  have hCE_rt_le_CR : C_E * Real.sqrt dt ≤ C_R := by
    have hle : Real.sqrt dt ≤ C_R / C_E :=
      hdt_rt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (le_div_iff₀' hCE_pos).mp hle
  have hgrad_bd : (gradNorm (q n)) ^ 2 ≤
      (2 * C_R / ε ^ 2) * ρ ^ n * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) := by
    have h1' : (2 * C_E / ε ^ 2) * ρ ^ n * dt ≤ (2 * C_R / ε ^ 2) * ρ ^ n * dt ^ (1 / 2 : ℝ) := by
      have hmul : 2 * C_E * Real.sqrt dt ≤ 2 * C_R := by linarith
      have hmul2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hmul (sq_nonneg ε)) (mul_nonneg (pow_nonneg hrate_nonneg n)
          (Real.sqrt_nonneg dt))
      have heq1 : (2 * C_E * Real.sqrt dt) / ε ^ 2 * (ρ ^ n * Real.sqrt dt) =
          (2 * C_E / ε ^ 2) * ρ ^ n * dt := by
        calc _ = (2 * C_E / ε ^ 2) * ρ ^ n * (Real.sqrt dt * Real.sqrt dt) := by ring
          _ = (2 * C_E / ε ^ 2) * ρ ^ n * dt := by rw [Real.mul_self_sqrt hdt.le]
      have heq2 : (2 * C_R) / ε ^ 2 * (ρ ^ n * Real.sqrt dt) =
          (2 * C_R / ε ^ 2) * ρ ^ n * dt ^ (1 / 2 : ℝ) := by
        rw [hdt_half]; ring
      linarith
    have hh_nn : 0 ≤ h ^ (3 / 2 : ℝ) := by positivity
    have h2' : (2 * C_R / ε ^ 2) * ρ ^ n * dt ^ (1 / 2 : ℝ) ≤
        (2 * C_R / ε ^ 2) * ρ ^ n * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh_nn) (by positivity)
    exact h1.trans (h1'.trans h2')
  have hm1_bd : (hMinusOneNorm ⟨q n, (mem_meanZeroGrid_iff _).mpr hqm⟩) ^ 2 ≤
      ρ ^ n * (dt ^ (3 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) := by
    have hg_nn : 0 ≤ (ε ^ 2 * dt / 2) * (gradNorm (q n)) ^ 2 := by positivity
    have ha : (hMinusOneNorm ⟨q n, (mem_meanZeroGrid_iff _).mpr hqm⟩) ^ 2 ≤
        2 * C_E * (ρ ^ n * dt ^ 2) := by linarith
    have h2CE_rt : 2 * C_E * Real.sqrt dt ≤ 1 := by
      have hle : Real.sqrt dt ≤ 1 / (2 * C_E) :=
        hdt_rt_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc 2 * C_E * Real.sqrt dt ≤ 2 * C_E * (1 / (2 * C_E)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have hb : 2 * C_E * (ρ ^ n * dt ^ 2) ≤ ρ ^ n * dt ^ (3 / 2 : ℝ) := by
      rw [hdt_sq_eq, ← hdt_half]
      have hmul := mul_le_mul_of_nonneg_right h2CE_rt
        (mul_nonneg (pow_nonneg hrate_nonneg n) (show 0 ≤ dt ^ (3 / 2 : ℝ) by positivity))
      linarith
    have hh_nn : 0 ≤ h ^ (3 / 2 : ℝ) := by positivity
    have hc : ρ ^ n * dt ^ (3 / 2 : ℝ) ≤ ρ ^ n * (dt ^ (3 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh_nn) (pow_nonneg hrate_nonneg n)
    exact ha.trans (hb.trans hc)
  have hh1_bd : (h1Norm (q n)) ^ 2 ≤
      ((ε ^ 2 + 2 * C_R) / (2 * ε ^ 2)) * ρ ^ n * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) := by
    have hp := discretePoincare_l2_le_gradNorm ⟨q n, (mem_meanZeroGrid_iff _).mpr hqm⟩
    have hl2_sq : (l2Norm (q n)) ^ 2 ≤ (1 / 16 : ℝ) * (gradNorm (q n)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hp 2
      linarith [show ((1 / 4 : ℝ) * gradNorm (q n)) ^ 2 = (1 / 16 : ℝ) * (gradNorm (q n)) ^ 2 by
        ring]
    have hh1_le : (h1Norm (q n)) ^ 2 ≤ (17 / 16 : ℝ) * (gradNorm (q n)) ^ 2 := by
      rw [sq_h1Norm]; linarith
    have hcoeff : (17 / 8 : ℝ) * (C_E * Real.sqrt dt) ≤ (ε ^ 2 + 2 * C_R) / 2 := by
      have hle : Real.sqrt dt ≤ (ε ^ 2 + 2 * C_R) / (5 * C_E) :=
        hdt_rt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h5 : 5 * C_E * Real.sqrt dt ≤ ε ^ 2 + 2 * C_R := by
        calc 5 * C_E * Real.sqrt dt
            ≤ 5 * C_E * ((ε ^ 2 + 2 * C_R) / (5 * C_E)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = ε ^ 2 + 2 * C_R := mul_div_cancel₀ _ (by positivity)
      have hC_nn : 0 ≤ C_E * Real.sqrt dt := mul_nonneg hCE_pos.le (Real.sqrt_nonneg dt)
      linarith only [h5, hC_nn]
    have hmul : ((17 / 8 : ℝ) * C_E * Real.sqrt dt) / ε ^ 2 * (ρ ^ n * Real.sqrt dt) ≤
        ((ε ^ 2 + 2 * C_R) / (2 * ε ^ 2)) * (ρ ^ n * Real.sqrt dt) := by
      have hdiv : ((17 / 8 : ℝ) * (C_E * Real.sqrt dt)) / ε ^ 2 ≤
          ((ε ^ 2 + 2 * C_R) / 2) / ε ^ 2 :=
        div_le_div_of_nonneg_right hcoeff (sq_nonneg ε)
      have hdiv' : ((17 / 8 : ℝ) * C_E * Real.sqrt dt) / ε ^ 2 ≤
          (ε ^ 2 + 2 * C_R) / (2 * ε ^ 2) := by
        simpa only [mul_assoc, div_div] using hdiv
      exact mul_le_mul_of_nonneg_right hdiv'
        (mul_nonneg (pow_nonneg hrate_nonneg n) (Real.sqrt_nonneg dt))
    have heq1 : ((17 / 8 : ℝ) * C_E * Real.sqrt dt) / ε ^ 2 * (ρ ^ n * Real.sqrt dt) =
        (17 / 16 : ℝ) * ((2 * C_E / ε ^ 2) * ρ ^ n * dt) := by
      calc _ = (17 / 8 : ℝ) * (C_E / ε ^ 2) * ρ ^ n * (Real.sqrt dt * Real.sqrt dt) := by ring
        _ = (17 / 8 : ℝ) * (C_E / ε ^ 2) * ρ ^ n * dt := by rw [Real.mul_self_sqrt hdt.le]
        _ = (17 / 16 : ℝ) * ((2 * C_E / ε ^ 2) * ρ ^ n * dt) := by ring
    have heq2 : ((ε ^ 2 + 2 * C_R) / (2 * ε ^ 2)) * (ρ ^ n * Real.sqrt dt) =
        ((ε ^ 2 + 2 * C_R) / (2 * ε ^ 2)) * ρ ^ n * dt ^ (1 / 2 : ℝ) := by
      rw [hdt_half]; ring
    have hh_nn : 0 ≤ h ^ (3 / 2 : ℝ) := by positivity
    calc (h1Norm (q n)) ^ 2 ≤ (17 / 16 : ℝ) * (gradNorm (q n)) ^ 2 := hh1_le
      _ ≤ (17 / 16 : ℝ) * ((2 * C_E / ε ^ 2) * ρ ^ n * dt) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((17 / 8 : ℝ) * C_E * Real.sqrt dt) / ε ^ 2 * (ρ ^ n * Real.sqrt dt) := heq1.symm
      _ ≤ ((ε ^ 2 + 2 * C_R) / (2 * ε ^ 2)) * (ρ ^ n * Real.sqrt dt) := hmul
      _ = ((ε ^ 2 + 2 * C_R) / (2 * ε ^ 2)) * ρ ^ n * dt ^ (1 / 2 : ℝ) := heq2
      _ ≤ ((ε ^ 2 + 2 * C_R) / (2 * ε ^ 2)) * ρ ^ n * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh_nn) (by positivity)
  exact ⟨hgrad_bd, hm1_bd, hh1_bd⟩

/-! ### 3. Equation (4.10) Counterexample, Non-Vacuity, and Double-Well Equilibria -/

/-- Counterexample refuting the literal constant $\ln(4\epsilon_0^{-1})$ in Equation (4.10)
(`\label{a priori-2}`, `psd_final.tex:803`): on a $2 \times 2$ periodic grid with $\epsilon_0 = 1/2$
and mean-zero grid function $\phi = \pm 7/8$ satisfying $1 \pm \phi \ge \epsilon_0 / 4 = 1/8$,
$\|\ln((1+\phi)/(1-\phi))\|_\infty = \ln 15 > \ln 8 = \ln(4 \epsilon_0^{-1})$.
See `abs_floryHugginsDeriv_le_of_sep` for the sharp bound $\ln(8 \epsilon_0^{-1})$. -/
theorem eq410_literal_counterexample :
    ¬ (∀ (N : ℕ) [NeZero N] (ε₀ : ℝ), 0 < ε₀ → ε₀ ≤ 1 →
      ∀ u : GridFun N, gridMean u = 0 →
        (∀ p, ε₀ / 4 ≤ 1 + u p ∧ ε₀ / 4 ≤ 1 - u p) →
        linfNorm (fun p ↦ floryHugginsDeriv (u p)) ≤ Real.log (4 * ε₀⁻¹)) := by
  intro hall
  let u : GridFun 2 := fun p ↦ if p.1 = 0 then (7 / 8 : ℝ) else -(7 / 8 : ℝ)
  have hu0 : ∀ j : ZMod 2, u (0, j) = 7 / 8 := fun j ↦ by simp [u]
  have hu1 : ∀ j : ZMod 2, u (1, j) = -(7 / 8 : ℝ) := fun j ↦ by simp [u]
  have hz2 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> [left; right] <;> rfl
  have hsum2 : ∀ f : ZMod 2 → ℝ, ∑ i : ZMod 2, f i = f 0 + f 1 := fun f ↦ by
    have h1 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [h1, Finset.sum_pair (by decide)]
  have hmean : gridMean u = 0 := by
    rw [gridMean_def, cellInner_def, Fintype.sum_prod_type]
    simp only [hsum2, mul_one, hu0, hu1]
    ring
  have hsep : ∀ p : GridIdx 2, (1 / 2 : ℝ) / 4 ≤ 1 + u p ∧ (1 / 2 : ℝ) / 4 ≤ 1 - u p := by
    intro ⟨i, j⟩
    rcases hz2 i with rfl | rfl
    · rw [hu0]; constructor <;> norm_num
    · rw [hu1]; constructor <;> norm_num
  have hineq := hall 2 (1 / 2) (by norm_num) (by norm_num) u hmean hsep
  have hpt := (abs_apply_le_linfNorm (fun p ↦ floryHugginsDeriv (u p)) (0, 0)).trans hineq
  have hfh : floryHugginsDeriv (u (0, 0)) = Real.log 15 := by
    rw [hu0, floryHugginsDeriv_def, ← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hlog8 : Real.log (4 * ((1 / 2 : ℝ))⁻¹) = Real.log 8 := by congr 1; norm_num
  have hlog_lt : Real.log 8 < Real.log 15 := Real.log_lt_log (by norm_num) (by norm_num)
  have hle_abs : Real.log 15 ≤ |floryHugginsDeriv (u (0, 0))| := by
    rw [hfh]; exact le_abs_self _
  linarith [hpt, hlog8]

private def torusConst (k : ℕ) (c : ℝ) : TorusCk k :=
  TorusCk.ofBounds (fun _ : Fin 2 → ℝ ↦ c) contDiff_const (fun _ _ ↦ rfl)
    (fun _ ↦ |c|) (fun _ ↦ abs_nonneg c) fun i x ↦ by
      by_cases hi : (i : ℕ) = 0
      · rw [hi, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      · simp [iteratedFDeriv_const_of_ne hi, abs_nonneg c]

private lemma torusConst_apply (k : ℕ) (c : ℝ) (z : UnitAddTorus (Fin 2)) :
    torusConst k c z = c := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  rw [TorusCk.coe_toTorus]
  exact congrFun (TorusCk.ofBounds_toCkHolderSpace _ _ _ _ _ _) x

private lemma partialDerivL_of_const {k : ℕ} (i : Fin 2) (u : TorusCk (k + 1)) (c : ℝ)
    (hu : ∀ z, u z = c) : TorusCk.partialDerivL i u = 0 := by
  apply TorusCk.ext
  intro z
  have hd1 := TorusCk.hasDerivAt_partialDerivL i u z
  have heq : (fun t : ℝ ↦
      u (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))) =
      fun _ ↦ c := funext fun _ ↦ hu _
  rw [heq] at hd1
  rw [TorusCk.coe_zero]
  exact hd1.unique (hasDerivAt_const 0 c)

private lemma laplacianL_of_const {k : ℕ} (u : TorusCk (k + 2)) (c : ℝ) (hu : ∀ z, u z = c) :
    TorusCk.laplacianL u = 0 := by
  apply TorusCk.ext
  intro z
  rw [TorusCk.laplacianL_apply, partialDerivL_of_const 0 u c hu,
    partialDerivL_of_const 1 u c hu, map_zero, map_zero, TorusCk.coe_zero, add_zero]

/-- Joint non-vacuity of the standing PDE, regularity, and strict-separation hypotheses for
Theorem 4.9 (`psd_iterate_convergence`): for all parameters $\theta_0, \varepsilon, T \in
\mathbb{R}$, there exist $\Phi, \Phi_t : \mathbb{R} \to C^2_{\mathrm{per}}(\Omega)$ and
$\epsilon_0 > 0$ jointly satisfying `InRegularityClass`, `HasWeakLineDerivOn`,
`SatisfiesCHPDE`, and `HasStrictSeparation`. -/
theorem standing_hypotheses_nonvacuous (θ₀ ε T : ℝ) :
    ∃ (Φ Φ_t : ℝ → TorusCk 2) (ε₀ : ℝ), 0 < ε₀ ∧
      InRegularityClass T Φ ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1 ∧
      SatisfiesCHPDE θ₀ ε T Φ Φ_t ∧
      HasStrictSeparation T ε₀ Φ := by
  let c2 : TorusCk 2 := torusConst 2 (1 / 2)
  let c6 : TorusCk 6 := torusConst 6 (1 / 2)
  let Φ : ℝ → TorusCk 2 := fun _ ↦ c2
  let Φ_t : ℝ → TorusCk 2 := fun _ ↦ 0
  have hΦ_val : ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)), Φ t z = 1 / 2 :=
    fun _ z ↦ torusConst_apply 2 (1 / 2) z
  have hc6_low : TorusCk.toLowerL (by omega : 2 ≤ 6) c6 = c2 := by
    apply TorusCk.ext; intro z
    rw [TorusCk.toLowerL_apply, torusConst_apply, torusConst_apply]
  have hd1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1 :=
    TauCeti.hasWeakLineDerivOn_const c2
  have hd2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) (fun _ ↦ (0 : TorusCk 0)) 1 := by
    simpa [Φ_t] using TauCeti.hasWeakLineDerivOn_const (0 : TorusCk 0)
  have hreg : InRegularityClass T Φ := by
    rw [inRegularityClass_iff]
    refine ⟨continuousOn_const, by simp [Φ],
      ⟨Φ_t, hd1, by simp [Φ_t], fun _ ↦ 0, hd2, by simp⟩,
      ⟨‖c6‖, fun _ ↦ c6, norm_nonneg c6, fun _ _ ↦ le_rfl,
        Eventually.of_forall fun _ ↦ hc6_low⟩⟩
  let c4 : TorusCk 4 := torusConst 4 (1 / 2)
  have hc4_lt1 : ∀ z, -1 < c4 z ∧ c4 z < 1 := fun z ↦ by
    rw [torusConst_apply]; constructor <;> norm_num
  have hc4_lap : TorusCk.laplacianL c4 = 0 := laplacianL_of_const c4 (1 / 2) (torusConst_apply 4 _)
  have hμ_lap :
      TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε c4 hc4_lt1) = 0 := by
    refine laplacianL_of_const _ (floryHugginsDeriv (1 / 2) - θ₀ * (1 / 2)) fun z ↦ ?_
    rw [continuousChemPotentialCk_apply, torusConst_apply, hc4_lap, TorusCk.coe_zero, mul_zero,
      sub_zero]
  have hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t := by
    rw [satisfiesCHPDE_iff]
    refine ⟨fun t _ z ↦ by rw [hΦ_val t z]; constructor <;> norm_num, ?_⟩
    filter_upwards with t
    refine ⟨c4, hc4_lt1, fun z ↦ by rw [torusConst_apply, hΦ_val t z], fun z ↦ ?_⟩
    rw [hμ_lap, TorusCk.coe_zero, TorusCk.coe_zero]
  have hsep : HasStrictSeparation T (1 / 2) Φ := by
    rw [hasStrictSeparation_iff]
    intro t _ z
    rw [hΦ_val t z]
    constructor <;> norm_num
  exact ⟨Φ, Φ_t, 1 / 2, by norm_num, hreg, hd1, hpde, hsep⟩

/-- Spatially uniform equilibrium witness for the symmetric Flory--Huggins double well
(Sections 1 and 5.2, `psd_final.tex:166, 1128`): for every $\theta_0 > 2$, there exists an
equilibrium $\phi_* \in (0, 1)$ solving $\ln(1 + \phi_*) - \ln(1 - \phi_*) - \theta_0 \phi_* = 0$;
moreover for $\theta_0 = 3$, $\phi_* \in (2/3, 99/100)$ (numerically $\phi_* \approx 0.8586$). -/
theorem doubleWell_equilibrium_witness :
    (∀ {θ₀ : ℝ}, 2 < θ₀ →
      ∃ φ_star ∈ Set.Ioo (0 : ℝ) 1, floryHugginsDeriv φ_star - θ₀ * φ_star = 0) ∧
    (∃ φ_star ∈ Set.Ioo (2 / 3 : ℝ) (99 / 100),
      floryHugginsDeriv φ_star - 3 * φ_star = 0) := by
  have hf_cont : ∀ (θ₀ : ℝ) {a b : ℝ}, -1 < a → b < 1 →
      ContinuousOn (fun s ↦ floryHugginsDeriv s - θ₀ * s) (Icc a b) := by
    intro θ₀ a b ha hb
    have heq : (fun s ↦ floryHugginsDeriv s - θ₀ * s) =
        fun s ↦ (Real.log (1 + s) - Real.log (1 - s)) - θ₀ * s :=
      funext fun s ↦ by rw [floryHugginsDeriv_def]
    rw [heq]
    have hl1 : ContinuousOn (fun s ↦ Real.log (1 + s)) (Icc a b) :=
      ContinuousOn.log (by fun_prop) fun s hs ↦ by linarith [hs.1]
    have hl2 : ContinuousOn (fun s ↦ Real.log (1 - s)) (Icc a b) :=
      ContinuousOn.log (by fun_prop) fun s hs ↦ by linarith [hs.2]
    exact (hl1.sub hl2).sub (by fun_prop)
  have hpart1 : ∀ {θ₀ : ℝ}, 2 < θ₀ →
      ∃ φ_star ∈ Set.Ioo (0 : ℝ) 1, floryHugginsDeriv φ_star - θ₀ * φ_star = 0 := by
    intro θ₀ hθ₀
    let f : ℝ → ℝ := fun s ↦ floryHugginsDeriv s - θ₀ * s
    let s₁ : ℝ := Real.sqrt ((1 - 2 / θ₀) / 2)
    have hr_pos : 0 < (1 - 2 / θ₀) / 2 := by
      have : 2 / θ₀ < 1 := (div_lt_one (by linarith)).mpr hθ₀
      linarith
    have hr_lt1 : (1 - 2 / θ₀) / 2 < 1 := by
      have : 0 < 2 / θ₀ := div_pos zero_lt_two (by linarith)
      linarith
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hr_pos
    have hs₁_sq : s₁ ^ 2 = (1 - 2 / θ₀) / 2 := Real.sq_sqrt hr_pos.le
    have hs₁_lt1 : s₁ < 1 := by
      have hsq : s₁ ^ 2 < 1 := by linarith
      nlinarith [hs₁_pos]
    have hf_neg : f s₁ < 0 := by
      have hf0 : f 0 = 0 := by simp [f, floryHugginsDeriv_def]
      have hderiv : ∀ x ∈ Icc 0 s₁, HasDerivAt f (floryHugginsSecondDeriv x - θ₀) x :=
        fun x hx ↦ by
          have hd1 := floryHugginsDeriv_hasDerivAt_local (s := x) (by linarith [hx.1])
            (by linarith [hx.2, hs₁_lt1])
          have hd2 : HasDerivAt (fun y : ℝ ↦ θ₀ * y) θ₀ x := by
            simpa using (hasDerivAt_id x).const_mul θ₀
          exact hd1.sub hd2
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f
        (fun x ↦ floryHugginsSecondDeriv x - θ₀) hs₁_pos
        (hf_cont θ₀ (by norm_num) hs₁_lt1) fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩
      have hξ_sq : ξ ^ 2 ≤ s₁ ^ 2 := by nlinarith [hξ.1, hξ.2]
      have h1m_pos : 0 < 1 - ξ ^ 2 := by nlinarith
      have hsec_eq : floryHugginsSecondDeriv ξ = 2 / (1 - ξ ^ 2) := by
        rw [floryHugginsSecondDeriv_def]
        field_simp [(by linarith [hξ.1, hξ.2, hs₁_lt1] : 1 + ξ ≠ 0),
          (by linarith [hξ.1, hξ.2, hs₁_lt1] : 1 - ξ ≠ 0), h1m_pos.ne']
        ring
      have hsec_lt : floryHugginsSecondDeriv ξ < θ₀ := by
        rw [hsec_eq, div_lt_iff₀ h1m_pos]
        have hden_gt : 2 / θ₀ < 1 - ξ ^ 2 := by
          have hden1 : 1 - s₁ ^ 2 = (1 + 2 / θ₀) / 2 := by rw [hs₁_sq]; ring
          have h2θ : 2 / θ₀ < 1 := (div_lt_one (by linarith)).mpr hθ₀
          linarith
        have hmul := mul_lt_mul_of_pos_left hden_gt (by linarith : 0 < θ₀)
        rwa [mul_div_cancel₀ _ (by linarith)] at hmul
      have hslope : (f s₁ - f 0) / (s₁ - 0) < 0 := by rw [← hξ_eq]; linarith
      rw [hf0, sub_zero, sub_zero, div_lt_iff₀ hs₁_pos, zero_mul] at hslope
      exact hslope
    let M : ℝ := θ₀ + 1
    let s₂ : ℝ := 1 - Real.exp (-M)
    have hexp_lt : Real.exp (-M) < 1 / 4 := by
      have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hexp2 : 4 < Real.exp 2 := by
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he2]
        nlinarith
      have h1 : Real.exp 2 < Real.exp M := Real.exp_lt_exp.mpr (by dsimp [M]; linarith)
      have h4_lt : 4 < Real.exp M := hexp2.trans h1
      rw [Real.exp_neg]
      calc (Real.exp M)⁻¹ < (4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h4_lt
        _ = 1 / 4 := by norm_num
    have hs₂_gt : s₁ < s₂ := by
      have hs₂_gt34 : 3 / 4 < s₂ := by dsimp [s₂]; linarith
      have hs₁_lt34 : s₁ < 3 / 4 := by
        have hs₁_sq_lt : s₁ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
          have : 0 < 2 / θ₀ := div_pos zero_lt_two (by linarith)
          linarith
        nlinarith [hs₁_pos]
      exact hs₁_lt34.trans hs₂_gt34
    have hs₂_lt1 : s₂ < 1 := by dsimp [s₂]; linarith [Real.exp_pos (-M)]
    have hf_pos : 0 < f s₂ := by
      have hlog1 : 0 < Real.log (1 + s₂) := Real.log_pos (by linarith)
      have hlog2 : Real.log (1 - s₂) = -M := by
        dsimp [s₂]; rw [show 1 - (1 - Real.exp (-M)) = Real.exp (-M) by ring, Real.log_exp]
      have hfh : M < floryHugginsDeriv s₂ := by rw [floryHugginsDeriv_def, hlog2]; linarith
      have hθs : θ₀ * s₂ < θ₀ := by
        have := mul_lt_mul_of_pos_left hs₂_lt1 (by linarith : 0 < θ₀)
        linarith
      dsimp [f, M] at hfh ⊢
      linarith
    have hcont : ContinuousOn f (Icc s₁ s₂) := hf_cont θ₀ (by linarith) hs₂_lt1
    obtain ⟨φ_star, hmem, hzero⟩ :=
      intermediate_value_Icc hs₂_gt.le hcont ⟨hf_neg.le, hf_pos.le⟩
    have hne1 : φ_star ≠ s₁ := fun h ↦ by rw [h] at hzero; linarith
    have hne2 : φ_star ≠ s₂ := fun h ↦ by rw [h] at hzero; linarith
    exact ⟨φ_star, ⟨hs₁_pos.trans_le hmem.1, hmem.2.trans_lt hs₂_lt1⟩, hzero⟩
  refine ⟨hpart1, ?_⟩
  let f3 : ℝ → ℝ := fun s ↦ floryHugginsDeriv s - 3 * s
  have hexp_ge : 8 / 3 ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg zero_le_one 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    exact hs
  have hf3_neg : f3 (2 / 3) < 0 := by
    have hexp2 : 5 < Real.exp 2 := by
      have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he2]
      nlinarith
    have hlog5 : Real.log 5 < 2 := by
      have h := Real.log_lt_log (by norm_num) hexp2
      rwa [Real.log_exp] at h
    have hfh : floryHugginsDeriv (2 / 3) = Real.log 5 := by
      rw [floryHugginsDeriv_def, ← Real.log_div (by norm_num) (by norm_num)]
      congr 1; norm_num
    dsimp [f3]
    linarith
  have hf3_pos : 0 < f3 (99 / 100) := by
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have h := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)
      rw [Real.exp_neg] at h
      have h12 : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by linarith
      calc Real.exp (1 / 2) = ((Real.exp (1 / 2))⁻¹)⁻¹ := (inv_inv _).symm
        _ < (1 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h12
        _ = 2 := by norm_num
    have hexp1_lt : Real.exp 1 < 4 := by
      have he1 : Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he1]
      nlinarith [Real.exp_pos (1 / 2)]
    have hexp3_lt : Real.exp (297 / 100) < 199 := by
      have h1 : Real.exp (297 / 100) < Real.exp 3 := Real.exp_lt_exp.mpr (by norm_num)
      have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he3] at h1
      have hpow : (Real.exp 1) ^ 3 < (4 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
      linarith
    have hlog199 : 297 / 100 < Real.log 199 := by
      have h := Real.log_lt_log (Real.exp_pos _) hexp3_lt
      rwa [Real.log_exp] at h
    have hfh : floryHugginsDeriv (99 / 100) = Real.log 199 := by
      rw [floryHugginsDeriv_def, ← Real.log_div (by norm_num) (by norm_num)]
      congr 1; norm_num
    dsimp [f3]
    linarith
  have hcont3 : ContinuousOn f3 (Icc (2 / 3) (99 / 100)) := hf_cont 3 (by norm_num) (by norm_num)
  obtain ⟨φ_star, hmem, hzero⟩ :=
    intermediate_value_Icc (by norm_num : (2 / 3 : ℝ) ≤ 99 / 100) hcont3 ⟨hf3_neg.le, hf3_pos.le⟩
  have hlt1 : (2 / 3 : ℝ) < φ_star :=
    lt_of_le_of_ne hmem.1 (fun h ↦ by rw [← h] at hzero; linarith)
  have hlt2 : φ_star < 99 / 100 :=
    lt_of_le_of_ne hmem.2 (fun h ↦ by rw [h] at hzero; linarith)
  exact ⟨φ_star, ⟨hlt1, hlt2⟩, hzero⟩

/-- Absence of nonzero uniform equilibria for $\theta_0 \le 2$: under the Flory--Huggins
normalization (1.1), $\ln((1 + s)/(1 - s)) - \theta_0 s > 0$ for every $s \in (0, 1)$ whenever
$\theta_0 \le 2$. -/
theorem no_nonzero_equilibrium_of_le_two {θ₀ s : ℝ} (hθ₀ : θ₀ ≤ 2) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < floryHugginsDeriv s - θ₀ * s := by
  let f : ℝ → ℝ := fun x ↦ floryHugginsDeriv x - θ₀ * x
  have hcont : ContinuousOn f (Icc 0 s) := by
    have heq : f = fun x ↦ (Real.log (1 + x) - Real.log (1 - x)) - θ₀ * x :=
      funext fun x ↦ by simp [f, floryHugginsDeriv_def]
    rw [heq]
    have hl1 : ContinuousOn (fun x ↦ Real.log (1 + x)) (Icc 0 s) :=
      ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.1]
    have hl2 : ContinuousOn (fun x ↦ Real.log (1 - x)) (Icc 0 s) :=
      ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.2]
    exact (hl1.sub hl2).sub (by fun_prop)
  have hderiv : ∀ x ∈ Icc 0 s, HasDerivAt f (floryHugginsSecondDeriv x - θ₀) x :=
    fun x hx ↦ by
      have hd1 := floryHugginsDeriv_hasDerivAt_local (s := x) (by linarith [hx.1])
        (by linarith [hx.2, hs1])
      have hd2 : HasDerivAt (fun y : ℝ ↦ θ₀ * y) θ₀ x := by
        simpa using (hasDerivAt_id x).const_mul θ₀
      exact hd1.sub hd2
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f
    (fun x ↦ floryHugginsSecondDeriv x - θ₀) hs0 hcont fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩
  have h1m_pos : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2, hs1]
  have h1m_lt1 : 1 - ξ ^ 2 < 1 := by nlinarith [hξ.1]
  have hsec_eq : floryHugginsSecondDeriv ξ = 2 / (1 - ξ ^ 2) := by
    rw [floryHugginsSecondDeriv_def]
    field_simp [(by linarith [hξ.1, hξ.2, hs1] : 1 + ξ ≠ 0),
      (by linarith [hξ.1, hξ.2, hs1] : 1 - ξ ≠ 0), h1m_pos.ne']
    ring
  have hsec_gt2 : 2 < floryHugginsSecondDeriv ξ := by
    rw [hsec_eq, lt_div_iff₀ h1m_pos]
    nlinarith
  have hf0 : f 0 = 0 := by simp [f, floryHugginsDeriv_def]
  have hslope_pos : 0 < (f s - f 0) / (s - 0) := by rw [← hξ_eq]; linarith
  rw [hf0, sub_zero, sub_zero, div_pos_iff] at hslope_pos
  rcases hslope_pos with ⟨hnum, _⟩ | ⟨_, hden⟩
  · exact hnum
  · linarith

end Papers.arxiv_2401_16316
