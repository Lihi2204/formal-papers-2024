module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16291.Discretization
public import Papers.arxiv_2405_16291.PadeApproximants

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 TBC Variational Formulation and Novel Padé Schemes (NP-BDF1, NP-TR)

Formalizes the Section 5 exact transparent boundary condition (TBC) semi-discrete system
`\eqref{eq:linear-sys-tbcs}`, segment IVP systems `\eqref{eq:linear-sys-ivps}`, their variational
derivation from the 2D and 1D Lobatto-Galerkin weak forms, and the Novel Padé temporal
discretizations NP-BDF1 and NP-TR of Samardhi Yadav and Vishal Vaibhav, *"Transparent boundary
condition and its high frequency approximation for the Schrödinger equation on a rectangular
computational domain"* (`arXiv:2405.16291v1`), under standard Lean axioms.

## Main declarations

* `SatisfiesTBCSemiDiscrete`, `satisfiesTBCSemiDiscrete_zero`, `tbcSubstitutedBoundary1`,
  `tbcSubstitutedBoundary2`, `SatisfiesTBCWeakForm`, `tbc_variational_to_semiDiscrete`,
  `tbc_variational_to_semiDiscrete_nonvacuous`: Section 5 semi-discrete TBC system
  `\eqref{eq:linear-sys-tbcs}` and segment IVPs `\eqref{eq:linear-sys-ivps}`, proved equivalent
  (`↔`) to the boundary-substituted 2D and 1D Lobatto-Galerkin weak forms (`\eqref{eq:vform-2d}`,
  `\eqref{eq:vform-aux}`, lines 1860–1995) via `integral_lobattoExpansion2D_mul_basis`,
  `integral_deriv_fst_lobattoExpansion2D_mul`, `integral_deriv_snd_lobattoExpansion2D_mul`,
  `integral_lobattoExpansion1D_mul_basis`, `integral_deriv_lobattoExpansion1D_mul`, and
  `endpoint_sum_lobattoExpansion1D`.
* `npImplicitLHS` (with `_def`, `_zero`, `_add`, `_smul`), `npSegImplicitLeft`,
  `npSegImplicitRight`, `npHistory`, `npSegHistLeft`, `npSegHistRight`, `npSegHistBottom`,
  `npSegHistTop`, `npHistory_eq_vecMulVec`: Novel Padé implicit operators and Remark 4
  (`\ref{rem:np-bdf1-hist}`) rank-1 history decomposition.
* `npBDF1_main_elimination`, `npBDF1_aux_elimination`, `npBDF1_aux_elimination_right`,
  `npBDF1_corner_update_equiv`: NP-BDF1 main-system, both left/right auxiliary-system
  eliminations (`\eqref{eq:sys-main-1}`, `\eqref{eq:sys-aux-1}` with repaired history sign),
  and corner update `\eqref{eq:corner-update-bdf1}`.
* `npTR_main_elimination`, `npTR_aux_fullStep_left`, `npTR_aux_fullStep_right`,
  `npTR_aux_elimination`, `npTR_aux_elimination_right`, `npTR_phi_elimination_left`,
  `npTR_phi_elimination_right`, `npTR_corner_update_horiz`, `npTR_corner_update_vert`:
  NP-TR main-system (`\eqref{eq:sys-main-2}`), half/full-step auxiliary equivalence
  (`\eqref{eq:tr-aux-np}` ↔ `\eqref{eq:tr-aux2-np}`), both `A` auxiliary eliminations
  (`\eqref{eq:sys-aux-2}`), both `Φ` auxiliary eliminations (`\eqref{eq:sys-aux-3}`), and both
  TR corner update equivalences (`\eqref{eq:corner-update-tr}`).
* `erratum_npBDF1_aux_sign_counterexample`: verified counterexample showing that the minus sign
  written on the corner history term in `\eqref{eq:sys-aux-1}` (lines 2468 and 2473) disagrees
  with the uneliminated system `\eqref{eq:ls-auxi-np-disc}` when $\hat{\mathcal{C}}^{j,j} \ne 0$.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 5 (lines 1860–2749).

## Formalization Notes

* `README.md#formalization-notes`: sign discrepancy in `\eqref{eq:sys-aux-1}` (lines 2468
  and 2473), witnessed by `erratum_npBDF1_aux_sign_counterexample` and repaired in
  `npBDF1_aux_elimination` and `npBDF1_aux_elimination_right`. Also notes the index typos in
  `\eqref{eq:ls-auxi-np-disc}` line 2440 ($\hat{\mathcal{A}}_1^{j,j+1}M_2$ vs.
  $\hat{\mathcal{A}}_1^{j,j}M_2$) and `\eqref{eq:sys-main-2}` lines 2569, 2579 (and Step 2 lines
  2729, 2739).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2405_16291

/-! ### Section 5: Semi-Discrete TBC System and Variational Derivation -/

/-- Semi-discrete TBC dynamical system `\eqref{eq:linear-sys-tbcs}` coupled with segment IVPs
`\eqref{eq:linear-sys-ivps}` for $(\hat{U}, \hat{\Phi}_1, \hat{\Phi}_2)$. -/
def SatisfiesTBCSemiDiscrete {N1 N2 : ℕ} (d : RectDomain)
    (U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (Phi1 : ℝ → ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (Phi2 : ℝ → ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Prop :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  (∀ t > 0,
    Complex.I • (M1 * deriv U t * M2) =
      ((rectBeta1 d : ℝ) : ℂ) • (S1 * U t * M2) +
        ((rectBeta2 d : ℝ) : ℂ) • (M1 * U t * S2) +
        phaseNegPiFour •
          (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
              (halfTimeDeriv (fun s ↦ Phi1 s t) t * M2) +
            ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
              (M1 * halfTimeDeriv (fun s ↦ Phi2 t s) t))) ∧
  (∀ t, Phi1 t t = L1 * U t ∧ Phi2 t t = U t * L2) ∧
  (∀ τ1 τ2, 0 ≤ τ2 → τ2 < τ1 →
    Complex.I • (M1 * deriv (fun s ↦ Phi2 s τ2) τ1) =
      ((rectBeta1 d : ℝ) : ℂ) • (S1 * Phi2 τ1 τ2) +
        (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ)) •
          halfTimeDeriv (fun s ↦ L1 * Phi2 s τ2) τ1) ∧
  (∀ τ1 τ2, 0 ≤ τ1 → τ1 < τ2 →
    Complex.I • (deriv (fun s ↦ Phi1 τ1 s) τ2 * M2) =
      ((rectBeta2 d : ℝ) : ℂ) • (Phi1 τ1 τ2 * S2) +
        (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ)) •
          halfTimeDeriv (fun s ↦ Phi1 τ1 s * L2) τ2)

/-- Non-vacuity witness: the identically zero fields $(0, 0, 0)$ satisfy
`SatisfiesTBCSemiDiscrete`. -/
theorem satisfiesTBCSemiDiscrete_zero {N1 N2 : ℕ} (d : RectDomain) :
    SatisfiesTBCSemiDiscrete (N1 := N1) (N2 := N2) d 0 0 0 := by
  have hht : ∀ t : ℝ,
      halfTimeDeriv (0 : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) t = 0 := fun t ↦ by
    rw [halfTimeDeriv_eq_deriv_halfTimeIntegral,
      show halfTimeIntegral (0 : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) = 0 from
        funext halfTimeIntegral_zero]
    simp
  have hd : ∀ τ : ℝ, deriv (0 : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) τ = 0 :=
    fun τ ↦ deriv_const τ 0
  refine ⟨fun t _ ↦ ?_, fun _ ↦ ⟨by simp, by simp⟩, fun τ1 τ2 _ _ ↦ ?_, fun τ1 τ2 _ _ ↦ ?_⟩
  · simp [show (fun s : ℝ ↦ (0 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)) = 0 from rfl, hd t, hht t]
  · simp [show (fun s : ℝ ↦ (0 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)) = 0 from rfl, hd τ1,
      hht τ1]
  · simp [show (fun s : ℝ ↦ (0 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)) = 0 from rfl, hd τ2,
      hht τ2]

/-- Boundary-substituted left/right TBC Galerkin functional $\mathcal{I}_1^{\mathrm{TBC}}$ from
Section 5 (lines 1870–1883), substituting the exact DtN maps `\eqref{eq:maps-cq}` on $y_1 = \pm 1$
into $\mathcal{I}_1$. -/
noncomputable def tbcSubstitutedBoundary1 {N1 N2 : ℕ} (d : RectDomain)
    (Phi : ℝ → ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) (t : ℝ) : ℂ :=
  ((rectJac1 d)⁻¹ : ℂ) *
    ∫ y2 in (-1 : ℝ)..1,
      ((((lobattoPoly p1.val).eval 1 : ℝ) : ℂ) *
          (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi s t) 1 y2) t) +
        (((lobattoPoly p1.val).eval (-1) : ℝ) : ℂ) *
          (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi s t) (-1) y2) t)) *
        (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ)

/-- Boundary-substituted bottom/top TBC Galerkin functional $\mathcal{I}_2^{\mathrm{TBC}}$ from
Section 5 (lines 1885–1898), substituting the exact DtN maps `\eqref{eq:maps-cq}` on $y_2 = \pm 1$
into $\mathcal{I}_2$. -/
noncomputable def tbcSubstitutedBoundary2 {N1 N2 : ℕ} (d : RectDomain)
    (Phi : ℝ → ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) (t : ℝ) : ℂ :=
  ((rectJac2 d)⁻¹ : ℂ) *
    ∫ y1 in (-1 : ℝ)..1,
      ((((lobattoPoly p2.val).eval 1 : ℝ) : ℂ) *
          (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi t s) y1 1) t) +
        (((lobattoPoly p2.val).eval (-1) : ℝ) : ℂ) *
          (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi t s) y1 (-1)) t)) *
        (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ)

/-- Section 5 boundary-substituted 2D and 1D Lobatto-Galerkin weak form (`\eqref{eq:vform-2d}`,
`\eqref{eq:vform-aux}`, lines 1860–1994) for an interior Lobatto coefficient trajectory $\hat{U}$
and two-time auxiliary coefficient trajectory $\hat{\Phi}(\tau_1, \tau_2)$:
1. the 2D weak form on $\Omega_i^{\mathrm{ref}}$ with $\mathcal{I}_1^{\mathrm{TBC}}$ and
   $\mathcal{I}_2^{\mathrm{TBC}}$ vanishes for all $t > 0$;
2. diagonal restriction agreement $\Lambda_1 \hat{\Phi}(t, t) = \Lambda_1 \hat{U}(t)$ and
   $\hat{\Phi}(t, t)\Lambda_2 = \hat{U}(t)\Lambda_2$ holds for all $t$;
3. the 1D Galerkin weak form `\eqref{eq:vform-aux}` on $\Gamma_{a_2}$ with substituted corner TBCs
   `\eqref{eq:maps-cq-auxi}` vanishes for all $0 \le \tau_2 < \tau_1$;
4. the 1D Galerkin weak form `\eqref{eq:vform-aux}` on $\Gamma_{a_1}$ with substituted corner TBCs
   `\eqref{eq:maps-cq-auxi}` vanishes for all $0 \le \tau_1 < \tau_2$. -/
def SatisfiesTBCWeakForm {N1 N2 : ℕ} (d : RectDomain)
    (U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (Phi : ℝ → ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Prop :=
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  let Phi1 := fun τ1 τ2 ↦ L1 * Phi τ1 τ2
  let Phi2 := fun τ1 τ2 ↦ Phi τ1 τ2 * L2
  (∀ t > 0, ∀ (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)),
    Complex.I *
        deriv (fun τ ↦ ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          lobattoExpansion2D (U τ) y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) t -
      (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          deriv (fun s ↦ lobattoExpansion2D (U t) s y2) y1 *
            (((lobattoPoly p1.val).derivative.eval y1 *
              (lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) -
      (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          deriv (fun s ↦ lobattoExpansion2D (U t) y1 s) y2 *
            (((lobattoPoly p1.val).eval y1 *
              (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) +
      tbcSubstitutedBoundary1 d Phi p1 p2 t +
      tbcSubstitutedBoundary2 d Phi p1 p2 t = 0) ∧
  (∀ t, Phi1 t t = L1 * U t ∧ Phi2 t t = U t * L2) ∧
  (∀ τ1 τ2, 0 ≤ τ2 → τ2 < τ1 → ∀ (p1 : Fin (N1 + 1)) (q2 : Fin (N2 + 1)),
    let c := fun s q1 ↦ Phi2 s τ2 q1 q2
    Complex.I *
        deriv (fun s ↦ ∫ y1 in (-1 : ℝ)..1,
          lobattoExpansion1D (c s) y1 * (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ)) τ1 -
      (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1,
          deriv (lobattoExpansion1D (c τ1)) y1 *
            (((lobattoPoly p1.val).derivative.eval y1 : ℝ) : ℂ)) +
      ((rectJac1 d)⁻¹ : ℂ) *
        ((((lobattoPoly p1.val).eval 1 : ℝ) : ℂ) *
            (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) 1) τ1) +
          (((lobattoPoly p1.val).eval (-1) : ℝ) : ℂ) *
            (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) (-1)) τ1)) = 0) ∧
  (∀ τ1 τ2, 0 ≤ τ1 → τ1 < τ2 → ∀ (q1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)),
    let c := fun s q2 ↦ Phi1 τ1 s q1 q2
    Complex.I *
        deriv (fun s ↦ ∫ y2 in (-1 : ℝ)..1,
          lobattoExpansion1D (c s) y2 * (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) τ2 -
      (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y2 in (-1 : ℝ)..1,
          deriv (lobattoExpansion1D (c τ2)) y2 *
            (((lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) +
      ((rectJac2 d)⁻¹ : ℂ) *
        ((((lobattoPoly p2.val).eval 1 : ℝ) : ℂ) *
            (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) 1) τ2) +
          (((lobattoPoly p2.val).eval (-1) : ℝ) : ℂ) *
            (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) (-1)) τ2)) = 0)

/-- Exact variational equivalence of Section 5 (`\eqref{eq:linear-sys-tbcs}` and
`\eqref{eq:linear-sys-ivps}`, lines 1860–1995): for any differentiable interior coefficient
trajectory $\hat{U}(t)$ and $C^1([0, \infty))$ boundary-projected auxiliary trajectories
$\hat{\Phi}_1 = \Lambda_1 \hat{\Phi}$ and $\hat{\Phi}_2 = \hat{\Phi}\Lambda_2$, the
boundary-substituted 2D and 1D Lobatto-Galerkin weak form `SatisfiesTBCWeakForm d U Phi` holds if
and only if $(\hat{U}, \hat{\Phi}_1, \hat{\Phi}_2)$ satisfies `SatisfiesTBCSemiDiscrete`. -/
theorem tbc_variational_to_semiDiscrete {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    (U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (Phi : ℝ → ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (hU_diff : ∀ t > 0, ∀ q1 q2, DifferentiableAt ℝ (fun τ ↦ U τ q1 q2) t)
    (hPhi1_c1 : ∀ τ2 > 0, ∀ q1 q2,
      ContDiffOn ℝ 1 (fun τ1 ↦ (lobattoBoundaryProjC N1 * Phi τ1 τ2) q1 q2) (Ici 0))
    (hPhi2_c1 : ∀ τ1 > 0, ∀ q1 q2,
      ContDiffOn ℝ 1 (fun τ2 ↦ (Phi τ1 τ2 * lobattoBoundaryProjC N2) q1 q2) (Ici 0))
    (hPhi2_c1_fst : ∀ τ2 ≥ 0, ∀ q1 q2,
      ContDiffOn ℝ 1 (fun τ1 ↦ (Phi τ1 τ2 * lobattoBoundaryProjC N2) q1 q2) (Ici 0))
    (hPhi1_c1_snd : ∀ τ1 ≥ 0, ∀ q1 q2,
      ContDiffOn ℝ 1 (fun τ2 ↦ (lobattoBoundaryProjC N1 * Phi τ1 τ2) q1 q2) (Ici 0)) :
    SatisfiesTBCWeakForm d U Phi ↔
      SatisfiesTBCSemiDiscrete d U
        (fun τ1 τ2 ↦ lobattoBoundaryProjC N1 * Phi τ1 τ2)
        (fun τ1 τ2 ↦ Phi τ1 τ2 * lobattoBoundaryProjC N2) := by
  let M1 := lobattoMassMatrixC N1
  let S1 := lobattoStiffnessMatrixC N1
  let L1 := lobattoBoundaryProjC N1
  let M2 := lobattoMassMatrixC N2
  let S2 := lobattoStiffnessMatrixC N2
  let L2 := lobattoBoundaryProjC N2
  let Phi1 := fun τ1 τ2 ↦ L1 * Phi τ1 τ2
  let Phi2 := fun τ1 τ2 ↦ Phi τ1 τ2 * L2
  have hb1 : (rectBeta1 d : ℂ) = (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) := by
    rw [rectBeta1_eq_zpow]
  have hb2 : (rectBeta2 d : ℂ) = (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) := by
    rw [rectBeta2_eq_zpow]
  have hsb1 : ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) = ((rectJac1 d)⁻¹ : ℂ) := by
    rw [sqrt_rectBeta1 hd]; push_cast; rfl
  have hsb2 : ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) = ((rectJac2 d)⁻¹ : ℂ) := by
    rw [sqrt_rectBeta2 hd]; push_cast; rfl
  have hmain_eq : ∀ t > 0, ∀ (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)),
      Complex.I *
          deriv (fun τ ↦ ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion2D (U τ) y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) t -
        (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
          (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            deriv (fun s ↦ lobattoExpansion2D (U t) s y2) y1 *
              (((lobattoPoly p1.val).derivative.eval y1 *
                (lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) -
        (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
          (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            deriv (fun s ↦ lobattoExpansion2D (U t) y1 s) y2 *
              (((lobattoPoly p1.val).eval y1 *
                (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) +
        tbcSubstitutedBoundary1 d Phi p1 p2 t +
        tbcSubstitutedBoundary2 d Phi p1 p2 t =
      (Complex.I • (M1 * deriv U t * M2) -
        (((rectBeta1 d : ℝ) : ℂ) • (S1 * U t * M2) +
          ((rectBeta2 d : ℝ) : ℂ) • (M1 * U t * S2) +
          phaseNegPiFour •
            (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
                (halfTimeDeriv (fun s ↦ Phi1 s t) t * M2) +
              ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
                (M1 * halfTimeDeriv (fun s ↦ Phi2 t s) t)))) p1 p2 := by
    intro t ht p1 p2
    let b : ℝ := t + 1
    have ht_Ioo : t ∈ Ioo 0 b := ⟨ht, by linarith⟩
    have hPhi1_b : ∀ q1 q2, ContDiffOn ℝ 1 (fun τ1 ↦ Phi1 τ1 t q1 q2) (Icc 0 b) :=
      fun q1 q2 ↦ (hPhi1_c1 t ht q1 q2).mono Icc_subset_Ici_self
    have hPhi2_b : ∀ q1 q2, ContDiffOn ℝ 1 (fun τ2 ↦ Phi2 t τ2 q1 q2) (Icc 0 b) :=
      fun q1 q2 ↦ (hPhi2_c1 t ht q1 q2).mono Icc_subset_Ici_self
    let U' : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
      Matrix.of fun q1 q2 ↦ deriv (fun τ ↦ U τ q1 q2) t
    have hU'_hd : ∀ q1 q2, HasDerivAt (fun τ ↦ U τ q1 q2) (U' q1 q2) t :=
      fun q1 q2 ↦ (hU_diff t ht q1 q2).hasDerivAt
    have hU'_eq : deriv U t = U' :=
      (hasDerivAt_pi.mpr fun q1 ↦ hasDerivAt_pi.mpr fun q2 ↦ hU'_hd q1 q2).deriv
    have htime :
        deriv (fun τ ↦ ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion2D (U τ) y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) t =
          (M1 * U' * M2) p1 p2 := by
      have hfun : (fun τ ↦ ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion2D (U τ) y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
          fun τ ↦ (M1 * U τ * M2) p1 p2 :=
        funext fun τ ↦ integral_lobattoExpansion2D_mul_basis (U τ) p1 p2
      rw [hfun]
      have hd_entry : HasDerivAt (fun τ ↦ (M1 * U τ * M2) p1 p2) ((M1 * U' * M2) p1 p2) t := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine HasDerivAt.fun_sum fun q2 _ ↦ HasDerivAt.fun_sum fun q1 _ ↦ ?_
        simpa only [smul_eq_mul, mul_left_comm, mul_assoc] using
          (hU'_hd q1 q2).smul_const (M1 p1 q1 * M2 q2 p2)
      exact hd_entry.deriv
    let V1 := halfTimeDeriv (fun s ↦ Phi1 s t) t
    let V2 := halfTimeDeriv (fun s ↦ Phi2 t s) t
    have hPhi1_eval_bdry (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y2 s : ℝ) :
        lobattoExpansion2D (Phi s t) σ y2 = lobattoExpansion2D (Phi1 s t) σ y2 := by
      simp only [lobattoExpansion2D_def, lobattoBasis2D_apply, Phi1, L1,
        lobattoBoundaryProjC_mul_apply]
      refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ ?_
      by_cases hq1 : q1.val < 2
      · simp [hq1]
      · simp only [hq1, ↓reduceIte, zero_mul]
        rcases hσ with rfl | rfl
        · rw [lobattoPoly_eval_one, ite_eq_right fun h ↦ by omega]; simp
        · rw [lobattoPoly_eval_neg_one, ite_eq_right fun h ↦ by omega]; simp
    have hPhi2_eval_bdry (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y1 s : ℝ) :
        lobattoExpansion2D (Phi t s) y1 σ = lobattoExpansion2D (Phi2 t s) y1 σ := by
      simp only [lobattoExpansion2D_def, lobattoBasis2D_apply, Phi2, L2,
        mul_lobattoBoundaryProjC_apply]
      refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ ?_
      by_cases hq2 : q2.val < 2
      · simp [hq2]
      · simp only [hq2, ↓reduceIte, zero_mul]
        rcases hσ with rfl | rfl
        · rw [lobattoPoly_eval_one, ite_eq_right fun h ↦ by omega]; simp
        · rw [lobattoPoly_eval_neg_one, ite_eq_right fun h ↦ by omega]; simp
    have hV1_comm (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y2 : ℝ) :
        halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi s t) σ y2) t =
          lobattoExpansion2D V1 σ y2 := by
      rw [show (fun s ↦ lobattoExpansion2D (Phi s t) σ y2) =
          fun s ↦ lobattoExpansion2D (Phi1 s t) σ y2 from funext (hPhi1_eval_bdry σ hσ y2)]
      refine halfTimeDeriv_linearMap_matrix
        { toFun := fun X ↦ lobattoExpansion2D X σ y2
          map_add' := fun X Y ↦ by
            simp only [lobattoExpansion2D_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r X ↦ by
            simp only [lobattoExpansion2D_def, Matrix.smul_apply, Complex.real_smul,
              RingHom.id_apply, Finset.mul_sum, mul_assoc] } hPhi1_b ht_Ioo
    have hV2_comm (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y1 : ℝ) :
        halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi t s) y1 σ) t =
          lobattoExpansion2D V2 y1 σ := by
      rw [show (fun s ↦ lobattoExpansion2D (Phi t s) y1 σ) =
          fun s ↦ lobattoExpansion2D (Phi2 t s) y1 σ from funext (hPhi2_eval_bdry σ hσ y1)]
      refine halfTimeDeriv_linearMap_matrix
        { toFun := fun X ↦ lobattoExpansion2D X y1 σ
          map_add' := fun X Y ↦ by
            simp only [lobattoExpansion2D_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r X ↦ by
            simp only [lobattoExpansion2D_def, Matrix.smul_apply, Complex.real_smul,
              RingHom.id_apply, Finset.mul_sum, mul_assoc] } hPhi2_b ht_Ioo
    have hI1 : tbcSubstitutedBoundary1 d Phi p1 p2 t =
        -phaseNegPiFour * ((rectJac1 d)⁻¹ : ℂ) * (V1 * M2) p1 p2 := by
      rw [tbcSubstitutedBoundary1]
      have hcongr : (fun y2 : ℝ ↦
            ((((lobattoPoly p1.val).eval 1 : ℝ) : ℂ) *
                (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi s t) 1 y2) t) +
              (((lobattoPoly p1.val).eval (-1) : ℝ) : ℂ) *
                (-phaseNegPiFour *
                  halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi s t) (-1) y2) t)) *
              (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) =
          fun y2 ↦ (-phaseNegPiFour) *
            ((((lobattoPoly p1.val).eval 1 : ℝ) : ℂ) *
                ((((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D V1 1 y2) +
              (((lobattoPoly p1.val).eval (-1) : ℝ) : ℂ) *
                ((((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D V1 (-1) y2)) := by
        ext y2; rw [hV1_comm 1 (Or.inl rfl) y2, hV1_comm (-1) (Or.inr rfl) y2]; ring
      have hcont (σ : ℝ) : IntervalIntegrable
          (fun y2 : ℝ ↦ (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D V1 σ y2)
          volume (-1) 1 := by
        simp only [lobattoExpansion2D_def, lobattoBasis2D_apply]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hcont 1).const_mul _) ((hcont (-1)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        boundary_mass_fst_lobattoExpansion2D V1 p1 p2]
      have hV1_idem : L1 * V1 = V1 := by
        have hlin : L1 * V1 = halfTimeDeriv (fun s ↦ L1 * Phi1 s t) t :=
          (halfTimeDeriv_linearMap_matrix
            { toFun := fun X ↦ L1 * X
              map_add' := fun X Y ↦ Matrix.mul_add L1 X Y
              map_smul' := fun r X ↦ by
                ext i j; simp only [RingHom.id_apply, Matrix.mul_apply, Matrix.smul_apply,
                  Complex.real_smul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring } hPhi1_b ht_Ioo).symm
        rw [hlin]; congr 1; ext s; simp only [Phi1, ← Matrix.mul_assoc, L1,
          lobattoBoundaryProjC_idempotent]
      change ((rectJac1 d)⁻¹ : ℂ) * ((-phaseNegPiFour) * (L1 * V1 * M2) p1 p2) = _
      rw [hV1_idem]; ring
    have hI2 : tbcSubstitutedBoundary2 d Phi p1 p2 t =
        -phaseNegPiFour * ((rectJac2 d)⁻¹ : ℂ) * (M1 * V2) p1 p2 := by
      rw [tbcSubstitutedBoundary2]
      have hcongr : (fun y1 : ℝ ↦
            ((((lobattoPoly p2.val).eval 1 : ℝ) : ℂ) *
                (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi t s) y1 1) t) +
              (((lobattoPoly p2.val).eval (-1) : ℝ) : ℂ) *
                (-phaseNegPiFour *
                  halfTimeDeriv (fun s ↦ lobattoExpansion2D (Phi t s) y1 (-1)) t)) *
              (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ)) =
          fun y1 ↦ (-phaseNegPiFour) *
            ((((lobattoPoly p2.val).eval 1 : ℝ) : ℂ) *
                ((((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D V2 y1 1) +
              (((lobattoPoly p2.val).eval (-1) : ℝ) : ℂ) *
                ((((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D V2 y1 (-1))) := by
        ext y1; rw [hV2_comm 1 (Or.inl rfl) y1, hV2_comm (-1) (Or.inr rfl) y1]; ring
      have hcont (σ : ℝ) : IntervalIntegrable
          (fun y1 : ℝ ↦ (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D V2 y1 σ)
          volume (-1) 1 := by
        simp only [lobattoExpansion2D_def, lobattoBasis2D_apply]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hcont 1).const_mul _) ((hcont (-1)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        boundary_mass_snd_lobattoExpansion2D V2 p1 p2]
      have hV2_idem : V2 * L2 = V2 := by
        have hlin : V2 * L2 = halfTimeDeriv (fun s ↦ Phi2 t s * L2) t :=
          (halfTimeDeriv_linearMap_matrix
            { toFun := fun X ↦ X * L2
              map_add' := fun X Y ↦ Matrix.add_mul X Y L2
              map_smul' := fun r X ↦ by
                ext i j; simp only [RingHom.id_apply, Matrix.mul_apply, Matrix.smul_apply,
                  Complex.real_smul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring } hPhi2_b ht_Ioo).symm
        rw [hlin]; congr 1; ext s; simp only [Phi2, Matrix.mul_assoc, L2,
          lobattoBoundaryProjC_idempotent]
      change ((rectJac2 d)⁻¹ : ℂ) * ((-phaseNegPiFour) * (M1 * V2 * L2) p1 p2) = _
      rw [Matrix.mul_assoc M1 V2 L2, hV2_idem]; ring
    rw [htime, integral_deriv_fst_lobattoExpansion2D_mul,
      integral_deriv_snd_lobattoExpansion2D_mul, hI1, hI2, hU'_eq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hb1, hb2, hsb1, hsb2, M1, M2, S1, S2, V1, V2]
    ring
  have hivp2_eq : ∀ τ1 τ2, 0 ≤ τ2 → τ2 < τ1 → ∀ (p1 : Fin (N1 + 1)) (q2 : Fin (N2 + 1)),
      let c := fun s q1 ↦ Phi2 s τ2 q1 q2
      Complex.I *
          deriv (fun s ↦ ∫ y1 in (-1 : ℝ)..1,
            lobattoExpansion1D (c s) y1 * (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ)) τ1 -
        (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
          (∫ y1 in (-1 : ℝ)..1,
            deriv (lobattoExpansion1D (c τ1)) y1 *
              (((lobattoPoly p1.val).derivative.eval y1 : ℝ) : ℂ)) +
        ((rectJac1 d)⁻¹ : ℂ) *
          ((((lobattoPoly p1.val).eval 1 : ℝ) : ℂ) *
              (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) 1) τ1) +
            (((lobattoPoly p1.val).eval (-1) : ℝ) : ℂ) *
              (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) (-1)) τ1)) =
      (Complex.I • (M1 * deriv (fun s ↦ Phi2 s τ2) τ1) -
        (((rectBeta1 d : ℝ) : ℂ) • (S1 * Phi2 τ1 τ2) +
          (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ)) •
            halfTimeDeriv (fun s ↦ L1 * Phi2 s τ2) τ1)) p1 q2 := by
    intro τ1 τ2 hτ2 hlt p1 q2 c
    have hτ1_pos : 0 < τ1 := lt_of_le_of_lt hτ2 hlt
    let b : ℝ := τ1 + 1
    have hτ1_Ioo : τ1 ∈ Ioo 0 b := ⟨hτ1_pos, by linarith⟩
    have hPhi2_b : ∀ r1 r2, ContDiffOn ℝ 1 (fun s ↦ Phi2 s τ2 r1 r2) (Icc 0 b) :=
      fun r1 r2 ↦ (hPhi2_c1_fst τ2 hτ2 r1 r2).mono Icc_subset_Ici_self
    let c' : Fin (N1 + 1) → ℂ := fun q1 ↦ deriv (fun s ↦ Phi2 s τ2 q1 q2) τ1
    have hc_hd : ∀ q1, HasDerivAt (fun s ↦ c s q1) (c' q1) τ1 := fun q1 ↦
      ((hPhi2_c1_fst τ2 hτ2 q1 q2).differentiableOn one_ne_zero).differentiableAt
        (Ici_mem_nhds hτ1_pos) |>.hasDerivAt
    have hD_eq : deriv (fun s ↦ Phi2 s τ2) τ1 =
        Matrix.of fun q1 r2 ↦ deriv (fun s ↦ Phi2 s τ2 q1 r2) τ1 :=
      (hasDerivAt_pi.mpr fun q1 ↦ hasDerivAt_pi.mpr fun r2 ↦
        (((hPhi2_c1_fst τ2 hτ2 q1 r2).differentiableOn one_ne_zero).differentiableAt
          (Ici_mem_nhds hτ1_pos)).hasDerivAt).deriv
    have htime :
        deriv (fun s ↦ ∫ y1 in (-1 : ℝ)..1,
            lobattoExpansion1D (c s) y1 * (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ)) τ1 =
          (M1.mulVec c') p1 := by
      have hfun : (fun s ↦ ∫ y1 in (-1 : ℝ)..1,
            lobattoExpansion1D (c s) y1 * (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ)) =
          fun s ↦ (M1.mulVec (c s)) p1 :=
        funext fun s ↦ integral_lobattoExpansion1D_mul_basis (c s) p1
      rw [hfun]
      have hd_mv : HasDerivAt (fun s ↦ (M1.mulVec (c s)) p1) ((M1.mulVec c') p1) τ1 := by
        simp only [Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun q1 _ ↦ (hc_hd q1).const_mul (M1 p1 q1)
      exact hd_mv.deriv
    let W := halfTimeDeriv (fun s ↦ Phi2 s τ2) τ1
    have hL1W : halfTimeDeriv (fun s ↦ L1 * Phi2 s τ2) τ1 = L1 * W :=
      halfTimeDeriv_linearMap_matrix
        { toFun := fun X ↦ L1 * X
          map_add' := fun X Y ↦ Matrix.mul_add L1 X Y
          map_smul' := fun r X ↦ by
            ext i j; simp only [RingHom.id_apply, Matrix.mul_apply, Matrix.smul_apply,
              Complex.real_smul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring } hPhi2_b hτ1_Ioo
    have hW_comm (σ : ℝ) :
        halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) σ) τ1 =
          lobattoExpansion1D (fun q1 ↦ W q1 q2) σ :=
      halfTimeDeriv_linearMap_matrix
        { toFun := fun X ↦ lobattoExpansion1D (fun q1 ↦ X q1 q2) σ
          map_add' := fun X Y ↦ by
            simp only [lobattoExpansion1D_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r X ↦ by
            simp only [lobattoExpansion1D_def, Matrix.smul_apply, Complex.real_smul,
              RingHom.id_apply, Finset.mul_sum, mul_assoc] } hPhi2_b hτ1_Ioo
    have hend := endpoint_sum_lobattoExpansion1D (fun q1 ↦ W q1 q2) p1
    have hLW : (L1 * W) p1 q2 = (L1.mulVec fun q1 ↦ W q1 q2) p1 := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, L1]
    have hMc : (M1 * Matrix.of fun q1 r2 ↦ deriv (fun s ↦ Phi2 s τ2 q1 r2) τ1) p1 q2 =
        (M1.mulVec c') p1 := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, c']
    have hSc : (S1 * Phi2 τ1 τ2) p1 q2 = (S1.mulVec (c τ1)) p1 := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, c]
    rw [htime, integral_deriv_lobattoExpansion1D_mul (c τ1) p1, hW_comm 1, hW_comm (-1),
      hD_eq, hL1W]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hb1, hsb1]
    rw [hMc, hSc, hLW]
    linear_combination -((rectJac1 d)⁻¹ : ℂ) * phaseNegPiFour * hend
  have hivp1_eq : ∀ τ1 τ2, 0 ≤ τ1 → τ1 < τ2 → ∀ (q1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)),
      let c := fun s q2 ↦ Phi1 τ1 s q1 q2
      Complex.I *
          deriv (fun s ↦ ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion1D (c s) y2 * (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) τ2 -
        (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
          (∫ y2 in (-1 : ℝ)..1,
            deriv (lobattoExpansion1D (c τ2)) y2 *
              (((lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) +
        ((rectJac2 d)⁻¹ : ℂ) *
          ((((lobattoPoly p2.val).eval 1 : ℝ) : ℂ) *
              (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) 1) τ2) +
            (((lobattoPoly p2.val).eval (-1) : ℝ) : ℂ) *
              (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) (-1)) τ2)) =
      (Complex.I • (deriv (fun s ↦ Phi1 τ1 s) τ2 * M2) -
        (((rectBeta2 d : ℝ) : ℂ) • (Phi1 τ1 τ2 * S2) +
          (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ)) •
            halfTimeDeriv (fun s ↦ Phi1 τ1 s * L2) τ2)) q1 p2 := by
    intro τ1 τ2 hτ1 hlt q1 p2 c
    have hτ2_pos : 0 < τ2 := lt_of_le_of_lt hτ1 hlt
    let b : ℝ := τ2 + 1
    have hτ2_Ioo : τ2 ∈ Ioo 0 b := ⟨hτ2_pos, by linarith⟩
    have hPhi1_b : ∀ r1 r2, ContDiffOn ℝ 1 (fun s ↦ Phi1 τ1 s r1 r2) (Icc 0 b) :=
      fun r1 r2 ↦ (hPhi1_c1_snd τ1 hτ1 r1 r2).mono Icc_subset_Ici_self
    let c' : Fin (N2 + 1) → ℂ := fun q2 ↦ deriv (fun s ↦ Phi1 τ1 s q1 q2) τ2
    have hc_hd : ∀ q2, HasDerivAt (fun s ↦ c s q2) (c' q2) τ2 := fun q2 ↦
      ((hPhi1_c1_snd τ1 hτ1 q1 q2).differentiableOn one_ne_zero).differentiableAt
        (Ici_mem_nhds hτ2_pos) |>.hasDerivAt
    have hD_eq : deriv (fun s ↦ Phi1 τ1 s) τ2 =
        Matrix.of fun r1 q2 ↦ deriv (fun s ↦ Phi1 τ1 s r1 q2) τ2 :=
      (hasDerivAt_pi.mpr fun r1 ↦ hasDerivAt_pi.mpr fun q2 ↦
        (((hPhi1_c1_snd τ1 hτ1 r1 q2).differentiableOn one_ne_zero).differentiableAt
          (Ici_mem_nhds hτ2_pos)).hasDerivAt).deriv
    have htime :
        deriv (fun s ↦ ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion1D (c s) y2 * (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) τ2 =
          (M2.mulVec c') p2 := by
      have hfun : (fun s ↦ ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion1D (c s) y2 * (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) =
          fun s ↦ (M2.mulVec (c s)) p2 :=
        funext fun s ↦ integral_lobattoExpansion1D_mul_basis (c s) p2
      rw [hfun]
      have hd_mv : HasDerivAt (fun s ↦ (M2.mulVec (c s)) p2) ((M2.mulVec c') p2) τ2 := by
        simp only [Matrix.mulVec, dotProduct]
        refine HasDerivAt.fun_sum fun q2 _ ↦ ?_
        simpa only [smul_eq_mul, mul_comm] using (hc_hd q2).smul_const (M2 p2 q2)
      exact hd_mv.deriv
    let W := halfTimeDeriv (fun s ↦ Phi1 τ1 s) τ2
    have hWL2 : halfTimeDeriv (fun s ↦ Phi1 τ1 s * L2) τ2 = W * L2 :=
      halfTimeDeriv_linearMap_matrix
        { toFun := fun X ↦ X * L2
          map_add' := fun X Y ↦ Matrix.add_mul X Y L2
          map_smul' := fun r X ↦ by
            ext i j; simp only [RingHom.id_apply, Matrix.mul_apply, Matrix.smul_apply,
              Complex.real_smul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring } hPhi1_b hτ2_Ioo
    have hW_comm (σ : ℝ) :
        halfTimeDeriv (fun s ↦ lobattoExpansion1D (c s) σ) τ2 =
          lobattoExpansion1D (fun q2 ↦ W q1 q2) σ :=
      halfTimeDeriv_linearMap_matrix
        { toFun := fun X ↦ lobattoExpansion1D (fun q2 ↦ X q1 q2) σ
          map_add' := fun X Y ↦ by
            simp only [lobattoExpansion1D_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r X ↦ by
            simp only [lobattoExpansion1D_def, Matrix.smul_apply, Complex.real_smul,
              RingHom.id_apply, Finset.mul_sum, mul_assoc] } hPhi1_b hτ2_Ioo
    have hend := endpoint_sum_lobattoExpansion1D (fun q2 ↦ W q1 q2) p2
    have hWL : (W * L2) q1 p2 = (L2.mulVec fun q2 ↦ W q1 q2) p2 := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym : L2 k p2 = L2 p2 k := (lobattoBoundaryProjC_isSymm N2).apply p2 k
      rw [hsym, mul_comm]
    have hMc : ((Matrix.of fun r1 q2 ↦ deriv (fun s ↦ Phi1 τ1 s r1 q2) τ2) * M2) q1 p2 =
        (M2.mulVec c') p2 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, c']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym : M2 k p2 = M2 p2 k := (lobattoMassMatrixC_isSymm N2).apply p2 k
      rw [hsym, mul_comm]
    have hSc : (Phi1 τ1 τ2 * S2) q1 p2 = (S2.mulVec (c τ2)) p2 := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, c]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym : S2 k p2 = S2 p2 k := (lobattoStiffnessMatrixC_isSymm N2).apply p2 k
      rw [hsym, mul_comm]
    rw [htime, integral_deriv_lobattoExpansion1D_mul (c τ2) p2, hW_comm 1, hW_comm (-1),
      hD_eq, hWL2]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hb2, hsb2]
    rw [hMc, hSc, hWL]
    linear_combination -((rectJac2 d)⁻¹ : ℂ) * phaseNegPiFour * hend
  constructor
  · rintro ⟨hm, hd', h2, h1⟩
    refine ⟨fun t ht ↦ ?_, hd', fun τ1 τ2 hτ2 hlt ↦ ?_, fun τ1 τ2 hτ1 hlt ↦ ?_⟩
    · ext p1 p2
      have hp := hmain_eq t ht p1 p2
      rw [hm t ht p1 p2] at hp
      exact sub_eq_zero.mp hp.symm
    · ext p1 q2
      have hp := hivp2_eq τ1 τ2 hτ2 hlt p1 q2
      dsimp only at hp
      have hw := h2 τ1 τ2 hτ2 hlt p1 q2
      dsimp only at hw
      rw [hw] at hp
      exact sub_eq_zero.mp hp.symm
    · ext q1 p2
      have hp := hivp1_eq τ1 τ2 hτ1 hlt q1 p2
      dsimp only at hp
      have hw := h1 τ1 τ2 hτ1 hlt q1 p2
      dsimp only at hw
      rw [hw] at hp
      exact sub_eq_zero.mp hp.symm
  · rintro ⟨hm, hd', h2, h1⟩
    refine ⟨fun t ht p1 p2 ↦ ?_, hd', fun τ1 τ2 hτ2 hlt p1 q2 ↦ ?_,
      fun τ1 τ2 hτ1 hlt q1 p2 ↦ ?_⟩
    · have hp := hmain_eq t ht p1 p2
      have hs := congrArg (fun M ↦ M p1 p2) (hm t ht)
      rw [hp, Matrix.sub_apply, hs, sub_self]
    · have hp := hivp2_eq τ1 τ2 hτ2 hlt p1 q2
      have hs := congrArg (fun M ↦ M p1 q2) (h2 τ1 τ2 hτ2 hlt)
      dsimp only at hp ⊢
      rw [hp, Matrix.sub_apply, hs, sub_self]
    · have hp := hivp1_eq τ1 τ2 hτ1 hlt q1 p2
      have hs := congrArg (fun M ↦ M q1 p2) (h1 τ1 τ2 hτ1 hlt)
      dsimp only at hp ⊢
      rw [hp, Matrix.sub_apply, hs, sub_self]

/-- Non-vacuity witness for `tbc_variational_to_semiDiscrete`: a concrete nonzero interior
trajectory $U(t) \not\equiv 0$ and two-time field $\Phi(\tau_1, \tau_2) = U(\tau_1)$ at
$N_1 = N_2 = 2$ satisfy all regularity hypotheses and instantiate the equivalence
`SatisfiesTBCWeakForm d U Phi ↔ SatisfiesTBCSemiDiscrete d U (Λ₁ Φ) (Φ Λ₂)` without collapsing
to $(U, \Phi) \equiv (0, 0)$. -/
theorem tbc_variational_to_semiDiscrete_nonvacuous {d : RectDomain} (hd : d.IsNonDegenerate) :
    ∃ (U : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (Phi : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ),
      U 0 ≠ 0 ∧ (∀ t, Phi t t = U t) ∧
      (SatisfiesTBCWeakForm d U Phi ↔
        SatisfiesTBCSemiDiscrete d U
          (fun τ1 τ2 ↦ lobattoBoundaryProjC 2 * Phi τ1 τ2)
          (fun τ1 τ2 ↦ Phi τ1 τ2 * lobattoBoundaryProjC 2)) := by
  let U0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then 1 else 0
  refine ⟨fun _ ↦ U0, fun _ _ ↦ U0, ?_, fun _ ↦ rfl,
    tbc_variational_to_semiDiscrete hd (fun _ ↦ U0) (fun _ _ ↦ U0)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun _ _ _ _ ↦ contDiffOn_const)
      (fun _ _ _ _ ↦ contDiffOn_const)
      (fun _ _ _ _ ↦ contDiffOn_const)
      (fun _ _ _ _ ↦ contDiffOn_const)⟩
  intro h0
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) h0
  simp [U0] at h22

/-! ### Section 5.2: Novel Padé Operators and Remark 4 History Decomposition -/

/-- Novel Padé implicit LHS operator $L_{\mathrm{NP}}(\alpha_1, \alpha_2, \varpi^{(1/2)}) U =
M_1 U M_2 + \alpha_1^{-2} S_1 U M_2 + \alpha_2^{-2} M_1 U S_2 +
\varpi^{(1/2)}(\alpha_1^{-1}\Lambda_1 U M_2 + \alpha_2^{-1} M_1 U \Lambda_2)$
from `\eqref{eq:sys-main-1}` and `\eqref{eq:sys-main-2}`. -/
noncomputable def npImplicitLHS {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos : ℝ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  M1 * U * M2 +
    (α1⁻¹ ^ 2) • (S1 * U * M2) + (α2⁻¹ ^ 2) • (M1 * U * S2) +
    (ϖPos : ℂ) • (α1⁻¹ • (L1 * U * M2) + α2⁻¹ • (M1 * U * L2))

theorem npImplicitLHS_def {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos : ℝ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npImplicitLHS α1 α2 ϖPos U =
      lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2 +
        (α1⁻¹ ^ 2) • (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2) +
        (α2⁻¹ ^ 2) • (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2) +
        (ϖPos : ℂ) • (α1⁻¹ • (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2) +
          α2⁻¹ • (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)) := rfl

@[simp]
theorem npImplicitLHS_zero {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos : ℝ) :
    npImplicitLHS (N1 := N1) (N2 := N2) α1 α2 ϖPos 0 = 0 := by
  simp [npImplicitLHS_def]

theorem npImplicitLHS_add {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos : ℝ)
    (U V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npImplicitLHS α1 α2 ϖPos (U + V) =
      npImplicitLHS α1 α2 ϖPos U + npImplicitLHS α1 α2 ϖPos V := by
  simp only [npImplicitLHS_def, Matrix.add_mul, Matrix.mul_add, smul_add]
  abel

theorem npImplicitLHS_smul {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos : ℝ) (c : ℂ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npImplicitLHS α1 α2 ϖPos (c • U) = c • npImplicitLHS α1 α2 ϖPos U := by
  simp only [npImplicitLHS_def, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_comm c]

/-- Left 1D segment implicit operator for NP-BDF1 / NP-TR auxiliary solves `\eqref{eq:sys-aux-1}`,
`\eqref{eq:sys-aux-2}`, and `\eqref{eq:sys-aux-3}`. -/
noncomputable def npSegImplicitLeft {N1 N2 : ℕ} (α1 : ℂ) (ϖPos : ℝ)
    (A : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  (lobattoMassMatrixC N1 +
    (α1⁻¹ ^ 2) • lobattoStiffnessMatrixC N1 +
    ((ϖPos : ℂ) * α1⁻¹) • lobattoBoundaryProjC N1) * A

theorem npSegImplicitLeft_def {N1 N2 : ℕ} (α1 : ℂ) (ϖPos : ℝ)
    (A : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npSegImplicitLeft α1 ϖPos A =
      (lobattoMassMatrixC N1 +
        (α1⁻¹ ^ 2) • lobattoStiffnessMatrixC N1 +
        ((ϖPos : ℂ) * α1⁻¹) • lobattoBoundaryProjC N1) * A := rfl

/-- Right 1D segment implicit operator for NP-BDF1 / NP-TR auxiliary solves `\eqref{eq:sys-aux-1}`,
`\eqref{eq:sys-aux-2}`, and `\eqref{eq:sys-aux-3}`. -/
noncomputable def npSegImplicitRight {N1 N2 : ℕ} (α2 : ℂ) (ϖPos : ℝ)
    (A : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  A * (lobattoMassMatrixC N2 +
    (α2⁻¹ ^ 2) • lobattoStiffnessMatrixC N2 +
    ((ϖPos : ℂ) * α2⁻¹) • lobattoBoundaryProjC N2)

theorem npSegImplicitRight_def {N1 N2 : ℕ} (α2 : ℂ) (ϖPos : ℝ)
    (A : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npSegImplicitRight α2 ϖPos A =
      A * (lobattoMassMatrixC N2 +
        (α2⁻¹ ^ 2) • lobattoStiffnessMatrixC N2 +
        ((ϖPos : ℂ) * α2⁻¹) • lobattoBoundaryProjC N2) := rfl

/-- NP-BDF1 history matrix $\mathcal{B}^{j+1}$ from line 2394. -/
noncomputable def npHistory {N1 N2 K : ℕ} (d : RectDomain) (ρ : ℝ)
    (A1_off A2_off : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  (stepAlpha ρ (rectBeta1 d))⁻¹ •
      ((∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A1_off k) * lobattoMassMatrixC N2) +
    (stepAlpha ρ (rectBeta2 d))⁻¹ •
      (lobattoMassMatrixC N1 * (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A2_off k))

theorem npHistory_def {N1 N2 K : ℕ} (d : RectDomain) (ρ : ℝ)
    (A1_off A2_off : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npHistory d ρ A1_off A2_off =
      (stepAlpha ρ (rectBeta1 d))⁻¹ •
          ((∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A1_off k) * lobattoMassMatrixC N2) +
        (stepAlpha ρ (rectBeta2 d))⁻¹ •
          (lobattoMassMatrixC N1 * (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A2_off k)) := rfl

/-- Remark 4 (`\ref{rem:np-bdf1-hist}`) left-segment history vector. -/
noncomputable def npSegHistLeft {N1 N2 K : ℕ} (ρ : ℝ)
    (A1_off : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N2 + 1) → ℂ :=
  fun q2 ↦ ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) * A1_off k 0 q2

/-- Remark 4 (`\ref{rem:np-bdf1-hist}`) right-segment history vector. -/
noncomputable def npSegHistRight {N1 N2 K : ℕ} (hN1 : 1 ≤ N1) (ρ : ℝ)
    (A1_off : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N2 + 1) → ℂ :=
  fun q2 ↦ ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) * A1_off k ⟨1, by omega⟩ q2

/-- Remark 4 (`\ref{rem:np-bdf1-hist}`) bottom-segment history vector. -/
noncomputable def npSegHistBottom {N1 N2 K : ℕ} (ρ : ℝ)
    (A2_off : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N1 + 1) → ℂ :=
  fun q1 ↦ ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) * A2_off k q1 0

/-- Remark 4 (`\ref{rem:np-bdf1-hist}`) top-segment history vector. -/
noncomputable def npSegHistTop {N1 N2 K : ℕ} (hN2 : 1 ≤ N2) (ρ : ℝ)
    (A2_off : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N1 + 1) → ℂ :=
  fun q1 ↦ ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) * A2_off k q1 ⟨1, by omega⟩

/-- Remark 4 (`\ref{rem:np-bdf1-hist}`, lines 2415–2423) rank-1 outer-product decomposition of
the NP-BDF1 history matrix $\mathcal{B}^{j+1}$ when $\Lambda_1 A_{1,k} = A_{1,k}$ and
$A_{2,k}\Lambda_2 = A_{2,k}$. -/
theorem npHistory_eq_vecMulVec {N1 N2 K : ℕ} (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2)
    (d : RectDomain) (ρ : ℝ)
    (A1_off A2_off : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (hA1 : ∀ k, lobattoBoundaryProjC N1 * A1_off k = A1_off k)
    (hA2 : ∀ k, A2_off k * lobattoBoundaryProjC N2 = A2_off k) :
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    npHistory d ρ A1_off A2_off =
      α1⁻¹ • Matrix.vecMulVec (Pi.single 0 1) (Matrix.vecMul (npSegHistLeft ρ A1_off) M2) +
      α1⁻¹ • Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1)
        (Matrix.vecMul (npSegHistRight hN1 ρ A1_off) M2) +
      α2⁻¹ • Matrix.vecMulVec (Matrix.mulVec M1 (npSegHistBottom ρ A2_off)) (Pi.single 0 1) +
      α2⁻¹ • Matrix.vecMulVec (Matrix.mulVec M1 (npSegHistTop hN2 ρ A2_off))
        (Pi.single ⟨1, by omega⟩ 1) := by
  intro α1 α2 M1 M2
  let S1 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A1_off k
  let S2 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A2_off k
  have hS1_supp : lobattoBoundaryProjC N1 * S1 = S1 := by
    simp only [S1, Matrix.mul_sum, Matrix.mul_smul, hA1]
  have hS2_supp : S2 * lobattoBoundaryProjC N2 = S2 := by
    simp only [S2, Matrix.sum_mul, Matrix.smul_mul, hA2]
  have hrow0 : (fun q2 ↦ S1 0 q2) = npSegHistLeft ρ A1_off := by
    ext q2; simp [S1, npSegHistLeft, Matrix.sum_apply, Matrix.smul_apply]
  have hrow1 : (fun q2 ↦ S1 ⟨1, by omega⟩ q2) = npSegHistRight hN1 ρ A1_off := by
    ext q2; simp [S1, npSegHistRight, Matrix.sum_apply, Matrix.smul_apply]
  have hcol0 : (fun q1 ↦ S2 q1 0) = npSegHistBottom ρ A2_off := by
    ext q1; simp [S2, npSegHistBottom, Matrix.sum_apply, Matrix.smul_apply]
  have hcol1 : (fun q1 ↦ S2 q1 ⟨1, by omega⟩) = npSegHistTop hN2 ρ A2_off := by
    ext q1; simp [S2, npSegHistTop, Matrix.sum_apply, Matrix.smul_apply]
  rw [npHistory_def]
  change α1⁻¹ • (S1 * M2) + α2⁻¹ • (M1 * S2) = _
  rw [← hS1_supp, lobattoBoundaryProjC_mul_mul_eq_vecMulVec hN1 S1 M2,
    ← hS2_supp, ← Matrix.mul_assoc M1 S2 (lobattoBoundaryProjC N2),
    mul_mul_lobattoBoundaryProjC_eq_vecMulVec hN2 M1 S2,
    hrow0, hrow1, hcol0, hcol1, smul_add, smul_add]
  abel

/-! ### NP-BDF1 Auxiliary and Main System Eliminations -/

private lemma np_pade_sum_expand {N1 N2 K : ℕ} (ρ : ℝ)
    (X : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (w : Fin K → ℝ)
    (C_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) •
        (((padeGKEntry K ρ k' : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • X) +
          ((w k' : ℝ) : ℂ) • C_curr k') =
      ((1 / ρ : ℂ) * ∑ k' : Fin K, (cpGammaPos K ρ k' : ℂ)) • X +
      ∑ k' : Fin K, ((padeBarBk K ρ k' * w k' : ℝ) : ℂ) • C_curr k' := by
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 1
  · refine congrArg (· • X) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [cpGammaPos_def]; push_cast; ring
  · refine Finset.sum_congr rfl fun k' _ ↦ ?_
    push_cast; rfl

private lemma np_seg_left_elim_alg {N1 N2 K : ℕ}
    (M1 S1 L1 : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ)
    (α1 : ℂ) (ρ : ℝ) (w : Fin K → ℝ)
    (A_next A_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (C_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let C_next := fun k' : Fin K ↦
      ((padeGKEntry K ρ k' : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (L1 * A_next)) +
        ((w k' : ℝ) : ℂ) • C_curr k'
    ((M1 + (α1⁻¹ ^ 2) • S1) * A_next =
      M1 * A_curr - α1⁻¹ • ((padeBarB0 K ρ : ℂ) • (L1 * A_next) -
        ∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) • C_next k')) ↔
    ((M1 + (α1⁻¹ ^ 2) • S1 + ((cpVarphiPos K ρ : ℂ) * α1⁻¹) • L1) * A_next =
      M1 * A_curr + α1⁻¹ •
        (∑ k' : Fin K, ((padeBarBk K ρ k' * w k' : ℝ) : ℂ) • C_curr k')) := by
  intro C_next
  rw [show (∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) • C_next k') =
        ((1 / ρ : ℂ) * ∑ k' : Fin K, (cpGammaPos K ρ k' : ℂ)) • (L1 * A_next) +
        ∑ k' : Fin K, ((padeBarBk K ρ k' * w k' : ℝ) : ℂ) • C_curr k' from
      np_pade_sum_expand ρ (L1 * A_next) w C_curr, cpVarphiPos_def]
  simp only [Matrix.add_mul, Matrix.smul_mul]
  push_cast
  generalize (∑ k' : Fin K, (cpGammaPos K ρ k' : ℂ)) = sG
  generalize (∑ k' : Fin K, ((padeBarBk K ρ k' * w k' : ℝ) : ℂ) • C_curr k') = sC
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> module

private lemma np_seg_right_elim_alg {N1 N2 K : ℕ}
    (M2 S2 L2 : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ)
    (α2 : ℂ) (ρ : ℝ) (w : Fin K → ℝ)
    (A_next A_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (C_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let C_next := fun k' : Fin K ↦
      ((padeGKEntry K ρ k' : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (A_next * L2)) +
        ((w k' : ℝ) : ℂ) • C_curr k'
    (A_next * (M2 + (α2⁻¹ ^ 2) • S2) =
      A_curr * M2 - α2⁻¹ • ((padeBarB0 K ρ : ℂ) • (A_next * L2) -
        ∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) • C_next k')) ↔
    (A_next * (M2 + (α2⁻¹ ^ 2) • S2 + ((cpVarphiPos K ρ : ℂ) * α2⁻¹) • L2) =
      A_curr * M2 + α2⁻¹ •
        (∑ k' : Fin K, ((padeBarBk K ρ k' * w k' : ℝ) : ℂ) • C_curr k')) := by
  intro C_next
  rw [show (∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) • C_next k') =
        ((1 / ρ : ℂ) * ∑ k' : Fin K, (cpGammaPos K ρ k' : ℂ)) • (A_next * L2) +
        ∑ k' : Fin K, ((padeBarBk K ρ k' * w k' : ℝ) : ℂ) • C_curr k' from
      np_pade_sum_expand ρ (A_next * L2) w C_curr, cpVarphiPos_def]
  simp only [Matrix.mul_add, Matrix.mul_smul]
  push_cast
  generalize (∑ k' : Fin K, (cpGammaPos K ρ k' : ℂ)) = sG
  generalize (∑ k' : Fin K, ((padeBarBk K ρ k' * w k' : ℝ) : ℂ) • C_curr k') = sC
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> module

/-- NP-BDF1 left-segment ($\Gamma_{a_2}$) corner auxiliary solve elimination
(`\eqref{eq:ls-auxi-np-disc}` $\implies$ `\eqref{eq:sys-aux-1}`, repaired sign on the corner
history term). -/
theorem npBDF1_aux_elimination {N1 N2 K : ℕ} {d : RectDomain} (_hd : d.IsNonDegenerate)
    {Δt : ℝ} (_hΔt : 0 < Δt)
    (A2_next A2_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (C_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 1 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let M1 := lobattoMassMatrixC N1
    let S1 := lobattoStiffnessMatrixC N1
    let L1 := lobattoBoundaryProjC N1
    let C_next := fun k' : Fin K ↦
      ((padeGKEntry K ρ k' : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (L1 * A2_next) + C_curr k')
    ((M1 + (α1⁻¹ ^ 2) • S1) * A2_next =
      M1 * A2_curr - α1⁻¹ • ((padeBarB0 K ρ : ℂ) • (L1 * A2_next) -
        ∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) • C_next k')) ↔
    (npSegImplicitLeft α1 (cpVarphiPos K ρ) A2_next =
      M1 * A2_curr + α1⁻¹ • (∑ k' : Fin K, (cpGammaPos K ρ k' : ℂ) • C_curr k')) := by
  simpa only [npSegImplicitLeft, cpGammaPos_def, smul_add] using
    np_seg_left_elim_alg (lobattoMassMatrixC N1) (lobattoStiffnessMatrixC N1)
      (lobattoBoundaryProjC N1) (stepAlpha (1 / Δt) (rectBeta1 d)) (1 / Δt)
      (padeGKEntry K (1 / Δt)) A2_next A2_curr C_curr

/-- NP-BDF1 right-segment ($\Gamma_{a_1}$) corner auxiliary solve elimination
(`\eqref{eq:ls-auxi-np-disc}` $\implies$ `\eqref{eq:sys-aux-1}`, repaired sign on the corner
history term and repaired $A_1^{j,j}M_2$ time index). -/
theorem npBDF1_aux_elimination_right {N1 N2 K : ℕ} {d : RectDomain} (_hd : d.IsNonDegenerate)
    {Δt : ℝ} (_hΔt : 0 < Δt)
    (A1_next A1_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (C_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 1 / Δt
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M2 := lobattoMassMatrixC N2
    let S2 := lobattoStiffnessMatrixC N2
    let L2 := lobattoBoundaryProjC N2
    let C_next := fun k' : Fin K ↦
      ((padeGKEntry K ρ k' : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (A1_next * L2) + C_curr k')
    (A1_next * (M2 + (α2⁻¹ ^ 2) • S2) =
      A1_curr * M2 - α2⁻¹ • ((padeBarB0 K ρ : ℂ) • (A1_next * L2) -
        ∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) • C_next k')) ↔
    (npSegImplicitRight α2 (cpVarphiPos K ρ) A1_next =
      A1_curr * M2 + α2⁻¹ • (∑ k' : Fin K, (cpGammaPos K ρ k' : ℂ) • C_curr k')) := by
  simpa only [npSegImplicitRight, cpGammaPos_def, smul_add] using
    np_seg_right_elim_alg (lobattoMassMatrixC N2) (lobattoStiffnessMatrixC N2)
      (lobattoBoundaryProjC N2) (stepAlpha (1 / Δt) (rectBeta2 d)) (1 / Δt)
      (padeGKEntry K (1 / Δt)) A1_next A1_curr C_curr

/-- NP-BDF1 diagonal corner ODE update equivalence (`\eqref{eq:odes-aux-corners}` $\iff$
`\eqref{eq:corner-update-bdf1}`, line 2480):
$\rho(\hat{\mathcal{C}}_{k,k'}^{j+1,j+1} - \hat{\mathcal{C}}_{k,k'}^{j,j+1}) =
-\eta_k^2 \hat{\mathcal{C}}_{k,k'}^{j+1,j+1} + \Lambda_1 \hat{\mathcal{A}}_{k',2}^{j+1,j+1}
\iff \hat{\mathcal{C}}_{k,k'}^{j+1,j+1} = \mathcal{G}_{K,k}(\frac{1}{\rho}\Lambda_1
\hat{\mathcal{A}}_{k',2}^{j+1,j+1} + \hat{\mathcal{C}}_{k,k'}^{j,j+1})$. -/
theorem npBDF1_corner_update_equiv {N1 N2 K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K)
    (C_next C_off A2_next : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ((ρ : ℂ) • (C_next - C_off) =
        -((padeEta K k ^ 2 : ℝ) : ℂ) • C_next + lobattoBoundaryProjC N1 * A2_next) ↔
      (C_next = ((padeGKEntry K ρ k : ℝ) : ℂ) •
        (((1 / ρ : ℝ) : ℂ) • (lobattoBoundaryProjC N1 * A2_next) + C_off)) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hden_pos : 0 < ρ + (padeEta K k) ^ 2 := by positivity
  have hden : (ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  have hG : ((padeGKEntry K ρ k : ℝ) : ℂ) =
      (ρ : ℂ) / ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) := by
    rw [padeGKEntry_def, padeBarEta_def]
    push_cast
    have hsq : (Real.sqrt ρ : ℂ) ^ 2 = (ρ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le]
    have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
    field_simp [hsr, hden]
    rw [hsq]
  have hmul_G : ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) * ((padeGKEntry K ρ k : ℝ) : ℂ) =
      (ρ : ℂ) := by
    rw [hG]; field_simp [hden]
  have hmul_G_inv : ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) *
      ((padeGKEntry K ρ k : ℝ) : ℂ) * ((1 / ρ : ℝ) : ℂ) = 1 := by
    rw [hmul_G]; push_cast; field_simp [hρc]
  constructor <;> intro h
  · have h1 : ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) • C_next =
        lobattoBoundaryProjC N1 * A2_next + (ρ : ℂ) • C_off := by
      rw [← sub_eq_zero] at h ⊢; rw [← h]; module
    have h2 := congrArg ((((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ))⁻¹) • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hden, one_smul] at h2
    rw [h2, smul_add, smul_add, smul_smul, smul_smul, hG]
    push_cast
    congr 1
    · congr 1; field_simp [hden, hρc]
    · congr 1; field_simp [hden]
  · rw [h]
    have h1 : ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) •
        (((padeGKEntry K ρ k : ℝ) : ℂ) •
          (((1 / ρ : ℝ) : ℂ) • (lobattoBoundaryProjC N1 * A2_next) + C_off)) =
        lobattoBoundaryProjC N1 * A2_next + (ρ : ℂ) • C_off := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, hmul_G_inv, hmul_G, one_smul]
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]; module

private lemma npBDF1_main_elim_alg {N1 N2 K : ℕ}
    (M1 S1 L1 : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ)
    (M2 S2 L2 : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ)
    (α1 α2 : ℂ) (ρ : ℝ)
    (U_next U_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_diag A2_diag : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let A1_next := fun k : Fin K ↦
      ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (L1 * U_next) + A1_diag k)
    let A2_next := fun k : Fin K ↦
      ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (U_next * L2) + A2_diag k)
    let B_a1 := α1⁻¹ • ((∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A1_diag k) * M2)
    let B_a2 := α2⁻¹ • (M1 * (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A2_diag k))
    let LHS_np :=
      M1 * U_next * M2 +
        (α1⁻¹ ^ 2) • (S1 * U_next * M2) + (α2⁻¹ ^ 2) • (M1 * U_next * S2) +
        (cpVarphiPos K ρ : ℂ) • (α1⁻¹ • (L1 * U_next * M2) + α2⁻¹ • (M1 * U_next * L2))
    (M1 * U_next * M2 + (α1⁻¹ ^ 2) • (S1 * U_next * M2) + (α2⁻¹ ^ 2) • (M1 * U_next * S2) +
      (padeBarB0 K ρ : ℂ) • (α1⁻¹ • (L1 * U_next * M2) + α2⁻¹ • (M1 * U_next * L2)) =
      M1 * U_curr * M2 +
        α1⁻¹ • ((∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_next k) * M2) +
        α2⁻¹ • (M1 * (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_next k))) ↔
    (LHS_np = M1 * U_curr * M2 + B_a1 + B_a2) := by
  intro A1_next A2_next B_a1 B_a2 LHS_np
  have hsum1 : (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_next k) =
      ((1 / ρ : ℂ) * ∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) • (L1 * U_next) +
      ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A1_diag k := by
    simpa only [A1_next, smul_add, cpGammaPos_def] using
      np_pade_sum_expand ρ (L1 * U_next) (padeGKEntry K ρ) A1_diag
  have hsum2 : (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_next k) =
      ((1 / ρ : ℂ) * ∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) • (U_next * L2) +
      ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A2_diag k := by
    simpa only [A2_next, smul_add, cpGammaPos_def] using
      np_pade_sum_expand ρ (U_next * L2) (padeGKEntry K ρ) A2_diag
  rw [hsum1, hsum2]
  simp only [LHS_np, B_a1, B_a2, cpVarphiPos_def, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  push_cast
  generalize (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A1_diag k) = sA1
  generalize (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A2_diag k) = sA2
  generalize (∑ x : Fin K, (cpGammaPos K ρ x : ℂ)) = sG
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> module

/-- NP-BDF1 main system elimination (`\eqref{eq:bdf1-main-np}` + `\eqref{eq:bdf1-aux-np}`
$\implies$ `\eqref{eq:sys-main-1}`). -/
theorem npBDF1_main_elimination {N1 N2 K : ℕ} {d : RectDomain} (_hd : d.IsNonDegenerate)
    {Δt : ℝ} (_hΔt : 0 < Δt)
    (U_next U_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_diag A2_diag : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 1 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    let S1 := lobattoStiffnessMatrixC N1
    let S2 := lobattoStiffnessMatrixC N2
    let L1 := lobattoBoundaryProjC N1
    let L2 := lobattoBoundaryProjC N2
    let A1_next := fun k : Fin K ↦
      ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (L1 * U_next) + A1_diag k)
    let A2_next := fun k : Fin K ↦
      ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (U_next * L2) + A2_diag k)
    let B_a1 := α1⁻¹ • ((∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A1_diag k) * M2)
    let B_a2 := α2⁻¹ • (M1 * (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • A2_diag k))
    (M1 * U_next * M2 + (α1⁻¹ ^ 2) • (S1 * U_next * M2) + (α2⁻¹ ^ 2) • (M1 * U_next * S2) +
      (padeBarB0 K ρ : ℂ) • (α1⁻¹ • (L1 * U_next * M2) + α2⁻¹ • (M1 * U_next * L2)) =
      M1 * U_curr * M2 +
        α1⁻¹ • ((∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_next k) * M2) +
        α2⁻¹ • (M1 * (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_next k))) ↔
    (npImplicitLHS α1 α2 (cpVarphiPos K ρ) U_next = M1 * U_curr * M2 + B_a1 + B_a2) :=
  npBDF1_main_elim_alg (lobattoMassMatrixC N1) (lobattoStiffnessMatrixC N1)
    (lobattoBoundaryProjC N1) (lobattoMassMatrixC N2) (lobattoStiffnessMatrixC N2)
    (lobattoBoundaryProjC N2) (stepAlpha (1 / Δt) (rectBeta1 d))
    (stepAlpha (1 / Δt) (rectBeta2 d)) (1 / Δt) U_next U_curr A1_diag A2_diag

/-! ### NP-TR Main, Half/Full-Step Auxiliary, Corner, and $\Phi$ Eliminations -/

private lemma npTR_main_sum_expand {N1 N2 K : ℕ} (ρ : ℝ)
    (X Y : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A_next A_diag : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ∑ k : Fin K, (padeBarBk K ρ k : ℂ) •
        ((1 / 2 : ℂ) • (((padeHKEntry K ρ k : ℝ) : ℂ) • A_next k + A_diag k) +
          ((padeGKEntry K ρ k : ℝ) : ℂ) • ((1 / ρ : ℂ) • (X + Y))) =
      (1 / 2 : ℂ) • ((∑ k : Fin K, ((padeBarBk K ρ k * padeHKEntry K ρ k : ℝ) : ℂ) • A_next k) +
        ∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A_diag k) +
      (((1 / ρ : ℂ) * ∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) • X +
        ((1 / ρ : ℂ) * ∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) • Y) := by
  have hterm : ∀ k : Fin K, (padeBarBk K ρ k : ℂ) •
        ((1 / 2 : ℂ) • (((padeHKEntry K ρ k : ℝ) : ℂ) • A_next k + A_diag k) +
          ((padeGKEntry K ρ k : ℝ) : ℂ) • ((1 / ρ : ℂ) • (X + Y))) =
      (1 / 2 : ℂ) • (((padeBarBk K ρ k * padeHKEntry K ρ k : ℝ) : ℂ) • A_next k +
        (padeBarBk K ρ k : ℂ) • A_diag k) +
      (((1 / ρ : ℂ) * (cpGammaPos K ρ k : ℂ)) • X +
        ((1 / ρ : ℂ) * (cpGammaPos K ρ k : ℂ)) • Y) := fun k ↦ by
    simp only [smul_add, smul_smul, cpGammaPos_def]
    congr 1
    · congr 1
      · congr 1; push_cast; ring
      · congr 1; ring
    · congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
    ← Finset.mul_sum]
  rw [Finset.sum_add_distrib]

private lemma npTR_main_elim_alg {N1 N2 K : ℕ}
    (M1 S1 L1 : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ)
    (M2 S2 L2 : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ)
    (α1 α2 : ℂ) (ρ : ℝ)
    (U_half U_curr Phi1_off Phi1_diag Phi2_off Phi2_diag :
      Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_next A1_diag A2_next A2_diag : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let A1_half := fun k : Fin K ↦
      (1 / 2 : ℂ) • (((padeHKEntry K ρ k : ℝ) : ℂ) • A1_next k + A1_diag k) +
        ((padeGKEntry K ρ k : ℝ) : ℂ) •
          ((1 / ρ : ℂ) • (L1 * U_half + (1 / 2 : ℂ) • (Phi1_off - Phi1_diag)))
    let A2_half := fun k : Fin K ↦
      (1 / 2 : ℂ) • (((padeHKEntry K ρ k : ℝ) : ℂ) • A2_next k + A2_diag k) +
        ((padeGKEntry K ρ k : ℝ) : ℂ) •
          ((1 / ρ : ℂ) • (U_half * L2 + (1 / 2 : ℂ) • (Phi2_off - Phi2_diag)))
    let B_a1 := α1⁻¹ • (((1 / ρ : ℂ) * ∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) •
        ((1 / 2 : ℂ) • (Phi1_off - Phi1_diag) * M2) +
      (1 / 2 : ℂ) • ((∑ k : Fin K, ((padeBarBk K ρ k * padeHKEntry K ρ k : ℝ) : ℂ) •
        A1_next k) + ∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_diag k) * M2)
    let B_a2 := α2⁻¹ • (((1 / ρ : ℂ) * ∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) •
        (M1 * ((1 / 2 : ℂ) • (Phi2_off - Phi2_diag))) +
      (1 / 2 : ℂ) • (M1 * (∑ k : Fin K, ((padeBarBk K ρ k * padeHKEntry K ρ k : ℝ) : ℂ) •
        A2_next k) + M1 * ∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_diag k))
    let LHS_np :=
      M1 * U_half * M2 +
        (α1⁻¹ ^ 2) • (S1 * U_half * M2) + (α2⁻¹ ^ 2) • (M1 * U_half * S2) +
        (cpVarphiPos K ρ : ℂ) • (α1⁻¹ • (L1 * U_half * M2) + α2⁻¹ • (M1 * U_half * L2))
    (M1 * U_half * M2 - M1 * U_curr * M2 =
      -(α1⁻¹ ^ 2) • (S1 * U_half * M2) - (α2⁻¹ ^ 2) • (M1 * U_half * S2) -
      (padeBarB0 K ρ : ℂ) • (α1⁻¹ • (L1 * U_half * M2) + α2⁻¹ • (M1 * U_half * L2)) +
      (α1⁻¹ • ((∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_half k) * M2) +
        α2⁻¹ • (M1 * (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_half k)))) ↔
    (LHS_np = M1 * U_curr * M2 + B_a1 + B_a2) := by
  intro A1_half A2_half B_a1 B_a2 LHS_np
  rw [show (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_half k) = _ from
      npTR_main_sum_expand ρ (L1 * U_half) ((1 / 2 : ℂ) • (Phi1_off - Phi1_diag)) A1_next A1_diag,
    show (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_half k) = _ from
      npTR_main_sum_expand ρ (U_half * L2) ((1 / 2 : ℂ) • (Phi2_off - Phi2_diag)) A2_next A2_diag]
  simp only [LHS_np, B_a1, B_a2, cpVarphiPos_def, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  push_cast
  simp only [div_eq_mul_inv]
  generalize (∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) = sG
  generalize (∑ k : Fin K, ((padeBarBk K ρ k * padeHKEntry K ρ k : ℝ) : ℂ) • A1_next k) = sH1
  generalize (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_diag k) = sD1
  generalize (∑ k : Fin K, ((padeBarBk K ρ k * padeHKEntry K ρ k : ℝ) : ℂ) • A2_next k) = sH2
  generalize (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_diag k) = sD2
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> module

/-- NP-TR main system elimination (`\eqref{eq:tr-main-np}` + `\eqref{eq:tr-aux-np}`
$\implies$ `\eqref{eq:sys-main-2}`). -/
theorem npTR_main_elimination {N1 N2 K : ℕ} {d : RectDomain} (_hd : d.IsNonDegenerate)
    {Δt : ℝ} (_hΔt : 0 < Δt)
    (U_half U_curr Phi1_off Phi1_diag Phi2_off Phi2_diag :
      Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_next A1_diag A2_next A2_diag : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 2 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    let S1 := lobattoStiffnessMatrixC N1
    let S2 := lobattoStiffnessMatrixC N2
    let L1 := lobattoBoundaryProjC N1
    let L2 := lobattoBoundaryProjC N2
    let A1_half := fun k : Fin K ↦
      (1 / 2 : ℂ) • (((padeHKEntry K ρ k : ℝ) : ℂ) • A1_next k + A1_diag k) +
        ((padeGKEntry K ρ k : ℝ) : ℂ) •
          ((1 / ρ : ℂ) • (L1 * U_half + (1 / 2 : ℂ) • (Phi1_off - Phi1_diag)))
    let A2_half := fun k : Fin K ↦
      (1 / 2 : ℂ) • (((padeHKEntry K ρ k : ℝ) : ℂ) • A2_next k + A2_diag k) +
        ((padeGKEntry K ρ k : ℝ) : ℂ) •
          ((1 / ρ : ℂ) • (U_half * L2 + (1 / 2 : ℂ) • (Phi2_off - Phi2_diag)))
    let B_a1 := α1⁻¹ • (((1 / ρ : ℂ) * ∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) •
        ((1 / 2 : ℂ) • (Phi1_off - Phi1_diag) * M2) +
      (1 / 2 : ℂ) • ((∑ k : Fin K, ((padeBarBk K ρ k * padeHKEntry K ρ k : ℝ) : ℂ) •
        A1_next k) + ∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_diag k) * M2)
    let B_a2 := α2⁻¹ • (((1 / ρ : ℂ) * ∑ k : Fin K, (cpGammaPos K ρ k : ℂ)) •
        (M1 * ((1 / 2 : ℂ) • (Phi2_off - Phi2_diag))) +
      (1 / 2 : ℂ) • (M1 * (∑ k : Fin K, ((padeBarBk K ρ k * padeHKEntry K ρ k : ℝ) : ℂ) •
        A2_next k) + M1 * ∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_diag k))
    (M1 * U_half * M2 - M1 * U_curr * M2 =
      -(α1⁻¹ ^ 2) • (S1 * U_half * M2) - (α2⁻¹ ^ 2) • (M1 * U_half * S2) -
      (padeBarB0 K ρ : ℂ) • (α1⁻¹ • (L1 * U_half * M2) + α2⁻¹ • (M1 * U_half * L2)) +
      (α1⁻¹ • ((∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_half k) * M2) +
        α2⁻¹ • (M1 * (∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_half k)))) ↔
    (npImplicitLHS α1 α2 (cpVarphiPos K ρ) U_half = M1 * U_curr * M2 + B_a1 + B_a2) :=
  npTR_main_elim_alg (lobattoMassMatrixC N1) (lobattoStiffnessMatrixC N1)
    (lobattoBoundaryProjC N1) (lobattoMassMatrixC N2) (lobattoStiffnessMatrixC N2)
    (lobattoBoundaryProjC N2) (stepAlpha (2 / Δt) (rectBeta1 d))
    (stepAlpha (2 / Δt) (rectBeta2 d)) (2 / Δt)
    U_half U_curr Phi1_off Phi1_diag Phi2_off Phi2_diag A1_next A1_diag A2_next A2_diag

/-- Exact equivalence between the NP-TR half-step diagonal auxiliary formula `\eqref{eq:tr-aux-np}`
(line 2540) and the full-step update `\eqref{eq:tr-aux2-np}` (line 2591) for $\hat{\mathcal{A}}_1$:
$\frac{1}{2}(\hat{\mathcal{A}}_{1,k}^{j+1,j+1} + \hat{\mathcal{A}}_{1,k}^{j,j}) =
\text{RHS of }\eqref{eq:tr-aux-np} \iff \hat{\mathcal{A}}_{1,k}^{j+1,j+1} =
\text{RHS of }\eqref{eq:tr-aux2-np}$. -/
theorem npTR_aux_fullStep_left {N1 N2 K : ℕ} (ρ : ℝ) (k : Fin K)
    (U_half Phi1_off Phi1_diag A1_next A1_off A1_diag : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ((1 / 2 : ℂ) • (A1_next + A1_diag) =
      (1 / 2 : ℂ) • (((padeHKEntry K ρ k : ℝ) : ℂ) • A1_off + A1_diag) +
        ((padeGKEntry K ρ k : ℝ) : ℂ) •
          ((1 / ρ : ℂ) • (lobattoBoundaryProjC N1 * U_half +
            (1 / 2 : ℂ) • (Phi1_off - Phi1_diag)))) ↔
    (A1_next =
      ((padeHKEntry K ρ k : ℝ) : ℂ) • A1_off +
        ((2 / ρ : ℂ) * (padeGKEntry K ρ k : ℂ)) •
          (lobattoBoundaryProjC N1 * U_half + (1 / 2 : ℂ) • (Phi1_off - Phi1_diag))) := by
  have h2 : (2 / ρ : ℂ) * (padeGKEntry K ρ k : ℂ) =
      (2 : ℂ) * ((padeGKEntry K ρ k : ℂ) * (1 / ρ : ℂ)) := by ring
  rw [h2]
  constructor <;> intro h
  · have h' := congrArg ((2 : ℂ) • ·) h
    simp only [smul_add, smul_smul] at h'
    norm_num at h'
    rw [← sub_eq_zero] at h' ⊢; rw [← h']; module
  · rw [h]; module

/-- Exact equivalence between `\eqref{eq:tr-aux-np}` (line 2545) and `\eqref{eq:tr-aux2-np}`
(line 2595) for $\hat{\mathcal{A}}_2$. -/
theorem npTR_aux_fullStep_right {N1 N2 K : ℕ} (ρ : ℝ) (k : Fin K)
    (U_half Phi2_off Phi2_diag A2_next A2_off A2_diag : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ((1 / 2 : ℂ) • (A2_next + A2_diag) =
      (1 / 2 : ℂ) • (((padeHKEntry K ρ k : ℝ) : ℂ) • A2_off + A2_diag) +
        ((padeGKEntry K ρ k : ℝ) : ℂ) •
          ((1 / ρ : ℂ) • (U_half * lobattoBoundaryProjC N2 +
            (1 / 2 : ℂ) • (Phi2_off - Phi2_diag)))) ↔
    (A2_next =
      ((padeHKEntry K ρ k : ℝ) : ℂ) • A2_off +
        ((2 / ρ : ℂ) * (padeGKEntry K ρ k : ℂ)) •
          (U_half * lobattoBoundaryProjC N2 + (1 / 2 : ℂ) • (Phi2_off - Phi2_diag))) := by
  have h2 : (2 / ρ : ℂ) * (padeGKEntry K ρ k : ℂ) =
      (2 : ℂ) * ((padeGKEntry K ρ k : ℂ) * (1 / ρ : ℂ)) := by ring
  rw [h2]
  constructor <;> intro h
  · have h' := congrArg ((2 : ℂ) • ·) h
    simp only [smul_add, smul_smul] at h'
    norm_num at h'
    rw [← sub_eq_zero] at h' ⊢; rw [← h']; module
  · rw [h]; module

/-- NP-TR left-segment ($\Gamma_{a_2}$) corner auxiliary solve elimination
(`\eqref{eq:ls-auxi-np-disc-tr}` + $\hat{\mathcal{C}}^{j+1/2,j}$ update $\implies$
`\eqref{eq:sys-aux-2}`). -/
theorem npTR_aux_elimination {N1 N2 K : ℕ} {d : RectDomain} (_hd : d.IsNonDegenerate)
    {Δt : ℝ} (_hΔt : 0 < Δt)
    (A2_half A2_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (C_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 2 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let M1 := lobattoMassMatrixC N1
    let S1 := lobattoStiffnessMatrixC N1
    let L1 := lobattoBoundaryProjC N1
    let C_half := fun k' : Fin K ↦
      ((padeGKEntry K ρ k' : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (L1 * A2_half)) +
        ((padeHKEntry K ρ k' : ℝ) : ℂ) • C_curr k'
    ((M1 + (α1⁻¹ ^ 2) • S1) * A2_half =
      M1 * A2_curr - α1⁻¹ • ((padeBarB0 K ρ : ℂ) • (L1 * A2_half) -
        ∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) • C_half k')) ↔
    (npSegImplicitLeft α1 (cpVarphiPos K ρ) A2_half =
      M1 * A2_curr + α1⁻¹ •
        (∑ k' : Fin K, ((padeBarBk K ρ k' * padeHKEntry K ρ k' : ℝ) : ℂ) • C_curr k')) :=
  np_seg_left_elim_alg (lobattoMassMatrixC N1) (lobattoStiffnessMatrixC N1)
    (lobattoBoundaryProjC N1) (stepAlpha (2 / Δt) (rectBeta1 d)) (2 / Δt)
    (padeHKEntry K (2 / Δt)) A2_half A2_curr C_curr

/-- NP-TR right-segment ($\Gamma_{a_1}$) corner auxiliary solve elimination
(`\eqref{eq:ls-auxi-np-disc-tr}` + $\hat{\mathcal{C}}^{j,j+1/2}$ update $\implies$
`\eqref{eq:sys-aux-2}`). -/
theorem npTR_aux_elimination_right {N1 N2 K : ℕ} {d : RectDomain} (_hd : d.IsNonDegenerate)
    {Δt : ℝ} (_hΔt : 0 < Δt)
    (A1_half A1_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (C_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 2 / Δt
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M2 := lobattoMassMatrixC N2
    let S2 := lobattoStiffnessMatrixC N2
    let L2 := lobattoBoundaryProjC N2
    let C_half := fun k' : Fin K ↦
      ((padeGKEntry K ρ k' : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (A1_half * L2)) +
        ((padeHKEntry K ρ k' : ℝ) : ℂ) • C_curr k'
    (A1_half * (M2 + (α2⁻¹ ^ 2) • S2) =
      A1_curr * M2 - α2⁻¹ • ((padeBarB0 K ρ : ℂ) • (A1_half * L2) -
        ∑ k' : Fin K, (padeBarBk K ρ k' : ℂ) • C_half k')) ↔
    (npSegImplicitRight α2 (cpVarphiPos K ρ) A1_half =
      A1_curr * M2 + α2⁻¹ •
        (∑ k' : Fin K, ((padeBarBk K ρ k' * padeHKEntry K ρ k' : ℝ) : ℂ) • C_curr k')) :=
  np_seg_right_elim_alg (lobattoMassMatrixC N2) (lobattoStiffnessMatrixC N2)
    (lobattoBoundaryProjC N2) (stepAlpha (2 / Δt) (rectBeta2 d)) (2 / Δt)
    (padeHKEntry K (2 / Δt)) A1_half A1_curr C_curr

/-- NP-TR left-segment ($\Gamma_{a_2}$) $\hat{\Phi}_2^{j+1/2,j}$ auxiliary elimination
(`\eqref{eq:ls-disc-phi}` + $\hat{\mathcal{A}}_1^{j+1/2,j}$ update $\implies$
`\eqref{eq:sys-aux-3}`, lines 2667–2699). -/
theorem npTR_phi_elimination_left {N1 N2 K : ℕ} {d : RectDomain} (_hd : d.IsNonDegenerate)
    {Δt : ℝ} (_hΔt : 0 < Δt)
    (Phi2_half Phi2_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 2 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let M1 := lobattoMassMatrixC N1
    let S1 := lobattoStiffnessMatrixC N1
    let L1 := lobattoBoundaryProjC N1
    let L2 := lobattoBoundaryProjC N2
    let A1_half := fun k : Fin K ↦
      ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (L1 * Phi2_half) + A1_curr k * L2)
    ((M1 + (α1⁻¹ ^ 2) • S1) * Phi2_half =
      M1 * Phi2_curr - α1⁻¹ • ((padeBarB0 K ρ : ℂ) • (L1 * Phi2_half) -
        ∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A1_half k)) ↔
    (npSegImplicitLeft α1 (cpVarphiPos K ρ) Phi2_half =
      M1 * Phi2_curr + α1⁻¹ •
        (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • (A1_curr k * L2))) := by
  simpa only [npSegImplicitLeft, cpGammaPos_def, smul_add] using
    np_seg_left_elim_alg (lobattoMassMatrixC N1) (lobattoStiffnessMatrixC N1)
      (lobattoBoundaryProjC N1) (stepAlpha (2 / Δt) (rectBeta1 d)) (2 / Δt)
      (padeGKEntry K (2 / Δt)) Phi2_half Phi2_curr (fun k ↦ A1_curr k * lobattoBoundaryProjC N2)

/-- NP-TR right-segment ($\Gamma_{a_1}$) $\hat{\Phi}_1^{j,j+1/2}$ auxiliary elimination
(`\eqref{eq:ls-disc-phi}` + $\hat{\mathcal{A}}_2^{j,j+1/2}$ update $\implies$
`\eqref{eq:sys-aux-3}`, lines 2671–2705). -/
theorem npTR_phi_elimination_right {N1 N2 K : ℕ} {d : RectDomain} (_hd : d.IsNonDegenerate)
    {Δt : ℝ} (_hΔt : 0 < Δt)
    (Phi1_half Phi1_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A2_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 2 / Δt
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M2 := lobattoMassMatrixC N2
    let S2 := lobattoStiffnessMatrixC N2
    let L1 := lobattoBoundaryProjC N1
    let L2 := lobattoBoundaryProjC N2
    let A2_half := fun k : Fin K ↦
      ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (Phi1_half * L2) + L1 * A2_curr k)
    (Phi1_half * (M2 + (α2⁻¹ ^ 2) • S2) =
      Phi1_curr * M2 - α2⁻¹ • ((padeBarB0 K ρ : ℂ) • (Phi1_half * L2) -
        ∑ k : Fin K, (padeBarBk K ρ k : ℂ) • A2_half k)) ↔
    (npSegImplicitRight α2 (cpVarphiPos K ρ) Phi1_half =
      Phi1_curr * M2 + α2⁻¹ •
        (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • (L1 * A2_curr k))) := by
  simpa only [npSegImplicitRight, cpGammaPos_def, smul_add] using
    np_seg_right_elim_alg (lobattoMassMatrixC N2) (lobattoStiffnessMatrixC N2)
      (lobattoBoundaryProjC N2) (stepAlpha (2 / Δt) (rectBeta2 d)) (2 / Δt)
      (padeGKEntry K (2 / Δt)) Phi1_half Phi1_curr (fun k ↦ lobattoBoundaryProjC N1 * A2_curr k)

private lemma npTR_corner_ode_equiv {N1 N2 K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K)
    (C_next C_curr F_half : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ((ρ : ℂ) • ((1 / 2 : ℂ) • (C_next - C_curr)) =
        -((padeEta K k ^ 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (C_next + C_curr)) + F_half) ↔
      (C_next = (((2 / ρ : ℝ) * padeGKEntry K ρ k : ℝ) : ℂ) • F_half +
        ((padeHKEntry K ρ k : ℝ) : ℂ) • C_curr) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hden_pos : 0 < ρ + (padeEta K k) ^ 2 := by positivity
  have hden : (ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hsq : (Real.sqrt ρ : ℂ) ^ 2 = (ρ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le]
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hG : ((padeGKEntry K ρ k : ℝ) : ℂ) =
      (ρ : ℂ) / ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) := by
    rw [padeGKEntry_def, padeBarEta_def]; push_cast; field_simp [hsr, hden]; rw [hsq]
  have hH : ((padeHKEntry K ρ k : ℝ) : ℂ) =
      ((ρ : ℂ) - ((padeEta K k ^ 2 : ℝ) : ℂ)) / ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) := by
    rw [padeHKEntry_def, padeBarEta_def]; push_cast; field_simp [hsr, hden]; rw [hsq]
  have hcoeffF : (((2 / ρ : ℝ) * padeGKEntry K ρ k : ℝ) : ℂ) =
      (2 : ℂ) / ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, hG]
    field_simp [hρc, hden]
  rw [hcoeffF, hH]
  have hstep1 :
      ((ρ : ℂ) • ((1 / 2 : ℂ) • (C_next - C_curr)) =
        -((padeEta K k ^ 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (C_next + C_curr)) + F_half) ↔
      (((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) • C_next =
        (2 : ℂ) • F_half + ((ρ : ℂ) - ((padeEta K k ^ 2 : ℝ) : ℂ)) • C_curr) := by
    constructor <;> intro h
    · have h2 := congrArg ((2 : ℂ) • ·) h
      rw [← sub_eq_zero] at h2 ⊢; rw [← h2]; module
    · have h2 := congrArg ((1 / 2 : ℂ) • ·) h
      rw [← sub_eq_zero] at h2 ⊢; rw [← h2]; module
  rw [hstep1]
  constructor <;> intro h
  · have h' := congrArg (((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ))⁻¹ • ·) h
    rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_add, smul_smul, smul_smul] at h'
    simpa only [div_eq_inv_mul] using h'
  · rw [h, smul_add, smul_smul, smul_smul]
    have hc1 : ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) *
        ((2 : ℂ) / ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ))) = 2 := by field_simp [hden]
    have hc2 : ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ)) *
        (((ρ : ℂ) - ((padeEta K k ^ 2 : ℝ) : ℂ)) / ((ρ : ℂ) + ((padeEta K k ^ 2 : ℝ) : ℂ))) =
        (ρ : ℂ) - ((padeEta K k ^ 2 : ℝ) : ℂ) := by field_simp [hden]
    rw [hc1, hc2]

/-- NP-TR horizontal corner update (`\eqref{eq:corner-update-tr}`, line 2652):
TR discretization of $\partial_{\tau_2}\hat{\mathcal{C}}_{k,k'} =
-\eta_{k'}^2\hat{\mathcal{C}}_{k,k'} + \hat{\mathcal{A}}_{k,1}\Lambda_2$ yields
$\hat{\mathcal{C}}_{k,k'}^{j,j+1} =
\frac{2}{\rho}\mathcal{G}_{K,k'}(\hat{\mathcal{A}}_{k,1}^{j,j+1/2}\Lambda_2) +
\mathcal{H}_{K,k'}\hat{\mathcal{C}}_{k,k'}^{j,j}$. -/
theorem npTR_corner_update_horiz {N1 N2 K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k' : Fin K)
    (C_off C_diag A1_half : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ((ρ : ℂ) • ((1 / 2 : ℂ) • (C_off - C_diag)) =
        -((padeEta K k' ^ 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (C_off + C_diag)) +
          A1_half * lobattoBoundaryProjC N2) ↔
      (C_off = (((2 / ρ : ℝ) * padeGKEntry K ρ k' : ℝ) : ℂ) •
          (A1_half * lobattoBoundaryProjC N2) +
        ((padeHKEntry K ρ k' : ℝ) : ℂ) • C_diag) :=
  npTR_corner_ode_equiv hρ k' C_off C_diag (A1_half * lobattoBoundaryProjC N2)

/-- NP-TR vertical corner update (`\eqref{eq:corner-update-tr}`, line 2655):
TR discretization of $\partial_{\tau_1}\hat{\mathcal{C}}_{k,k'} = -\eta_k^2\hat{\mathcal{C}}_{k,k'}
+ \Lambda_1\hat{\mathcal{A}}_{k',2}$ yields
$\hat{\mathcal{C}}_{k,k'}^{j+1,j+1} = \frac{2}{\rho}\mathcal{G}_{K,k}\frac{1}{2}(\Lambda_1
\hat{\mathcal{A}}_{k',2}^{j+1,j+1} + \Lambda_1\hat{\mathcal{A}}_{k',2}^{j,j+1}) +
\mathcal{H}_{K,k}\hat{\mathcal{C}}_{k,k'}^{j,j+1}$. -/
theorem npTR_corner_update_vert {N1 N2 K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K)
    (C_next C_off A2_next A2_off : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ((ρ : ℂ) • ((1 / 2 : ℂ) • (C_next - C_off)) =
        -((padeEta K k ^ 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (C_next + C_off)) +
          (1 / 2 : ℂ) • (lobattoBoundaryProjC N1 * A2_next + lobattoBoundaryProjC N1 * A2_off)) ↔
      (C_next = (((2 / ρ : ℝ) * padeGKEntry K ρ k : ℝ) : ℂ) •
          ((1 / 2 : ℂ) • (lobattoBoundaryProjC N1 * A2_next + lobattoBoundaryProjC N1 * A2_off)) +
        ((padeHKEntry K ρ k : ℝ) : ℂ) • C_off) :=
  npTR_corner_ode_equiv hρ k C_next C_off
    ((1 / 2 : ℂ) • (lobattoBoundaryProjC N1 * A2_next + lobattoBoundaryProjC N1 * A2_off))

/-! ### Erratum Witness for `\eqref{eq:sys-aux-1}` -/

/-- **Erratum witness for `\eqref{eq:sys-aux-1}` (lines 2468 and 2473)**:
Under the paper's own standing assumptions (`K = 1`, `N1 = N2 = 1`, `d = (-1, 1)^2`, `Δt = 1`,
`C_curr 0 = 1`), the corner history coefficient `α1⁻¹ * cpGammaPos 1 1 0` is nonzero, so the
minus sign written on the history term in `\eqref{eq:sys-aux-1}` disagrees with the true
eliminated RHS from `\eqref{eq:ls-auxi-np-disc}` (repaired in `npBDF1_aux_elimination`). -/
theorem erratum_npBDF1_aux_sign_counterexample :
    let d : RectDomain := ⟨-1, 1, -1, 1⟩
    let ρ : ℝ := 1
    let α1 := stepAlpha ρ (rectBeta1 d)
    let M1 := lobattoMassMatrixC 1
    let A2_curr : Matrix (Fin 2) (Fin 2) ℂ := 0
    let C_curr : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    (M1 * A2_curr + α1⁻¹ • (∑ k' : Fin 1, (cpGammaPos 1 ρ k' : ℂ) • C_curr k')) ≠
    (M1 * A2_curr - α1⁻¹ • (∑ k' : Fin 1, (cpGammaPos 1 ρ k' : ℂ) • C_curr k')) := by
  intro d ρ α1 M1 A2_curr C_curr heq
  have hd : d.IsNonDegenerate := ⟨by norm_num, by norm_num⟩
  have hβ1 : 0 < rectBeta1 d := rectBeta1_pos hd
  have hα1_inv_ne : α1⁻¹ ≠ 0 := by
    rw [show α1 = stepAlpha ρ (rectBeta1 d) from rfl, stepAlpha_inv one_pos hβ1]
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hβ1 one_pos)).ne'
    · rw [phasePosPiFour_def]; exact Complex.exp_ne_zero _
  have hgamma : cpGammaPos 1 ρ 0 = 2 := by
    rw [cpGammaPos_def, padeBarBk_def, padeGKEntry_def, padeBarEta_def, padeBk_one]
    have hη3 : (padeEta 1 0) ^ 2 = 3 := padeEta_one_sq
    simp only [ρ, Real.sqrt_one, div_one]
    rw [hη3]; norm_num
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp only [A2_curr, Matrix.mul_zero, zero_add, zero_sub, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, C_curr, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.neg_apply,
    smul_eq_mul, mul_one, hgamma] at h00
  have h2 : (α1⁻¹ * (2 : ℂ)) = -(α1⁻¹ * (2 : ℂ)) := h00
  have hzero : α1⁻¹ * (2 : ℂ) = 0 := by
    have h4 : (2 : ℂ) * (α1⁻¹ * 2) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  exact hα1_inv_ne ((mul_eq_zero.mp hzero).resolve_right (by norm_num))

end Papers.arxiv_2405_16291
