module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn, "Networks of Pendula with
Diffusive Interactions", arXiv:2408.02352 (v1), https://arxiv.org/abs/2408.02352. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.02352/README.md. -/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Papers.arxiv_2408_02352.TrivalentReduction

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pitchfork Bifurcations and Double-Cusp Unfolding in Coupled Pendula Networks

Formalization of the axis-slice decoupling, exact pitchfork jet formulas, symmetric 1-to-3
supercritical and subcritical pitchfork bifurcations (both for the 1-d.o.f. reduced system and
lifted to the full `N`-pendulum network), the critical-parameter sign erratum counterexample, the
2-node complete-graph double-well benchmark, and the double-cusp ($X_9$) unfolding zero level-set
structure from Section 3 (`sections/general_theory.tex`, lines 415–502) and Section 5.1
(`sections/simulations.tex`, lines 62–73) of Bonetto, Jardón-Kojakhmetov, and Kuehn, *Networks of
Pendula with Diffusive Interactions* (`arXiv:2408.02352v1`).

## Main declarations

- **Axis-slice decoupling, odd symmetry, and smoothness**:
  - `Papers.arxiv_2408_02352.reducedVectorFieldG_zero_left`,
    `Papers.arxiv_2408_02352.reducedVectorFieldF_zero_right`,
    `Papers.arxiv_2408_02352.reducedVectorFieldF_zero_left_odd`,
    `Papers.arxiv_2408_02352.reducedVectorFieldG_zero_right_odd`.
  - `Papers.arxiv_2408_02352.reducedFSlice`, `Papers.arxiv_2408_02352.reducedFSlice_def`,
    `Papers.arxiv_2408_02352.reducedFSlice_apply`,
    `Papers.arxiv_2408_02352.contDiff_reducedFSlice`,
    `Papers.arxiv_2408_02352.reducedGSlice`, `Papers.arxiv_2408_02352.reducedGSlice_def`,
    `Papers.arxiv_2408_02352.reducedGSlice_apply`,
    `Papers.arxiv_2408_02352.contDiff_reducedGSlice`.
- **Exact pitchfork jet formulas**:
  - `Papers.arxiv_2408_02352.reducedFSlice_pitchfork_jets`,
    `Papers.arxiv_2408_02352.reducedGSlice_pitchfork_jets`.
- **Symmetric 1-to-3 pitchfork bifurcations and full `N`-pendulum network lift**:
  - `Papers.arxiv_2408_02352.reduced_pitchfork_y_supercritical`,
    `Papers.arxiv_2408_02352.reduced_pitchfork_y_subcritical`,
    `Papers.arxiv_2408_02352.reduced_pitchfork_y_of_nondeg`,
    `Papers.arxiv_2408_02352.network_trivalent_pitchfork_y`.
  - `Papers.arxiv_2408_02352.reduced_pitchfork_x_supercritical`,
    `Papers.arxiv_2408_02352.reduced_pitchfork_x_subcritical`,
    `Papers.arxiv_2408_02352.reduced_pitchfork_x_of_nondeg`,
    `Papers.arxiv_2408_02352.network_trivalent_pitchfork_x`,
    `Papers.arxiv_2408_02352.network_trivalent_pitchfork_equilibria`.
- **Sign-erratum counterexample, two-node $K_2$ witness, and double-cusp ($X_9$) unfolding**:
  - `Papers.arxiv_2408_02352.pitchfork_positive_sign_not_critical`,
    `Papers.arxiv_2408_02352.doubleWell_K2_pitchfork_witness`.
  - `Papers.arxiv_2408_02352.doubleCuspUnfolding`,
    `Papers.arxiv_2408_02352.doubleCuspUnfolding_def`,
    `Papers.arxiv_2408_02352.doubleCuspUnfolding_zero_levelSet_eq_singleton`,
    `Papers.arxiv_2408_02352.doubleCuspUnfolding_nontrivial_zero_of_neg_alpha`.

## Source correspondence

Corresponds to `sections/general_theory.tex` (lines 415–502) and
`sections/simulations.tex` (lines 62–73):
- `\label{eq:eq_invariant_reduced}` and slice restrictions (lines 420–445):
  `reducedVectorFieldG_zero_left`, `reducedVectorFieldF_zero_right`,
  `reducedVectorFieldF_zero_left_odd`, `reducedVectorFieldG_zero_right_odd`,
  `reducedFSlice`, `reducedGSlice`, `contDiff_reducedFSlice`, `contDiff_reducedGSlice`.
- Proposition 6 (`\label{prop:pitchfork}`) jet formulas and bifurcations (lines 415–465):
  `reducedFSlice_pitchfork_jets`, `reducedGSlice_pitchfork_jets`,
  `reduced_pitchfork_y_supercritical`, `reduced_pitchfork_y_subcritical`,
  `reduced_pitchfork_y_of_nondeg`, `network_trivalent_pitchfork_y`,
  `reduced_pitchfork_x_supercritical`, `reduced_pitchfork_x_subcritical`,
  `reduced_pitchfork_x_of_nondeg`, `network_trivalent_pitchfork_x`,
  `network_trivalent_pitchfork_equilibria`, `pitchfork_positive_sign_not_critical`.
- Two-node complete graph $K_2$ anti-synchrony pitchfork (`sections/simulations.tex`, lines 62–73,
  Figure 4 `\label{fig:bif_2}`): `doubleWell_K2_pitchfork_witness`.
- `\label{eq:mimics}` and `\label{fig:homoclinic}` (Figure 3, lines 473–501):
  `doubleCuspUnfolding`, `doubleCuspUnfolding_zero_levelSet_eq_singleton`,
  `doubleCuspUnfolding_nontrivial_zero_of_neg_alpha`.
-/

@[expose] public section

open Finset Matrix SimpleGraph Set
open scoped ContDiff Topology

namespace Papers.arxiv_2408_02352

/-! ### Slice decoupling, odd symmetry, and smoothness -/

section SliceDecoupling

/-- On the momentum slice $x = 0$, the reduced momentum component vanishes identically:
$\dot{y} = g(0, y, \kappa) = 0$. -/
@[simp]
theorem reducedVectorFieldG_zero_left (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ y : ℝ) :
    reducedVectorFieldG G dpm d0 κ 0 y = 0 := by
  rw [reducedVectorFieldG_def]
  simp

/-- On the position slice $y = 0$, the reduced position component vanishes identically:
$\dot{x} = f(x, 0, \kappa) = 0$. -/
@[simp]
theorem reducedVectorFieldF_zero_right (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ x : ℝ) :
    reducedVectorFieldF G dpm d0 κ x 0 = 0 := by
  rw [reducedVectorFieldF_def]
  simp

/-- Along $x = 0$, the reduced position vector field is odd in $y$:
$f(0, -y, \kappa) = -f(0, y, \kappa)$. -/
theorem reducedVectorFieldF_zero_left_odd (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ y : ℝ) :
    reducedVectorFieldF G dpm d0 κ 0 (-y) = -reducedVectorFieldF G dpm d0 κ 0 y := by
  rw [reducedVectorFieldF_def, reducedVectorFieldF_def, mul_neg, G.partialY_neg_snd,
    G.partialY_neg_snd]
  ring

/-- Along $y = 0$, the reduced momentum vector field is odd in $x$:
$g(-x, 0, \kappa) = -g(x, 0, \kappa)$. -/
theorem reducedVectorFieldG_zero_right_odd (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ x : ℝ) :
    reducedVectorFieldG G dpm d0 κ (-x) 0 = -reducedVectorFieldG G dpm d0 κ x 0 := by
  rw [reducedVectorFieldG_def, reducedVectorFieldG_def, Real.sin_neg, mul_neg, G.partialX_neg_fst,
    G.partialX_neg_fst]
  ring

/-- Scalar bifurcation map on the momentum slice $x = 0$, sending
$(\kappa, y) \mapsto f(0, y, \kappa)$. -/
noncomputable def reducedFSlice (G : DiffusiveInteraction) (dpm d0 : ℕ) (p : ℝ × ℝ) : ℝ :=
  reducedVectorFieldF G dpm d0 p.1 0 p.2

/-- Defining equation for `reducedFSlice`. -/
theorem reducedFSlice_def (G : DiffusiveInteraction) (dpm d0 : ℕ) (p : ℝ × ℝ) :
    reducedFSlice G dpm d0 p = reducedVectorFieldF G dpm d0 p.1 0 p.2 := rfl

@[simp]
theorem reducedFSlice_apply (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ y : ℝ) :
    reducedFSlice G dpm d0 (κ, y) = reducedVectorFieldF G dpm d0 κ 0 y := rfl

/-- Scalar bifurcation map on the position slice $y = 0$, sending
$(\kappa, x) \mapsto g(x, 0, \kappa)$. -/
noncomputable def reducedGSlice (G : DiffusiveInteraction) (dpm d0 : ℕ) (p : ℝ × ℝ) : ℝ :=
  reducedVectorFieldG G dpm d0 p.1 p.2 0

/-- Defining equation for `reducedGSlice`. -/
theorem reducedGSlice_def (G : DiffusiveInteraction) (dpm d0 : ℕ) (p : ℝ × ℝ) :
    reducedGSlice G dpm d0 p = reducedVectorFieldG G dpm d0 p.1 p.2 0 := rfl

@[simp]
theorem reducedGSlice_apply (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ x : ℝ) :
    reducedGSlice G dpm d0 (κ, x) = reducedVectorFieldG G dpm d0 κ x 0 := rfl

/-- Smoothness ($C^\infty$) of the momentum-slice bifurcation map `reducedFSlice`. -/
theorem contDiff_reducedFSlice (G : DiffusiveInteraction) (dpm d0 : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (reducedFSlice G dpm d0) := by
  have heq : reducedFSlice G dpm d0 = fun p : ℝ × ℝ ↦
      p.2 + p.1 * (dpm : ℝ) * G.partialY 0 (2 * p.2) +
        p.1 * (d0 : ℝ) * G.partialY 0 p.2 := by
    ext ⟨κ, y⟩
    rw [reducedFSlice_apply, reducedVectorFieldF_def, mul_zero]
  rw [heq]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ G.partialY 0 (2 * p.2)) :=
    (G.contDiff_partialY.of_le le_top).comp
      (contDiff_const.prodMk (contDiff_const.mul contDiff_snd))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ G.partialY 0 p.2) :=
    (G.contDiff_partialY.of_le le_top).comp (contDiff_const.prodMk contDiff_snd)
  exact (contDiff_snd.add ((contDiff_fst.mul contDiff_const).mul h1)).add
    ((contDiff_fst.mul contDiff_const).mul h2)

/-- Smoothness ($C^\infty$) of the position-slice bifurcation map `reducedGSlice`. -/
theorem contDiff_reducedGSlice (G : DiffusiveInteraction) (dpm d0 : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (reducedGSlice G dpm d0) := by
  have heq : reducedGSlice G dpm d0 = fun p : ℝ × ℝ ↦
      -Real.sin p.2 - p.1 * (dpm : ℝ) * G.partialX (2 * p.2) 0 -
        p.1 * (d0 : ℝ) * G.partialX p.2 0 := by
    ext ⟨κ, x⟩
    rw [reducedGSlice_apply, reducedVectorFieldG_def, mul_zero]
  rw [heq]
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ -Real.sin p.2) :=
    ((Real.contDiff_sin.of_le le_top).comp contDiff_snd).neg
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ G.partialX (2 * p.2) 0) :=
    (G.contDiff_partialX.of_le le_top).comp
      ((contDiff_const.mul contDiff_snd).prodMk contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ G.partialX p.2 0) :=
    (G.contDiff_partialX.of_le le_top).comp (contDiff_snd.prodMk contDiff_const)
  exact (hsin.sub ((contDiff_fst.mul contDiff_const).mul h1)).sub
    ((contDiff_fst.mul contDiff_const).mul h2)

end SliceDecoupling

/-! ### Exact pitchfork jet formulas -/

section PitchforkJets

private lemma deriv_reducedFSlice_snd_zero (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ : ℝ) :
    deriv (fun y ↦ reducedFSlice G dpm d0 (κ, y)) 0 =
      1 + 2 * κ * (2 * (dpm : ℝ) + (d0 : ℝ)) * G.c01 := by
  have hd : deriv (fun y ↦ reducedHamiltonian G dpm d0 κ 0 y) =
      fun y ↦ reducedFSlice G dpm d0 (κ, y) := by
    ext y
    simpa using (reducedHamiltonian_hasDerivAt G dpm d0 κ 0 y).1.deriv
  have hcoeff := reducedHamiltonian_yy_coeff G dpm d0 κ
  rw [hd] at hcoeff
  linarith

private lemma deriv_reducedGSlice_snd_zero (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ : ℝ) :
    deriv (fun x ↦ reducedGSlice G dpm d0 (κ, x)) 0 =
      -(1 + 2 * κ * (2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10) := by
  have hd : deriv (fun x ↦ reducedHamiltonian G dpm d0 κ x 0) =
      fun x ↦ -reducedGSlice G dpm d0 (κ, x) := by
    ext x
    simpa using (reducedHamiltonian_hasDerivAt G dpm d0 κ x 0).2.deriv
  have hcoeff := reducedHamiltonian_xx_coeff G dpm d0 κ
  rw [hd, deriv.fun_neg] at hcoeff
  linarith

private lemma iteratedDeriv_three_reducedFSlice_snd_zero (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (κ : ℝ) :
    iteratedDeriv 3 (fun y ↦ reducedFSlice G dpm d0 (κ, y)) 0 =
      24 * κ * G.c02 * (8 * (dpm : ℝ) + (d0 : ℝ)) := by
  have hd : deriv (fun y ↦ reducedHamiltonian G dpm d0 κ 0 y) =
      fun y ↦ reducedFSlice G dpm d0 (κ, y) := by
    ext y
    simpa using (reducedHamiltonian_hasDerivAt G dpm d0 κ 0 y).1.deriv
  have h4 := reducedHamiltonian_yyyy_coeff G dpm d0 κ
  rw [iteratedDeriv_succ', hd] at h4
  linarith

private lemma iteratedDeriv_three_reducedGSlice_snd_zero (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (κ : ℝ) :
    iteratedDeriv 3 (fun x ↦ reducedGSlice G dpm d0 (κ, x)) 0 =
      1 - 24 * κ * G.c20 * (8 * (dpm : ℝ) + (d0 : ℝ)) := by
  have hd : deriv (fun x ↦ reducedHamiltonian G dpm d0 κ x 0) =
      fun x ↦ -reducedGSlice G dpm d0 (κ, x) := by
    ext x
    simpa using (reducedHamiltonian_hasDerivAt G dpm d0 κ x 0).2.deriv
  have h4 := reducedHamiltonian_xxxx_coeff G dpm d0 κ
  have hneg : iteratedDeriv 3 (fun x ↦ -reducedGSlice G dpm d0 (κ, x)) 0 =
      -iteratedDeriv 3 (fun x ↦ reducedGSlice G dpm d0 (κ, x)) 0 := by
    simp
  rw [iteratedDeriv_succ', hd, hneg] at h4
  linarith

/-- Exact pitchfork jet conditions for `reducedFSlice` along the momentum slice $x = 0$ at the
critical coupling $\kappa^{\mathrm{crit}}(c_{01}, \lambda) = -1 / (2 c_{01} \lambda)$ where
$\lambda = 2 d_\pm + d_0$. -/
theorem reducedFSlice_pitchfork_jets (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc01 : G.c01 ≠ 0) (hlam : 2 * (dpm : ℝ) + (d0 : ℝ) ≠ 0) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c01 lam
    (∀ κ, reducedFSlice G dpm d0 (κ, 0) = 0) ∧
      deriv (fun y ↦ reducedFSlice G dpm d0 (κc, y)) 0 = 0 ∧
      deriv (deriv (fun y ↦ reducedFSlice G dpm d0 (κc, y))) 0 = 0 ∧
      deriv (fun κ ↦ deriv (fun y ↦ reducedFSlice G dpm d0 (κ, y)) 0) κc =
        2 * lam * G.c01 ∧
      iteratedDeriv 3 (fun y ↦ reducedFSlice G dpm d0 (κc, y)) 0 =
        -12 * G.c02 / (lam * G.c01) * (8 * (dpm : ℝ) + (d0 : ℝ)) := by
  intro lam κc
  refine ⟨fun κ ↦ by simp, ?_, ?_, ?_, ?_⟩
  · rw [deriv_reducedFSlice_snd_zero]
    dsimp only [κc, lam] at *
    rw [critKappa_def]
    field_simp
    ring
  · exact Bifurcation.deriv_deriv_snd_zero_of_odd isOpen_univ (mem_univ _)
      fun y _ ↦ by simpa using reducedVectorFieldF_zero_left_odd G dpm d0 κc y
  · have hlin : (fun κ ↦ deriv (fun y ↦ reducedFSlice G dpm d0 (κ, y)) 0) =
        fun κ ↦ 1 + (2 * lam * G.c01) * κ := by
      ext κ
      rw [deriv_reducedFSlice_snd_zero]
      dsimp only [lam]
      ring
    rw [hlin]
    have hd : HasDerivAt (fun κ : ℝ ↦ 1 + (2 * lam * G.c01) * κ)
        (0 + 2 * lam * G.c01 * 1) κc :=
      (hasDerivAt_const κc (1 : ℝ)).add ((hasDerivAt_id κc).const_mul (2 * lam * G.c01))
    rw [hd.deriv]
    ring
  · rw [iteratedDeriv_three_reducedFSlice_snd_zero]
    dsimp only [κc, lam] at *
    rw [critKappa_def]
    field_simp
    ring

/-- Exact pitchfork jet conditions for `reducedGSlice` along the position slice $y = 0$ at the
critical coupling $\kappa^{\mathrm{crit}}(c_{10}, \lambda) = -1 / (2 c_{10} \lambda)$ where
$\lambda = 2 d_\pm + d_0$, including the transversality derivative $-2 \lambda c_{10}$. -/
theorem reducedGSlice_pitchfork_jets (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc10 : G.c10 ≠ 0) (hlam : 2 * (dpm : ℝ) + (d0 : ℝ) ≠ 0) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c10 lam
    (∀ κ, reducedGSlice G dpm d0 (κ, 0) = 0) ∧
      deriv (fun x ↦ reducedGSlice G dpm d0 (κc, x)) 0 = 0 ∧
      deriv (deriv (fun x ↦ reducedGSlice G dpm d0 (κc, x))) 0 = 0 ∧
      deriv (fun κ ↦ deriv (fun x ↦ reducedGSlice G dpm d0 (κ, x)) 0) κc =
        -2 * lam * G.c10 ∧
      iteratedDeriv 3 (fun x ↦ reducedGSlice G dpm d0 (κc, x)) 0 =
        1 + 12 * G.c20 / (lam * G.c10) * (8 * (dpm : ℝ) + (d0 : ℝ)) := by
  intro lam κc
  refine ⟨fun κ ↦ by simp, ?_, ?_, ?_, ?_⟩
  · rw [deriv_reducedGSlice_snd_zero]
    dsimp only [κc, lam] at *
    rw [critKappa_def]
    field_simp
    ring
  · exact Bifurcation.deriv_deriv_snd_zero_of_odd isOpen_univ (mem_univ _)
      fun x _ ↦ by simpa using reducedVectorFieldG_zero_right_odd G dpm d0 κc x
  · have hlin : (fun κ ↦ deriv (fun x ↦ reducedGSlice G dpm d0 (κ, x)) 0) =
        fun κ ↦ -1 + (-2 * lam * G.c10) * κ := by
      ext κ
      rw [deriv_reducedGSlice_snd_zero]
      dsimp only [lam]
      ring
    rw [hlin]
    have hd : HasDerivAt (fun κ : ℝ ↦ -1 + (-2 * lam * G.c10) * κ)
        (0 + (-2 * lam * G.c10) * 1) κc :=
      (hasDerivAt_const κc (-1 : ℝ)).add ((hasDerivAt_id κc).const_mul (-2 * lam * G.c10))
    rw [hd.deriv]
    ring
  · rw [iteratedDeriv_three_reducedGSlice_snd_zero]
    dsimp only [κc, lam] at *
    rw [critKappa_def]
    field_simp
    ring

end PitchforkJets

/-! ### Symmetric 1-to-3 pitchfork bifurcations and full `N`-pendulum network lift -/

section PitchforkBifurcations

private lemma eight_dpm_add_d0_pos {dpm d0 : ℕ} (hlam : 0 < 2 * (dpm : ℝ) + (d0 : ℝ)) :
    0 < 8 * (dpm : ℝ) + (d0 : ℝ) := by
  have hdpm : (0 : ℝ) ≤ (dpm : ℝ) := Nat.cast_nonneg dpm
  linarith

private lemma smul_trivalent_eq_zero_iff {V : Type*} {v : V → ℝ} (hv : IsTrivalentVec v)
    (c : ℝ) : c • v = 0 ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hv.2.1
    have hi0 := congrFun h i
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hi, mul_one] at hi0
    exact hi0
  · rintro rfl
    exact zero_smul ℝ v

private lemma reduced_y_slice_eq_iff (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ y : ℝ) :
    (reducedVectorFieldF G dpm d0 κ 0 y = 0 ∧ reducedVectorFieldG G dpm d0 κ 0 y = 0) ↔
      reducedFSlice G dpm d0 (κ, y) = 0 := by
  simp

private lemma reduced_x_slice_eq_iff (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ x : ℝ) :
    (reducedVectorFieldF G dpm d0 κ x 0 = 0 ∧ reducedVectorFieldG G dpm d0 κ x 0 = 0) ↔
      reducedGSlice G dpm d0 (κ, x) = 0 := by
  simp

private lemma y_slice_pair_set_singleton (G : DiffusiveInteraction) (dpm d0 : ℕ) {κ ε : ℝ}
    (hset : {y ∈ Ioo (-ε) ε | reducedFSlice G dpm d0 (κ, y) = 0} = {0}) :
    {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
      reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
      reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hy, hF, _⟩
    have hy0 : y ∈ ({0} : Set ℝ) := by
      rw [← hset]
      exact ⟨hy, hF⟩
    exact ⟨rfl, mem_singleton_iff.mp hy0⟩
  · rintro ⟨rfl, rfl⟩
    have h0 : (0 : ℝ) ∈ {y ∈ Ioo (-ε) ε | reducedFSlice G dpm d0 (κ, y) = 0} := by
      rw [hset]
      exact mem_singleton 0
    exact ⟨rfl, h0.1, by simp, by simp⟩

private lemma y_slice_pair_set_triple (G : DiffusiveInteraction) (dpm d0 : ℕ) {κ ε y₀ : ℝ}
    (hset : {y ∈ Ioo (-ε) ε | reducedFSlice G dpm d0 (κ, y) = 0} = {0, -y₀, y₀}) :
    {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
      reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
      reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (0, -y₀), (0, y₀)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hv, hF, _⟩
    have hmem : v ∈ ({0, -y₀, y₀} : Set ℝ) := by
      rw [← hset]
      exact ⟨hv, hF⟩
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hv⟩)
    · have h0 : (0 : ℝ) ∈ {y ∈ Ioo (-ε) ε | reducedFSlice G dpm d0 (κ, y) = 0} := by
        rw [hset]; simp
      exact ⟨rfl, h0.1, h0.2, by simp⟩
    · have hm : -y₀ ∈ {y ∈ Ioo (-ε) ε | reducedFSlice G dpm d0 (κ, y) = 0} := by
        rw [hset]; simp
      exact ⟨rfl, hm.1, hm.2, by simp⟩
    · subst v
      have hp : y₀ ∈ {y ∈ Ioo (-ε) ε | reducedFSlice G dpm d0 (κ, y) = 0} := by
        rw [hset]; simp
      exact ⟨rfl, hp.1, hp.2, by simp⟩

private lemma x_slice_pair_set_singleton (G : DiffusiveInteraction) (dpm d0 : ℕ) {κ ε : ℝ}
    (hset : {x ∈ Ioo (-ε) ε | reducedGSlice G dpm d0 (κ, x) = 0} = {0}) :
    {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
      reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
      reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hu, rfl, _, hG⟩
    have hx0 : u ∈ ({0} : Set ℝ) := by
      rw [← hset]
      exact ⟨hu, hG⟩
    exact ⟨mem_singleton_iff.mp hx0, rfl⟩
  · rintro ⟨rfl, rfl⟩
    have h0 : (0 : ℝ) ∈ {x ∈ Ioo (-ε) ε | reducedGSlice G dpm d0 (κ, x) = 0} := by
      rw [hset]
      exact mem_singleton 0
    exact ⟨h0.1, rfl, by simp, by simp⟩

private lemma x_slice_pair_set_triple (G : DiffusiveInteraction) (dpm d0 : ℕ) {κ ε x₀ : ℝ}
    (hset : {x ∈ Ioo (-ε) ε | reducedGSlice G dpm d0 (κ, x) = 0} = {0, -x₀, x₀}) :
    {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
      reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
      reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (-x₀, 0), (x₀, 0)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hu, rfl, _, hG⟩
    have hmem : u ∈ ({0, -x₀, x₀} : Set ℝ) := by
      rw [← hset]
      exact ⟨hu, hG⟩
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl⟩)
    · have h0 : (0 : ℝ) ∈ {x ∈ Ioo (-ε) ε | reducedGSlice G dpm d0 (κ, x) = 0} := by
        rw [hset]; simp
      exact ⟨h0.1, rfl, by simp, h0.2⟩
    · have hm : -x₀ ∈ {x ∈ Ioo (-ε) ε | reducedGSlice G dpm d0 (κ, x) = 0} := by
        rw [hset]; simp
      exact ⟨hm.1, rfl, by simp, hm.2⟩
    · subst u
      have hp : x₀ ∈ {x ∈ Ioo (-ε) ε | reducedGSlice G dpm d0 (κ, x) = 0} := by
        rw [hset]; simp
      exact ⟨hp.1, rfl, by simp, hp.2⟩

/-- Supercritical symmetric 1-to-3 pitchfork bifurcation of the 1-d.o.f. reduced system along the
momentum slice $\{0\} \times (-\varepsilon, \varepsilon)$ at
$\kappa^{\mathrm{crit}}(c_{01}, \lambda) = -1 / (2 c_{01} \lambda)$ when $c_{02} > 0$. -/
theorem reduced_pitchfork_y_supercritical (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc01 : G.c01 ≠ 0) (hlam : 0 < 2 * (dpm : ℝ) + (d0 : ℝ)) (hc02 : 0 < G.c02) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c01 lam
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧
      κCurve 0 = κc ∧ deriv κCurve 0 = 0 ∧
      deriv (deriv κCurve) 0 =
        2 * G.c02 * (8 * (dpm : ℝ) + (d0 : ℝ)) / (lam ^ 2 * G.c01 ^ 2) ∧
      0 < deriv (deriv κCurve) 0 ∧
      (∀ y ∈ Ioo (-ε) ε, y ≠ 0 → κc < κCurve y) ∧
      (∀ κ ∈ Ioc (κc - η) κc,
        {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
          reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
          reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)}) ∧
      (∀ κ ∈ Ioo κc (κc + η₀), ∃ y₀ ∈ Ioo 0 ε,
        {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
          reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
          reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (0, -y₀), (0, y₀)}) := by
  intro lam κc
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  obtain ⟨hf0, hdu0, huu0, htr, huuu⟩ := reducedFSlice_pitchfork_jets G dpm d0 hc01 hlam_ne
  have hcurv_eq : -iteratedDeriv 3 (fun y ↦ reducedFSlice G dpm d0 (κc, y)) 0 /
      (3 * deriv (fun κ ↦ deriv (fun y ↦ reducedFSlice G dpm d0 (κ, y)) 0) κc) =
      2 * G.c02 * (8 * (dpm : ℝ) + (d0 : ℝ)) / (lam ^ 2 * G.c01 ^ 2) := by
    rw [huuu, htr]
    field_simp
    ring
  have hcurv_pos : 0 < 2 * G.c02 * (8 * (dpm : ℝ) + (d0 : ℝ)) / (lam ^ 2 * G.c01 ^ 2) := by
    have h8 := eight_dpm_add_d0_pos hlam
    positivity
  have htop : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (reducedFSlice G dpm d0) univ :=
    (contDiff_reducedFSlice G dpm d0).contDiffOn
  obtain ⟨ε, hε, η, hη, -, κCurve, hκC, hκC0, hd1, hd2, hd2_pos, hgt, htriv, ⟨η₀, hη₀, htwo⟩⟩ :=
    Bifurcation.exists_pitchfork_supercritical (Ω := univ) (μ₀ := κc) (k := ⊤) isOpen_univ
      (mem_univ _) (by decide) htop (fun κ _ ↦ hf0 κ) hdu0
      (by rw [htr]; exact mul_ne_zero (mul_ne_zero two_ne_zero hlam_ne) hc01) huu0
      (hcurv_eq ▸ hcurv_pos)
  refine ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2.trans hcurv_eq, hd2_pos, hgt,
    fun κ hκ ↦ y_slice_pair_set_singleton G dpm d0 (htriv κ hκ), fun κ hκ ↦ ?_⟩
  obtain ⟨y₁, _, y₀, hy₀, hroots⟩ := htwo κ hκ
  have hsymm : y₁ = -y₀ := Bifurcation.pitchfork_roots_neg_eq_of_odd
    (fun y _ ↦ by simpa using reducedVectorFieldF_zero_left_odd G dpm d0 κ y) hroots
  subst hsymm
  exact ⟨y₀, hy₀, y_slice_pair_set_triple G dpm d0 hroots⟩

/-- Subcritical symmetric 3-to-1 pitchfork bifurcation of the 1-d.o.f. reduced system along the
momentum slice $\{0\} \times (-\varepsilon, \varepsilon)$ at
$\kappa^{\mathrm{crit}}(c_{01}, \lambda) = -1 / (2 c_{01} \lambda)$ when $c_{02} < 0$. -/
theorem reduced_pitchfork_y_subcritical (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc01 : G.c01 ≠ 0) (hlam : 0 < 2 * (dpm : ℝ) + (d0 : ℝ)) (hc02 : G.c02 < 0) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c01 lam
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧
      κCurve 0 = κc ∧ deriv κCurve 0 = 0 ∧
      deriv (deriv κCurve) 0 =
        2 * G.c02 * (8 * (dpm : ℝ) + (d0 : ℝ)) / (lam ^ 2 * G.c01 ^ 2) ∧
      deriv (deriv κCurve) 0 < 0 ∧
      (∀ y ∈ Ioo (-ε) ε, y ≠ 0 → κCurve y < κc) ∧
      (∀ κ ∈ Ico κc (κc + η),
        {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
          reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
          reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)}) ∧
      (∀ κ ∈ Ioo (κc - η₀) κc, ∃ y₀ ∈ Ioo 0 ε,
        {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
          reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
          reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (0, -y₀), (0, y₀)}) := by
  intro lam κc
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  obtain ⟨hf0, hdu0, huu0, htr, huuu⟩ := reducedFSlice_pitchfork_jets G dpm d0 hc01 hlam_ne
  have hcurv_eq : -iteratedDeriv 3 (fun y ↦ reducedFSlice G dpm d0 (κc, y)) 0 /
      (3 * deriv (fun κ ↦ deriv (fun y ↦ reducedFSlice G dpm d0 (κ, y)) 0) κc) =
      2 * G.c02 * (8 * (dpm : ℝ) + (d0 : ℝ)) / (lam ^ 2 * G.c01 ^ 2) := by
    rw [huuu, htr]
    field_simp
    ring
  have hcurv_neg : 2 * G.c02 * (8 * (dpm : ℝ) + (d0 : ℝ)) / (lam ^ 2 * G.c01 ^ 2) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (eight_dpm_add_d0_pos hlam))
      (by positivity)
  have htop : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (reducedFSlice G dpm d0) univ :=
    (contDiff_reducedFSlice G dpm d0).contDiffOn
  obtain ⟨ε, hε, η, hη, -, κCurve, hκC, hκC0, hd1, hd2, hd2_neg, hlt, htriv, ⟨η₀, hη₀, htwo⟩⟩ :=
    Bifurcation.exists_pitchfork_subcritical (Ω := univ) (μ₀ := κc) (k := ⊤) isOpen_univ
      (mem_univ _) (by decide) htop (fun κ _ ↦ hf0 κ) hdu0
      (by rw [htr]; exact mul_ne_zero (mul_ne_zero two_ne_zero hlam_ne) hc01) huu0
      (hcurv_eq ▸ hcurv_neg)
  refine ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2.trans hcurv_eq, hd2_neg, hlt,
    fun κ hκ ↦ y_slice_pair_set_singleton G dpm d0 (htriv κ hκ), fun κ hκ ↦ ?_⟩
  obtain ⟨y₁, _, y₀, hy₀, hroots⟩ := htwo κ hκ
  have hsymm : y₁ = -y₀ := Bifurcation.pitchfork_roots_neg_eq_of_odd
    (fun y _ ↦ by simpa using reducedVectorFieldF_zero_left_odd G dpm d0 κ y) hroots
  subst hsymm
  exact ⟨y₀, hy₀, y_slice_pair_set_triple G dpm d0 hroots⟩

/-- Combined non-degenerate pitchfork bifurcation theorem along the momentum slice $x = 0$ for any
$c_{02} \ne 0$, splitting into supercritical ($c_{02} > 0$) and subcritical ($c_{02} < 0$)
1-to-3 symmetric branches. -/
theorem reduced_pitchfork_y_of_nondeg (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc01 : G.c01 ≠ 0) (hlam : 0 < 2 * (dpm : ℝ) + (d0 : ℝ)) (hc02 : G.c02 ≠ 0) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c01 lam
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧
      κCurve 0 = κc ∧ deriv κCurve 0 = 0 ∧ deriv (deriv κCurve) 0 ≠ 0 ∧
      ((0 < deriv (deriv κCurve) 0 ∧
        (∀ κ ∈ Ioc (κc - η) κc,
          {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
            reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
            reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)}) ∧
        (∀ κ ∈ Ioo κc (κc + η₀), ∃ y₀ ∈ Ioo 0 ε,
          {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
            reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
            reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (0, -y₀), (0, y₀)})) ∨
      (deriv (deriv κCurve) 0 < 0 ∧
        (∀ κ ∈ Ico κc (κc + η),
          {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
            reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
            reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)}) ∧
        (∀ κ ∈ Ioo (κc - η₀) κc, ∃ y₀ ∈ Ioo 0 ε,
          {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Ioo (-ε) ε ∧
            reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
            reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (0, -y₀), (0, y₀)}))) := by
  rcases lt_or_gt_of_ne hc02 with hneg | hpos
  · obtain ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, _, hd2_neg, _, htriv, htwo⟩ :=
      reduced_pitchfork_y_subcritical G dpm d0 hc01 hlam hneg
    exact ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, ne_of_lt hd2_neg,
      Or.inr ⟨hd2_neg, htriv, htwo⟩⟩
  · obtain ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, _, hd2_pos, _, htriv, htwo⟩ :=
      reduced_pitchfork_y_supercritical G dpm d0 hc01 hlam hpos
    exact ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, ne_of_gt hd2_pos,
      Or.inl ⟨hd2_pos, htriv, htwo⟩⟩

private lemma reducedGSlice_pitchfork_setup (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc10 : G.c10 ≠ 0) (hlam : 0 < 2 * (dpm : ℝ) + (d0 : ℝ)) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c10 lam
    ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (reducedGSlice G dpm d0) univ ∧
    (∀ κ, reducedGSlice G dpm d0 (κ, 0) = 0) ∧
    deriv (fun x ↦ reducedGSlice G dpm d0 (κc, x)) 0 = 0 ∧
    deriv (fun κ ↦ deriv (fun x ↦ reducedGSlice G dpm d0 (κ, x)) 0) κc ≠ 0 ∧
    deriv (deriv (fun x ↦ reducedGSlice G dpm d0 (κc, x))) 0 = 0 ∧
    -iteratedDeriv 3 (fun x ↦ reducedGSlice G dpm d0 (κc, x)) 0 /
        (3 * deriv (fun κ ↦ deriv (fun x ↦ reducedGSlice G dpm d0 (κ, x)) 0) κc) =
      (1 + 12 * G.c20 / (lam * G.c10) * (8 * (dpm : ℝ) + (d0 : ℝ))) / (6 * lam * G.c10) := by
  intro lam κc
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  obtain ⟨hf0, hdu0, huu0, htr, huuu⟩ := reducedGSlice_pitchfork_jets G dpm d0 hc10 hlam_ne
  refine ⟨(contDiff_reducedGSlice G dpm d0).contDiffOn, hf0, hdu0,
    by rw [htr]; exact mul_ne_zero (mul_ne_zero (by norm_num) hlam_ne) hc10, huu0, ?_⟩
  rw [huuu, htr]; field_simp; ring

/-- Supercritical symmetric 1-to-3 pitchfork bifurcation of the 1-d.o.f. reduced system along the
position slice $(-\varepsilon, \varepsilon) \times \{0\}$ at
$\kappa^{\mathrm{crit}}(c_{10}, \lambda) = -1 / (2 c_{10} \lambda)$ when the pitchfork curvature
$\bigl(1 + \frac{12 c_{20}}{\lambda c_{10}}(8 d_\pm + d_0)\bigr) / (6 \lambda c_{10})$ is
strictly positive. -/
theorem reduced_pitchfork_x_supercritical (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc10 : G.c10 ≠ 0) (hlam : 0 < 2 * (dpm : ℝ) + (d0 : ℝ))
    (hpitch : 0 < (1 + 12 * G.c20 / ((2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10) *
      (8 * (dpm : ℝ) + (d0 : ℝ))) / (6 * (2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10)) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c10 lam
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧ κCurve 0 = κc ∧ deriv κCurve 0 = 0 ∧
      deriv (deriv κCurve) 0 =
        (1 + 12 * G.c20 / (lam * G.c10) * (8 * (dpm : ℝ) + (d0 : ℝ))) / (6 * lam * G.c10) ∧
      0 < deriv (deriv κCurve) 0 ∧ (∀ x ∈ Ioo (-ε) ε, x ≠ 0 → κc < κCurve x) ∧
      (∀ κ ∈ Ioc (κc - η) κc,
        {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
          reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
          reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)}) ∧
      (∀ κ ∈ Ioo κc (κc + η₀), ∃ x₀ ∈ Ioo 0 ε,
        {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
          reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
          reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (-x₀, 0), (x₀, 0)}) := by
  intro lam κc
  obtain ⟨htop, hf0, hdu0, htr_ne, huu0, hcurv_eq⟩ :=
    reducedGSlice_pitchfork_setup G dpm d0 hc10 hlam
  obtain ⟨ε, hε, η, hη, -, κCurve, hκC, hκC0, hd1, hd2, hd2_pos, hgt, htriv, ⟨η₀, hη₀, htwo⟩⟩ :=
    Bifurcation.exists_pitchfork_supercritical (Ω := univ) (μ₀ := κc) (k := ⊤) isOpen_univ
      (mem_univ _) (by decide) htop (fun κ _ ↦ hf0 κ) hdu0 htr_ne huu0 (hcurv_eq ▸ hpitch)
  refine ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2.trans hcurv_eq, hd2_pos, hgt,
    fun κ hκ ↦ x_slice_pair_set_singleton G dpm d0 (htriv κ hκ), fun κ hκ ↦ ?_⟩
  obtain ⟨x₁, _, x₀, hx₀, hroots⟩ := htwo κ hκ
  have hsymm : x₁ = -x₀ := Bifurcation.pitchfork_roots_neg_eq_of_odd
    (fun x _ ↦ by simpa using reducedVectorFieldG_zero_right_odd G dpm d0 κ x) hroots
  subst hsymm
  exact ⟨x₀, hx₀, x_slice_pair_set_triple G dpm d0 hroots⟩

/-- Subcritical symmetric 3-to-1 pitchfork bifurcation of the 1-d.o.f. reduced system along the
position slice $(-\varepsilon, \varepsilon) \times \{0\}$ at
$\kappa^{\mathrm{crit}}(c_{10}, \lambda) = -1 / (2 c_{10} \lambda)$ when the pitchfork curvature
$\bigl(1 + \frac{12 c_{20}}{\lambda c_{10}}(8 d_\pm + d_0)\bigr) / (6 \lambda c_{10})$ is
strictly negative. -/
theorem reduced_pitchfork_x_subcritical (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc10 : G.c10 ≠ 0) (hlam : 0 < 2 * (dpm : ℝ) + (d0 : ℝ))
    (hpitch : (1 + 12 * G.c20 / ((2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10) *
      (8 * (dpm : ℝ) + (d0 : ℝ))) / (6 * (2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10) < 0) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c10 lam
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧ κCurve 0 = κc ∧ deriv κCurve 0 = 0 ∧
      deriv (deriv κCurve) 0 =
        (1 + 12 * G.c20 / (lam * G.c10) * (8 * (dpm : ℝ) + (d0 : ℝ))) / (6 * lam * G.c10) ∧
      deriv (deriv κCurve) 0 < 0 ∧ (∀ x ∈ Ioo (-ε) ε, x ≠ 0 → κCurve x < κc) ∧
      (∀ κ ∈ Ico κc (κc + η),
        {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
          reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
          reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)}) ∧
      (∀ κ ∈ Ioo (κc - η₀) κc, ∃ x₀ ∈ Ioo 0 ε,
        {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
          reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
          reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (-x₀, 0), (x₀, 0)}) := by
  intro lam κc
  obtain ⟨htop, hf0, hdu0, htr_ne, huu0, hcurv_eq⟩ :=
    reducedGSlice_pitchfork_setup G dpm d0 hc10 hlam
  obtain ⟨ε, hε, η, hη, -, κCurve, hκC, hκC0, hd1, hd2, hd2_neg, hlt, htriv, ⟨η₀, hη₀, htwo⟩⟩ :=
    Bifurcation.exists_pitchfork_subcritical (Ω := univ) (μ₀ := κc) (k := ⊤) isOpen_univ
      (mem_univ _) (by decide) htop (fun κ _ ↦ hf0 κ) hdu0 htr_ne huu0 (hcurv_eq ▸ hpitch)
  refine ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2.trans hcurv_eq, hd2_neg, hlt,
    fun κ hκ ↦ x_slice_pair_set_singleton G dpm d0 (htriv κ hκ), fun κ hκ ↦ ?_⟩
  obtain ⟨x₁, _, x₀, hx₀, hroots⟩ := htwo κ hκ
  have hsymm : x₁ = -x₀ := Bifurcation.pitchfork_roots_neg_eq_of_odd
    (fun x _ ↦ by simpa using reducedVectorFieldG_zero_right_odd G dpm d0 κ x) hroots
  subst hsymm
  exact ⟨x₀, hx₀, x_slice_pair_set_triple G dpm d0 hroots⟩

/-- Combined non-degenerate pitchfork bifurcation theorem along the position slice $y = 0$
whenever $1 + \frac{12 c_{20}}{\lambda c_{10}} (8 d_\pm + d_0) \ne 0$, splitting into
supercritical and subcritical 1-to-3 symmetric branches. -/
theorem reduced_pitchfork_x_of_nondeg (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (hc10 : G.c10 ≠ 0) (hlam : 0 < 2 * (dpm : ℝ) + (d0 : ℝ))
    (hnondeg : 1 + 12 * G.c20 / ((2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10) *
      (8 * (dpm : ℝ) + (d0 : ℝ)) ≠ 0) :
    let lam : ℝ := 2 * (dpm : ℝ) + (d0 : ℝ)
    let κc : ℝ := critKappa G.c10 lam
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧
      κCurve 0 = κc ∧ deriv κCurve 0 = 0 ∧ deriv (deriv κCurve) 0 ≠ 0 ∧
      ((0 < deriv (deriv κCurve) 0 ∧
        (∀ κ ∈ Ioc (κc - η) κc,
          {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
            reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
            reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)}) ∧
        (∀ κ ∈ Ioo κc (κc + η₀), ∃ x₀ ∈ Ioo 0 ε,
          {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
            reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
            reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (-x₀, 0), (x₀, 0)})) ∨
      (deriv (deriv κCurve) 0 < 0 ∧
        (∀ κ ∈ Ico κc (κc + η),
          {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
            reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
            reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0)}) ∧
        (∀ κ ∈ Ioo (κc - η₀) κc, ∃ x₀ ∈ Ioo 0 ε,
          {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ p.2 = 0 ∧
            reducedVectorFieldF G dpm d0 κ p.1 p.2 = 0 ∧
            reducedVectorFieldG G dpm d0 κ p.1 p.2 = 0} = {(0, 0), (-x₀, 0), (x₀, 0)}))) := by
  set curv := (1 + 12 * G.c20 / ((2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10) *
      (8 * (dpm : ℝ) + (d0 : ℝ))) / (6 * (2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10)
  have hcurv_ne : curv ≠ 0 := div_ne_zero hnondeg
    (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hlam)) hc10)
  rcases lt_or_gt_of_ne hcurv_ne with hneg | hpos
  · obtain ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, _, hd2_neg, _, htriv, htwo⟩ :=
      reduced_pitchfork_x_subcritical G dpm d0 hc10 hlam hneg
    exact ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, ne_of_lt hd2_neg,
      Or.inr ⟨hd2_neg, htriv, htwo⟩⟩
  · obtain ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, _, hd2_pos, _, htriv, htwo⟩ :=
      reduced_pitchfork_x_supercritical G dpm d0 hc10 hlam hpos
    exact ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, ne_of_gt hd2_pos,
      Or.inl ⟨hd2_pos, htriv, htwo⟩⟩

/-- Exact equivalence between full `N`-pendulum equilibria along `(x • v, y • v)` and equilibria
of the 1-d.o.f. reduced vector field for an odd-balanced trivalent eigenvector `v`. -/
theorem network_trivalent_pitchfork_equilibria {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ x y : ℝ)
    {v : V → ℝ} {lam : ℝ} (heig : IsTrivalentEigenvector Γ v lam)
    (hbal : IsOddBalanced Γ (trivalentPartition v heig.1))
    {dpm d0 : ℕ}
    (hdpm : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v heig.1) (-1) i = dpm)
    (hd0 : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v heig.1) 0 i = d0) :
    vectorField Γ G κ (x • v, y • v) = 0 ↔
      reducedVectorFieldF G dpm d0 κ x y = 0 ∧ reducedVectorFieldG G dpm d0 κ x y = 0 := by
  rw [vectorField_trivalent_eq_reduced G κ x y heig hbal hdpm hd0, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, smul_trivalent_eq_zero_iff heig.1, smul_trivalent_eq_zero_iff heig.1]

/-- Full `N`-pendulum network momentum-slice pitchfork bifurcation lifted along an odd-balanced
trivalent Laplacian eigenvector `v`: at $\kappa^{\mathrm{crit}}(c_{01}, \lambda)$, the
anti-synchrony equilibria `(0, y • v)` undergo a symmetric 1-to-3 pitchfork bifurcation spawning
nonzero equilibria `(0, ± y₀ • v)` of `vectorField Γ G κ`. -/
theorem network_trivalent_pitchfork_y {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    {v : V → ℝ} {lam : ℝ} (heig : IsTrivalentEigenvector Γ v lam)
    (hbal : IsOddBalanced Γ (trivalentPartition v heig.1))
    {dpm d0 : ℕ}
    (hdpm : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v heig.1) (-1) i = dpm)
    (hd0 : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v heig.1) 0 i = d0)
    (hlam_pos : 0 < lam) (hc01 : G.c01 ≠ 0) (hc02 : G.c02 ≠ 0) :
    let κc : ℝ := critKappa G.c01 lam
    lam = 2 * (dpm : ℝ) + (d0 : ℝ) ∧
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧
      κCurve 0 = κc ∧ deriv κCurve 0 = 0 ∧ deriv (deriv κCurve) 0 ≠ 0 ∧
      ((0 < G.c02 ∧ 0 < deriv (deriv κCurve) 0 ∧
        (∀ κ ∈ Ioc (κc - η) κc,
          {y ∈ Ioo (-ε) ε | vectorField Γ G κ (0, y • v) = 0} = {0}) ∧
        (∀ κ ∈ Ioo κc (κc + η₀), ∃ y₀ ∈ Ioo 0 ε,
          {y ∈ Ioo (-ε) ε | vectorField Γ G κ (0, y • v) = 0} = {0, -y₀, y₀} ∧
          (0, y₀ • v) ≠ (0, 0) ∧ (0, (-y₀) • v) ≠ (0, 0))) ∨
      (G.c02 < 0 ∧ deriv (deriv κCurve) 0 < 0 ∧
        (∀ κ ∈ Ico κc (κc + η),
          {y ∈ Ioo (-ε) ε | vectorField Γ G κ (0, y • v) = 0} = {0}) ∧
        (∀ κ ∈ Ioo (κc - η₀) κc, ∃ y₀ ∈ Ioo 0 ε,
          {y ∈ Ioo (-ε) ε | vectorField Γ G κ (0, y • v) = 0} = {0, -y₀, y₀} ∧
          (0, y₀ • v) ≠ (0, 0) ∧ (0, (-y₀) • v) ≠ (0, 0)))) := by
  intro κc
  obtain ⟨i₀, hi₀⟩ := heig.1.2.1
  have hlam_eq : lam = 2 * (dpm : ℝ) + (d0 : ℝ) := by
    rw [(laplacian_eigenvalue_eq_two_mul_add heig hbal hi₀).1, hdpm i₀ hi₀, hd0 i₀ hi₀]
  refine ⟨hlam_eq, ?_⟩
  have hlam' : 0 < 2 * (dpm : ℝ) + (d0 : ℝ) := hlam_eq ▸ hlam_pos
  have hκc_eq : κc = critKappa G.c01 (2 * (dpm : ℝ) + (d0 : ℝ)) := by rw [← hlam_eq]
  have hv_eq (κ y : ℝ) : vectorField Γ G κ (0, y • v) = 0 ↔
      reducedVectorFieldF G dpm d0 κ 0 y = 0 ∧ reducedVectorFieldG G dpm d0 κ 0 y = 0 := by
    simpa [zero_smul] using network_trivalent_pitchfork_equilibria G κ 0 y heig hbal hdpm hd0
  rcases lt_or_gt_of_ne hc02 with hneg | hpos
  · obtain ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, _, hd2_neg, _, htriv, htwo⟩ :=
      reduced_pitchfork_y_subcritical G dpm d0 hc01 hlam' hneg
    rw [← hκc_eq] at hκC0 htriv htwo
    refine ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, ne_of_lt hd2_neg,
      Or.inr ⟨hneg, hd2_neg, fun κ hκ ↦ ?_, fun κ hκ ↦ ?_⟩⟩
    · ext y
      simp only [Set.mem_ofPred_eq, hv_eq, mem_singleton_iff]
      have hs := Set.ext_iff.mp (htriv κ hκ) (0, y)
      simpa using hs
    · obtain ⟨y₀, hy₀, hpair⟩ := htwo κ hκ
      refine ⟨y₀, hy₀, ?_, ?_, ?_⟩
      · ext y
        simp only [Set.mem_ofPred_eq, hv_eq, mem_insert_iff, mem_singleton_iff]
        have hs := Set.ext_iff.mp hpair (0, y)
        simpa using hs
      · intro h0
        exact ne_of_gt hy₀.1 ((smul_trivalent_eq_zero_iff heig.1 y₀).mp (Prod.ext_iff.mp h0).2)
      · intro h0
        exact neg_ne_zero.mpr (ne_of_gt hy₀.1)
          ((smul_trivalent_eq_zero_iff heig.1 (-y₀)).mp (Prod.ext_iff.mp h0).2)
  · obtain ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, _, hd2_pos, _, htriv, htwo⟩ :=
      reduced_pitchfork_y_supercritical G dpm d0 hc01 hlam' hpos
    rw [← hκc_eq] at hκC0 htriv htwo
    refine ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, ne_of_gt hd2_pos,
      Or.inl ⟨hpos, hd2_pos, fun κ hκ ↦ ?_, fun κ hκ ↦ ?_⟩⟩
    · ext y
      simp only [Set.mem_ofPred_eq, hv_eq, mem_singleton_iff]
      have hs := Set.ext_iff.mp (htriv κ hκ) (0, y)
      simpa using hs
    · obtain ⟨y₀, hy₀, hpair⟩ := htwo κ hκ
      refine ⟨y₀, hy₀, ?_, ?_, ?_⟩
      · ext y
        simp only [Set.mem_ofPred_eq, hv_eq, mem_insert_iff, mem_singleton_iff]
        have hs := Set.ext_iff.mp hpair (0, y)
        simpa using hs
      · intro h0
        exact ne_of_gt hy₀.1 ((smul_trivalent_eq_zero_iff heig.1 y₀).mp (Prod.ext_iff.mp h0).2)
      · intro h0
        exact neg_ne_zero.mpr (ne_of_gt hy₀.1)
          ((smul_trivalent_eq_zero_iff heig.1 (-y₀)).mp (Prod.ext_iff.mp h0).2)

/-- Full `N`-pendulum network position-slice pitchfork bifurcation lifted along an odd-balanced
trivalent Laplacian eigenvector `v`: at $\kappa^{\mathrm{crit}}(c_{10}, \lambda)$, the
anti-synchrony equilibria `(x • v, 0)` undergo a symmetric 1-to-3 pitchfork bifurcation spawning
nonzero equilibria `(± x₀ • v, 0)` of `vectorField Γ G κ`. -/
theorem network_trivalent_pitchfork_x {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    {v : V → ℝ} {lam : ℝ} (heig : IsTrivalentEigenvector Γ v lam)
    (hbal : IsOddBalanced Γ (trivalentPartition v heig.1))
    {dpm d0 : ℕ}
    (hdpm : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v heig.1) (-1) i = dpm)
    (hd0 : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v heig.1) 0 i = d0)
    (hlam_pos : 0 < lam) (hc10 : G.c10 ≠ 0)
    (hnondeg : 1 + 12 * G.c20 / (lam * G.c10) * (8 * (dpm : ℝ) + (d0 : ℝ)) ≠ 0) :
    let κc : ℝ := critKappa G.c10 lam
    lam = 2 * (dpm : ℝ) + (d0 : ℝ) ∧
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧
      κCurve 0 = κc ∧ deriv κCurve 0 = 0 ∧
      deriv (deriv κCurve) 0 =
        (1 + 12 * G.c20 / (lam * G.c10) * (8 * (dpm : ℝ) + (d0 : ℝ))) / (6 * lam * G.c10) ∧
      deriv (deriv κCurve) 0 ≠ 0 ∧
      ((0 < deriv (deriv κCurve) 0 ∧
        (∀ κ ∈ Ioc (κc - η) κc,
          {x ∈ Ioo (-ε) ε | vectorField Γ G κ (x • v, 0) = 0} = {0}) ∧
        (∀ κ ∈ Ioo κc (κc + η₀), ∃ x₀ ∈ Ioo 0 ε,
          {x ∈ Ioo (-ε) ε | vectorField Γ G κ (x • v, 0) = 0} = {0, -x₀, x₀} ∧
          (x₀ • v, (0 : V → ℝ)) ≠ (0, 0) ∧ ((-x₀) • v, (0 : V → ℝ)) ≠ (0, 0))) ∨
      (deriv (deriv κCurve) 0 < 0 ∧
        (∀ κ ∈ Ico κc (κc + η),
          {x ∈ Ioo (-ε) ε | vectorField Γ G κ (x • v, 0) = 0} = {0}) ∧
        (∀ κ ∈ Ioo (κc - η₀) κc, ∃ x₀ ∈ Ioo 0 ε,
          {x ∈ Ioo (-ε) ε | vectorField Γ G κ (x • v, 0) = 0} = {0, -x₀, x₀} ∧
          (x₀ • v, (0 : V → ℝ)) ≠ (0, 0) ∧ ((-x₀) • v, (0 : V → ℝ)) ≠ (0, 0)))) := by
  intro κc
  obtain ⟨i₀, hi₀⟩ := heig.1.2.1
  have hlam_eq : lam = 2 * (dpm : ℝ) + (d0 : ℝ) := by
    rw [(laplacian_eigenvalue_eq_two_mul_add heig hbal hi₀).1, hdpm i₀ hi₀, hd0 i₀ hi₀]
  refine ⟨hlam_eq, ?_⟩
  have hlam' : 0 < 2 * (dpm : ℝ) + (d0 : ℝ) := hlam_eq ▸ hlam_pos
  have hnondeg' : 1 + 12 * G.c20 / ((2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10) *
      (8 * (dpm : ℝ) + (d0 : ℝ)) ≠ 0 := hlam_eq ▸ hnondeg
  have hκc_eq : κc = critKappa G.c10 (2 * (dpm : ℝ) + (d0 : ℝ)) := by rw [← hlam_eq]
  have hv_eq (κ x : ℝ) : vectorField Γ G κ (x • v, 0) = 0 ↔
      reducedVectorFieldF G dpm d0 κ x 0 = 0 ∧ reducedVectorFieldG G dpm d0 κ x 0 = 0 := by
    simpa [zero_smul] using network_trivalent_pitchfork_equilibria G κ x 0 heig hbal hdpm hd0
  set curv := (1 + 12 * G.c20 / ((2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10) *
      (8 * (dpm : ℝ) + (d0 : ℝ))) / (6 * (2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10)
  have hcurv_ne : curv ≠ 0 := div_ne_zero hnondeg'
    (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hlam')) hc10)
  rcases lt_or_gt_of_ne hcurv_ne with hneg | hpos
  · obtain ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2, hd2_neg, _, htriv, htwo⟩ :=
      reduced_pitchfork_x_subcritical G dpm d0 hc10 hlam' hneg
    rw [← hκc_eq] at hκC0 htriv htwo
    rw [← hlam_eq] at hd2
    refine ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2, ne_of_lt hd2_neg,
      Or.inr ⟨hd2_neg, fun κ hκ ↦ ?_, fun κ hκ ↦ ?_⟩⟩
    · ext x
      simp only [Set.mem_ofPred_eq, hv_eq, mem_singleton_iff]
      have hs := Set.ext_iff.mp (htriv κ hκ) (x, 0)
      simpa using hs
    · obtain ⟨x₀, hx₀, hpair⟩ := htwo κ hκ
      refine ⟨x₀, hx₀, ?_, ?_, ?_⟩
      · ext x
        simp only [Set.mem_ofPred_eq, hv_eq, mem_insert_iff, mem_singleton_iff]
        have hs := Set.ext_iff.mp hpair (x, 0)
        simpa using hs
      · intro h0
        exact ne_of_gt hx₀.1 ((smul_trivalent_eq_zero_iff heig.1 x₀).mp (Prod.ext_iff.mp h0).1)
      · intro h0
        exact neg_ne_zero.mpr (ne_of_gt hx₀.1)
          ((smul_trivalent_eq_zero_iff heig.1 (-x₀)).mp (Prod.ext_iff.mp h0).1)
  · obtain ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2, hd2_pos, _, htriv, htwo⟩ :=
      reduced_pitchfork_x_supercritical G dpm d0 hc10 hlam' hpos
    rw [← hκc_eq] at hκC0 htriv htwo
    rw [← hlam_eq] at hd2
    refine ⟨ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2, ne_of_gt hd2_pos,
      Or.inl ⟨hd2_pos, fun κ hκ ↦ ?_, fun κ hκ ↦ ?_⟩⟩
    · ext x
      simp only [Set.mem_ofPred_eq, hv_eq, mem_singleton_iff]
      have hs := Set.ext_iff.mp (htriv κ hκ) (x, 0)
      simpa using hs
    · obtain ⟨x₀, hx₀, hpair⟩ := htwo κ hκ
      refine ⟨x₀, hx₀, ?_, ?_, ?_⟩
      · ext x
        simp only [Set.mem_ofPred_eq, hv_eq, mem_insert_iff, mem_singleton_iff]
        have hs := Set.ext_iff.mp hpair (x, 0)
        simpa using hs
      · intro h0
        exact ne_of_gt hx₀.1 ((smul_trivalent_eq_zero_iff heig.1 x₀).mp (Prod.ext_iff.mp h0).1)
      · intro h0
        exact neg_ne_zero.mpr (ne_of_gt hx₀.1)
          ((smul_trivalent_eq_zero_iff heig.1 (-x₀)).mp (Prod.ext_iff.mp h0).1)

end PitchforkBifurcations

/-! ### Sign-erratum counterexample, two-node $K_2$ witness, and double-cusp ($X_9$) unfolding -/

section CounterexamplesAndWitnesses

/-- Concrete counterexample distinguishing the critical sign and mixed-derivative sign on
`doubleWellInteraction` ($c_{10} = -1, c_{20} = 1$) with $d_\pm = 1, d_0 = 0$ ($\lambda = 2$):
1. At $+1 / (2 c_{10} \lambda) = -1/4$, the spatial derivative at $0$ is $-2 \ne 0$ (hyperbolic,
   not critical), whereas at `critKappa doubleWellInteraction.c10 2 = 1/4` it vanishes.
2. At $\kappa = 1/4$, the mixed derivative $\partial_\kappa \partial_x g(0, 0, 1/4)$ equals
   $4 = -2 \lambda c_{10} \ne +2 \lambda c_{10} = -4$. -/
theorem pitchfork_positive_sign_not_critical :
    1 / (2 * doubleWellInteraction.c10 * 2) = (-1 / 4 : ℝ) ∧
    critKappa doubleWellInteraction.c10 2 = (1 / 4 : ℝ) ∧
    deriv (fun x ↦ reducedGSlice doubleWellInteraction 1 0 (-1 / 4, x)) 0 = -2 ∧
    deriv (fun x ↦ reducedGSlice doubleWellInteraction 1 0 (-1 / 4, x)) 0 ≠ 0 ∧
    deriv (fun x ↦ reducedGSlice doubleWellInteraction 1 0 (1 / 4, x)) 0 = 0 ∧
    deriv (fun κ ↦ deriv (fun x ↦ reducedGSlice doubleWellInteraction 1 0 (κ, x)) 0) (1 / 4) = 4 ∧
    deriv (fun κ ↦ deriv (fun x ↦ reducedGSlice doubleWellInteraction 1 0 (κ, x)) 0) (1 / 4) ≠
      2 * (2 : ℝ) * doubleWellInteraction.c10 := by
  have hc10 := doubleWellInteraction_c10
  have hd_bad : deriv (fun x ↦ reducedGSlice doubleWellInteraction 1 0 (-1 / 4, x)) 0 = -2 := by
    rw [deriv_reducedGSlice_snd_zero, hc10]
    norm_num
  have hjets := reducedGSlice_pitchfork_jets doubleWellInteraction 1 0
    (by rw [hc10]; norm_num) (by norm_num)
  have hκc : critKappa doubleWellInteraction.c10 (2 * ((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) = 1 / 4 := by
    rw [critKappa_def, hc10]; norm_num
  have hd_crit : deriv (fun x ↦ reducedGSlice doubleWellInteraction 1 0 (1 / 4, x)) 0 = 0 := by
    have h := hjets.2.1
    rwa [hκc] at h
  have hmix : deriv (fun κ ↦ deriv (fun x ↦ reducedGSlice doubleWellInteraction 1 0 (κ, x)) 0)
      (1 / 4) = 4 := by
    have h := hjets.2.2.2.1
    rw [hκc, hc10] at h
    norm_num at h
    exact h
  refine ⟨by rw [hc10]; norm_num, by rw [critKappa_def, hc10]; norm_num, hd_bad,
    by rw [hd_bad]; norm_num, hd_crit, hmix, ?_⟩
  rw [hmix, hc10]
  norm_num

/-- Complete two-node graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) supercritical pitchfork bifurcation
witness: for `v = ![1, -1]` ($\lambda = 2, d_\pm = 1, d_0 = 0$) and `doubleWellInteraction`, the
full 2-pendulum system undergoes a supercritical pitchfork bifurcation in the anti-synchrony
subspace at `critKappa doubleWellInteraction.c10 2 = 1/4` with curvature $47/12 > 0$, spawning
symmetric nontrivial equilibria $(\pm x_0 \cdot ![1, -1], 0)$ for $\kappa > 1/4$. -/
theorem doubleWell_K2_pitchfork_witness :
    let Γ : SimpleGraph (Fin 2) := ⊤
    let v : Fin 2 → ℝ := ![1, -1]
    IsBivalentEigenvector Γ v 2 ∧
    critKappa doubleWellInteraction.c10 2 = (1 / 4 : ℝ) ∧
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ η₀ ∈ Ioo 0 η, ∃ κCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) κCurve (Ioo (-ε) ε) ∧
      κCurve 0 = 1 / 4 ∧ deriv κCurve 0 = 0 ∧ deriv (deriv κCurve) 0 = 47 / 12 ∧
      (∀ κ ∈ Ioc (1 / 4 - η) (1 / 4),
        {x ∈ Ioo (-ε) ε | vectorField Γ doubleWellInteraction κ (x • v, 0) = 0} = {0}) ∧
      (∀ κ ∈ Ioo (1 / 4) (1 / 4 + η₀), ∃ x₀ ∈ Ioo 0 ε,
        {x ∈ Ioo (-ε) ε | vectorField Γ doubleWellInteraction κ (x • v, 0) = 0} =
          {0, -x₀, x₀} ∧
        (x₀ • v, (0 : Fin 2 → ℝ)) ≠ (0, 0) ∧ ((-x₀) • v, (0 : Fin 2 → ℝ)) ≠ (0, 0)) := by
  intro Γ v
  have hbiv_vec : IsBivalentVec v :=
    ⟨fun i ↦ by fin_cases i <;> simp [v], ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have heig_vec : Γ.lapMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
    ext i
    fin_cases i
    · simp [Γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.ofNat_apply, v]
    · simp [Γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.ofNat_apply, v]
      norm_num
  have hbiv : IsBivalentEigenvector Γ v 2 := ⟨hbiv_vec, heig_vec⟩
  have htriv : IsTrivalentEigenvector Γ v 2 := hbiv.isTrivalentEigenvector
  have hbal : IsOddBalanced Γ (trivalentPartition v htriv.1) := hbiv.isOddBalanced
  have hdpm : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v htriv.1) (-1) i = 1 := by
    intro i hi
    have hi0 : i = 0 := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rfl
      · rw [Fin.eq_zero j] at hi
        norm_num [v] at hi
    subst hi0
    rw [partDegree_eq_sum_adj, Fin.sum_univ_two]
    have hc1 : (trivalentPartition v htriv.1).cls 1 = -1 :=
      trivalentPartition_cls_of_eq_neg_one htriv.1 rfl
    simp [Γ, hc1]
  have hd0 : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v htriv.1) 0 i = 0 := by
    intro i hi
    apply partDegree_eq_zero_of_not_mem_range
    rintro ⟨j, hj⟩
    have hvj : v j = 0 := (trivalentPartition_cls_eq_zero_iff htriv.1 j).mp hj
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · norm_num [v] at hvj
    · rw [Fin.eq_zero k] at hvj
      norm_num [v] at hvj
  have hc10 := doubleWellInteraction_c10
  have hc20 := doubleWellInteraction_c20
  have hκc : critKappa doubleWellInteraction.c10 2 = (1 / 4 : ℝ) := by
    rw [critKappa_def, hc10]; norm_num
  obtain ⟨-, ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2, -, hcases⟩ :=
    network_trivalent_pitchfork_x doubleWellInteraction htriv hbal hdpm hd0 (by norm_num)
      (by rw [hc10]; norm_num) (by rw [hc10, hc20]; norm_num)
  rw [hκc] at hκC0 hcases
  have hd2_val : deriv (deriv κCurve) 0 = 47 / 12 := by
    rw [hd2, hc10, hc20]; norm_num
  refine ⟨hbiv, hκc, ε, hε, η, hη, η₀, hη₀, κCurve, hκC, hκC0, hd1, hd2_val, ?_⟩
  rcases hcases with ⟨_, htriv_branch, htwo_branch⟩ | ⟨hlt, _, _⟩
  · exact ⟨htriv_branch, htwo_branch⟩
  · linarith [hd2_val, hlt]

/-- Double-cusp ($X_9$) unfolding polynomial:
$F(x, y) = x^4 + y^4 + a x^2 y^2 + \alpha x^2 + \beta y^2$. -/
def doubleCuspUnfolding (a α β x y : ℝ) : ℝ :=
  x ^ 4 + y ^ 4 + a * x ^ 2 * y ^ 2 + α * x ^ 2 + β * y ^ 2

/-- Defining equation for `doubleCuspUnfolding`. -/
theorem doubleCuspUnfolding_def (a α β x y : ℝ) :
    doubleCuspUnfolding a α β x y =
      x ^ 4 + y ^ 4 + a * x ^ 2 * y ^ 2 + α * x ^ 2 + β * y ^ 2 := rfl

/-- Pre-bifurcation zero level-set theorem for `doubleCuspUnfolding`: whenever $a > -2$,
$\alpha > 0$, and $\beta > 0$, the origin $(0, 0)$ is the unique point on the zero level-set
$F(x, y) = 0$. -/
theorem doubleCuspUnfolding_zero_levelSet_eq_singleton {a α β : ℝ}
    (ha : -2 < a) (hα : 0 < α) (hβ : 0 < β) :
    {p : ℝ × ℝ | doubleCuspUnfolding a α β p.1 p.2 = 0} = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq, doubleCuspUnfolding]
  constructor
  · intro h
    have hquartic : 0 ≤ x ^ 4 + y ^ 4 + a * x ^ 2 * y ^ 2 := by
      have hsq : 0 ≤ (x ^ 2 - y ^ 2) ^ 2 := sq_nonneg (x ^ 2 - y ^ 2)
      have hprod : 0 ≤ (a + 2) * (x ^ 2 * y ^ 2) :=
        mul_nonneg (by linarith) (mul_nonneg (sq_nonneg x) (sq_nonneg y))
      linarith
    have hx2 : x ^ 2 = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hy2 : y ^ 2 = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨sq_eq_zero_iff.mp hx2, sq_eq_zero_iff.mp hy2⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Post-bifurcation zero level-set witness: when $\alpha < 0$ (specifically $a = 1, \alpha = -1$,
and either $\beta = 1$ or $\beta = -1$), the zero level-set of `doubleCuspUnfolding` contains
nontrivial points $(1, 0) \ne (0, 0)$ and $(-1, 0) \ne (0, 0)$. -/
theorem doubleCuspUnfolding_nontrivial_zero_of_neg_alpha :
    ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) ∧
    doubleCuspUnfolding 1 (-1) 1 1 0 = 0 ∧
    doubleCuspUnfolding 1 (-1) 1 (-1) 0 = 0 ∧
    doubleCuspUnfolding 1 (-1) (-1) 1 0 = 0 ∧
    doubleCuspUnfolding 1 (-1) (-1) (-1) 0 = 0 := by
  refine ⟨fun h ↦ by norm_num [Prod.ext_iff] at h, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [doubleCuspUnfolding]

end CounterexamplesAndWitnesses

end Papers.arxiv_2408_02352

end
