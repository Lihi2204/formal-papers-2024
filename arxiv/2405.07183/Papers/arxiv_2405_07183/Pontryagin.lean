module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: CH Ramanjaneyulu, Dinesh Nayak, D K K
   Vamsi, "A Study of Quantitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction", arXiv:2405.07183 (v1), https://arxiv.org/abs/2405.07183v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07183.Costate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Control Gradients, Pontryagin Minimum Principle, and Source Discrepancy Verification

Building on the Hamiltonians and repaired co-state equations in `Costate.lean`, this module
formalizes the control-gradient partial derivatives, Newton-gradient control updates, explicit
box-clamped Hamiltonian minimizers, the Pontryagin Minimum Principle in the smooth sub-threshold
zero-delay regime, and concrete clinical-parameter discrepancy theorems verifying the typographical
corrections to Sections 4.1 and 5.1 of `arXiv:2405.07183v1`.

## Main declarations

* `Papers.arxiv_2405_07183.singleControlGradient`,
  `Papers.arxiv_2405_07183.delayControlGradient`,
  `Papers.arxiv_2405_07183.hasDerivAt_singleDosageHamiltonian_control`,
  `Papers.arxiv_2405_07183.hasDerivAt_delayDosageHamiltonian_delayedControl`,
  `Papers.arxiv_2405_07183.hasDerivAt_delayDosageHamiltonian_instantControl`:
  repaired control gradients and exact partial-derivative identities for single-dosage and
  two-dosage delay Hamiltonians.
* `Papers.arxiv_2405_07183.newtonGradientControlStep`,
  `Papers.arxiv_2405_07183.singleDosageHamiltonian_newtonGradientControlStep_lt`,
  `Papers.arxiv_2405_07183.clampedOptimalSingleControl`,
  `Papers.arxiv_2405_07183.singleDosageHamiltonian_clamped_le_and_unique`:
  steepest-descent / Newton-gradient control update, strict Hamiltonian descent, and unique global
  box-clamped Hamiltonian minimizer.
* `Papers.arxiv_2405_07183.subthresholdZeroDelayDrift`,
  `Papers.arxiv_2405_07183.singleCompartmentInputCLM`,
  `Papers.arxiv_2405_07183.pontryagin_singleDosage_zeroDelay_subthreshold`:
  Pontryagin Minimum Principle in the sub-threshold zero-delay regime via
  `ODE.pontryagin_controlAffine_freeEndpoint`.
* `Papers.arxiv_2405_07183.printed_sec4_g2_ne_control_deriv`,
  `Papers.arxiv_2405_07183.printed_sec4_costate4_ne_neg_state_deriv`,
  `Papers.arxiv_2405_07183.printed_sec5_costate4_ne_neg_state_deriv`,
  `Papers.arxiv_2405_07183.printed_costate6_ne_neg_state_deriv`,
  `Papers.arxiv_2405_07183.printed_costate1_ne_instantaneous_neg_state_deriv`:
  concrete clinical-parameter discrepancy witnesses for Sections 4.1 and 5.1.

## Source correspondence

Read against `main.tex` (`arXiv:2405.07183v1`):

* Section 4.1 (`main.tex:452-468`, Eqs. `\label{updatecontrol1}`):
  `singleControlGradient`, `hasDerivAt_singleDosageHamiltonian_control`,
  `newtonGradientControlStep`, `singleDosageHamiltonian_newtonGradientControlStep_lt`,
  `clampedOptimalSingleControl`, `singleDosageHamiltonian_clamped_le_and_unique`,
  `pontryagin_singleDosage_zeroDelay_subthreshold`.
* Section 5.1 (`main.tex:1386-1404`, Eqs. `\label{updatecontrol3}`):
  `delayControlGradient`, `hasDerivAt_delayDosageHamiltonian_delayedControl`,
  `hasDerivAt_delayDosageHamiltonian_instantControl`.

## Formalization Notes

See `README.md#formalization-notes` for minor typographical discrepancies in the printed
co-state and control-gradient displays (`main.tex:435, 440, 443, 466, 1369, 1374, 1377`), verified
by the discrepancy theorems in Section 3 below.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2405_07183

/-! ### 1. Control Gradients, Gradient-Step Descent, and Clamped Minimizers -/

private lemma hasDerivAt_quad_linear {f : ℝ → ℝ} {a b c d s₀ : ℝ}
    (heq : ∀ s, f s = a * s ^ 2 + b * s + c) (hd_eq : d = 2 * a * s₀ + b) :
    HasDerivAt f d s₀ := by
  have hd_id : HasDerivAt (fun s : ℝ ↦ s) 1 s₀ :=
    (hasDerivAt_id s₀).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * s₀ + s₀ * 1) s₀ :=
    (hd_id.mul hd_id).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq s)
  have hd := (((hd_sq.const_mul a).add (hd_id.const_mul b)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).add_const c
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv (by rw [hd_eq]; ring)

private lemma singleDosageHamiltonian_decomp (K : LepraReactionKinetics)
    (P Q R c1Delayed : ℝ) (x p : CompartmentVec) (w : SingleControlVec) :
    singleDosageHamiltonian K P Q R c1Delayed x p w =
      P * w.ofLp 0 ^ 2 + Q * w.ofLp 1 ^ 2 + R * w.ofLp 2 ^ 2 +
      (p.ofLp 0 / K.vPlasma) * (w.ofLp 0 + w.ofLp 1 + w.ofLp 2) +
      singleDosageHamiltonian K P Q R c1Delayed x p 0 := by
  rw [singleDosageHamiltonian_eq, singleDosageHamiltonian_eq,
    Fin.sum_univ_succ (n := 10), Fin.sum_univ_succ (n := 10)]
  simp only [singleDosageLagrangian_def, singleDosageRHS_def, coreCompartmentRHS_def,
    mkCompartmentVec_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hz (i : Fin 3) : (0 : SingleControlVec).ofLp i = 0 := rfl
  rw [hz 0, hz 1, hz 2]
  ring

/-- Repaired control gradient vector
$g(D) = (2 P D_1 + \lambda_1 / V_1,\, 2 Q D_2 + \lambda_1 / V_1,\, 2 R D_3 + \lambda_1 / V_1)$
of `singleDosageHamiltonian` (`main.tex:465-467` repaired). -/
noncomputable def singleControlGradient (K : LepraReactionKinetics) (P Q R : ℝ)
    (p : CompartmentVec) (u : SingleControlVec) : SingleControlVec :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![
    2 * P * u.ofLp 0 + p.ofLp 0 / K.vPlasma,
    2 * Q * u.ofLp 1 + p.ofLp 0 / K.vPlasma,
    2 * R * u.ofLp 2 + p.ofLp 0 / K.vPlasma
  ]

/-- **Control Partial-Derivative Identity (Single-Dosage):** for every drug index
$i \in \mathrm{Fin}\,3$,
$\frac{\partial \mathcal{H}}{\partial D_i} = (\text{singleControlGradient})_i$. -/
theorem hasDerivAt_singleDosageHamiltonian_control (K : LepraReactionKinetics)
    (P Q R c1Delayed : ℝ) (x p : CompartmentVec) (u : SingleControlVec) (i : Fin 3) :
    HasDerivAt (fun s ↦ singleDosageHamiltonian K P Q R c1Delayed x p (updCoord u i s))
      ((singleControlGradient K P Q R p u).ofLp i) (u.ofLp i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · exact hasDerivAt_quad_linear (a := P) (b := p.ofLp 0 / K.vPlasma)
      (c := Q * u.ofLp 1 ^ 2 + R * u.ofLp 2 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (u.ofLp 1 + u.ofLp 2) +
        singleDosageHamiltonian K P Q R c1Delayed x p 0)
      (fun s ↦ by rw [singleDosageHamiltonian_decomp]; simp [updCoord_ofLp]; ring) rfl
  · exact hasDerivAt_quad_linear (a := Q) (b := p.ofLp 0 / K.vPlasma)
      (c := P * u.ofLp 0 ^ 2 + R * u.ofLp 2 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (u.ofLp 0 + u.ofLp 2) +
        singleDosageHamiltonian K P Q R c1Delayed x p 0)
      (fun s ↦ by rw [singleDosageHamiltonian_decomp]; simp [updCoord_ofLp]; ring) rfl
  · exact hasDerivAt_quad_linear (a := R) (b := p.ofLp 0 / K.vPlasma)
      (c := P * u.ofLp 0 ^ 2 + Q * u.ofLp 1 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (u.ofLp 0 + u.ofLp 1) +
        singleDosageHamiltonian K P Q R c1Delayed x p 0)
      (fun s ↦ by rw [singleDosageHamiltonian_decomp]; simp [updCoord_ofLp]; ring) rfl

/-- Six-component control gradient vector $(g_{11}, g_{21}, g_{31}, g_{12}, g_{22}, g_{32})$ of
`delayDosageHamiltonian` (`main.tex:1398-1403`). -/
noncomputable def delayControlGradient (K : LepraReactionKinetics) (P Q R : ℝ)
    (p : CompartmentVec) (uDelayed uNow : DelayControlVec) : DelayControlVec :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![
    2 * P * uDelayed.ofLp 0 + p.ofLp 0 / K.vPlasma,
    2 * Q * uDelayed.ofLp 1 + p.ofLp 0 / K.vPlasma,
    2 * R * uDelayed.ofLp 2 + p.ofLp 0 / K.vPlasma,
    2 * P * uNow.ofLp 3 + p.ofLp 0 / K.vPlasma,
    2 * Q * uNow.ofLp 4 + p.ofLp 0 / K.vPlasma,
    2 * R * uNow.ofLp 5 + p.ofLp 0 / K.vPlasma
  ]

/-- Exact partial derivatives $\partial \mathcal{H}/\partial D_{11},
\partial \mathcal{H}/\partial D_{21}, \partial \mathcal{H}/\partial D_{31}$
(`main.tex:1398, 1400, 1402`). -/
theorem hasDerivAt_delayDosageHamiltonian_delayedControl (K : LepraReactionKinetics)
    (P Q R c1DelBoth c1DelTox : ℝ) (x p : CompartmentVec)
    (uDelayed uNow : DelayControlVec) (i : Fin 3) :
    let j : Fin 6 := ⟨i.val, by omega⟩
    HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p (updCoord uDelayed j s) uNow)
      ((delayControlGradient K P Q R p uDelayed uNow).ofLp j) (uDelayed.ofLp j) := by
  intro j
  have hsum_d (w : DelayControlVec) :
      delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p w uNow =
        P * w.ofLp 0 ^ 2 + Q * w.ofLp 1 ^ 2 + R * w.ofLp 2 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (w.ofLp 0 + w.ofLp 1 + w.ofLp 2) +
        delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p 0 uNow := by
    rw [delayDosageHamiltonian_eq, delayDosageHamiltonian_eq,
      Fin.sum_univ_succ (n := 10), Fin.sum_univ_succ (n := 10)]
    simp only [delayDosageLagrangian_def, delayDosageRHS_def, coreCompartmentRHS_def,
      mkCompartmentVec_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hz (m : Fin 6) : (0 : DelayControlVec).ofLp m = 0 := rfl
    rw [hz 0, hz 1, hz 2]
    ring
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · change HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p (updCoord uDelayed 0 s) uNow)
      ((delayControlGradient K P Q R p uDelayed uNow).ofLp 0) (uDelayed.ofLp 0)
    exact hasDerivAt_quad_linear (a := P) (b := p.ofLp 0 / K.vPlasma)
      (c := Q * uDelayed.ofLp 1 ^ 2 + R * uDelayed.ofLp 2 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (uDelayed.ofLp 1 + uDelayed.ofLp 2) +
        delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p 0 uNow)
      (fun s ↦ by rw [hsum_d]; simp [updCoord_ofLp]; ring) rfl
  · change HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p (updCoord uDelayed 1 s) uNow)
      ((delayControlGradient K P Q R p uDelayed uNow).ofLp 1) (uDelayed.ofLp 1)
    exact hasDerivAt_quad_linear (a := Q) (b := p.ofLp 0 / K.vPlasma)
      (c := P * uDelayed.ofLp 0 ^ 2 + R * uDelayed.ofLp 2 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (uDelayed.ofLp 0 + uDelayed.ofLp 2) +
        delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p 0 uNow)
      (fun s ↦ by rw [hsum_d]; simp [updCoord_ofLp]; ring) rfl
  · change HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p (updCoord uDelayed 2 s) uNow)
      ((delayControlGradient K P Q R p uDelayed uNow).ofLp 2) (uDelayed.ofLp 2)
    exact hasDerivAt_quad_linear (a := R) (b := p.ofLp 0 / K.vPlasma)
      (c := P * uDelayed.ofLp 0 ^ 2 + Q * uDelayed.ofLp 1 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (uDelayed.ofLp 0 + uDelayed.ofLp 1) +
        delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p 0 uNow)
      (fun s ↦ by rw [hsum_d]; simp [updCoord_ofLp]; ring) rfl

/-- Exact partial derivatives $\partial \mathcal{H}/\partial D_{12},
\partial \mathcal{H}/\partial D_{22}, \partial \mathcal{H}/\partial D_{32}$
(`main.tex:1399, 1401, 1403`). -/
theorem hasDerivAt_delayDosageHamiltonian_instantControl (K : LepraReactionKinetics)
    (P Q R c1DelBoth c1DelTox : ℝ) (x p : CompartmentVec)
    (uDelayed uNow : DelayControlVec) (i : Fin 3) :
    let j : Fin 6 := ⟨i.val + 3, by omega⟩
    HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed (updCoord uNow j s))
      ((delayControlGradient K P Q R p uDelayed uNow).ofLp j) (uNow.ofLp j) := by
  intro j
  have hsum_n (w : DelayControlVec) :
      delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed w =
        P * w.ofLp 3 ^ 2 + Q * w.ofLp 4 ^ 2 + R * w.ofLp 5 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (w.ofLp 3 + w.ofLp 4 + w.ofLp 5) +
        delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed 0 := by
    rw [delayDosageHamiltonian_eq, delayDosageHamiltonian_eq,
      Fin.sum_univ_succ (n := 10), Fin.sum_univ_succ (n := 10)]
    simp only [delayDosageLagrangian_def, delayDosageRHS_def, coreCompartmentRHS_def,
      mkCompartmentVec_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hz (m : Fin 6) : (0 : DelayControlVec).ofLp m = 0 := rfl
    rw [hz 3, hz 4, hz 5]
    ring
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · change HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed (updCoord uNow 3 s))
      ((delayControlGradient K P Q R p uDelayed uNow).ofLp 3) (uNow.ofLp 3)
    exact hasDerivAt_quad_linear (a := P) (b := p.ofLp 0 / K.vPlasma)
      (c := Q * uNow.ofLp 4 ^ 2 + R * uNow.ofLp 5 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (uNow.ofLp 4 + uNow.ofLp 5) +
        delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed 0)
      (fun s ↦ by rw [hsum_n]; simp [updCoord_ofLp]; ring) rfl
  · change HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed (updCoord uNow 4 s))
      ((delayControlGradient K P Q R p uDelayed uNow).ofLp 4) (uNow.ofLp 4)
    exact hasDerivAt_quad_linear (a := Q) (b := p.ofLp 0 / K.vPlasma)
      (c := P * uNow.ofLp 3 ^ 2 + R * uNow.ofLp 5 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (uNow.ofLp 3 + uNow.ofLp 5) +
        delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed 0)
      (fun s ↦ by rw [hsum_n]; simp [updCoord_ofLp]; ring) rfl
  · change HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed (updCoord uNow 5 s))
      ((delayControlGradient K P Q R p uDelayed uNow).ofLp 5) (uNow.ofLp 5)
    exact hasDerivAt_quad_linear (a := R) (b := p.ofLp 0 / K.vPlasma)
      (c := P * uNow.ofLp 3 ^ 2 + Q * uNow.ofLp 4 ^ 2 +
        (p.ofLp 0 / K.vPlasma) * (uNow.ofLp 3 + uNow.ofLp 4) +
        delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed 0)
      (fun s ↦ by rw [hsum_n]; simp [updCoord_ofLp]; ring) rfl

/-- Steepest-descent / Newton-gradient control update $u^{(k+1)} = u^{(k)} - \theta_k g(u^{(k)})$
(`main.tex:461, 1394`). -/
def newtonGradientControlStep {n : ℕ} (θ : ℝ) (u grad : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  u - θ • grad

/-- Taking a step $\theta > 0$ satisfying $\theta \max(P, Q, R) < 1$ along
`-singleControlGradient` strictly decreases `singleDosageHamiltonian` whenever
`singleControlGradient ≠ 0`. -/
theorem singleDosageHamiltonian_newtonGradientControlStep_lt (K : LepraReactionKinetics)
    {P Q R θ : ℝ} (hθ0 : 0 < θ) (hθ_ub : θ * max (max P Q) R < 1)
    (c1Delayed : ℝ) (x p : CompartmentVec) (u : SingleControlVec)
    (hgrad : singleControlGradient K P Q R p u ≠ 0) :
    let g := singleControlGradient K P Q R p u
    singleDosageHamiltonian K P Q R c1Delayed x p (newtonGradientControlStep θ u g) <
      singleDosageHamiltonian K P Q R c1Delayed x p u := by
  intro g
  have hn (i : Fin 3) : (newtonGradientControlStep θ u g).ofLp i = u.ofLp i - θ * g.ofLp i := rfl
  have hg0 : g.ofLp 0 = 2 * P * u.ofLp 0 + p.ofLp 0 / K.vPlasma := rfl
  have hg1 : g.ofLp 1 = 2 * Q * u.ofLp 1 + p.ofLp 0 / K.vPlasma := rfl
  have hg2 : g.ofLp 2 = 2 * R * u.ofLp 2 + p.ofLp 0 / K.vPlasma := rfl
  have hdiff_H :
      singleDosageHamiltonian K P Q R c1Delayed x p (newtonGradientControlStep θ u g) -
        singleDosageHamiltonian K P Q R c1Delayed x p u =
      -θ * ((1 - θ * P) * g.ofLp 0 ^ 2 + (1 - θ * Q) * g.ofLp 1 ^ 2 +
        (1 - θ * R) * g.ofLp 2 ^ 2) := by
    rw [singleDosageHamiltonian_decomp K P Q R c1Delayed x p (newtonGradientControlStep θ u g),
      singleDosageHamiltonian_decomp K P Q R c1Delayed x p u,
      hn 0, hn 1, hn 2, hg0, hg1, hg2]
    ring
  have hsq_pos : 0 < g.ofLp 0 ^ 2 + g.ofLp 1 ^ 2 + g.ofLp 2 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : g.ofLp 0 = 0 := by
      nlinarith [sq_nonneg (g.ofLp 0), sq_nonneg (g.ofLp 1), sq_nonneg (g.ofLp 2)]
    have h1 : g.ofLp 1 = 0 := by
      nlinarith [sq_nonneg (g.ofLp 0), sq_nonneg (g.ofLp 1), sq_nonneg (g.ofLp 2)]
    have h2 : g.ofLp 2 = 0 := by
      nlinarith [sq_nonneg (g.ofLp 0), sq_nonneg (g.ofLp 1), sq_nonneg (g.ofLp 2)]
    apply hgrad
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  set c_min : ℝ := 1 - θ * max (max P Q) R
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; linarith
  have hcP : c_min ≤ 1 - θ * P := by
    dsimp [c_min]
    linarith [mul_le_mul_of_nonneg_left ((le_max_left P Q).trans (le_max_left (max P Q) R)) hθ0.le]
  have hcQ : c_min ≤ 1 - θ * Q := by
    dsimp [c_min]
    linarith [mul_le_mul_of_nonneg_left
      ((le_max_right P Q).trans (le_max_left (max P Q) R)) hθ0.le]
  have hcR : c_min ≤ 1 - θ * R := by
    dsimp [c_min]
    linarith [mul_le_mul_of_nonneg_left (le_max_right (max P Q) R) hθ0.le]
  have hsum_pos : 0 < (1 - θ * P) * g.ofLp 0 ^ 2 + (1 - θ * Q) * g.ofLp 1 ^ 2 +
      (1 - θ * R) * g.ofLp 2 ^ 2 := by
    have m0 := mul_le_mul_of_nonneg_right hcP (sq_nonneg (g.ofLp 0))
    have m1 := mul_le_mul_of_nonneg_right hcQ (sq_nonneg (g.ofLp 1))
    have m2 := mul_le_mul_of_nonneg_right hcR (sq_nonneg (g.ofLp 2))
    nlinarith
  linarith [mul_pos hθ0 hsum_pos]

private lemma quad_clamped_le_and_unique {a b M w : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hw : w ∈ Icc 0 M) :
    let w_opt := min (max (-b / (2 * a)) 0) M
    w_opt ∈ Icc 0 M ∧
    a * w_opt ^ 2 + b * w_opt ≤ a * w ^ 2 + b * w ∧
    (a * w ^ 2 + b * w ≤ a * w_opt ^ 2 + b * w_opt → w = w_opt) := by
  intro w_opt
  have hw_opt_mem : w_opt ∈ Icc 0 M := ⟨le_min (le_max_right _ _) hM, min_le_right _ _⟩
  set w_unc : ℝ := -b / (2 * a)
  have hb_eq : b = -2 * a * w_unc := by dsimp [w_unc]; field_simp [ha.ne']
  have hdiff (y z : ℝ) :
      (a * y ^ 2 + b * y) - (a * z ^ 2 + b * z) =
        a * (y - z) ^ 2 + 2 * a * (z - w_unc) * (y - z) := by
    rw [hb_eq]; ring
  have hge_prod : 0 ≤ (w_opt - w_unc) * (w - w_opt) := by
    rcases le_or_gt w_unc 0 with hle0 | hgt0
    · have ho : w_opt = 0 := by
        dsimp [w_opt]; rw [max_eq_right hle0, min_eq_left hM]
      rw [ho]; nlinarith [hw.1]
    · rcases le_or_gt w_unc M with hleM | hgtM
      · have ho : w_opt = w_unc := by
          dsimp [w_opt]; rw [max_eq_left hgt0.le, min_eq_left hleM]
        rw [ho]; ring_nf; exact le_rfl
      · have ho : w_opt = M := by
          dsimp [w_opt]; rw [max_eq_left hgt0.le, min_eq_right hgtM.le]
        rw [ho]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hw.2])
  have hsq_nn : 0 ≤ a * (w - w_opt) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have hlin_nn : 0 ≤ 2 * a * (w_opt - w_unc) * (w - w_opt) := by
    have h2a : 0 ≤ 2 * a := by positivity
    nlinarith
  have hmain := hdiff w w_opt
  refine ⟨hw_opt_mem, by linarith, fun hle ↦ ?_⟩
  have hsq0 : (w - w_opt) ^ 2 ≤ 0 := by nlinarith
  have h0 : w - w_opt = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  linarith

/-- Explicit box-clamped Hamiltonian-minimizing single-dosage MDT control vector
$D_i^* = \min(\max(-\lambda_1 / (2 W_i V_1), 0), D_{i,\max})$ for $W = (P, Q, R) > 0$. -/
noncomputable def clampedOptimalSingleControl (K : LepraReactionKinetics) (P Q R : ℝ)
    (dMax : Fin 3 → ℝ) (p : CompartmentVec) : SingleControlVec :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![
    min (max (-(p.ofLp 0 / K.vPlasma) / (2 * P)) 0) (dMax 0),
    min (max (-(p.ofLp 0 / K.vPlasma) / (2 * Q)) 0) (dMax 1),
    min (max (-(p.ofLp 0 / K.vPlasma) / (2 * R)) 0) (dMax 2)
  ]

/-- When $P, Q, R > 0$ and $D_{i,\max} \ge 0$, `clampedOptimalSingleControl` lies in
`singleControlBox dMax` and is the **unique** global minimizer of `singleDosageHamiltonian` over
`singleControlBox dMax`. -/
theorem singleDosageHamiltonian_clamped_le_and_unique (K : LepraReactionKinetics)
    {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    {dMax : Fin 3 → ℝ} (hdMax : ∀ i : Fin 3, 0 ≤ dMax i)
    (c1Delayed : ℝ) (x p : CompartmentVec) :
    let u_opt := clampedOptimalSingleControl K P Q R dMax p
    u_opt ∈ singleControlBox dMax ∧
    (∀ w ∈ singleControlBox dMax,
      singleDosageHamiltonian K P Q R c1Delayed x p u_opt ≤
        singleDosageHamiltonian K P Q R c1Delayed x p w) ∧
    (∀ w ∈ singleControlBox dMax,
      singleDosageHamiltonian K P Q R c1Delayed x p w ≤
        singleDosageHamiltonian K P Q R c1Delayed x p u_opt →
      w = u_opt) := by
  intro u_opt
  set b := p.ofLp 0 / K.vPlasma
  have hc0 : u_opt.ofLp 0 = min (max (-b / (2 * P)) 0) (dMax 0) := rfl
  have hc1 : u_opt.ofLp 1 = min (max (-b / (2 * Q)) 0) (dMax 1) := rfl
  have hc2 : u_opt.ofLp 2 = min (max (-b / (2 * R)) 0) (dMax 2) := rfl
  have hdecomp (w : SingleControlVec) :
      singleDosageHamiltonian K P Q R c1Delayed x p w =
        (P * w.ofLp 0 ^ 2 + b * w.ofLp 0) +
        (Q * w.ofLp 1 ^ 2 + b * w.ofLp 1) +
        (R * w.ofLp 2 ^ 2 + b * w.ofLp 2) +
        singleDosageHamiltonian K P Q R c1Delayed x p 0 := by
    rw [singleDosageHamiltonian_decomp]; ring
  have h0_mem := (quad_clamped_le_and_unique hP (hdMax 0) ⟨le_rfl, hdMax 0⟩ (b := b)).1
  have h1_mem := (quad_clamped_le_and_unique hQ (hdMax 1) ⟨le_rfl, hdMax 1⟩ (b := b)).1
  have h2_mem := (quad_clamped_le_and_unique hR (hdMax 2) ⟨le_rfl, hdMax 2⟩ (b := b)).1
  have hu_mem : u_opt ∈ singleControlBox dMax := by
    rw [mem_singleControlBox_iff]
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · rw [hc0]; exact h0_mem
    · rw [hc1]; exact h1_mem
    · rw [hc2]; exact h2_mem
  refine ⟨hu_mem, fun w hw ↦ ?_, fun w hw hle ↦ ?_⟩
  · have hw_b := mem_singleControlBox_iff.mp hw
    have q0 := (quad_clamped_le_and_unique hP (hdMax 0) (hw_b 0) (b := b)).2.1
    have q1 := (quad_clamped_le_and_unique hQ (hdMax 1) (hw_b 1) (b := b)).2.1
    have q2 := (quad_clamped_le_and_unique hR (hdMax 2) (hw_b 2) (b := b)).2.1
    rw [hdecomp u_opt, hdecomp w, hc0, hc1, hc2]
    linarith
  · have hw_b := mem_singleControlBox_iff.mp hw
    rcases quad_clamped_le_and_unique hP (hdMax 0) (hw_b 0) (b := b) with ⟨-, q0_le, q0_eq⟩
    rcases quad_clamped_le_and_unique hQ (hdMax 1) (hw_b 1) (b := b) with ⟨-, q1_le, q1_eq⟩
    rcases quad_clamped_le_and_unique hR (hdMax 2) (hw_b 2) (b := b) with ⟨-, q2_le, q2_eq⟩
    rw [hdecomp u_opt, hdecomp w, hc0, hc1, hc2] at hle
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · rw [hc0]; exact q0_eq (by linarith)
    · rw [hc1]; exact q1_eq (by linarith)
    · rw [hc2]; exact q2_eq (by linarith)

/-! ### 2. Smooth-Regime Pontryagin Minimum Principle -/

/-- Smooth sub-threshold zero-delay drift field ($c_2 \le C_{\min}$, $\tau_d = 0$), which is a
globally smooth polynomial vector field on $\mathbb{R}^{11}$. -/
noncomputable def subthresholdZeroDelayDrift (K : LepraReactionKinetics)
    (x : CompartmentVec) : CompartmentVec :=
  let c1 := x.ofLp 0
  let c2 := x.ofLp 1
  let s := x.ofLp 2
  let i := x.ofLp 3
  let b := x.ofLp 4
  let ig := x.ofLp 5
  let ta := x.ofLp 6
  let i10 := x.ofLp 7
  let i12 := x.ofLp 8
  let i15 := x.ofLp 9
  let i17 := x.ofLp 10
  (-(K.k12 + K.k1) * c1) • EuclideanSpace.single 0 (1 : ℝ) +
  (K.k12 * (K.vPlasma / K.vAction) * c1 - K.k2 * c2) • EuclideanSpace.single 1 (1 : ℝ) +
  (K.omega - K.beta * s * b - K.gamma * s - K.mu1 * s - K.totalToxicity * c1 * s) •
    EuclideanSpace.single 2 (1 : ℝ) +
  (K.beta * s * b - K.delta * i - K.mu1 * i) • EuclideanSpace.single 3 (1 : ℝ) +
  (K.alpha * i - K.yClear * b - K.mu2 * b) • EuclideanSpace.single 4 (1 : ℝ) +
  (K.alphaIfn * i -
    (K.deltaTnfIfn * ta + K.deltaIl12Ifn * i12 + K.deltaIl15Ifn * i15 +
      K.deltaIl17Ifn * i17) * i - K.muIfn * (ig - K.qIfn)) • EuclideanSpace.single 5 (1 : ℝ) +
  (K.betaTnf * ig * i - K.muTnf * (ta - K.qTnf)) • EuclideanSpace.single 6 (1 : ℝ) +
  (K.alphaIl10 * i - K.deltaIfnIl10 * ig - K.muIl10 * (i10 - K.qIl10)) •
    EuclideanSpace.single 7 (1 : ℝ) +
  (K.betaIl12 * ig * i - K.muIl12 * (i12 - K.qIl12)) • EuclideanSpace.single 8 (1 : ℝ) +
  (K.betaIl15 * ig * i - K.muIl15 * (i15 - K.qIl15)) • EuclideanSpace.single 9 (1 : ℝ) +
  (K.betaIl17 * ig * i - K.muIl17 * (i17 - K.qIl17)) • EuclideanSpace.single 10 (1 : ℝ)

/-- Continuous linear 11-compartment control input operator $u \mapsto (\sum_i u_i / V_1) e_0$. -/
noncomputable def singleCompartmentInputCLM (K : LepraReactionKinetics) :
    SingleControlVec →L[ℝ] CompartmentVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ((u.ofLp 0 + u.ofLp 1 + u.ofLp 2) / K.vPlasma) •
        EuclideanSpace.single 0 (1 : ℝ)
      map_add' := fun u v ↦ by
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun c u ↦ by
        ext k
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private lemma singleCompartmentInputCLM_ofLp (K : LepraReactionKinetics)
    (u : SingleControlVec) (k : Fin 11) :
    (singleCompartmentInputCLM K u).ofLp k =
      if k = 0 then (u.ofLp 0 + u.ofLp 1 + u.ofLp 2) / K.vPlasma else 0 := by
  change (((u.ofLp 0 + u.ofLp 1 + u.ofLp 2) / K.vPlasma) •
    EuclideanSpace.single (0 : Fin 11) (1 : ℝ)).ofLp k = _
  simp [EuclideanSpace.single]

theorem singleDosageRHS_eq_subthreshold {K : LepraReactionKinetics} {x : CompartmentVec}
    (hc2 : concAction x ≤ K.cMin) (u : SingleControlVec) :
    singleDosageRHS K (concPlasma x) x u =
      subthresholdZeroDelayDrift K x + singleCompartmentInputCLM K u := by
  have heff0 : thresholdExcess (concAction x) K.cMin = 0 := by
    rw [thresholdExcess_eq_max, max_eq_right (sub_nonpos.mpr hc2)]
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [singleDosageRHS_def, ← concPlasma_def, concPlasma_coreCompartmentRHS, concPlasma_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]; ring
  · rw [singleDosageRHS_def, ← concAction_def, concAction_coreCompartmentRHS, concPlasma_def,
      concAction_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← susceptible_def, susceptible_coreCompartmentRHS, concPlasma_def,
      susceptible_def, bacteria_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← infected_def, infected_coreCompartmentRHS, heff0, susceptible_def,
      infected_def, bacteria_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← bacteria_def, bacteria_coreCompartmentRHS, heff0, infected_def,
      bacteria_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← ifnGamma_def, ifnGamma_coreCompartmentRHS, infected_def,
      ifnGamma_def, tnfAlpha_def, il12_def, il15_def, il17_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← tnfAlpha_def, tnfAlpha_coreCompartmentRHS, infected_def,
      ifnGamma_def, tnfAlpha_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← il10_def, il10_coreCompartmentRHS, infected_def, ifnGamma_def,
      il10_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← il12_def, il12_coreCompartmentRHS, infected_def, ifnGamma_def,
      il12_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← il15_def, il15_coreCompartmentRHS, infected_def, ifnGamma_def,
      il15_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]
  · rw [singleDosageRHS_def, ← il17_def, il17_coreCompartmentRHS, infected_def, ifnGamma_def,
      il17_def]
    simp [subthresholdZeroDelayDrift, singleCompartmentInputCLM_ofLp]

private lemma contDiff_subthresholdZeroDelayDrift (K : LepraReactionKinetics) :
    ContDiff ℝ 1 (subthresholdZeroDelayDrift K) := by
  have hc (k : Fin 11) : ContDiff ℝ 1 (fun x : CompartmentVec ↦ x.ofLp k) :=
    (euclidCoordCLM k).contDiff
  have sm (k : Fin 11) {f : CompartmentVec → ℝ} (hf : ContDiff ℝ 1 f) :
      ContDiff ℝ 1 (fun x ↦ f x • EuclideanSpace.single k (1 : ℝ)) :=
    hf.smul contDiff_const
  have f0 : ContDiff ℝ 1 (fun x : CompartmentVec ↦ -(K.k12 + K.k1) * x.ofLp 0) :=
    contDiff_const.mul (hc 0)
  have f1 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.k12 * (K.vPlasma / K.vAction) * x.ofLp 0 - K.k2 * x.ofLp 1) :=
    (contDiff_const.mul (hc 0)).sub (contDiff_const.mul (hc 1))
  have f2 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.omega - K.beta * x.ofLp 2 * x.ofLp 4 - K.gamma * x.ofLp 2 - K.mu1 * x.ofLp 2 -
        K.totalToxicity * x.ofLp 0 * x.ofLp 2) :=
    ((((contDiff_const.sub ((contDiff_const.mul (hc 2)).mul (hc 4))).sub
      (contDiff_const.mul (hc 2))).sub (contDiff_const.mul (hc 2))).sub
      ((contDiff_const.mul (hc 0)).mul (hc 2)))
  have f3 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.beta * x.ofLp 2 * x.ofLp 4 - K.delta * x.ofLp 3 - K.mu1 * x.ofLp 3) :=
    (((contDiff_const.mul (hc 2)).mul (hc 4)).sub (contDiff_const.mul (hc 3))).sub
      (contDiff_const.mul (hc 3))
  have f4 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.alpha * x.ofLp 3 - K.yClear * x.ofLp 4 - K.mu2 * x.ofLp 4) :=
    ((contDiff_const.mul (hc 3)).sub (contDiff_const.mul (hc 4))).sub
      (contDiff_const.mul (hc 4))
  have f5 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.alphaIfn * x.ofLp 3 -
        (K.deltaTnfIfn * x.ofLp 6 + K.deltaIl12Ifn * x.ofLp 8 + K.deltaIl15Ifn * x.ofLp 9 +
          K.deltaIl17Ifn * x.ofLp 10) * x.ofLp 3 - K.muIfn * (x.ofLp 5 - K.qIfn)) :=
    ((contDiff_const.mul (hc 3)).sub
      (((((contDiff_const.mul (hc 6)).add (contDiff_const.mul (hc 8))).add
        (contDiff_const.mul (hc 9))).add (contDiff_const.mul (hc 10))).mul (hc 3))).sub
      (contDiff_const.mul ((hc 5).sub contDiff_const))
  have f6 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.betaTnf * x.ofLp 5 * x.ofLp 3 - K.muTnf * (x.ofLp 6 - K.qTnf)) :=
    ((contDiff_const.mul (hc 5)).mul (hc 3)).sub
      (contDiff_const.mul ((hc 6).sub contDiff_const))
  have f7 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.alphaIl10 * x.ofLp 3 - K.deltaIfnIl10 * x.ofLp 5 - K.muIl10 * (x.ofLp 7 - K.qIl10)) :=
    ((contDiff_const.mul (hc 3)).sub (contDiff_const.mul (hc 5))).sub
      (contDiff_const.mul ((hc 7).sub contDiff_const))
  have f8 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.betaIl12 * x.ofLp 5 * x.ofLp 3 - K.muIl12 * (x.ofLp 8 - K.qIl12)) :=
    ((contDiff_const.mul (hc 5)).mul (hc 3)).sub
      (contDiff_const.mul ((hc 8).sub contDiff_const))
  have f9 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.betaIl15 * x.ofLp 5 * x.ofLp 3 - K.muIl15 * (x.ofLp 9 - K.qIl15)) :=
    ((contDiff_const.mul (hc 5)).mul (hc 3)).sub
      (contDiff_const.mul ((hc 9).sub contDiff_const))
  have f10 : ContDiff ℝ 1 (fun x : CompartmentVec ↦
      K.betaIl17 * x.ofLp 5 * x.ofLp 3 - K.muIl17 * (x.ofLp 10 - K.qIl17)) :=
    ((contDiff_const.mul (hc 5)).mul (hc 3)).sub
      (contDiff_const.mul ((hc 10).sub contDiff_const))
  exact ((((((((((sm 0 f0).add (sm 1 f1)).add (sm 2 f2)).add (sm 3 f3)).add
    (sm 4 f4)).add (sm 5 f5)).add (sm 6 f6)).add (sm 7 f7)).add (sm 8 f8)).add
    (sm 9 f9)).add (sm 10 f10)

/-- **Pontryagin Minimum Principle in the Smooth Sub-Threshold Zero-Delay Regime.**
When $\tau_d = 0$ and the site-of-action upper bound satisfies $m_{C_2} < C_{\min}$ so every
admissible trajectory remains strictly below the drug-clearance kink $C_{\min}$, any optimal
single-dosage pair $(x^*, u^*)$ admits an absolutely continuous co-state trajectory $\lambda^*$ on
`[0, T]` with $\lambda^*(T) = 0$ solving the repaired canonical co-state equation
$\dot\lambda^* = \text{singleDosageZeroDelayCostateRHS}(x^*, \lambda^*)$ almost everywhere and
minimizing `singleDosageHamiltonian` almost everywhere on `singleControlBox dMax` (hence uniquely
characterized by `clampedOptimalSingleControl` when $P, Q, R > 0$). -/
theorem pontryagin_singleDosage_zeroDelay_subthreshold {K : LepraReactionKinetics}
    (hK : NonnegKinetics K) {P Q R T : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) (hT : 0 ≤ T)
    {dMax : Fin 3 → ℝ} (hdMax : ∀ i : Fin 3, 0 ≤ dMax i)
    {x₀ : CompartmentVec} (hx₀ : NonnegCoreCompartments x₀)
    (hsub_cMin :
      let mDrug := dMax 0 + dMax 1 + dMax 2
      let mC1 := concPlasma x₀ + (mDrug / K.vPlasma) * T
      concAction x₀ + K.k12 * (K.vPlasma / K.vAction) * mC1 * T < K.cMin)
    {x_star : ℝ → CompartmentVec} {u_star : ℝ → SingleControlVec}
    (hstar_adm : (x_star, u_star) ∈
      singleAdmissibleSolutions K T 0 dMax x₀ (fun _ ↦ concPlasma x₀))
    (hopt : ∀ pair ∈ singleAdmissibleSolutions K T 0 dMax x₀ (fun _ ↦ concPlasma x₀),
      singleDosageCost P Q R T x_star u_star ≤ singleDosageCost P Q R T pair.1 pair.2) :
    ∃ p : ℝ → CompartmentVec,
      AbsolutelyContinuousOnInterval p 0 T ∧
      p T = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt p (singleDosageZeroDelayCostateRHS K (x_star t) (p t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ w ∈ singleControlBox dMax,
        singleDosageHamiltonian K P Q R (concPlasma (x_star t)) (x_star t) (p t) (u_star t) ≤
          singleDosageHamiltonian K P Q R (concPlasma (x_star t)) (x_star t) (p t) w) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        u_star t = clampedOptimalSingleControl K P Q R dMax (p t)) := by
  set mDrug : ℝ := dMax 0 + dMax 1 + dMax 2
  have hmDrug : 0 ≤ mDrug := add_nonneg (add_nonneg (hdMax 0) (hdMax 1)) (hdMax 2)
  rcases (nonnegCoreCompartments_iff x₀).mp hx₀ with ⟨hc1₀, hc2₀, -⟩
  have hsub_all {y : ℝ → CompartmentVec} {u : ℝ → SingleControlVec}
      (hu : ODE.IsAdmissibleControlOn (singleControlBox dMax) 0 T u)
      (hy_cont : ContinuousOn y (Icc 0 T))
      (hy_sol : ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t,
        (subthresholdZeroDelayDrift K (y s) + singleCompartmentInputCLM K (u s))) :
      ∀ t ∈ Icc 0 T, concAction (y t) < K.cMin := by
    let drugSum : ℝ → ℝ := fun s ↦ (u s).ofLp 0 + (u s).ofLp 1 + (u s).ofLp 2
    have hDrug_m : AEStronglyMeasurable drugSum (volume.restrict (Icc 0 T)) := by
      have hm := hu.aestronglyMeasurable
      exact (((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm).add
        ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm)).add
        ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm)
    have hDrug_b : ∀ s ∈ Icc 0 T, 0 ≤ drugSum s ∧ drugSum s ≤ mDrug := fun s hs ↦ by
      have hb := mem_singleControlBox_iff.mp (hu.2 s hs)
      exact ⟨add_nonneg (add_nonneg (hb 0).1 (hb 1).1) (hb 2).1,
        add_le_add (add_le_add (hb 0).2 (hb 1).2) (hb 2).2⟩
    obtain ⟨zPk, -, -, hzPk_b, hzPk_uniq⟩ :=
      existsUnique_pk_sol hK hT hmDrug hDrug_m hDrug_b
        (z₀ := projPkCLM x₀) (by simp [hc1₀]) (by simp [hc2₀])
    have hf_int : IntegrableOn
        (fun s ↦ subthresholdZeroDelayDrift K (y s) + singleCompartmentInputCLM K (u s))
        (Icc 0 T) := by
      have h1 : IntegrableOn (fun s ↦ subthresholdZeroDelayDrift K (y s)) (Icc 0 T) :=
        ((contDiff_subthresholdZeroDelayDrift K).continuous.comp_continuousOn
          hy_cont).integrableOn_Icc
      obtain ⟨R_U0, hR_U0⟩ := isBounded_iff_forall_norm_le.mp (isBounded_singleControlBox dMax)
      have hU_n : ∀ w ∈ singleControlBox dMax, ‖w‖ ≤ max R_U0 0 := fun w hw ↦
        (hR_U0 w hw).trans (le_max_left _ _)
      have h2 := (singleCompartmentInputCLM K).integrableOn_comp (hu.integrableOn hU_n)
      exact h1.add h2
    have hpk_eq : EqOn (fun t ↦ projPkCLM (y t)) zPk (Icc 0 T) := by
      refine hzPk_uniq _ (projPkCLM.continuous.comp_continuousOn hy_cont) fun t ht ↦ ?_
      have hvi : IntervalIntegrable
          (fun s ↦ subthresholdZeroDelayDrift K (y s) + singleCompartmentInputCLM K (u s))
          volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hf_int.mono_set (Icc_subset_Icc_right ht.2))
      rw [hy_sol t ht, map_add, ← projPkCLM.intervalIntegral_comp_comm hvi]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [Function.comp_apply]
      ext j
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl
      · simp [pkDrift_def, concPlasma_def, subthresholdZeroDelayDrift,
          singleCompartmentInputCLM_ofLp, drugSum]
      · simp [pkDrift_def, concPlasma_def, concAction_def, subthresholdZeroDelayDrift,
          singleCompartmentInputCLM_ofLp]
    intro t ht
    have h1 := congrArg (fun v : PkVec ↦ v.ofLp 1) (hpk_eq ht)
    simp only [projPkCLM_apply_one] at h1
    have hb2 := (hzPk_b t ht).2.2.2
    simp only [projPkCLM_apply_zero, projPkCLM_apply_one] at hb2
    rw [h1]
    exact hb2.trans_lt hsub_cMin
  rcases mem_singleAdmissibleSolutions_iff.mp hstar_adm with ⟨hu_star, hx_star_traj⟩
  dsimp only at hu_star hx_star_traj
  have hx_star_cont : ContinuousOn x_star (Icc 0 T) :=
    uIcc_of_le hT ▸ hx_star_traj.2.1.continuousOn
  have hx_star_c2_lt : ∀ t ∈ Icc 0 T, concAction (x_star t) < K.cMin := by
    let drugSum : ℝ → ℝ := fun s ↦ (u_star s).ofLp 0 + (u_star s).ofLp 1 + (u_star s).ofLp 2
    have hDrug_m : AEStronglyMeasurable drugSum (volume.restrict (Icc 0 T)) := by
      have hm := hu_star.aestronglyMeasurable
      exact (((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm).add
        ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm)).add
        ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm)
    have hDrug_b : ∀ s ∈ Icc 0 T, 0 ≤ drugSum s ∧ drugSum s ≤ mDrug := fun s hs ↦ by
      have hb := mem_singleControlBox_iff.mp (hu_star.2 s hs)
      exact ⟨add_nonneg (add_nonneg (hb 0).1 (hb 1).1) (hb 2).1,
        add_le_add (add_le_add (hb 0).2 (hb 1).2) (hb 2).2⟩
    obtain ⟨zPk, -, -, hzPk_b, hzPk_uniq⟩ :=
      existsUnique_pk_sol hK hT hmDrug hDrug_m hDrug_b
        (z₀ := projPkCLM x₀) (by simp [hc1₀]) (by simp [hc2₀])
    have hc1_c : ContinuousOn (fun s ↦ concPlasma (x_star s)) (Icc 0 T) := by
      simp_rw [concPlasma_def]
      exact (PiLp.continuous_apply 2 _ 0).comp_continuousOn hx_star_cont
    obtain ⟨M_c1, hM_c1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1_c
    have hvel_int : IntegrableOn
        (fun s ↦ singleDosageRHS K (concPlasma (x_star s)) (x_star s) (u_star s)) (Icc 0 T) :=
      integrableOn_coreCompartmentRHS hK hDrug_m
        (hc1_c.aestronglyMeasurable measurableSet_Icc)
        (fun s hs ↦ by rw [abs_of_nonneg (hDrug_b s hs).1]; exact (hDrug_b s hs).2)
        hM_c1 hx_star_cont
    have hpk_eq : EqOn (fun t ↦ projPkCLM (x_star t)) zPk (Icc 0 T) := by
      refine hzPk_uniq _ (projPkCLM.continuous.comp_continuousOn hx_star_cont) fun t ht ↦ ?_
      have hvi : IntervalIntegrable
          (fun s ↦ singleDosageRHS K (concPlasma (x_star (s - 0))) (x_star s) (u_star s))
          volume 0 t := by
        simpa only [sub_zero] using (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
      rw [hx_star_traj.2.2 t ht, map_add, ← projPkCLM.intervalIntegral_comp_comm hvi]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [sub_zero, singleDosageRHS_def, projPk_coreCompartmentRHS]
    intro t ht
    have h1 := congrArg (fun v : PkVec ↦ v.ofLp 1) (hpk_eq ht)
    simp only [projPkCLM_apply_one] at h1
    have hb2 := (hzPk_b t ht).2.2.2
    simp only [projPkCLM_apply_zero, projPkCLM_apply_one] at hb2
    rw [h1]
    exact hb2.trans_lt hsub_cMin
  have hx_star_smooth_sol : ∀ t ∈ Icc 0 T, x_star t = x₀ + ∫ s in (0 : ℝ)..t,
      (subthresholdZeroDelayDrift K (x_star s) + singleCompartmentInputCLM K (u_star s)) := by
    intro t ht
    rw [hx_star_traj.2.2 t ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [sub_zero, singleDosageRHS_eq_subthreshold (hx_star_c2_lt s hsT).le]
  let L_prod : CompartmentVec × SingleControlVec → ℝ := fun z ↦
    singleDosageLagrangian P Q R z.1 z.2
  have hL_c1 : ContDiff ℝ 1 L_prod := by
    have hI : ContDiff ℝ 1 (fun z : CompartmentVec × SingleControlVec ↦ infected z.1) := by
      simp_rw [infected_def]; exact (euclidCoordCLM 3).contDiff.comp contDiff_fst
    have hB : ContDiff ℝ 1 (fun z : CompartmentVec × SingleControlVec ↦ bacteria z.1) := by
      simp_rw [bacteria_def]; exact (euclidCoordCLM 4).contDiff.comp contDiff_fst
    have hu (i : Fin 3) :
        ContDiff ℝ 1 (fun z : CompartmentVec × SingleControlVec ↦ z.2.ofLp i ^ 2) := by
      have hi : ContDiff ℝ 1 (fun z : CompartmentVec × SingleControlVec ↦ z.2.ofLp i) :=
        (euclidCoordCLM i).contDiff.comp contDiff_snd
      simpa only [sq] using hi.mul hi
    have hpen : ContDiff ℝ 1
        (fun z : CompartmentVec × SingleControlVec ↦ singleControlPenalty P Q R z.2) := by
      simp_rw [singleControlPenalty_def]
      exact ((contDiff_const.mul (hu 0)).add (contDiff_const.mul (hu 1))).add
        (contDiff_const.mul (hu 2))
    have heq : L_prod = fun z ↦ (infected z.1 + bacteria z.1) + singleControlPenalty P Q R z.2 := by
      ext z; exact singleDosageLagrangian_eq_add_penalty P Q R z.1 z.2
    rw [heq]; exact (hI.add hB).add hpen
  have hL_conv : ∀ x : CompartmentVec,
      ConvexOn ℝ (singleControlBox dMax) (fun w ↦ L_prod (x, w)) := fun x ↦ by
    have heq : (fun w ↦ L_prod (x, w)) =
        fun w ↦ (infected x + bacteria x) + singleControlPenalty P Q R w := by
      ext w; exact singleDosageLagrangian_eq_add_penalty P Q R x w
    rw [heq]
    exact (convexOn_const (infected x + bacteria x) (convex_singleControlBox dMax)).add
      (convexOn_singleControlPenalty hP.le hQ.le hR.le (convex_singleControlBox dMax))
  have hopt_smooth : ∀ (y : ℝ → CompartmentVec) (u : ℝ → SingleControlVec),
      ODE.IsAdmissibleControlOn (singleControlBox dMax) 0 T u →
      ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t,
        (subthresholdZeroDelayDrift K (y s) + singleCompartmentInputCLM K (u s))) →
      (∫ t in (0 : ℝ)..T, L_prod (x_star t, u_star t)) ≤
        ∫ t in (0 : ℝ)..T, L_prod (y t, u t) := by
    intro y u hu hy_cont hy_sol
    have hc2_lt := hsub_all hu hy_cont hy_sol
    let y_ext : ℝ → CompartmentVec := fun t ↦ if t < 0 then x₀ else y t
    have hy0 : y 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hy_sol 0 (left_mem_Icc.mpr hT)
    have hy_ext_on : ∀ t ∈ Icc 0 T, y_ext t = y t := fun t ht ↦ by
      dsimp only [y_ext]; split_ifs with hlt
      · linarith [ht.1]
      · rfl
    have hf_int : IntegrableOn
        (fun s ↦ subthresholdZeroDelayDrift K (y s) + singleCompartmentInputCLM K (u s))
        (Icc 0 T) := by
      have h1 : IntegrableOn (fun s ↦ subthresholdZeroDelayDrift K (y s)) (Icc 0 T) :=
        ((contDiff_subthresholdZeroDelayDrift K).continuous.comp_continuousOn
          hy_cont).integrableOn_Icc
      obtain ⟨R_U0, hR_U0⟩ := isBounded_iff_forall_norm_le.mp (isBounded_singleControlBox dMax)
      have hU_n : ∀ w ∈ singleControlBox dMax, ‖w‖ ≤ max R_U0 0 := fun w hw ↦
        (hR_U0 w hw).trans (le_max_left _ _)
      exact h1.add ((singleCompartmentInputCLM K).integrableOn_comp (hu.integrableOn hU_n))
    have hy_ac0 : AbsolutelyContinuousOnInterval y 0 T :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
        hf_int).mpr fun t ht ↦ by rw [hy0]; exact hy_sol t ht).1
    have hy_ext_ac : AbsolutelyContinuousOnInterval y_ext 0 T :=
      hy_ac0.congr fun t ht ↦ (hy_ext_on t (uIcc_of_le hT ▸ ht)).symm
    have hy_ext_hist : ∀ s ∈ Icc (-0) 0, concPlasma (y_ext s) = concPlasma x₀ := fun s hs ↦ by
      have hs0 : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      subst hs0
      rw [hy_ext_on 0 (left_mem_Icc.mpr hT), hy0]
    have hy_ext_sol : ∀ t ∈ Icc 0 T, y_ext t = x₀ + ∫ s in (0 : ℝ)..t,
        singleDosageRHS K (concPlasma (y_ext (s - 0))) (y_ext s) (u s) := fun t ht ↦ by
      rw [hy_ext_on t ht, hy_sol t ht]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      rw [sub_zero, hy_ext_on s hsT, singleDosageRHS_eq_subthreshold (hc2_lt s hsT).le]
    have hcost_eq : singleDosageCost P Q R T y_ext u = ∫ t in (0 : ℝ)..T, L_prod (y t, u t) := by
      rw [singleDosageCost_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hy_ext_on t (uIcc_of_le hT ▸ ht)]
    simpa only [singleDosageCost_def, ← hcost_eq] using
      hopt (y_ext, u) ⟨hu, hy_ext_hist, hy_ext_ac, hy_ext_sol⟩
  obtain ⟨p, hp_ac, hpT, -, hp_deriv, -, -, hae_min⟩ :=
    ODE.pontryagin_controlAffine_freeEndpoint hT (convex_singleControlBox dMax)
      (isBounded_singleControlBox dMax) (contDiff_subthresholdZeroDelayDrift K)
      contDiff_const hL_c1 hL_conv hu_star hx_star_cont hx_star_smooth_sol hopt_smooth
  have hadj_eq : ∀ t ∈ Icc 0 T,
      -(fderiv ℝ (fun x ↦ subthresholdZeroDelayDrift K x + singleCompartmentInputCLM K (u_star t))
          (x_star t)).adjoint (p t) -
        gradient (fun x ↦ L_prod (x, u_star t)) (x_star t) =
      singleDosageZeroDelayCostateRHS K (x_star t) (p t) := by
    intro t ht
    set x := x_star t
    set u := u_star t
    let F_x : CompartmentVec → CompartmentVec :=
      fun y ↦ subthresholdZeroDelayDrift K y + singleCompartmentInputCLM K u
    let L_x : CompartmentVec → ℝ := fun y ↦ L_prod (y, u)
    have hFx_diff : DifferentiableAt ℝ F_x x :=
      (((contDiff_subthresholdZeroDelayDrift K).differentiable one_ne_zero) x).add
        (differentiableAt_const _)
    have hLx_diff : DifferentiableAt ℝ L_x x := by
      have heq : L_x = fun y ↦ (euclidCoordCLM 3 y + euclidCoordCLM 4 y) +
          singleControlPenalty P Q R u := by
        ext y; exact singleDosageLagrangian_eq_add_penalty P Q R y u
      rw [heq]
      exact (((euclidCoordCLM 3).differentiableAt.add (euclidCoordCLM 4).differentiableAt).add
        (differentiableAt_const _))
    ext j
    let ej : CompartmentVec := EuclideanSpace.single j (1 : ℝ)
    have h_inner_ej (v : CompartmentVec) : v.ofLp j = ⟪v, ej⟫_ℝ := by
      simpa only [ej, conj_trivial, one_mul] using
        (EuclideanSpace.inner_single_right (𝕜 := ℝ) j 1 v).symm
    have hd_fderiv : HasDerivAt (fun s ↦ L_x (updCoord x j s) + ⟪p t, F_x (updCoord x j s)⟫_ℝ)
        (⟪gradient L_x x, ej⟫_ℝ + ⟪(fderiv ℝ F_x x).adjoint (p t), ej⟫_ℝ) (x.ofLp j) := by
      have hLx_at : HasFDerivAt L_x (fderiv ℝ L_x x) (updCoord x j (x.ofLp j)) := by
        rw [updCoord_self]; exact hLx_diff.hasFDerivAt
      have hFx_at : HasFDerivAt F_x (fderiv ℝ F_x x) (updCoord x j (x.ofLp j)) := by
        rw [updCoord_self]; exact hFx_diff.hasFDerivAt
      have hd1 : HasDerivAt (fun s ↦ L_x (updCoord x j s))
          (fderiv ℝ L_x x ej) (x.ofLp j) :=
        hLx_at.comp_hasDerivAt (x.ofLp j) (hasDerivAt_updCoord x j (x.ofLp j))
      have hd2_vec : HasDerivAt (fun s ↦ F_x (updCoord x j s))
          (fderiv ℝ F_x x ej) (x.ofLp j) :=
        hFx_at.comp_hasDerivAt (x.ofLp j) (hasDerivAt_updCoord x j (x.ofLp j))
      have hd2 : HasDerivAt (fun s ↦ ⟪p t, F_x (updCoord x j s)⟫_ℝ)
          ⟪p t, fderiv ℝ F_x x ej⟫_ℝ (x.ofLp j) :=
        (innerSL ℝ (p t)).hasFDerivAt.comp_hasDerivAt (x.ofLp j) hd2_vec
      have hgrad_ej : fderiv ℝ L_x x ej = ⟪gradient L_x x, ej⟫_ℝ := by
        rw [hLx_diff.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
      rw [hgrad_ej] at hd1
      rw [← ContinuousLinearMap.adjoint_inner_left] at hd2
      exact (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_canon := hasDerivAt_singleDosageHamiltonian_zeroDelay_state K P Q R x (p t) u j
      fun _ ↦ (hx_star_c2_lt t ht).ne
    have hev_eq : (fun s ↦ singleDosageHamiltonian K P Q R (concPlasma (updCoord x j s))
          (updCoord x j s) (p t) u) =ᶠ[𝓝 (x.ofLp j)]
        (fun s ↦ L_x (updCoord x j s) + ⟪p t, F_x (updCoord x j s)⟫_ℝ) := by
      by_cases hj1 : j = 1
      · subst hj1
        have hlt_x : x.ofLp 1 < K.cMin := by simpa only [concAction_def] using hx_star_c2_lt t ht
        filter_upwards [Iio_mem_nhds hlt_x] with s (hs : s < K.cMin)
        have hc2_s : concAction (updCoord x 1 s) ≤ K.cMin := by
          rw [concAction_def, updCoord_apply_same]; exact hs.le
        simp only [singleDosageHamiltonian_def, Dynamics.pontryaginHamiltonian_apply,
          singleDosageRHS_eq_subthreshold hc2_s, L_x, L_prod, F_x]
      · refine Eventually.of_forall fun s ↦ ?_
        have hc2_s : concAction (updCoord x j s) ≤ K.cMin := by
          rw [concAction_def, updCoord_apply_ne x s (Ne.symm hj1), ← concAction_def]
          exact (hx_star_c2_lt t ht).le
        simp only [singleDosageHamiltonian_def, Dynamics.pontryaginHamiltonian_apply,
          singleDosageRHS_eq_subthreshold hc2_s, L_x, L_prod, F_x]
    have hderiv_eq := (hd_canon.congr_of_eventuallyEq hev_eq.symm).unique hd_fderiv
    rw [h_inner_ej (-(fderiv ℝ F_x x).adjoint (p t) - gradient L_x x),
      inner_sub_left, inner_neg_left]
    linarith
  have hae_min' : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ w ∈ singleControlBox dMax,
      singleDosageHamiltonian K P Q R (concPlasma (x_star t)) (x_star t) (p t) (u_star t) ≤
        singleDosageHamiltonian K P Q R (concPlasma (x_star t)) (x_star t) (p t) w := by
    filter_upwards [hae_min, ae_restrict_mem measurableSet_Icc] with t ht htI w hw
    have hc2_le := (hx_star_c2_lt t htI).le
    simpa only [singleDosageHamiltonian_def, Dynamics.pontryaginHamiltonian_apply,
      singleDosageRHS_eq_subthreshold hc2_le, L_prod] using ht w hw
  refine ⟨p, hp_ac, hpT, ?_, hae_min', ?_⟩
  · filter_upwards [hp_deriv, ae_restrict_mem measurableSet_Icc] with t ht htI
    rwa [hadj_eq t htI] at ht
  · filter_upwards [hae_min', ae_restrict_mem measurableSet_Icc] with t ht htI
    rcases singleDosageHamiltonian_clamped_le_and_unique K hP hQ hR hdMax
      (concPlasma (x_star t)) (x_star t) (p t) with ⟨hopt_mem, -, hopt_uniq⟩
    exact hopt_uniq (u_star t) (hu_star.2 t htI) (ht _ hopt_mem)

/-! ### 3. Concrete Clinical-Parameter Discrepancy Theorems (`README.md#formalization-notes`
Verification) -/

private lemma single_ofLp_same {n : ℕ} (j : Fin n) (c : ℝ) :
    (EuclideanSpace.single j c).ofLp j = c := by
  simp [EuclideanSpace.single]

private lemma single_ofLp_ne {n : ℕ} {j k : Fin n} (c : ℝ) (hkj : k ≠ j) :
    (EuclideanSpace.single j c).ofLp k = 0 := by
  simp [EuclideanSpace.single, hkj]

/-- **Discrepancy 1 (`main.tex:466`, Section 4.1 control gradient $g_2$):**
For `clinicalLepraKinetics` ($V_1 = 1200$), $Q = 3/2$, $D_2 = 100$, and co-state
$\lambda = (1200, 0, \dots, 0)$ ($\lambda_1 = 1200 \ne 0 = \lambda_2$), the printed formula
$2 Q D_2 + \lambda_2 / V_1$ evaluates to $300$, whereas the true partial derivative
$\partial \mathcal{H} / \partial D_2$ (`(singleControlGradient ...).ofLp 1`) equals $301$. -/
theorem printed_sec4_g2_ne_control_deriv :
    let K := clinicalLepraKinetics
    let Q : ℝ := 3 / 2
    let u : SingleControlVec := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![20, 100, 10]
    let p : CompartmentVec := EuclideanSpace.single 0 (1200 : ℝ)
    let g2_printed : ℝ := 2 * Q * u.ofLp 1 + p.ofLp 1 / K.vPlasma
    g2_printed ≠ (singleControlGradient K (3 / 2) Q (3 / 2) p u).ofLp 1 := by
  let K := clinicalLepraKinetics
  let Q : ℝ := 3 / 2
  let u : SingleControlVec := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![20, 100, 10]
  let p : CompartmentVec := EuclideanSpace.single 0 (1200 : ℝ)
  have hv : K.vPlasma = 1200 := rfl
  have hu1 : u.ofLp 1 = 100 := rfl
  have hp0 : p.ofLp 0 = 1200 := single_ofLp_same 0 1200
  have hp1 : p.ofLp 1 = 0 := single_ofLp_ne 1200 (by decide)
  have hg : (singleControlGradient K (3 / 2) Q (3 / 2) p u).ofLp 1 =
      2 * Q * u.ofLp 1 + p.ofLp 0 / K.vPlasma := rfl
  change 2 * Q * u.ofLp 1 + p.ofLp 1 / K.vPlasma ≠
    (singleControlGradient K (3 / 2) Q (3 / 2) p u).ofLp 1
  rw [hg, hu1, hv, hp0, hp1]
  norm_num [Q]

/-- **Discrepancy 2a (`main.tex:440`, Section 4.1 co-state $d\lambda_4/dt$):**
On `main.tex:440`, the minus sign before $\beta_{T_\alpha} I_\gamma \lambda_7$ is omitted (printing
the product $\lambda_6 \beta_{T_\alpha} I_\gamma \lambda_7$). Evaluated at `clinicalLepraKinetics`
($\beta_{T_\alpha} = 4/1000$), `clinicalInitialVec` ($I_\gamma(0) = 50$), and $\lambda = e_6$
($\lambda_7 = 1$, $\lambda_6 = 0$), the printed expression gives $-1$, whereas
$-\partial \mathcal{H} / \partial I$ equals $-6/5$. -/
theorem printed_sec4_costate4_ne_neg_state_deriv :
    let K := clinicalLepraKinetics
    let x := clinicalInitialVec
    let p : CompartmentVec := EuclideanSpace.single 6 (1 : ℝ)
    let printed : ℝ :=
      (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess (concAction x) K.cMin) *
        p.ofLp 3 - K.alpha * p.ofLp 4 - K.alphaIfn * p.ofLp 5 +
      (K.deltaTnfIfn * tnfAlpha x + K.deltaIl12Ifn * il12 x + K.deltaIl15Ifn * il15 x +
        K.deltaIl17Ifn * il17 x) * p.ofLp 5 * K.betaTnf * ifnGamma x * p.ofLp 6 -
      K.alphaIl10 * p.ofLp 7 - K.betaIl12 * ifnGamma x * p.ofLp 8 -
      K.betaIl15 * ifnGamma x * p.ofLp 9 - K.betaIl17 * ifnGamma x * p.ofLp 10 - 1
    printed ≠ (singleDosageInstantaneousCostateRHS K 0 x p).ofLp 3 := by
  intro K x p printed
  have hbt : K.betaTnf = 4 / 1000 := rfl
  have hx5 : x.ofLp 5 = 50 := rfl
  have hig : ifnGamma x = 50 := rfl
  have hp6 : p.ofLp 6 = 1 := single_ofLp_same 6 1
  have hp3 : p.ofLp 3 = 0 := single_ofLp_ne 1 (by decide)
  have hp4 : p.ofLp 4 = 0 := single_ofLp_ne 1 (by decide)
  have hp5 : p.ofLp 5 = 0 := single_ofLp_ne 1 (by decide)
  have hp7 : p.ofLp 7 = 0 := single_ofLp_ne 1 (by decide)
  have hp8 : p.ofLp 8 = 0 := single_ofLp_ne 1 (by decide)
  have hp9 : p.ofLp 9 = 0 := single_ofLp_ne 1 (by decide)
  have hp10 : p.ofLp 10 = 0 := single_ofLp_ne 1 (by decide)
  have hL : printed = -1 := by
    dsimp only [printed]; rw [hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hbt, hig]; ring
  have hR : (singleDosageInstantaneousCostateRHS K 0 x p).ofLp 3 = -6 / 5 := by
    rw [singleDosageInstantaneousCostateRHS_def, coreCostateRHS_ofLp_3,
      hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hbt, hx5]; ring
  rw [hL, hR]; norm_num

/-- **Discrepancy 2b (`main.tex:1374`, Section 5.1 co-state $d\lambda_4/dt$):**
On `main.tex:1374`, $+\beta_{T_\alpha} I_\gamma \lambda_7$ is printed with a plus sign instead of
$-\beta_{T_\alpha} I_\gamma \lambda_7$. Evaluated at `clinicalLepraKinetics`, `clinicalInitialVec`,
and $\lambda = e_6$ ($\lambda_7 = 1$), the printed expression gives $-4/5$, whereas
$-\partial \mathcal{H} / \partial I$ equals $-6/5$. -/
theorem printed_sec5_costate4_ne_neg_state_deriv :
    let K := clinicalLepraKinetics
    let x := clinicalInitialVec
    let p : CompartmentVec := EuclideanSpace.single 6 (1 : ℝ)
    let printed : ℝ :=
      (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess (concAction x) K.cMin) *
        p.ofLp 3 - K.alpha * p.ofLp 4 - K.alphaIfn * p.ofLp 5 +
      (K.deltaTnfIfn * tnfAlpha x + K.deltaIl12Ifn * il12 x + K.deltaIl15Ifn * il15 x +
        K.deltaIl17Ifn * il17 x) * p.ofLp 5 + K.betaTnf * ifnGamma x * p.ofLp 6 -
      K.alphaIl10 * p.ofLp 7 - K.betaIl12 * ifnGamma x * p.ofLp 8 -
      K.betaIl15 * ifnGamma x * p.ofLp 9 - K.betaIl17 * ifnGamma x * p.ofLp 10 - 1
    printed ≠ (delayDosageInstantaneousCostateRHS K 0 0 x p).ofLp 3 := by
  intro K x p printed
  have hbt : K.betaTnf = 4 / 1000 := rfl
  have hx5 : x.ofLp 5 = 50 := rfl
  have hig : ifnGamma x = 50 := rfl
  have hp6 : p.ofLp 6 = 1 := single_ofLp_same 6 1
  have hp3 : p.ofLp 3 = 0 := single_ofLp_ne 1 (by decide)
  have hp4 : p.ofLp 4 = 0 := single_ofLp_ne 1 (by decide)
  have hp5 : p.ofLp 5 = 0 := single_ofLp_ne 1 (by decide)
  have hp7 : p.ofLp 7 = 0 := single_ofLp_ne 1 (by decide)
  have hp8 : p.ofLp 8 = 0 := single_ofLp_ne 1 (by decide)
  have hp9 : p.ofLp 9 = 0 := single_ofLp_ne 1 (by decide)
  have hp10 : p.ofLp 10 = 0 := single_ofLp_ne 1 (by decide)
  have hL : printed = -4 / 5 := by
    dsimp only [printed]; rw [hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hbt, hig]; ring
  have hR : (delayDosageInstantaneousCostateRHS K 0 0 x p).ofLp 3 = -6 / 5 := by
    rw [delayDosageInstantaneousCostateRHS_def, coreCostateRHS_ofLp_3,
      hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hbt, hx5]; ring
  rw [hL, hR]; norm_num

/-- **Discrepancy 3 (`main.tex:443, 1377`, Sections 4.1 & 5.1 co-state $d\lambda_6/dt$):**
Both displays print $+\delta_{I_{10}}^{I_\gamma} I \lambda_8$ with an extra factor of $I$, whereas
in the IL-10 state equation (`main.tex:293, 1340`) the term $-\delta_{I_\gamma}^{I_{10}} I_\gamma$
is linear in $I_\gamma$ with no factor of $I$. At `clinicalLepraKinetics`
($\delta_{I_\gamma}^{I_{10}} = 146/100000$), `clinicalInitialVec` ($I(0) = 250$), and
$\lambda = e_7$ ($\lambda_8 = 1$), the printed formula gives $73/200$, whereas
$-\partial \mathcal{H} / \partial I_\gamma$ equals $73/50000$. -/
theorem printed_costate6_ne_neg_state_deriv :
    let K := clinicalLepraKinetics
    let x := clinicalInitialVec
    let p : CompartmentVec := EuclideanSpace.single 7 (1 : ℝ)
    let printed : ℝ :=
      K.muIfn * p.ofLp 5 - K.betaTnf * infected x * p.ofLp 6 +
      K.deltaIfnIl10 * infected x * p.ofLp 7 - K.betaIl12 * infected x * p.ofLp 8 -
      K.betaIl15 * infected x * p.ofLp 9 - K.betaIl17 * infected x * p.ofLp 10
    printed ≠ (singleDosageInstantaneousCostateRHS K 0 x p).ofLp 5 := by
  intro K x p printed
  have hd : K.deltaIfnIl10 = 146 / 100000 := rfl
  have hinf : infected x = 250 := rfl
  have hp7 : p.ofLp 7 = 1 := single_ofLp_same 7 1
  have hp5 : p.ofLp 5 = 0 := single_ofLp_ne 1 (by decide)
  have hp6 : p.ofLp 6 = 0 := single_ofLp_ne 1 (by decide)
  have hp8 : p.ofLp 8 = 0 := single_ofLp_ne 1 (by decide)
  have hp9 : p.ofLp 9 = 0 := single_ofLp_ne 1 (by decide)
  have hp10 : p.ofLp 10 = 0 := single_ofLp_ne 1 (by decide)
  have hL : printed = 73 / 200 := by
    dsimp only [printed]; rw [hp5, hp6, hp7, hp8, hp9, hp10, hd, hinf]; ring
  have hR : (singleDosageInstantaneousCostateRHS K 0 x p).ofLp 5 = 73 / 50000 := by
    rw [singleDosageInstantaneousCostateRHS_def, coreCostateRHS_ofLp_5,
      hp5, hp6, hp7, hp8, hp9, hp10, hd]; ring
  rw [hL, hR]; norm_num

/-- **Discrepancy 4 (`main.tex:435, 1369`, co-state $d\lambda_1/dt$ delay vs. instantaneous):**
When $\tau_d > 0$ so `c1Delayed` does not depend on instantaneous $c_1(t)$, the instantaneous
partial derivative $-\partial \mathcal{H}/\partial c_1$ at `clinicalLepraKinetics`,
`clinicalInitialVec` ($S(0) = 520$), and $\lambda = e_2$ ($\lambda_3 = 1$) vanishes, whereas the
zero-delay expression printed on `main.tex:435` equals
$(\mu_{d_1}+\mu_{d_2}+\mu_{d_3}) S(0) \lambda_3 = 30966/5 > 0$. -/
theorem printed_costate1_ne_instantaneous_neg_state_deriv :
    let K := clinicalLepraKinetics
    let x := clinicalInitialVec
    let p : CompartmentVec := EuclideanSpace.single 2 (1 : ℝ)
    (singleDosageZeroDelayCostateRHS K x p).ofLp 0 ≠
      (singleDosageInstantaneousCostateRHS K 0 x p).ofLp 0 := by
  intro K x p
  have htox : K.totalToxicity = 1191 / 100 := by
    rw [LepraReactionKinetics.totalToxicity_def]
    have h1 : K.muD1 = 1 := rfl
    have h2 : K.muD2 = 381 / 100 := rfl
    have h3 : K.muD3 = 71 / 10 := rfl
    rw [h1, h2, h3]; norm_num
  have hx2 : x.ofLp 2 = 520 := rfl
  have hp2 : p.ofLp 2 = 1 := single_ofLp_same 2 1
  have hp0 : p.ofLp 0 = 0 := single_ofLp_ne 1 (by decide)
  have hp1 : p.ofLp 1 = 0 := single_ofLp_ne 1 (by decide)
  have hL : (singleDosageZeroDelayCostateRHS K x p).ofLp 0 = 30966 / 5 := by
    rw [singleDosageZeroDelayCostateRHS_def, coreCostateRHS_ofLp_0, hp0, hp1, hp2, hx2, htox]
    ring
  have hR : (singleDosageInstantaneousCostateRHS K 0 x p).ofLp 0 = 0 := by
    rw [singleDosageInstantaneousCostateRHS_def, coreCostateRHS_ofLp_0, hp0, hp1, hp2]
    ring
  rw [hL, hR]; norm_num

end Papers.arxiv_2405_07183
