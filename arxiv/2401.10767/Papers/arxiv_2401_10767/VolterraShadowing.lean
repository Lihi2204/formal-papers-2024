module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v2,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10767.VolterraDefs
public import Papers.arxiv_2401_10767.VolterraDuality
public import Papers.arxiv_2401_10767.VolterraSpectral
public import Papers.arxiv_2401_10767.SpectralDichotomy

/-!
# Shadowing Characterization for Linear Volterra Difference Equations

Sufficiency `(ii) ⇒ (i)` and the full equivalence (`Theorem \ref{mainresult2}`) characterizing
positive shadowing on `ℤ⁺₀` for linear Volterra difference equations with infinite delay under the
exponential kernel decay condition (`\eqref{gammacond}`), proving that shadowability is equivalent
to hyperbolicity (`det Δ(z) ≠ 0` on the unit circle `|z| = 1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.10767».isVolterraShadowable_of_not_det_charMatrix_eq_zero`: sufficiency
  `(ii) ⇒ (i)` of `Theorem \ref{mainresult2}`.
* `Papers.«arxiv-2401.10767».theorem_mainresult2`: full equivalence `Theorem \ref{mainresult2}`.

## Source correspondence

* `main.tex` (Section 3, `\label{veid}`):
  - Proof of `Theorem \ref{mainresult2}`, `(ii) ⇒ (i)`:
    `isVolterraShadowable_of_not_det_charMatrix_eq_zero`.
  - `Theorem \ref{mainresult2}`: `theorem_mainresult2`.
-/

public section

namespace Papers.arxiv_2401_10767

private lemma volterraHistory_succ_zero {d : ℕ} (x : ℤ → VolterraVec d) (n : ℕ) :
    volterraHistory x (n + 1) 0 = x ((n : ℤ) + 1) := by
  rw [volterraHistory_def]
  congr 1

private lemma volterraHistory_succ_succ {d : ℕ} (x : ℤ → VolterraVec d) (n k : ℕ) :
    volterraHistory x (n + 1) (k + 1) = volterraHistory x n k := by
  rw [volterraHistory_def, volterraHistory_def]
  congr 1
  push_cast
  ring

/-- If the characteristic matrix is invertible on the unit circle, then the linear Volterra
difference equation with infinite delay is shadowable on `ℤ⁺₀`. -/
theorem isVolterraShadowable_of_not_det_charMatrix_eq_zero {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ) (hA : HasExponentialKernelDecay A γ)
    (hdet : ∀ z : ℂ, ‖z‖ = 1 → (charMatrix A z).det ≠ 0) :
    IsVolterraShadowable A γ hA := by
  have hspec : ∀ z : ℂ, ‖z‖ = 1 → z ∉ spectrum ℂ (volterraOp A γ hA) := by
    intro z hz
    have hz_gt : Real.exp (-γ) < ‖z‖ := by
      rw [hz]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hA.pos)
    exact _root_.spectrum.notMem_iff.mpr (_root_.spectrum.mem_resolventSet_iff.mp
      (mem_resolventSet_volterraOp_of_det_ne_zero A γ hA hz_gt (hdet z hz)))
  rw [isVolterraShadowable_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hshad_orb⟩ :=
    exists_orbit_shadowing_of_disjoint_sphere (volterraOp A γ hA) hspec 1 zero_le_one ε hε
  refine ⟨δ, hδ_pos, fun y hyn hy_pseudo ↦ ?_⟩
  let y_state : ℕ → VolterraPhaseSpace d γ := fun n ↦
    VolterraPhaseSpace.ofSeq γ (volterraHistory y n) (hyn n)
  let g : ℕ → VolterraPhaseSpace d γ := fun n ↦
    volterraGamma d γ
      (y ((n : ℤ) + 1) - volterraFunctional A γ hA (y_state n))
  have hrec : ∀ n : ℕ, y_state (n + 1) = volterraOp A γ hA (y_state n) + g n := by
    intro n
    apply VolterraPhaseSpace.ext_evalNeg γ
    intro k
    cases k with
    | zero =>
      dsimp only [y_state, g]
      rw [VolterraPhaseSpace.evalNeg_ofSeq, VolterraPhaseSpace.evalNeg_add,
        volterraOp_evalNeg_zero, volterraGamma_evalNeg_zero, volterraHistory_succ_zero]
      abel
    | succ k =>
      dsimp only [y_state, g]
      rw [VolterraPhaseSpace.evalNeg_ofSeq, VolterraPhaseSpace.evalNeg_add,
        volterraOp_evalNeg_succ, volterraGamma_evalNeg_succ, add_zero,
        VolterraPhaseSpace.evalNeg_ofSeq, volterraHistory_succ_succ]
  have hg_bound : ∀ n : ℕ, ‖g n‖ ≤ 1 * δ := by
    intro n
    dsimp only [g, y_state]
    rw [norm_volterraGamma_apply, one_mul]
    exact hy_pseudo n
  obtain ⟨φ, hφ_shadow⟩ := hshad_orb y_state g hrec hg_bound
  obtain ⟨x, hxn, hx0, _, hx_eq⟩ := exists_volterraNonhomSol A γ hA φ 0
  have hstate : ∀ n : ℕ,
      VolterraPhaseSpace.ofSeq γ (volterraHistory x n) (hxn n) =
        (volterraOp A γ hA ^ n) φ := by
    intro n
    have hvoc := volterra_variation_of_constants A γ hA φ x hxn 0 hx0 hx_eq n
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at hvoc
    exact hvoc
  refine ⟨φ, x, hxn, hx0, fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa only [Pi.zero_apply, add_zero] using hx_eq n
  · rw [hstate n]
    exact hφ_shadow n

/-- Under exponential kernel decay, a linear Volterra difference equation with infinite delay is
shadowable on `ℤ⁺₀` if and only if its characteristic matrix is invertible at every point of the
unit circle. -/
theorem theorem_mainresult2 {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
    (hA : HasExponentialKernelDecay A γ) :
    IsVolterraShadowable A γ hA ↔ ∀ z : ℂ, ‖z‖ = 1 → (charMatrix A z).det ≠ 0 :=
  ⟨fun hshad _ hz ↦ not_det_charMatrix_eq_zero_of_isVolterraShadowable A γ hA hshad hz,
    isVolterraShadowable_of_not_det_charMatrix_eq_zero A γ hA⟩

end Papers.arxiv_2401_10767
