module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Oblapenko, Manuel Torrilhon,
   "Entropy-conservative high-order methods for high-enthalpy gas flows", arXiv:2403.16882 (v1),
   https://arxiv.org/abs/2403.16882v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.KineticEnergyPreserving
public import Papers.arxiv_2403_16882.EntropyFlux

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consistency, Kinetic-Energy Preservation, Chandrashekar Reduction, and Dissipative Fluxes

Formalization of Sections 3.3 (consistency, kinetic-energy preservation, and constant-$c_v$
reduction to Chandrashekar's flux) and 3.6 (matrix-dissipation and local Lax--Friedrichs
entropy-stable fluxes) of `arXiv:2403.16882v1`, proved under standard Lean axioms.

## Main declarations

- **Consistency and diagonal continuity**: `tendsto_dividedDiff_diag`,
  `ecFluxXPrim_self_of_tendsto`, `ecFluxYPrim_self_of_tendsto`, `tendsto_ecFluxXPrim_diag`,
  `tendsto_ecFluxYPrim_diag`, `isConsistentFlux_ecFluxXCons`, `isConsistentFlux_ecFluxYCons`,
  `isConsistentFlux_exactECFluxXCons_of_deriv`, `isConsistentFlux_exactECFluxYCons_of_deriv`.
- **Kinetic-energy preservation**: `idealGasPressure2D`, `pressureAvg2D`, `ecFlux2D`,
  `isKineticEnergyPreservingEulerFlux_ecFlux2D`, `consInner_kineticEnergyGrad_ecFlux2D`.
- **Constant-$c_v$ reduction to Chandrashekar's flux**:
  `neg_geomMean_sq_mul_arithMean_inv_add_arithMean`, `entropySlope_const_cv`,
  `energySlope_const_cv`, `ecFlux2D_const_cv_eq_chandrashekarEulerFlux`,
  `exactECFluxXCons_const_cv_eq_chandrashekarEulerFluxFin`,
  `exactECFluxYCons_const_cv_eq_chandrashekarEulerFluxFin`.
- **Dissipative entropy-stable fluxes**: `matrixDissFluxXCons`, `matrixDissFluxYCons`,
  `isEntropyStableFlux_matrixDissFluxXCons`, `isEntropyStableFlux_matrixDissFluxYCons`,
  `laxFriedrichsECFluxXCons`, `laxFriedrichsECFluxYCons`,
  `isConsistentFlux_laxFriedrichsECFluxXCons`, `isConsistentFlux_laxFriedrichsECFluxYCons`,
  `laxFriedrichsECFluxXCons_zero`, `laxFriedrichsECFluxYCons_zero`,
  `laxFriedrichsECFluxXCons_swap`, `laxFriedrichsECFluxYCons_swap`,
  `tadmor_jump_laxFriedrichsECFluxXCons`, `tadmor_jump_laxFriedrichsECFluxYCons`,
  `isEntropyStableFlux_laxFriedrichsECFluxXCons`, `isEntropyStableFlux_laxFriedrichsECFluxYCons`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2403.16882v1`):
- Section 3.3 (`\label{theorem:consistency}`: `ecFluxXPrim_self_of_tendsto`,
  `ecFluxYPrim_self_of_tendsto`, `isConsistentFlux_ecFluxXCons`, `isConsistentFlux_ecFluxYCons`,
  `isConsistentFlux_exactECFluxXCons_of_deriv`, `isConsistentFlux_exactECFluxYCons_of_deriv`;
  Theorem 2: `isKineticEnergyPreservingEulerFlux_ecFlux2D`; Remark 1,
  `\label{eq:flux-ec-energy-2}`--`\label{eq:flux-ec-energy-3}`:
  `ecFlux2D_const_cv_eq_chandrashekarEulerFlux`).
- Section 3.6: matrix-dissipation
  and local Lax--Friedrichs scalar-dissipation entropy-stable fluxes.

## Formalization Notes

None.
-/

public section

open Filter Set Topology NumericalAnalysis.SummationByParts
open scoped Matrix

namespace Papers.arxiv_2403_16882

noncomputable section

/-! ### 1. Consistency and Diagonal Continuity of the Entropy-Conservative Flux -/

/-- Diagonal limit of `dividedDiff f df`: if `f` has derivative `df` on a neighborhood of `T` and
`df` is continuous at `T`, then `dividedDiff f df TL TR → df T` as `(TL, TR) → (T, T)`. -/
theorem tendsto_dividedDiff_diag {f df : ℝ → ℝ} {T : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 T) (hderiv : ∀ τ ∈ U, HasDerivAt f (df τ) τ) (hdf : ContinuousAt df T) :
    Tendsto (Function.uncurry (dividedDiff f df)) (𝓝 (T, T)) (𝓝 (df T)) := by
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ₂, hδ₂, hballC⟩ := Metric.continuousAt_iff.mp hdf ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨TL, TR⟩ hdist
  have hTL : dist TL T < min δ₁ δ₂ := lt_of_le_of_lt (le_max_left _ _) hdist
  have hTR : dist TR T < min δ₁ δ₂ := lt_of_le_of_lt (le_max_right _ _) hdist
  have hball : ∀ {δ : ℝ}, dist TL T < δ → dist TR T < δ →
      ∀ τ ∈ Icc (min TL TR) (max TL TR), dist τ T < δ := fun h1 h2 τ hτ ↦ by
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    exact ⟨lt_of_lt_of_le (lt_min h1.1 h2.1) (by linarith [hτ.1, min_sub_sub_right TL TR T]),
      lt_of_le_of_lt (by linarith [hτ.2, max_sub_sub_right TL TR T]) (max_lt h1.2 h2.2)⟩
  have hsubU : uIcc TL TR ⊆ U := fun τ hτ ↦ hballU
    (hball (lt_of_lt_of_le hTL (min_le_left _ _)) (lt_of_lt_of_le hTR (min_le_left _ _)) τ hτ)
  dsimp only [Function.uncurry]
  by_cases hEq : TR = TL
  · subst hEq; rw [dividedDiff_self]; exact hballC (lt_of_lt_of_le hTL (min_le_right _ _))
  · obtain ⟨c, hc, hjump⟩ := exists_mvt_slope
      (fun τ hτ ↦ (hderiv τ (hsubU hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hderiv τ (hsubU (Ioo_subset_Icc_self hτ)))
    rw [dividedDiff_of_ne f df hEq]; simp only [jump_apply] at hjump
    rw [hjump, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hEq)]
    exact hballC (hball (lt_of_lt_of_le hTL (min_le_right _ _))
      (lt_of_lt_of_le hTR (min_le_right _ _)) c hc)

private lemma eq_of_tendsto_nhds_diag {q : ℝ → ℝ → ℝ} {T l : ℝ}
    (hq : Tendsto (Function.uncurry q) (𝓝 (T, T)) (𝓝 l)) : q T T = l :=
  tendsto_nhds_unique (tendsto_pure_nhds (Function.uncurry q) (T, T))
    (hq.mono_left (pure_le_nhds (T, T)))

/-- Consistency in primitive variables ($x$-direction): if `q1` and `q2` converge to $c_v(T) / T$
and $c_v(T)$ as $(T_-, T_+) \to (T, T)$, then the $x$-direction numerical flux agrees with the
physical Euler flux on identical states $(\mathbf{z}, \mathbf{z})$. -/
theorem ecFluxXPrim_self_of_tendsto (k m : ℝ) (εInt cv : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {z : Fin 4 → ℝ} (hz : z ∈ admissiblePrimSet)
    (hq1 : Tendsto (Function.uncurry q1) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3) / z 3)))
    (hq2 : Tendsto (Function.uncurry q2) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3)))) :
    ecFluxXPrim k m εInt q1 q2 z z = eulerFluxXPrim k m εInt z :=
  ecFluxXPrim_self_of_diag_eq k m εInt hz
    (by rw [eq_of_tendsto_nhds_diag hq1, eq_of_tendsto_nhds_diag hq2])

/-- Consistency in primitive variables ($y$-direction): if `q1` and `q2` converge to $c_v(T) / T$
and $c_v(T)$ as $(T_-, T_+) \to (T, T)$, then the $y$-direction numerical flux agrees with the
physical Euler flux on identical states $(\mathbf{z}, \mathbf{z})$. -/
theorem ecFluxYPrim_self_of_tendsto (k m : ℝ) (εInt cv : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {z : Fin 4 → ℝ} (hz : z ∈ admissiblePrimSet)
    (hq1 : Tendsto (Function.uncurry q1) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3) / z 3)))
    (hq2 : Tendsto (Function.uncurry q2) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3)))) :
    ecFluxYPrim k m εInt q1 q2 z z = eulerFluxYPrim k m εInt z :=
  ecFluxYPrim_self_of_diag_eq k m εInt hz
    (by rw [eq_of_tendsto_nhds_diag hq1, eq_of_tendsto_nhds_diag hq2])

private lemma tendsto_arithMean_of_tendsto {α : Type*} {l : Filter α} {f g : α → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 a)) :
    Tendsto (fun x ↦ arithMean (f x) (g x)) l (𝓝 a) := by
  have h := (hf.add hg).div_const (2 : ℝ); rw [show (a + a) / 2 = a by ring] at h
  exact h.congr fun x ↦ (arithMean_apply (f x) (g x)).symm

private lemma tendsto_coord_fst (i : Fin 4) (z : Fin 4 → ℝ) :
    Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.1 i) (𝓝 (z, z)) (𝓝 (z i)) :=
  ((continuous_apply i).comp continuous_fst).continuousAt

private lemma tendsto_coord_snd (i : Fin 4) (z : Fin 4 → ℝ) :
    Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.2 i) (𝓝 (z, z)) (𝓝 (z i)) :=
  ((continuous_apply i).comp continuous_snd).continuousAt

private lemma tendsto_invTempAvg_diag {z : Fin 4 → ℝ} (hT : 0 < z 3) :
    Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ arithMean (1 / p.1 3) (1 / p.2 3))
      (𝓝 (z, z)) (𝓝 (1 / z 3)) :=
  tendsto_arithMean_of_tendsto
    (tendsto_const_nhds (x := (1 : ℝ)).div (tendsto_coord_fst 3 z) hT.ne')
    (tendsto_const_nhds (x := (1 : ℝ)).div (tendsto_coord_snd 3 z) hT.ne')

private lemma tendsto_logMean_density {z : Fin 4 → ℝ} (hρ : 0 < z 0) :
    Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ Real.logarithmicMean (p.1 0) (p.2 0))
      (𝓝 (z, z)) (𝓝 (z 0)) := by
  have hcont : ContinuousAt (Function.uncurry Real.logarithmicMean) (z 0, z 0) :=
    Real.continuousOn_logarithmicMean.continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hρ, hρ⟩)
  have h := hcont.tendsto.comp ((tendsto_coord_fst 0 z).prodMk_nhds (tendsto_coord_snd 0 z))
  rwa [Function.uncurry, Real.logarithmicMean_self hρ.le] at h

private lemma tendsto_pressureAvg_diag (k m : ℝ) {z : Fin 4 → ℝ} (hT : 0 < z 3) :
    Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ pressureAvg k m (p.1 0) (p.2 0) (p.1 3) (p.2 3))
      (𝓝 (z, z)) (𝓝 (idealGasPressure k m (z 0) (z 3))) := by
  have hmul := (tendsto_const_nhds (x := k / m)).mul
    ((tendsto_arithMean_of_tendsto (tendsto_coord_fst 0 z) (tendsto_coord_snd 0 z)).div
      (tendsto_invTempAvg_diag hT) (one_div_ne_zero hT.ne'))
  rw [show (k / m) * (z 0 / (1 / z 3)) = idealGasPressure k m (z 0) (z 3) by
    rw [idealGasPressure_apply]; field_simp [hT.ne']] at hmul
  exact hmul.congr fun p ↦ (pressureAvg_apply ..).symm

private lemma tendsto_ecEnergyFlux_diag {εInt cv : ℝ → ℝ} {q1 q2 : ℝ → ℝ → ℝ}
    {fRho fMx fMy : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} {lRho lMx lMy : ℝ} {z : Fin 4 → ℝ}
    (hT : 0 < z 3) (hε : ContinuousAt εInt (z 3))
    (hq1 : Tendsto (Function.uncurry q1) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3) / z 3)))
    (hq2 : Tendsto (Function.uncurry q2) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3))))
    (hfRho : Tendsto fRho (𝓝 (z, z)) (𝓝 lRho)) (hfMx : Tendsto fMx (𝓝 (z, z)) (𝓝 lMx))
    (hfMy : Tendsto fMy (𝓝 (z, z)) (𝓝 lMy)) :
    Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecEnergyFlux (fRho p) (fMx p) (fMy p) (p.1 1) (p.2 1) (p.1 2) (p.2 2)
        (εInt (p.1 3)) (εInt (p.2 3)) (p.1 3) (p.2 3) (q1 (p.1 3) (p.2 3)) (q2 (p.1 3) (p.2 3)))
      (𝓝 (z, z)) (𝓝 (lRho * (εInt (z 3) - (z 1 ^ 2 + z 2 ^ 2) / 2) + z 1 * lMx + z 2 * lMy)) := by
  have hTpair := (tendsto_coord_fst 3 z).prodMk_nhds (tendsto_coord_snd 3 z)
  have hgeoSq : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ geomMean (p.1 3) (p.2 3) ^ 2)
      (𝓝 (z, z)) (𝓝 (z 3 ^ 2)) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_coord_fst 3 z).mul (tendsto_coord_snd 3 z))).pow 2
    rw [Real.sq_sqrt (mul_nonneg hT.le hT.le), ← sq] at h
    exact h.congr fun p ↦ by simp only [Function.comp_apply, geomMean_apply]
  have hdiff : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      q1 (p.1 3) (p.2 3) - arithMean (1 / p.1 3) (1 / p.2 3) * q2 (p.1 3) (p.2 3))
      (𝓝 (z, z)) (𝓝 0) := by
    have h := (hq1.comp hTpair).sub ((tendsto_invTempAvg_diag hT).mul (hq2.comp hTpair))
    rwa [show cv (z 3) / z 3 - 1 / z 3 * cv (z 3) = 0 by ring] at h
  have hεAvg := tendsto_arithMean_of_tendsto (hε.tendsto.comp (tendsto_coord_fst 3 z))
    (hε.tendsto.comp (tendsto_coord_snd 3 z))
  have hvx2 := tendsto_arithMean_of_tendsto ((tendsto_coord_fst 1 z).pow 2)
    ((tendsto_coord_snd 1 z).pow 2)
  have hvy2 := tendsto_arithMean_of_tendsto ((tendsto_coord_fst 2 z).pow 2)
    ((tendsto_coord_snd 2 z).pow 2)
  have hcomb := ((((hfRho.mul hgeoSq).mul hdiff).add
    (hfRho.mul (hεAvg.sub ((hvx2.add hvy2).div_const 2)))).add
    ((tendsto_arithMean_of_tendsto (tendsto_coord_fst 1 z) (tendsto_coord_snd 1 z)).mul hfMx)).add
    ((tendsto_arithMean_of_tendsto (tendsto_coord_fst 2 z) (tendsto_coord_snd 2 z)).mul hfMy)
  rw [show ((lRho * z 3 ^ 2 * 0 + lRho * (εInt (z 3) - (z 1 ^ 2 + z 2 ^ 2) / 2)) +
      z 1 * lMx) + z 2 * lMy =
      lRho * (εInt (z 3) - (z 1 ^ 2 + z 2 ^ 2) / 2) + z 1 * lMx + z 2 * lMy by ring] at hcomb
  exact hcomb.congr fun p ↦ (ecEnergyFlux_apply ..).symm

/-- Full diagonal continuity of `ecFluxXPrim` as $(\mathbf{z}_-, \mathbf{z}_+) \to
(\mathbf{z}, \mathbf{z})$ under the diagonal slope limits and continuity of
$\varepsilon_{\mathrm{int}}$ at $T$. -/
theorem tendsto_ecFluxXPrim_diag (k m : ℝ) (εInt cv : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {z : Fin 4 → ℝ} (hz : z ∈ admissiblePrimSet) (hε : ContinuousAt εInt (z 3))
    (hq1 : Tendsto (Function.uncurry q1) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3) / z 3)))
    (hq2 : Tendsto (Function.uncurry q2) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3)))) :
    Tendsto (Function.uncurry (ecFluxXPrim k m εInt q1 q2))
      (𝓝 (z, z)) (𝓝 (eulerFluxXPrim k m εInt z)) := by
  rw [mem_admissiblePrimSet] at hz
  have hvx := tendsto_arithMean_of_tendsto (tendsto_coord_fst 1 z) (tendsto_coord_snd 1 z)
  have hvy := tendsto_arithMean_of_tendsto (tendsto_coord_fst 2 z) (tendsto_coord_snd 2 z)
  have hf0 : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecFluxXPrim k m εInt q1 q2 p.1 p.2 0) (𝓝 (z, z)) (𝓝 (eulerFluxXPrim k m εInt z 0)) := by
    rw [eulerFluxXPrim_zero]
    exact ((tendsto_logMean_density hz.1).mul hvx).congr fun p ↦ (ecFluxXPrim_zero ..).symm
  have hf1 : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecFluxXPrim k m εInt q1 q2 p.1 p.2 1) (𝓝 (z, z)) (𝓝 (eulerFluxXPrim k m εInt z 1)) := by
    have h := (hf0.mul hvx).add (tendsto_pressureAvg_diag k m hz.2)
    rw [show eulerFluxXPrim k m εInt z 0 * z 1 + idealGasPressure k m (z 0) (z 3) =
      eulerFluxXPrim k m εInt z 1 by simp only [eulerFluxXPrim_zero, eulerFluxXPrim_one]; ring] at h
    exact h.congr fun p ↦ by simp only [ecFluxXPrim_zero, ecFluxXPrim_one]
  have hf2 : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecFluxXPrim k m εInt q1 q2 p.1 p.2 2) (𝓝 (z, z)) (𝓝 (eulerFluxXPrim k m εInt z 2)) := by
    have h := hf0.mul hvy
    rw [show eulerFluxXPrim k m εInt z 0 * z 2 = eulerFluxXPrim k m εInt z 2 by
      simp only [eulerFluxXPrim_zero, eulerFluxXPrim_two]] at h
    exact h.congr fun p ↦ by simp only [ecFluxXPrim_zero, ecFluxXPrim_two]
  have hf3 : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecFluxXPrim k m εInt q1 q2 p.1 p.2 3) (𝓝 (z, z)) (𝓝 (eulerFluxXPrim k m εInt z 3)) := by
    have h := tendsto_ecEnergyFlux_diag hz.2 hε hq1 hq2 hf0 hf1 hf2
    rw [show eulerFluxXPrim k m εInt z 0 * (εInt (z 3) - (z 1 ^ 2 + z 2 ^ 2) / 2) +
        z 1 * eulerFluxXPrim k m εInt z 1 + z 2 * eulerFluxXPrim k m εInt z 2 =
        eulerFluxXPrim k m εInt z 3 by
      simp only [eulerFluxXPrim_zero, eulerFluxXPrim_one, eulerFluxXPrim_two,
        eulerFluxXPrim_three, totalEnergyOfPrim_apply]; ring] at h
    exact h.congr fun p ↦ by
      simp only [ecFluxXPrim_zero, ecFluxXPrim_one, ecFluxXPrim_two, ecFluxXPrim_three]
  rw [tendsto_pi_nhds]; intro i; fin_cases i <;> assumption

/-- Full diagonal continuity of `ecFluxYPrim` as $(\mathbf{z}_-, \mathbf{z}_+) \to
(\mathbf{z}, \mathbf{z})$ under the diagonal slope limits and continuity of
$\varepsilon_{\mathrm{int}}$ at $T$. -/
theorem tendsto_ecFluxYPrim_diag (k m : ℝ) (εInt cv : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {z : Fin 4 → ℝ} (hz : z ∈ admissiblePrimSet) (hε : ContinuousAt εInt (z 3))
    (hq1 : Tendsto (Function.uncurry q1) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3) / z 3)))
    (hq2 : Tendsto (Function.uncurry q2) (𝓝 (z 3, z 3)) (𝓝 (cv (z 3)))) :
    Tendsto (Function.uncurry (ecFluxYPrim k m εInt q1 q2))
      (𝓝 (z, z)) (𝓝 (eulerFluxYPrim k m εInt z)) := by
  rw [mem_admissiblePrimSet] at hz
  have hvx := tendsto_arithMean_of_tendsto (tendsto_coord_fst 1 z) (tendsto_coord_snd 1 z)
  have hvy := tendsto_arithMean_of_tendsto (tendsto_coord_fst 2 z) (tendsto_coord_snd 2 z)
  have hf0 : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecFluxYPrim k m εInt q1 q2 p.1 p.2 0) (𝓝 (z, z)) (𝓝 (eulerFluxYPrim k m εInt z 0)) := by
    rw [eulerFluxYPrim_zero]
    exact ((tendsto_logMean_density hz.1).mul hvy).congr fun p ↦ (ecFluxYPrim_zero ..).symm
  have hf1 : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecFluxYPrim k m εInt q1 q2 p.1 p.2 1) (𝓝 (z, z)) (𝓝 (eulerFluxYPrim k m εInt z 1)) := by
    have h := hf0.mul hvx
    rw [show eulerFluxYPrim k m εInt z 0 * z 1 = eulerFluxYPrim k m εInt z 1 by
      simp only [eulerFluxYPrim_zero, eulerFluxYPrim_one]; ring] at h
    exact h.congr fun p ↦ by simp only [ecFluxYPrim_zero, ecFluxYPrim_one]
  have hf2 : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecFluxYPrim k m εInt q1 q2 p.1 p.2 2) (𝓝 (z, z)) (𝓝 (eulerFluxYPrim k m εInt z 2)) := by
    have h := (hf0.mul hvy).add (tendsto_pressureAvg_diag k m hz.2)
    rw [show eulerFluxYPrim k m εInt z 0 * z 2 + idealGasPressure k m (z 0) (z 3) =
      eulerFluxYPrim k m εInt z 2 by simp only [eulerFluxYPrim_zero, eulerFluxYPrim_two]; ring] at h
    exact h.congr fun p ↦ by simp only [ecFluxYPrim_zero, ecFluxYPrim_two]
  have hf3 : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      ecFluxYPrim k m εInt q1 q2 p.1 p.2 3) (𝓝 (z, z)) (𝓝 (eulerFluxYPrim k m εInt z 3)) := by
    have h := tendsto_ecEnergyFlux_diag hz.2 hε hq1 hq2 hf0 hf1 hf2
    rw [show eulerFluxYPrim k m εInt z 0 * (εInt (z 3) - (z 1 ^ 2 + z 2 ^ 2) / 2) +
        z 1 * eulerFluxYPrim k m εInt z 1 + z 2 * eulerFluxYPrim k m εInt z 2 =
        eulerFluxYPrim k m εInt z 3 by
      simp only [eulerFluxYPrim_zero, eulerFluxYPrim_one, eulerFluxYPrim_two,
        eulerFluxYPrim_three, totalEnergyOfPrim_apply]; ring] at h
    exact h.congr fun p ↦ by
      simp only [ecFluxYPrim_zero, ecFluxYPrim_one, ecFluxYPrim_two, ecFluxYPrim_three]
  rw [tendsto_pi_nhds]; intro i; fin_cases i <;> assumption

/-- Consistency in conservative variables ($x$-direction): `ecFluxXCons` is a consistent numerical
flux (`IsConsistentFlux`) on `Ω` under the diagonal slope limit hypotheses. -/
theorem isConsistentFlux_ecFluxXCons (k m : ℝ) (cv tempOfEnergy : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {Ω : Set (Fin 4 → ℝ)} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hq1 : ∀ u ∈ Ω, let T := tempOfEnergy (consSpecificInternalEnergy u)
      Tendsto (Function.uncurry q1) (𝓝 (T, T)) (𝓝 (cv T / T)))
    (hq2 : ∀ u ∈ Ω, let T := tempOfEnergy (consSpecificInternalEnergy u)
      Tendsto (Function.uncurry q2) (𝓝 (T, T)) (𝓝 (cv T))) :
    IsConsistentFlux Ω (eulerFluxXCons k m tempOfEnergy)
      (ecFluxXCons k m tempOfEnergy q1 q2) := fun u hu ↦
  ecFluxXCons_self_of_diag_eq k m tempOfEnergy (hρ u hu) (hT u hu)
    (by rw [eq_of_tendsto_nhds_diag (hq1 u hu), eq_of_tendsto_nhds_diag (hq2 u hu)])

/-- Consistency in conservative variables ($y$-direction): `ecFluxYCons` is a consistent numerical
flux (`IsConsistentFlux`) on `Ω` under the diagonal slope limit hypotheses. -/
theorem isConsistentFlux_ecFluxYCons (k m : ℝ) (cv tempOfEnergy : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {Ω : Set (Fin 4 → ℝ)} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hq1 : ∀ u ∈ Ω, let T := tempOfEnergy (consSpecificInternalEnergy u)
      Tendsto (Function.uncurry q1) (𝓝 (T, T)) (𝓝 (cv T / T)))
    (hq2 : ∀ u ∈ Ω, let T := tempOfEnergy (consSpecificInternalEnergy u)
      Tendsto (Function.uncurry q2) (𝓝 (T, T)) (𝓝 (cv T))) :
    IsConsistentFlux Ω (eulerFluxYCons k m tempOfEnergy)
      (ecFluxYCons k m tempOfEnergy q1 q2) := fun u hu ↦
  ecFluxYCons_self_of_diag_eq k m tempOfEnergy (hρ u hu) (hT u hu)
    (by rw [eq_of_tendsto_nhds_diag (hq1 u hu), eq_of_tendsto_nhds_diag (hq2 u hu)])

/-- Consistency of `exactECFluxXCons` deduced from `isConsistentFlux_ecFluxXCons` and
`tendsto_dividedDiff_diag` whenever $\eta'(T) = c_v(T)/T$, $\varepsilon_{\mathrm{int}}'(T) =
c_v(T)$, and $c_v$ is continuous on a neighborhood `U` of recovered temperatures. -/
theorem isConsistentFlux_exactECFluxXCons_of_deriv (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {Ω : Set (Fin 4 → ℝ)} {U : Set ℝ} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hU : ∀ u ∈ Ω, U ∈ 𝓝 (tempOfEnergy (consSpecificInternalEnergy u)))
    (hη : ∀ τ ∈ U, HasDerivAt η (cv τ / τ) τ) (hε : ∀ τ ∈ U, HasDerivAt εInt (cv τ) τ)
    (hcv : ContinuousOn cv U) :
    IsConsistentFlux Ω (eulerFluxXCons k m tempOfEnergy)
      (exactECFluxXCons k m εInt η cv tempOfEnergy) := by
  rw [exactECFluxXCons_def, entropySlope_def, energySlope_def]
  exact isConsistentFlux_ecFluxXCons k m cv tempOfEnergy hρ hT
    (fun u hu ↦ tendsto_dividedDiff_diag (hU u hu) hη
      ((hcv.continuousAt (hU u hu)).div continuousAt_id (hT u hu).ne'))
    (fun u hu ↦ tendsto_dividedDiff_diag (hU u hu) hε (hcv.continuousAt (hU u hu)))

/-- Consistency of `exactECFluxYCons` deduced from `isConsistentFlux_ecFluxYCons` and
`tendsto_dividedDiff_diag` whenever $\eta'(T) = c_v(T)/T$, $\varepsilon_{\mathrm{int}}'(T) =
c_v(T)$, and $c_v$ is continuous on a neighborhood `U` of recovered temperatures. -/
theorem isConsistentFlux_exactECFluxYCons_of_deriv (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {Ω : Set (Fin 4 → ℝ)} {U : Set ℝ} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hU : ∀ u ∈ Ω, U ∈ 𝓝 (tempOfEnergy (consSpecificInternalEnergy u)))
    (hη : ∀ τ ∈ U, HasDerivAt η (cv τ / τ) τ) (hε : ∀ τ ∈ U, HasDerivAt εInt (cv τ) τ)
    (hcv : ContinuousOn cv U) :
    IsConsistentFlux Ω (eulerFluxYCons k m tempOfEnergy)
      (exactECFluxYCons k m εInt η cv tempOfEnergy) := by
  rw [exactECFluxYCons_def, entropySlope_def, energySlope_def]
  exact isConsistentFlux_ecFluxYCons k m cv tempOfEnergy hρ hT
    (fun u hu ↦ tendsto_dividedDiff_diag (hU u hu) hη
      ((hcv.continuousAt (hU u hu)).div continuousAt_id (hT u hu).ne'))
    (fun u hu ↦ tendsto_dividedDiff_diag (hU u hu) hε (hcv.continuousAt (hU u hu)))

/-! ### 2. Kinetic-Energy Preservation -/

/-- Physical 2D ideal-gas pressure on conservative tuples
$\mathbf{u} = (\rho, \mathbf{m}, E) \in \mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}$. -/
def idealGasPressure2D (k m : ℝ) (tempOfEnergy : ℝ → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  idealGasPressure k m u.1
    (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin u)))
theorem idealGasPressure2D_def (k m : ℝ) (tempOfEnergy : ℝ → ℝ) :
    idealGasPressure2D k m tempOfEnergy = fun u ↦ idealGasPressure k m u.1
      (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin u))) := by rfl
@[simp, grind =] theorem idealGasPressure2D_apply (k m : ℝ) (tempOfEnergy : ℝ → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : idealGasPressure2D k m tempOfEnergy u =
    idealGasPressure k m u.1
      (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin u))) := by rfl

/-- Consistent symmetric two-point pressure average on 2D conservative tuples. -/
def pressureAvg2D (k m : ℝ) (tempOfEnergy : ℝ → ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  pressureAvg k m uL.1 uR.1
    (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin uL)))
    (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin uR)))
theorem pressureAvg2D_def (k m : ℝ) (tempOfEnergy : ℝ → ℝ) : pressureAvg2D k m tempOfEnergy =
    fun uL uR ↦ pressureAvg k m uL.1 uR.1
      (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin uL)))
      (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin uR))) := by rfl
@[simp, grind =] theorem pressureAvg2D_apply (k m : ℝ) (tempOfEnergy : ℝ → ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : pressureAvg2D k m tempOfEnergy uL uR =
    pressureAvg k m uL.1 uR.1
      (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin uL)))
      (tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin uR))) := by rfl

/-- Directional 2D entropy-conservative numerical flux on conservative tuples
$\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}$. -/
def ecFlux2D (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) (j : Fin 2)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  CompressibleEuler.finToCons (if j = 0 then
    ecFluxXCons k m tempOfEnergy q1 q2 (CompressibleEuler.consToFin uL)
      (CompressibleEuler.consToFin uR)
  else ecFluxYCons k m tempOfEnergy q1 q2 (CompressibleEuler.consToFin uL)
    (CompressibleEuler.consToFin uR))
theorem ecFlux2D_def (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) :
    ecFlux2D k m tempOfEnergy q1 q2 = fun j uL uR ↦ CompressibleEuler.finToCons (if j = 0 then
      ecFluxXCons k m tempOfEnergy q1 q2 (CompressibleEuler.consToFin uL)
        (CompressibleEuler.consToFin uR)
    else ecFluxYCons k m tempOfEnergy q1 q2 (CompressibleEuler.consToFin uL)
      (CompressibleEuler.consToFin uR)) := by rfl
@[simp, grind =] theorem ecFlux2D_zero (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ecFlux2D k m tempOfEnergy q1 q2 0 uL uR =
    CompressibleEuler.finToCons (ecFluxXCons k m tempOfEnergy q1 q2
      (CompressibleEuler.consToFin uL) (CompressibleEuler.consToFin uR)) := by simp [ecFlux2D_def]
@[simp, grind =] theorem ecFlux2D_one (k m : ℝ) (tempOfEnergy : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ecFlux2D k m tempOfEnergy q1 q2 1 uL uR =
    CompressibleEuler.finToCons (ecFluxYCons k m tempOfEnergy q1 q2
      (CompressibleEuler.consToFin uL) (CompressibleEuler.consToFin uR)) := by simp [ecFlux2D_def]

private lemma consVelX_consToFin (u : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    consVelX (CompressibleEuler.consToFin u) = CompressibleEuler.velocityOfCons u 0 := by
  rw [consVelX_apply, CompressibleEuler.velocityOfCons_apply, CompressibleEuler.consToFin_zero_idx]
  exact congrArg (· / u.1) (CompressibleEuler.consToFin_momentum_idx u 0)

private lemma consVelY_consToFin (u : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    consVelY (CompressibleEuler.consToFin u) = CompressibleEuler.velocityOfCons u 1 := by
  rw [consVelY_apply, CompressibleEuler.velocityOfCons_apply, CompressibleEuler.consToFin_zero_idx]
  exact congrArg (· / u.1) (CompressibleEuler.consToFin_momentum_idx u 1)

private lemma fin2_ext {v w : EuclideanSpace ℝ (Fin 2)} (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    v = w := by ext ⟨_ | _ | i, hi⟩; exacts [h0, h1, by omega]

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | n, hn⟩; exacts [Or.inl rfl, Or.inr rfl, by omega]

/-- Kinetic-energy preservation: for any slope functions `q1` and `q2`, the two-point numerical
flux `ecFlux2D` paired with `pressureAvg2D` is kinetic-energy-preserving in the Jameson--Ranocha
sense on the positive-density, positive-temperature domain. -/
theorem isKineticEnergyPreservingEulerFlux_ecFlux2D (k m : ℝ) (tempOfEnergy : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) :
    IsKineticEnergyPreservingEulerFlux
      {u : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ |
        0 < u.1 ∧ 0 < tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin u))}
      (idealGasPressure2D k m tempOfEnergy) (ecFlux2D k m tempOfEnergy q1 q2)
      (pressureAvg2D k m tempOfEnergy) := by
  rw [isKineticEnergyPreservingEulerFlux_iff]
  refine ⟨fun u hu ↦ pressureAvg_self k m u.1 hu.2.ne',
    fun uL _ uR _ ↦ pressureAvg_comm k m _ _ _ _, ?_, ?_⟩
  · intro j uL _ uR _; rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp only [ecFlux2D_zero, finToCons_two_fst, ecFluxXCons_zero,
        CompressibleEuler.consToFin_zero_idx, Real.logarithmicMean_comm uL.1 uR.1,
        arithMean_comm (consVelX _) (consVelX _)]
    · simp only [ecFlux2D_one, finToCons_two_fst, ecFluxYCons_zero,
        CompressibleEuler.consToFin_zero_idx, Real.logarithmicMean_comm uL.1 uR.1,
        arithMean_comm (consVelY _) (consVelY _)]
  · intro j uL _ uR _; rcases fin2_eq_zero_or_one j with rfl | rfl
    · refine fin2_ext ?_ ?_
      · simp only [ecFlux2D_zero, finToCons_two_mom_zero, finToCons_two_fst, ecFluxXCons_zero,
          ecFluxXCons_one, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
          pressureAvg2D_apply, CompressibleEuler.consToFin_zero_idx, consVelX_consToFin,
          arithMean_apply, ↓reduceIte, mul_one]; ring
      · simp only [ecFlux2D_zero, finToCons_two_mom_one, finToCons_two_fst, ecFluxXCons_zero,
          ecFluxXCons_two, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
          consVelX_consToFin, consVelY_consToFin, arithMean_apply, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, ↓reduceIte, mul_zero, add_zero]; ring
    · refine fin2_ext ?_ ?_
      · simp only [ecFlux2D_one, finToCons_two_mom_zero, finToCons_two_fst, ecFluxYCons_zero,
          ecFluxYCons_one, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
          consVelX_consToFin, consVelY_consToFin, arithMean_apply, Fin.zero_eq_one_iff,
          Nat.reduceEqDiff, ↓reduceIte, mul_zero, add_zero]; ring
      · simp only [ecFlux2D_one, finToCons_two_mom_one, finToCons_two_fst, ecFluxYCons_zero,
          ecFluxYCons_two, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
          pressureAvg2D_apply, CompressibleEuler.consToFin_zero_idx, consVelY_consToFin,
          arithMean_apply, ↓reduceIte, mul_one]; ring

/-- Discrete kinetic-energy pairing: pairing the kinetic-energy gradient jump with `ecFlux2D`
cancels all advective terms and yields pure discrete pressure work. -/
theorem consInner_kineticEnergyGrad_ecFlux2D (k m : ℝ) (tempOfEnergy : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) (j : Fin 2) {uL uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (huL : 0 < uL.1 ∧
      0 < tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin uL)))
    (huR : 0 < uR.1 ∧
      0 < tempOfEnergy (consSpecificInternalEnergy (CompressibleEuler.consToFin uR))) :
    CompressibleEuler.consInner (kineticEnergyGrad uR - kineticEnergyGrad uL)
        (ecFlux2D k m tempOfEnergy q1 q2 j uL uR) =
      pressureAvg2D k m tempOfEnergy uL uR *
        (CompressibleEuler.velocityOfCons uR j - CompressibleEuler.velocityOfCons uL j) :=
  (isKineticEnergyPreservingEulerFlux_ecFlux2D k m tempOfEnergy q1
    q2).consInner_kineticEnergyGrad_sub j huL huR

/-! ### 3. Reduction to Chandrashekar's Flux for Constant Specific Heat -/

/-- Exact cancellation $-\{\!\{T\}\!\}_{\mathrm{geo}}^2 \{\!\{1 / T\}\!\} + \{\!\{T\}\!\} = 0$
for positive temperatures $T_-, T_+ > 0$. -/
theorem neg_geomMean_sq_mul_arithMean_inv_add_arithMean {TL TR : ℝ} (hTL : 0 < TL) (hTR : 0 < TR) :
    -(geomMean TL TR ^ 2 * arithMean (1 / TL) (1 / TR)) + arithMean TL TR = 0 := by
  rw [geomMean_sq hTL.le hTR.le, arithMean_apply, arithMean_apply]
  field_simp [hTL.ne', hTR.ne']; ring

/-- For constant specific heat $c_v$, the exact entropy slope reduces to
$c_v / \{\!\{T\}\!\}_{\mathrm{log}}$. -/
theorem entropySlope_const_cv (cv : ℝ) {Tref TL TR : ℝ} (hTref : 0 < Tref)
    (hTL : 0 < TL) (hTR : 0 < TR) :
    entropySlope (entropyIntegral (fun _ ↦ cv) Tref) (fun _ ↦ cv) TL TR =
      cv / Real.logarithmicMean TL TR := by
  rw [entropySlope_apply]
  by_cases hEq : TR = TL
  · subst hEq; rw [dividedDiff_self, Real.logarithmicMean_self hTL.le]
  · rw [dividedDiff_of_ne _ _ hEq, entropyIntegral_apply, entropyIntegral_apply]
    have hint : ∀ {T : ℝ}, 0 < T →
        ∫ τ in Tref..T, cv / τ = cv * (Real.log T - Real.log Tref) := fun {T} hT ↦ by
      calc ∫ τ in Tref..T, cv / τ
          = cv * ∫ τ in Tref..T, τ⁻¹ := intervalIntegral.integral_const_mul cv _
        _ = cv * Real.log (T / Tref) := by rw [integral_inv_of_pos hTref hT]
        _ = cv * (Real.log T - Real.log Tref) := by rw [Real.log_div hT.ne' hTref.ne']
    rw [hint hTL, hint hTR]
    have hlog := jump_log_eq_jump_div_logarithmicMean hTL hTR; simp only [jump_apply] at hlog
    have hLne : Real.logarithmicMean TL TR ≠ 0 := (Real.logarithmicMean_pos hTL hTR).ne'
    calc (cv * (Real.log TR - Real.log Tref) - cv * (Real.log TL - Real.log Tref)) / (TR - TL)
        = cv * (Real.log TR - Real.log TL) / (TR - TL) := by ring
      _ = cv * ((TR - TL) / Real.logarithmicMean TL TR) / (TR - TL) := by rw [hlog]
      _ = cv / Real.logarithmicMean TL TR := by field_simp [sub_ne_zero.mpr hEq, hLne]

/-- For constant specific heat $c_v$ ($\varepsilon_{\mathrm{int}}(T) = c_v T$), the exact energy
slope is identically $c_v$. -/
theorem energySlope_const_cv (cv TL TR : ℝ) :
    energySlope (fun T ↦ cv * T) (fun _ ↦ cv) TL TR = cv := by
  rw [energySlope_apply]
  by_cases hEq : TR = TL
  · subst hEq; rw [dividedDiff_self]
  · rw [dividedDiff_of_ne _ _ hEq]; field_simp [sub_ne_zero.mpr hEq]

private lemma logarithmicMean_inv_eq_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logarithmicMean a⁻¹ b⁻¹ = Real.logarithmicMean a b / (a * b) := by
  by_cases hab : a = b
  · subst hab
    rw [Real.logarithmicMean_self (inv_pos.mpr ha).le, Real.logarithmicMean_self ha.le]
    field_simp [ha.ne']
  · have hlog_ne : Real.log a - Real.log b ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hab (Real.log_injOn_pos ha hb h)
    have hneg_ne : -Real.log a - -Real.log b ≠ 0 := fun h ↦ hlog_ne (by linarith)
    rw [Real.logarithmicMean_of_pos_ne (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_injective.ne hab),
      Real.logarithmicMean_of_pos_ne ha hb hab, Real.log_inv, Real.log_inv]
    field_simp [ha.ne', hb.ne', hlog_ne, hneg_ne]; ring

private lemma specificInternalEnergy_pos_of_admissible {u : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hu : u ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    0 < consSpecificInternalEnergy (CompressibleEuler.consToFin u) := by
  have h1 := CompressibleEuler.internalEnergyOfCons_pos hu
  have h2 := internalEnergyOfCons_finToCons (u := CompressibleEuler.consToFin u)
    (by rw [CompressibleEuler.consToFin_zero_idx]; exact hu.1.ne')
  rw [CompressibleEuler.finToCons_consToFin, CompressibleEuler.consToFin_zero_idx] at h2
  rw [h2] at h1; exact pos_of_mul_pos_right h1 hu.1.le

private lemma chandrashekarBeta_const_cv {k m cv : ℝ} (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv)
    {u : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hu : u ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    chandrashekarBeta ((cv + k / m) / cv) u =
      (m / (2 * k)) * (consSpecificInternalEnergy (CompressibleEuler.consToFin u) / cv)⁻¹ := by
  have hint := internalEnergyOfCons_finToCons (u := CompressibleEuler.consToFin u)
    (by rw [CompressibleEuler.consToFin_zero_idx]; exact hu.1.ne')
  rw [CompressibleEuler.finToCons_consToFin, CompressibleEuler.consToFin_zero_idx] at hint
  rw [chandrashekarBeta_def, CompressibleEuler.eulerPressureOfCons_eq_mul_internalEnergyOfCons,
    hint, show (cv + k / m) / cv - 1 = (k / m) / cv by field_simp [hcv.ne']; ring]
  field_simp [hk.ne', hm.ne', hcv.ne', hu.1.ne', (specificInternalEnergy_pos_of_admissible hu).ne']

/-- Reduction to Chandrashekar's flux: for a calorically perfect gas with constant $c_v > 0$,
$k > 0$, $m > 0$, $T_{\mathrm{ref}} > 0$, and adiabatic index $\gamma = (c_v + k / m) / c_v$,
the exact entropy-conservative 2D flux coincides identically with
`NumericalAnalysis.SummationByParts.chandrashekarEulerFlux γ` on `eulerAdmissibleSet 2`. -/
theorem ecFlux2D_const_cv_eq_chandrashekarEulerFlux {k m cv Tref : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) (hTref : 0 < Tref) (j : Fin 2)
    {uL uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (huL : uL ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (huR : uR ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    let γ := (cv + k / m) / cv
    ecFlux2D k m (fun e ↦ e / cv)
        (entropySlope (entropyIntegral (fun _ ↦ cv) Tref) (fun _ ↦ cv))
        (energySlope (fun T ↦ cv * T) (fun _ ↦ cv)) j uL uR =
      chandrashekarEulerFlux γ j uL uR := by
  intro γ
  set q1 := entropySlope (entropyIntegral (fun _ ↦ cv) Tref) (fun _ ↦ cv)
  set q2 := energySlope (fun T ↦ cv * T) (fun _ ↦ cv)
  set TL := consSpecificInternalEnergy (CompressibleEuler.consToFin uL) / cv
  set TR := consSpecificInternalEnergy (CompressibleEuler.consToFin uR) / cv
  have hTL : 0 < TL := div_pos (specificInternalEnergy_pos_of_admissible huL) hcv
  have hTR : 0 < TR := div_pos (specificInternalEnergy_pos_of_admissible huR) hcv
  have hβL : chandrashekarBeta γ uL = (m / (2 * k)) * TL⁻¹ :=
    chandrashekarBeta_const_cv hk hm hcv huL
  have hβR : chandrashekarBeta γ uR = (m / (2 * k)) * TR⁻¹ :=
    chandrashekarBeta_const_cv hk hm hcv huR
  have hpAvg : pressureAvg k m uL.1 uR.1 TL TR = chandrashekarPressureAvg γ uL uR := by
    rw [pressureAvg_apply, arithMean_apply, arithMean_apply, chandrashekarPressureAvg_def, hβL, hβR]
    field_simp [hk.ne', hm.ne', hTL.ne', hTR.ne',
      (add_pos (inv_pos.mpr hTL) (inv_pos.mpr hTR)).ne']
  have hEterm : geomMean TL TR ^ 2 * (q1 TL TR - arithMean (1 / TL) (1 / TR) * q2 TL TR) +
        arithMean (consSpecificInternalEnergy (CompressibleEuler.consToFin uL))
          (consSpecificInternalEnergy (CompressibleEuler.consToFin uR)) =
      1 / (2 * (γ - 1) *
        Real.logarithmicMean (chandrashekarBeta γ uL) (chandrashekarBeta γ uR)) := by
    dsimp only [q1, q2]
    rw [hβL, hβR, Real.logarithmicMean_smul (by positivity), logarithmicMean_inv_eq_div_sq hTL hTR,
      entropySlope_const_cv cv hTref hTL hTR, energySlope_const_cv,
      show γ - 1 = (k / m) / cv by dsimp only [γ]; field_simp [hcv.ne']; ring,
      geomMean_sq hTL.le hTR.le,
      show consSpecificInternalEnergy (CompressibleEuler.consToFin uL) = cv * TL by
        dsimp only [TL]; field_simp [hcv.ne'],
      show consSpecificInternalEnergy (CompressibleEuler.consToFin uR) = cv * TR by
        dsimp only [TR]; field_simp [hcv.ne']]
    simp only [arithMean_apply]
    field_simp [hk.ne', hm.ne', hcv.ne', hTL.ne', hTR.ne', (Real.logarithmicMean_pos hTL hTR).ne']
    ring
  have hnorm : ∀ u : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ, ‖CompressibleEuler.velocityOfCons u‖ ^ 2 =
      CompressibleEuler.velocityOfCons u 0 ^ 2 + CompressibleEuler.velocityOfCons u 1 ^ 2 :=
    fun u ↦ by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  have hE_eq : ∀ fMass fMx fMy : ℝ,
      ecEnergyFlux fMass fMx fMy
        (CompressibleEuler.velocityOfCons uL 0) (CompressibleEuler.velocityOfCons uR 0)
        (CompressibleEuler.velocityOfCons uL 1) (CompressibleEuler.velocityOfCons uR 1)
        (consSpecificInternalEnergy (CompressibleEuler.consToFin uL))
        (consSpecificInternalEnergy (CompressibleEuler.consToFin uR)) TL TR (q1 TL TR) (q2 TL TR) =
      fMass * (1 / (2 * (γ - 1) *
            Real.logarithmicMean (chandrashekarBeta γ uL) (chandrashekarBeta γ uR)) -
          (4⁻¹ : ℝ) * (‖CompressibleEuler.velocityOfCons uL‖ ^ 2 +
            ‖CompressibleEuler.velocityOfCons uR‖ ^ 2)) +
        (2⁻¹ : ℝ) * (CompressibleEuler.velocityOfCons uL 0 +
          CompressibleEuler.velocityOfCons uR 0) * fMx +
        (2⁻¹ : ℝ) * (CompressibleEuler.velocityOfCons uL 1 +
          CompressibleEuler.velocityOfCons uR 1) * fMy := fun fMass fMx fMy ↦ by
    rw [ecEnergyFlux_apply, hnorm uL, hnorm uR, ← hEterm]; simp only [arithMean_apply]; ring
  have hfst : (ecFlux2D k m (fun e ↦ e / cv) q1 q2 j uL uR).1 =
      (chandrashekarEulerFlux γ j uL uR).1 := by
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp only [ecFlux2D_zero, finToCons_two_fst, ecFluxXCons_zero, chandrashekarEulerFlux_fst,
        CompressibleEuler.consToFin_zero_idx, consVelX_consToFin, arithMean_apply]; ring
    · simp only [ecFlux2D_one, finToCons_two_fst, ecFluxYCons_zero, chandrashekarEulerFlux_fst,
        CompressibleEuler.consToFin_zero_idx, consVelY_consToFin, arithMean_apply]; ring
  have hmom : (ecFlux2D k m (fun e ↦ e / cv) q1 q2 j uL uR).2.1 =
      (chandrashekarEulerFlux γ j uL uR).2.1 := by
    have h := (isKineticEnergyPreservingEulerFlux_ecFlux2D k m (fun e ↦ e / cv) q1 q2).momentum_eq
      j ⟨huL.1, hTL⟩ ⟨huR.1, hTR⟩
    rw [h, chandrashekarEulerFlux_momentum, hfst, pressureAvg2D_apply, hpAvg]
  refine Prod.ext hfst (Prod.ext hmom ?_)
  rw [chandrashekarEulerFlux_energy, ← hfst, ← hmom, PiLp.inner_apply, Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      ecFlux2D_zero, finToCons_two_fst, finToCons_two_mom_zero, finToCons_two_mom_one,
      finToCons_two_energy, ecFluxXCons_zero, ecFluxXCons_one, ecFluxXCons_two, ecFluxXCons_three,
      CompressibleEuler.consToFin_zero_idx, consVelX_consToFin, consVelY_consToFin]
    rw [hE_eq]; ring
  · simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      ecFlux2D_one, finToCons_two_fst, finToCons_two_mom_zero, finToCons_two_mom_one,
      finToCons_two_energy, ecFluxYCons_zero, ecFluxYCons_one, ecFluxYCons_two, ecFluxYCons_three,
      CompressibleEuler.consToFin_zero_idx, consVelX_consToFin, consVelY_consToFin]
    rw [hE_eq]; ring

/-- Coordinate-vector reduction of `exactECFluxXCons` to `chandrashekarEulerFluxFin` for constant
$c_v > 0$ on `CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem exactECFluxXCons_const_cv_eq_chandrashekarEulerFluxFin {k m cv Tref : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) (hTref : 0 < Tref) {qL qR : Fin 4 → ℝ}
    (hqL : qL ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hqR : qR ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2) :
    exactECFluxXCons k m (fun T ↦ cv * T) (entropyIntegral (fun _ ↦ cv) Tref) (fun _ ↦ cv)
        (fun e ↦ e / cv) qL qR = chandrashekarEulerFluxFin ((cv + k / m) / cv) 0 qL qR := by
  rcases hqL with ⟨uL, huL, rfl⟩; rcases hqR with ⟨uR, huR, rfl⟩
  have h := congrArg (CompressibleEuler.consToFin (d := 2))
    (ecFlux2D_const_cv_eq_chandrashekarEulerFlux hk hm hcv hTref 0 huL huR)
  simpa only [ecFlux2D_zero, exactECFluxXCons_apply, chandrashekarEulerFluxFin_apply,
    CompressibleEuler.consToFin_finToCons, CompressibleEuler.finToCons_consToFin] using h

/-- Coordinate-vector reduction of `exactECFluxYCons` to `chandrashekarEulerFluxFin` for constant
$c_v > 0$ on `CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem exactECFluxYCons_const_cv_eq_chandrashekarEulerFluxFin {k m cv Tref : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) (hTref : 0 < Tref) {qL qR : Fin 4 → ℝ}
    (hqL : qL ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hqR : qR ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2) :
    exactECFluxYCons k m (fun T ↦ cv * T) (entropyIntegral (fun _ ↦ cv) Tref) (fun _ ↦ cv)
        (fun e ↦ e / cv) qL qR = chandrashekarEulerFluxFin ((cv + k / m) / cv) 1 qL qR := by
  rcases hqL with ⟨uL, huL, rfl⟩; rcases hqR with ⟨uR, huR, rfl⟩
  have h := congrArg (CompressibleEuler.consToFin (d := 2))
    (ecFlux2D_const_cv_eq_chandrashekarEulerFlux hk hm hcv hTref 1 huL huR)
  simpa only [ecFlux2D_one, exactECFluxYCons_apply, chandrashekarEulerFluxFin_apply,
    CompressibleEuler.consToFin_finToCons, CompressibleEuler.finToCons_consToFin] using h

/-! ### 4. Dissipative Entropy-Stable Fluxes -/

/-- Matrix-dissipation entropy-stable flux $\mathbf{F}^{\mathrm{num},ES,x} =
\mathbf{F}^{\mathrm{num},EC,x} - \frac{1}{2} \mathbf{D} \llbracket \bm{\omega} \rrbracket$. -/
def matrixDissFluxXCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  entropyStableFlux (entropyVarsCons k m η tempOfEnergy)
    (exactECFluxXCons k m εInt η cv tempOfEnergy) D uL uR
theorem matrixDissFluxXCons_def (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :
    matrixDissFluxXCons k m εInt η cv tempOfEnergy D = entropyStableFlux
      (entropyVarsCons k m η tempOfEnergy) (exactECFluxXCons k m εInt η cv tempOfEnergy) D := by rfl
@[simp, grind =] theorem matrixDissFluxXCons_apply (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (uL uR : Fin 4 → ℝ) :
    matrixDissFluxXCons k m εInt η cv tempOfEnergy D uL uR =
      exactECFluxXCons k m εInt η cv tempOfEnergy uL uR - (2⁻¹ : ℝ) • (D uL uR *ᵥ
        (entropyVarsCons k m η tempOfEnergy uR - entropyVarsCons k m η tempOfEnergy uL)) := by rfl

/-- Matrix-dissipation entropy-stable flux $\mathbf{F}^{\mathrm{num},ES,y} =
\mathbf{F}^{\mathrm{num},EC,y} - \frac{1}{2} \mathbf{D} \llbracket \bm{\omega} \rrbracket$. -/
def matrixDissFluxYCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  entropyStableFlux (entropyVarsCons k m η tempOfEnergy)
    (exactECFluxYCons k m εInt η cv tempOfEnergy) D uL uR
theorem matrixDissFluxYCons_def (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :
    matrixDissFluxYCons k m εInt η cv tempOfEnergy D = entropyStableFlux
      (entropyVarsCons k m η tempOfEnergy) (exactECFluxYCons k m εInt η cv tempOfEnergy) D := by rfl
@[simp, grind =] theorem matrixDissFluxYCons_apply (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (uL uR : Fin 4 → ℝ) :
    matrixDissFluxYCons k m εInt η cv tempOfEnergy D uL uR =
      exactECFluxYCons k m εInt η cv tempOfEnergy uL uR - (2⁻¹ : ℝ) • (D uL uR *ᵥ
        (entropyVarsCons k m η tempOfEnergy uR - entropyVarsCons k m η tempOfEnergy uL)) := by rfl

/-- Entropy stability of `matrixDissFluxXCons` whenever the dissipation quadratic form is
nonnegative on entropy-variable jumps across `Ω`. -/
theorem isEntropyStableFlux_matrixDissFluxXCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {Ω : Set (Fin 4 → ℝ)}
    (hρ : ∀ u ∈ Ω, 0 < u 0) (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hE : ∀ u ∈ Ω, εInt (tempOfEnergy (consSpecificInternalEnergy u)) =
      consSpecificInternalEnergy u) (hD : ∀ uL ∈ Ω, ∀ uR ∈ Ω,
      0 ≤ (entropyVarsCons k m η tempOfEnergy uR - entropyVarsCons k m η tempOfEnergy uL) ⬝ᵥ
        (D uL uR *ᵥ (entropyVarsCons k m η tempOfEnergy uR -
          entropyVarsCons k m η tempOfEnergy uL))) :
    IsEntropyStableFlux Ω (eulerFluxXCons k m tempOfEnergy)
      (shiftedEntropyFluxXCons k m η tempOfEnergy) (entropyVarsCons k m η tempOfEnergy)
      (matrixDissFluxXCons k m εInt η cv tempOfEnergy D) := by
  have hEC := isEntropyConservativeFlux_exactECFluxXCons k m εInt η cv tempOfEnergy hρ hT hE
  rw [matrixDissFluxXCons_def]; exact ⟨isConsistentFlux_entropyStableFlux D hEC.isConsistent,
    fun uL huL uR huR ↦ entropyStableFlux_dotProduct_le_of_quad_nonneg hEC huL huR
      (hD uL huL uR huR)⟩

/-- Entropy stability of `matrixDissFluxYCons` whenever the dissipation quadratic form is
nonnegative on entropy-variable jumps across `Ω`. -/
theorem isEntropyStableFlux_matrixDissFluxYCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {Ω : Set (Fin 4 → ℝ)}
    (hρ : ∀ u ∈ Ω, 0 < u 0) (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hE : ∀ u ∈ Ω, εInt (tempOfEnergy (consSpecificInternalEnergy u)) =
      consSpecificInternalEnergy u) (hD : ∀ uL ∈ Ω, ∀ uR ∈ Ω,
      0 ≤ (entropyVarsCons k m η tempOfEnergy uR - entropyVarsCons k m η tempOfEnergy uL) ⬝ᵥ
        (D uL uR *ᵥ (entropyVarsCons k m η tempOfEnergy uR -
          entropyVarsCons k m η tempOfEnergy uL))) :
    IsEntropyStableFlux Ω (eulerFluxYCons k m tempOfEnergy)
      (shiftedEntropyFluxYCons k m η tempOfEnergy) (entropyVarsCons k m η tempOfEnergy)
      (matrixDissFluxYCons k m εInt η cv tempOfEnergy D) := by
  have hEC := isEntropyConservativeFlux_exactECFluxYCons k m εInt η cv tempOfEnergy hρ hT hE
  rw [matrixDissFluxYCons_def]; exact ⟨isConsistentFlux_entropyStableFlux D hEC.isConsistent,
    fun uL huL uR huR ↦ entropyStableFlux_dotProduct_le_of_quad_nonneg hEC huL huR
      (hD uL huL uR huR)⟩

/-- Local Lax--Friedrichs scalar-dissipation flux $\mathbf{F}^{\mathrm{num},D,x} =
\mathbf{F}^{\mathrm{num},EC,x} - (\lambda / 2) \llbracket \mathbf{u} \rrbracket$. -/
def laxFriedrichsECFluxXCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  exactECFluxXCons k m εInt η cv tempOfEnergy uL uR - (lam uL uR / 2) • vecJump uL uR
theorem laxFriedrichsECFluxXCons_def (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy lam = fun uL uR ↦
      exactECFluxXCons k m εInt η cv tempOfEnergy uL uR - (lam uL uR / 2) • vecJump uL uR := by rfl
@[simp, grind =] theorem laxFriedrichsECFluxXCons_apply (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (uL uR : Fin 4 → ℝ) :
    laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy lam uL uR =
      exactECFluxXCons k m εInt η cv tempOfEnergy uL uR - (lam uL uR / 2) • vecJump uL uR := by rfl

/-- Local Lax--Friedrichs scalar-dissipation flux $\mathbf{F}^{\mathrm{num},D,y} =
\mathbf{F}^{\mathrm{num},EC,y} - (\lambda / 2) \llbracket \mathbf{u} \rrbracket$. -/
def laxFriedrichsECFluxYCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  exactECFluxYCons k m εInt η cv tempOfEnergy uL uR - (lam uL uR / 2) • vecJump uL uR
theorem laxFriedrichsECFluxYCons_def (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy lam = fun uL uR ↦
      exactECFluxYCons k m εInt η cv tempOfEnergy uL uR - (lam uL uR / 2) • vecJump uL uR := by rfl
@[simp, grind =] theorem laxFriedrichsECFluxYCons_apply (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (uL uR : Fin 4 → ℝ) :
    laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy lam uL uR =
      exactECFluxYCons k m εInt η cv tempOfEnergy uL uR - (lam uL uR / 2) • vecJump uL uR := by rfl

/-- Consistency of `laxFriedrichsECFluxXCons` for any wave-speed estimate `lam`. -/
theorem isConsistentFlux_laxFriedrichsECFluxXCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) {Ω : Set (Fin 4 → ℝ)}
    (hρ : ∀ u ∈ Ω, 0 < u 0) (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u)) :
    IsConsistentFlux Ω (eulerFluxXCons k m tempOfEnergy)
      (laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy lam) := fun u hu ↦ by
  rw [laxFriedrichsECFluxXCons_apply, vecJump_apply, sub_self, smul_zero, sub_zero,
    exactECFluxXCons_apply]
  exact ecFluxXCons_self_of_diag_eq k m tempOfEnergy (hρ u hu) (hT u hu)
    (by simp only [entropySlope_apply, energySlope_apply, dividedDiff_self])

/-- Consistency of `laxFriedrichsECFluxYCons` for any wave-speed estimate `lam`. -/
theorem isConsistentFlux_laxFriedrichsECFluxYCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) {Ω : Set (Fin 4 → ℝ)}
    (hρ : ∀ u ∈ Ω, 0 < u 0) (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u)) :
    IsConsistentFlux Ω (eulerFluxYCons k m tempOfEnergy)
      (laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy lam) := fun u hu ↦ by
  rw [laxFriedrichsECFluxYCons_apply, vecJump_apply, sub_self, smul_zero, sub_zero,
    exactECFluxYCons_apply]
  exact ecFluxYCons_self_of_diag_eq k m tempOfEnergy (hρ u hu) (hT u hu)
    (by simp only [entropySlope_apply, energySlope_apply, dividedDiff_self])

/-- Zero-speed reduction of `laxFriedrichsECFluxXCons` to `exactECFluxXCons`. -/
theorem laxFriedrichsECFluxXCons_zero (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy (fun _ _ ↦ 0) uL uR =
    exactECFluxXCons k m εInt η cv tempOfEnergy uL uR := by simp [laxFriedrichsECFluxXCons_apply]

/-- Zero-speed reduction of `laxFriedrichsECFluxYCons` to `exactECFluxYCons`. -/
theorem laxFriedrichsECFluxYCons_zero (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (uL uR : Fin 4 → ℝ) : laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy (fun _ _ ↦ 0) uL uR =
    exactECFluxYCons k m εInt η cv tempOfEnergy uL uR := by simp [laxFriedrichsECFluxYCons_apply]

/-- Skew-symmetry of the scalar dissipation term in the $x$ direction when `lam` is symmetric. -/
theorem laxFriedrichsECFluxXCons_swap (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ} {uL uR : Fin 4 → ℝ} (hlam : lam uR uL = lam uL uR) :
    laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy lam uR uL =
      exactECFluxXCons k m εInt η cv tempOfEnergy uL uR + (lam uL uR / 2) • vecJump uL uR := by
  rw [laxFriedrichsECFluxXCons_apply, exactECFluxXCons_comm, hlam, vecJump_apply, vecJump_apply]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Skew-symmetry of the scalar dissipation term in the $y$ direction when `lam` is symmetric. -/
theorem laxFriedrichsECFluxYCons_swap (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ} {uL uR : Fin 4 → ℝ} (hlam : lam uR uL = lam uL uR) :
    laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy lam uR uL =
      exactECFluxYCons k m εInt η cv tempOfEnergy uL uR + (lam uL uR / 2) • vecJump uL uR := by
  rw [laxFriedrichsECFluxYCons_apply, exactECFluxYCons_comm, hlam, vecJump_apply, vecJump_apply]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact Tadmor entropy-jump contraction identity for `laxFriedrichsECFluxXCons`. -/
theorem tadmor_jump_laxFriedrichsECFluxXCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) {Ω : Set (Fin 4 → ℝ)} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hE : ∀ u ∈ Ω, εInt (tempOfEnergy (consSpecificInternalEnergy u)) =
      consSpecificInternalEnergy u) {uL uR : Fin 4 → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    (entropyVarsCons k m η tempOfEnergy uR - entropyVarsCons k m η tempOfEnergy uL) ⬝ᵥ
        laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy lam uL uR =
      (fluxPotential (eulerFluxXCons k m tempOfEnergy) (shiftedEntropyFluxXCons k m η tempOfEnergy)
          (entropyVarsCons k m η tempOfEnergy) uR -
        fluxPotential (eulerFluxXCons k m tempOfEnergy) (shiftedEntropyFluxXCons k m η tempOfEnergy)
          (entropyVarsCons k m η tempOfEnergy) uL) - (lam uL uR / 2) *
        ((entropyVarsCons k m η tempOfEnergy uR - entropyVarsCons k m η tempOfEnergy uL) ⬝ᵥ
          (uR - uL)) := by
  have hEC := isEntropyConservativeFlux_exactECFluxXCons k m εInt η cv tempOfEnergy hρ hT hE
  rw [laxFriedrichsECFluxXCons_apply, vecJump_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hEC.tadmor_eq_right_sub_left huL huR]

/-- Exact Tadmor entropy-jump contraction identity for `laxFriedrichsECFluxYCons`. -/
theorem tadmor_jump_laxFriedrichsECFluxYCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    (lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) {Ω : Set (Fin 4 → ℝ)} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hE : ∀ u ∈ Ω, εInt (tempOfEnergy (consSpecificInternalEnergy u)) =
      consSpecificInternalEnergy u) {uL uR : Fin 4 → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    (entropyVarsCons k m η tempOfEnergy uR - entropyVarsCons k m η tempOfEnergy uL) ⬝ᵥ
        laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy lam uL uR =
      (fluxPotential (eulerFluxYCons k m tempOfEnergy) (shiftedEntropyFluxYCons k m η tempOfEnergy)
          (entropyVarsCons k m η tempOfEnergy) uR -
        fluxPotential (eulerFluxYCons k m tempOfEnergy) (shiftedEntropyFluxYCons k m η tempOfEnergy)
          (entropyVarsCons k m η tempOfEnergy) uL) - (lam uL uR / 2) *
        ((entropyVarsCons k m η tempOfEnergy uR - entropyVarsCons k m η tempOfEnergy uL) ⬝ᵥ
          (uR - uL)) := by
  have hEC := isEntropyConservativeFlux_exactECFluxYCons k m εInt η cv tempOfEnergy hρ hT hE
  rw [laxFriedrichsECFluxYCons_apply, vecJump_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hEC.tadmor_eq_right_sub_left huL huR]

/-- Entropy stability of `laxFriedrichsECFluxXCons` whenever `0 ≤ lam uL uR` and the entropy
variable mapping is monotone on `Ω`. -/
theorem isEntropyStableFlux_laxFriedrichsECFluxXCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ} {Ω : Set (Fin 4 → ℝ)} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hE : ∀ u ∈ Ω, εInt (tempOfEnergy (consSpecificInternalEnergy u)) =
      consSpecificInternalEnergy u) (hlam : ∀ uL ∈ Ω, ∀ uR ∈ Ω, 0 ≤ lam uL uR)
    (hmono : ∀ uL ∈ Ω, ∀ uR ∈ Ω, 0 ≤ (entropyVarsCons k m η tempOfEnergy uR -
      entropyVarsCons k m η tempOfEnergy uL) ⬝ᵥ (uR - uL)) :
    IsEntropyStableFlux Ω (eulerFluxXCons k m tempOfEnergy)
      (shiftedEntropyFluxXCons k m η tempOfEnergy) (entropyVarsCons k m η tempOfEnergy)
      (laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy lam) :=
  ⟨isConsistentFlux_laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy lam hρ hT,
    fun uL huL uR huR ↦ by
      rw [tadmor_jump_laxFriedrichsECFluxXCons k m εInt η cv tempOfEnergy lam hρ hT hE huL huR]
      linarith [mul_nonneg (div_nonneg (hlam uL huL uR huR) zero_le_two) (hmono uL huL uR huR)]⟩

/-- Entropy stability of `laxFriedrichsECFluxYCons` whenever `0 ≤ lam uL uR` and the entropy
variable mapping is monotone on `Ω`. -/
theorem isEntropyStableFlux_laxFriedrichsECFluxYCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {lam : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ} {Ω : Set (Fin 4 → ℝ)} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hE : ∀ u ∈ Ω, εInt (tempOfEnergy (consSpecificInternalEnergy u)) =
      consSpecificInternalEnergy u) (hlam : ∀ uL ∈ Ω, ∀ uR ∈ Ω, 0 ≤ lam uL uR)
    (hmono : ∀ uL ∈ Ω, ∀ uR ∈ Ω, 0 ≤ (entropyVarsCons k m η tempOfEnergy uR -
      entropyVarsCons k m η tempOfEnergy uL) ⬝ᵥ (uR - uL)) :
    IsEntropyStableFlux Ω (eulerFluxYCons k m tempOfEnergy)
      (shiftedEntropyFluxYCons k m η tempOfEnergy) (entropyVarsCons k m η tempOfEnergy)
      (laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy lam) :=
  ⟨isConsistentFlux_laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy lam hρ hT,
    fun uL huL uR huR ↦ by
      rw [tadmor_jump_laxFriedrichsECFluxYCons k m εInt η cv tempOfEnergy lam hρ hT hE huL huR]
      linarith [mul_nonneg (div_nonneg (hlam uL huL uR huR) zero_le_two) (hmono uL huL uR huR)]⟩

end

end Papers.arxiv_2403_16882

end
