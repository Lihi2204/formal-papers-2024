module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metin Gürses, Asli Pekcan, "Moving null
   curves and integrability", arXiv:2401.12841 (v1), https://arxiv.org/abs/2401.12841v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12841.NullSurfaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spin Vector of the Heisenberg Model (Section 7)

Formalization of Section 7 (`Nullcurves-January23-2024.tex`, lines 501–544) and the causal-character
remark of Section 8 (line 548) of Gürses and Pekcan, *Moving null curves and integrability*
(`arXiv:2401.12841v1`), built on `NullSurfaces` and `PseudoEuclidean.nullCross3` under standard
Lean axioms.

## Main declarations (all in `namespace Papers.arxiv_2401_12841`)

- **Heisenberg spin equation & Darboux cross rules**: `IsHeisenbergSpinAt`,
  `isHeisenbergSpinAt_def`, `isHeisenbergSpinAt_iff`, `darbouxFrame3_cross_rules`.
- **Case 1 (`S = tVec`)**: `isHeisenbergSpinAt_tVec_iff`,
  `heisenbergSpin_tVec_integrability`, `heisenbergSpin_tVec_tau_pde`,
  `heisenbergSpin_tVec_const_kappa`, `erratum_sec7_heisenberg_t_B_nonzero`.
- **Case 2 (`S = nVec`) & causal character**: `isHeisenbergSpinAt_nVec_iff`,
  `heisenbergSpin_nVec_integrability`, `heisenbergSpin_nVec_zeroCurvature_iff`,
  `heisenbergSpin_nVec_nls_iff`, `darbouxFrame3_causal_character`.
- **Case 3 (`S = bVec`)**: `isHeisenbergSpinAt_bVec_iff`,
  `heisenbergSpin_bVec_integrability`, `heisenbergSpin_bVec_kappa_pde`.
- **Joint regular non-vacuity witnesses**: `exists_heisenberg_t_witness`,
  `exists_heisenberg_n_witness`, `exists_heisenberg_b_witness`.

## Source correspondence

- `Nullcurves-January23-2024.tex`, Sec. 7 (lines 501–544): eqs. (504), (509)–(511), line 517,
  eqs. (520)–(521), line 524, line 528, eqs. (531)–(532), line 534, line 538, eqs. (541)–(542).
- `Nullcurves-January23-2024.tex`, Sec. 8 (line 548): spacelike normal vs. null tangent/binormal.

## Formalization Notes

- **Erratum #12 (Sec. 7, line 517)**: Line 517 asserts `B = 0` when `S = t` solves the Heisenberg
  spin equation. In fact `erratum_sec7_heisenberg_t_B_nonzero` exhibits the polynomial moving null
  surface `x(s, t) = ![s + t, (s + t)² / 2 + t, -(s + t)³ / 6 - t² / 2 + t]` (`κ = 1`, `τ = 0`,
  `f = 0`, `g = 1`, `h = 0`, `A = 1`, `B = 1`, `C = s + 1`), which is regular on `s ≠ -1` and
  solves `S = t` Heisenberg flow everywhere on `ℝ²` while `B = 1 ≠ 0`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2401_12841

/-! ### 1. Heisenberg Ferromagnetism Equation and Darboux Vector Products -/

section SpinDefinitionAndCrossRules

/-- The Heisenberg ferromagnetism spin equation `∂_t S = S × ∂_s² S` (eq. (504)) with respect to
the `3D` Minkowski cross product `PseudoEuclidean.nullCross3`. -/
def IsHeisenbergSpinAt (S : ℝ → ℝ → Fin 3 → ℝ) (s t : ℝ) : Prop :=
  deriv (fun r ↦ S s r) t =
    PseudoEuclidean.nullCross3 (S s t) (iteratedDeriv 2 (fun y ↦ S y t) s)

/-- Definitional unfolding of `IsHeisenbergSpinAt`. -/
theorem isHeisenbergSpinAt_def :
    IsHeisenbergSpinAt = fun S s t ↦
      deriv (fun r ↦ S s r) t =
        PseudoEuclidean.nullCross3 (S s t) (iteratedDeriv 2 (fun y ↦ S y t) s) := by rfl

/-- Characterization of `IsHeisenbergSpinAt`. -/
@[simp, grind =]
theorem isHeisenbergSpinAt_iff (S : ℝ → ℝ → Fin 3 → ℝ) (s t : ℝ) :
    IsHeisenbergSpinAt S s t ↔
      deriv (fun r ↦ S s r) t =
        PseudoEuclidean.nullCross3 (S s t) (iteratedDeriv 2 (fun y ↦ S y t) s) := by rfl

/-- Darboux cross-product rules (eqs. (509)–(511) and antisymmetric counterparts) for any
positively oriented (`det = 1`) anti-diagonal Darboux frame `darbouxFrame3 t n b`. -/
theorem darbouxFrame3_cross_rules {t n b : Fin 3 → ℝ}
    (hf : PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 t n b))
    (hdet : Matrix.det (darbouxFrame3 t n b) = 1) :
    PseudoEuclidean.nullCross3 t n = t ∧
    PseudoEuclidean.nullCross3 t b = -n ∧
    PseudoEuclidean.nullCross3 n b = b ∧
    PseudoEuclidean.nullCross3 n t = -t ∧
    PseudoEuclidean.nullCross3 b t = n ∧
    PseudoEuclidean.nullCross3 b n = -b := by
  rw [darbouxFrame3_def] at hf hdet
  exact ⟨PseudoEuclidean.nullCross3_darboux_t_n hf hdet,
    PseudoEuclidean.nullCross3_darboux_t_b hf hdet,
    PseudoEuclidean.nullCross3_darboux_n_b hf hdet,
    PseudoEuclidean.nullCross3_darboux_n_t hf hdet,
    PseudoEuclidean.nullCross3_darboux_b_t hf hdet,
    PseudoEuclidean.nullCross3_darboux_b_n hf hdet⟩

end SpinDefinitionAndCrossRules

/-! ### 2. Private Helpers for Second Derivatives and Linear Independence -/

section SpinHelpers

private lemma iteratedDeriv_two_eq_of_nhds {u u' : ℝ → Fin 3 → ℝ} {u'' : Fin 3 → ℝ} {s : ℝ}
    (hu : ∀ᶠ y in 𝓝 s, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' s) :
    iteratedDeriv 2 u s = u'' := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv u =ᶠ[𝓝 s] u' := hu.mono fun y hy ↦ hy.deriv
  rw [hev.deriv_eq, hu'.deriv]

private lemma darbouxFrame3_linComb_eq_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : V →L[ℝ] V →L[ℝ] ℝ} {t n b : V}
    (hf : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 t n b))
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} :
    a₁ • t + b₁ • n + c₁ • b = a₂ • t + b₂ • n + c₂ • b ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro heq
    let c : Fin 3 → ℝ := ![a₁ - a₂, b₁ - b₂, c₁ - c₂]
    have hlin : ∑ i : Fin 3, c i • darbouxFrame3 t n b i = 0 := by
      simp only [c, Fin.sum_univ_three, darbouxFrame3_apply_zero, darbouxFrame3_apply_one,
        darbouxFrame3_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← sub_eq_zero.mpr heq]; module
    have hc := (linearIndependent_iff'.mp hf.linearIndependent) Finset.univ c hlin
    exact ⟨sub_eq_zero.mp (hc 0 (Finset.mem_univ _)),
      sub_eq_zero.mp (hc 1 (Finset.mem_univ _)),
      sub_eq_zero.mp (hc 2 (Finset.mem_univ _))⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma zeroCurvature_darboux3_diff {κ τ f g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hzc : Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t) :
    DifferentiableAt ℝ (fun r ↦ κ s r) t ∧ DifferentiableAt ℝ (fun r ↦ τ s r) t ∧
      DifferentiableAt ℝ (fun y ↦ f y t) s ∧ DifferentiableAt ℝ (fun y ↦ g y t) s ∧
      DifferentiableAt ℝ (fun y ↦ h y t) s := by
  have ⟨hΛ, hM, _⟩ := (PseudoEuclidean.isZeroCurvatureAt_iff_entrywiseDeriv_sub _ _ s t).mp hzc
  exact ⟨by simpa only [darbouxLambda3_zero_one] using hΛ 0 1,
    by simpa only [darbouxLambda3_one_zero] using hΛ 1 0,
    by simpa only [movingTimeMat_zero_zero] using hM 0 0,
    by simpa only [movingTimeMat_zero_one] using hM 0 1,
    by simpa only [movingTimeMat_one_zero] using hM 1 0⟩

private lemma zeroCurvature_darboux3_eqs {κ τ f g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hzc : Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t) :
    deriv (fun r ↦ κ s r) t = deriv (fun y ↦ g y t) s + κ s t * f s t ∧
      deriv (fun r ↦ τ s r) t = deriv (fun y ↦ h y t) s - τ s t * f s t ∧
      deriv (fun y ↦ f y t) s = κ s t * h s t - τ s t * g s t := by
  obtain ⟨hκ, hτ, hf, hg, hh⟩ := zeroCurvature_darboux3_diff hzc
  exact (isZeroCurvatureAt_darboux3_iff hκ hτ hf hg hh).mp hzc

end SpinHelpers

/-! ### 3. Case 1: Tangent Spin Vector `S = tVec` (Lines 517–524) -/

section TangentSpin

/-- **Case 1 pointwise equivalence (line 517)**: `S = tVec` satisfies the Heisenberg spin equation
(504) at `(s, t)` iff `f = κ_s` and `g = κ²`. -/
theorem isHeisenbergSpinAt_tVec_iff {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ f g : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hdet : Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hts_ev : ∀ᶠ y in 𝓝 s, HasDerivAt (fun z ↦ tVec z t) (κ y t • nVec y t) y)
    (hns : HasDerivAt (fun y ↦ nVec y t) (τ s t • tVec s t - κ s t • bVec s t) s)
    (htt : HasDerivAt (fun r ↦ tVec s r) (f s t • tVec s t + g s t • nVec s t) t) :
    IsHeisenbergSpinAt tVec s t ↔
      f s t = deriv (fun y ↦ κ y t) s ∧ g s t = κ s t ^ 2 := by
  obtain ⟨hxn, hxb, _, _, _, _⟩ := darbouxFrame3_cross_rules hframe hdet
  have htss_drv : HasDerivAt (fun y ↦ κ y t • nVec y t)
      ((κ s t * τ s t) • tVec s t + deriv (fun y ↦ κ y t) s • nVec s t -
        κ s t ^ 2 • bVec s t) s := by
    convert (hκs.hasDerivAt.smul hns).congr_deriv ?_ using 1; module
  have htss : iteratedDeriv 2 (fun y ↦ tVec y t) s =
      (κ s t * τ s t) • tVec s t + deriv (fun y ↦ κ y t) s • nVec s t -
        κ s t ^ 2 • bVec s t :=
    iteratedDeriv_two_eq_of_nhds hts_ev htss_drv
  have hcross : PseudoEuclidean.nullCross3 (tVec s t) (iteratedDeriv 2 (fun y ↦ tVec y t) s) =
      deriv (fun y ↦ κ y t) s • tVec s t + κ s t ^ 2 • nVec s t := by
    rw [htss, sub_eq_add_neg, ← neg_smul,
      PseudoEuclidean.nullCross3_add_right, PseudoEuclidean.nullCross3_add_right,
      PseudoEuclidean.nullCross3_smul_right, PseudoEuclidean.nullCross3_smul_right,
      PseudoEuclidean.nullCross3_smul_right, PseudoEuclidean.nullCross3_self, hxn, hxb]
    module
  rw [isHeisenbergSpinAt_iff, htt.deriv, hcross]
  have hlin : f s t • tVec s t + g s t • nVec s t + (0 : ℝ) • bVec s t =
      deriv (fun y ↦ κ y t) s • tVec s t + κ s t ^ 2 • nVec s t + (0 : ℝ) • bVec s t ↔
        f s t = deriv (fun y ↦ κ y t) s ∧ g s t = κ s t ^ 2 ∧ (0 : ℝ) = 0 :=
    darbouxFrame3_linComb_eq_iff hframe
  simpa using hlin

/-- **Case 1 integrability and `κ`-PDE (line 517, eq. (520))**: Along a moving `det = 1`
anti-diagonal Darboux frame satisfying zero curvature and `S = tVec` Heisenberg spin near `s`,
we have `f = κ_s`, `g = κ²`, `h κ = τ g + f_s`, and `κ_t = 3 κ κ_s`. -/
theorem heisenbergSpin_tVec_integrability {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ f g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : ∀ᶠ y in 𝓝 s, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)))
    (hdet : ∀ᶠ y in 𝓝 s, Matrix.det (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)) = 1)
    (hκs : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ (fun z ↦ κ z t) y)
    (hfrenet : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun z ↦ darbouxFrame3 (tVec z t) (nVec z t) (bVec z t) a)
        (∑ c : Fin 3, darbouxLambda3 (κ y t) (τ y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) y)
    (htime : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun r ↦ darbouxFrame3 (tVec y r) (nVec y r) (bVec y r) a)
        (∑ c : Fin 3, movingTimeMat (f y t) (g y t) (h y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) t)
    (hzc : Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t)
    (hspin : ∀ᶠ y in 𝓝 s, IsHeisenbergSpinAt tVec y t) :
    f s t = deriv (fun y ↦ κ y t) s ∧ g s t = κ s t ^ 2 ∧
      h s t * κ s t = τ s t * g s t + deriv (fun y ↦ f y t) s ∧
      h s t * κ s t = τ s t * κ s t ^ 2 + iteratedDeriv 2 (fun y ↦ κ y t) s ∧
      deriv (fun r ↦ κ s r) t = 3 * κ s t * deriv (fun y ↦ κ y t) s := by
  have hts_all : ∀ᶠ y in 𝓝 s, HasDerivAt (fun z ↦ tVec z t) (κ y t • nVec y t) y :=
    hfrenet.mono fun y hy ↦ (hasDerivAt_darbouxFrame3_frenet_iff.mp hy).1
  have hfg_ev : ∀ᶠ y in 𝓝 s, f y t = deriv (fun z ↦ κ z t) y ∧ g y t = κ y t ^ 2 := by
    filter_upwards [hframe, hdet, hκs, hts_all.eventually_nhds, hfrenet, htime, hspin] with
      y hyf hyd hyk hyts hyfr hytm hysp
    exact (isHeisenbergSpinAt_tVec_iff hyf hyd hyk hyts
      (hasDerivAt_darbouxFrame3_frenet_iff.mp hyfr).2.1
      (hasDerivAt_darbouxFrame3_movingTime_iff.mp hytm).1).mp hysp
  have ⟨hf_eq, hg_eq⟩ := hfg_ev.self_of_nhds
  have ⟨hκ_eq, _, hf_zc⟩ := zeroCurvature_darboux3_eqs hzc
  have hfs_eq : deriv (fun y ↦ f y t) s = iteratedDeriv 2 (fun y ↦ κ y t) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact Filter.EventuallyEq.deriv_eq (hfg_ev.mono fun y hy ↦ hy.1)
  have hgs_eq : deriv (fun y ↦ g y t) s = 2 * κ s t * deriv (fun y ↦ κ y t) s := by
    rw [Filter.EventuallyEq.deriv_eq (hfg_ev.mono fun y hy ↦ hy.2)]
    exact ((hκs.self_of_nhds.hasDerivAt.fun_pow 2).congr_deriv (by ring)).deriv
  refine ⟨hf_eq, hg_eq, by linarith, ?_, ?_⟩
  · rw [← hfs_eq, ← hg_eq]; linarith
  · rw [hκ_eq, hgs_eq, hf_eq]; ring

/-- **Case 1 `τ`-PDE (eq. (521))**: When `κ ≠ 0` along the `s`-slice near `s` and `τ(·, t)` is
differentiable at `s`, `S = tVec` Heisenberg flow and zero curvature yield
`τ_t = (κ_{ss} / κ)_s + κ τ_s`. -/
theorem heisenbergSpin_tVec_tau_pde {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ f g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : ∀ᶠ y in 𝓝 s, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)))
    (hdet : ∀ᶠ y in 𝓝 s, Matrix.det (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)) = 1)
    (hκs : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ (fun z ↦ κ z t) y)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hκ_ne : ∀ᶠ y in 𝓝 s, κ y t ≠ 0)
    (hfrenet : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun z ↦ darbouxFrame3 (tVec z t) (nVec z t) (bVec z t) a)
        (∑ c : Fin 3, darbouxLambda3 (κ y t) (τ y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) y)
    (htime : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun r ↦ darbouxFrame3 (tVec y r) (nVec y r) (bVec y r) a)
        (∑ c : Fin 3, movingTimeMat (f y t) (g y t) (h y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) t)
    (hzc : ∀ᶠ y in 𝓝 s, Matrix.IsZeroCurvatureAt (fun z r ↦ darbouxLambda3 (κ z r) (τ z r))
      (fun z r ↦ movingTimeMat (f z r) (g z r) (h z r)) y t)
    (hspin : ∀ᶠ y in 𝓝 s, IsHeisenbergSpinAt tVec y t) :
    deriv (fun r ↦ τ s r) t =
      deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y / κ y t) s +
        κ s t * deriv (fun y ↦ τ y t) s := by
  have hts_all : ∀ᶠ y in 𝓝 s, HasDerivAt (fun z ↦ tVec z t) (κ y t • nVec y t) y :=
    hfrenet.mono fun y hy ↦ (hasDerivAt_darbouxFrame3_frenet_iff.mp hy).1
  have hfg_ev : ∀ᶠ y in 𝓝 s, f y t = deriv (fun z ↦ κ z t) y ∧ g y t = κ y t ^ 2 := by
    filter_upwards [hframe, hdet, hκs, hts_all.eventually_nhds, hfrenet, htime, hspin] with
      y hyf hyd hyk hyts hyfr hytm hysp
    exact (isHeisenbergSpinAt_tVec_iff hyf hyd hyk hyts
      (hasDerivAt_darbouxFrame3_frenet_iff.mp hyfr).2.1
      (hasDerivAt_darbouxFrame3_movingTime_iff.mp hytm).1).mp hysp
  have hh_ev : (fun y ↦ h y t) =ᶠ[𝓝 s]
      fun y ↦ τ y t * κ y t + iteratedDeriv 2 (fun z ↦ κ z t) y / κ y t := by
    filter_upwards [hfg_ev.eventually_nhds, hzc, hκ_ne] with y hyfg hyzc hykne
    have ⟨_, _, hf_zc⟩ := zeroCurvature_darboux3_eqs hyzc
    have hfs_y : deriv (fun z ↦ f z t) y = iteratedDeriv 2 (fun z ↦ κ z t) y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact Filter.EventuallyEq.deriv_eq (hyfg.mono fun z hz ↦ hz.1)
    have hself := hyfg.self_of_nhds
    have hmul : h y t * κ y t = τ y t * κ y t ^ 2 + iteratedDeriv 2 (fun z ↦ κ z t) y := by
      rw [← hfs_y, ← hself.2]; linarith
    field_simp [hykne]; linarith
  have hh_diff := (zeroCurvature_darboux3_diff hzc.self_of_nhds).2.2.2.2
  have htk_diff := hτs.mul hκs.self_of_nhds
  have hq_diff : DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y / κ y t) s :=
    (hh_diff.sub htk_diff).congr_of_eventuallyEq (hh_ev.mono fun y hy ↦ by
      dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith)
  have hhs_eq : deriv (fun y ↦ h y t) s =
      (deriv (fun y ↦ τ y t) s * κ s t + τ s t * deriv (fun y ↦ κ y t) s) +
        deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y / κ y t) s := by
    rw [hh_ev.deriv_eq]
    exact ((hτs.hasDerivAt.mul hκs.self_of_nhds.hasDerivAt).add hq_diff.hasDerivAt).deriv
  have ⟨_, hτ_zc, _⟩ := zeroCurvature_darboux3_eqs hzc.self_of_nhds
  rw [hhs_eq, hfg_ev.self_of_nhds.1] at hτ_zc
  linarith

/-- **Case 1 constant nonzero curvature specialization (line 524)**: If `κ(y, t) = κ₀ ≠ 0` near
`s`, then `τ_t = κ₀ τ_s`. -/
theorem heisenbergSpin_tVec_const_kappa {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ f g h : ℝ → ℝ → ℝ} {κ₀ s t : ℝ}
    (hframe : ∀ᶠ y in 𝓝 s, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)))
    (hdet : ∀ᶠ y in 𝓝 s, Matrix.det (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)) = 1)
    (hκ_eq : ∀ᶠ y in 𝓝 s, κ y t = κ₀) (hκ₀ : κ₀ ≠ 0)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hfrenet : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun z ↦ darbouxFrame3 (tVec z t) (nVec z t) (bVec z t) a)
        (∑ c : Fin 3, darbouxLambda3 (κ y t) (τ y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) y)
    (htime : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun r ↦ darbouxFrame3 (tVec y r) (nVec y r) (bVec y r) a)
        (∑ c : Fin 3, movingTimeMat (f y t) (g y t) (h y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) t)
    (hzc : ∀ᶠ y in 𝓝 s, Matrix.IsZeroCurvatureAt (fun z r ↦ darbouxLambda3 (κ z r) (τ z r))
      (fun z r ↦ movingTimeMat (f z r) (g z r) (h z r)) y t)
    (hspin : ∀ᶠ y in 𝓝 s, IsHeisenbergSpinAt tVec y t) :
    deriv (fun r ↦ τ s r) t = κ₀ * deriv (fun y ↦ τ y t) s := by
  have hκs : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ (fun z ↦ κ z t) y :=
    hκ_eq.eventually_nhds.mono fun _ hy ↦
      (differentiableAt_const κ₀).congr_of_eventuallyEq hy
  have hκ_ne : ∀ᶠ y in 𝓝 s, κ y t ≠ 0 := hκ_eq.mono fun _ hy ↦ by rw [hy]; exact hκ₀
  have hpde := heisenbergSpin_tVec_tau_pde hframe hdet hκs hτs hκ_ne hfrenet htime hzc hspin
  have hk1 : (fun y ↦ deriv (fun z ↦ κ z t) y) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    hκ_eq.eventually_nhds.mono fun y hy ↦ by
      dsimp only; rw [Filter.EventuallyEq.deriv_eq hy, deriv_const]
  have hk2 : (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y / κ y t) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    hk1.eventually_nhds.mono fun y hy ↦ by
      dsimp only
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hy, deriv_const,
        zero_div]
  rw [Filter.EventuallyEq.deriv_eq hk2, deriv_const, zero_add, hκ_eq.self_of_nhds] at hpde
  exact hpde

private lemma antiDiagContBilin3_isSymm :
    (PseudoEuclidean.antiDiagContBilin 3).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simpa [PseudoEuclidean.antiDiagContBilin_toBilinForm] using
      (PseudoEuclidean.isSymm_antiDiagBilin 3).eq u v⟩

/-- **Erratum #12 (Sec. 7, line 517)**: Line 517 asserts `B = 0` when `S = tVec` solves the
Heisenberg spin equation. In fact, the `c = 1` polynomial surface
`x(s, t) = ![s + t, (s + t)² / 2 + t, -(s + t)³ / 6 - t² / 2 + t]` (`κ = 1, τ = 0, f = 0,
g = 1, h = 0, A = 1, B = 1, C = s + 1`) is a `det = 1`, zero-curvature `IsMovingNullSurfaceAt`
solving `IsHeisenbergSpinAt tVec s t` everywhere on `ℝ²` (and regular wherever `s ≠ -1`), yet
`B s t = 1 ≠ 0` everywhere on `ℝ²`. -/
theorem erratum_sec7_heisenberg_t_B_nonzero :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ),
      (∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
        x tVec nVec bVec κ τ f g h A B C s t) ∧
      (∀ s t : ℝ, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1) ∧
      (∀ s t : ℝ, Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
        (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t) ∧
      (∀ s t : ℝ, IsHeisenbergSpinAt tVec s t) ∧
      (∀ s t : ℝ, s ≠ -1 → C s t ≠ 0 ∧
        PseudoEuclidean.IsBilinSurfaceRegularAt (PseudoEuclidean.antiDiagContBilin 3) x s t ∧
        PseudoEuclidean.IsBilinUnitNormalAt (PseudoEuclidean.antiDiagContBilin 3) x
          (nullSurfaceNormal 1 B C tVec nVec) s t) ∧
      (∀ s t : ℝ, B s t = 1 ∧ B s t ≠ 0) := by
  let x : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦
    ![s + t, (s + t) ^ 2 / 2 + t, -(s + t) ^ 3 / 6 - t ^ 2 / 2 + t]
  let tVec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ ![1, s + t, -(s + t) ^ 2 / 2]
  let nVec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ ![0, 1, -(s + t)]
  let bVec : ℝ → ℝ → Fin 3 → ℝ := fun _ _ ↦ ![0, 0, 1]
  let κ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let τ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let g : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let A : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let B : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let C : ℝ → ℝ → ℝ := fun s _ ↦ s + 1
  have hU : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 + p.2) := contDiff_fst.add contDiff_snd
  have hx_cd : ContDiff ℝ 2 (Function.uncurry x) := contDiff_pi.mpr fun k ↦ by
    fin_cases k
    · exact hU
    · exact ((hU.pow 2).div_const 2).add contDiff_snd
    · exact (((hU.pow 3).neg.div_const 6).sub ((contDiff_snd.pow 2).div_const 2)).add
        contDiff_snd
  have ht_diff : ∀ s t : ℝ, DifferentiableAt ℝ (Function.uncurry tVec) (s, t) := fun s t ↦
    differentiableAt_pi.mpr fun k ↦ by
      have hUd := hU.differentiable (by norm_num) (s, t)
      fin_cases k
      · exact differentiableAt_const 1
      · exact hUd
      · exact (hUd.pow 2).neg.mul_const (2⁻¹ : ℝ)
  have hn_diff : ∀ s t : ℝ, DifferentiableAt ℝ (Function.uncurry nVec) (s, t) := fun s t ↦
    differentiableAt_pi.mpr fun k ↦ by
      have hUd := hU.differentiable (by norm_num) (s, t)
      fin_cases k
      · exact differentiableAt_const 0
      · exact differentiableAt_const 1
      · exact hUd.neg
  have hls (s t : ℝ) : HasDerivAt (fun y ↦ y + t) 1 s := by
    simpa using (hasDerivAt_id' s).add_const t
  have hlt (s t : ℝ) : HasDerivAt (fun r ↦ s + r) 1 t := by
    simpa using (hasDerivAt_id' t).const_add s
  have hfd (u : ℝ) : HasDerivAt (fun z ↦ (![1, z, -z ^ 2 / 2] : Fin 3 → ℝ))
      ![0, 1, -u] u := hasDerivAt_pi.mpr fun k ↦ by
    fin_cases k
    · exact hasDerivAt_const u 1
    · exact hasDerivAt_id' u
    · exact ((hasDerivAt_pow 2 u).fun_neg.div_const 2).congr_deriv (by simp; ring)
  have hnd (u : ℝ) : HasDerivAt (fun z ↦ (![0, 1, -z] : Fin 3 → ℝ)) ![0, 0, -1] u :=
    hasDerivAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact hasDerivAt_const u 0
      · exact hasDerivAt_const u 1
      · simpa using (hasDerivAt_id' u).fun_neg
  have hfr : ∀ p : ℝ × ℝ, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2)) := fun p ↦ by
    rw [isAntiDiagFrame_darbouxFrame3_iff (fun a b ↦ antiDiagContBilin3_isSymm.eq a b)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      dsimp [tVec, nVec, bVec]
      rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; ring)
  have hxs : ∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ x y p.2) (tVec p.1 p.2) p.1 := fun p ↦
    hasDerivAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact hls p.1 p.2
      · exact (((hls p.1 p.2).fun_pow 2).div_const 2 |>.add_const p.2).congr_deriv (by simp [tVec])
      · exact (((((hls p.1 p.2).fun_pow 3).fun_neg.div_const 6).sub_const _).add_const
          _).congr_deriv (by simp [tVec]; ring)
  have hxt : ∀ p : ℝ × ℝ, HasDerivAt (fun r ↦ x p.1 r)
      (A p.1 p.2 • tVec p.1 p.2 + B p.1 p.2 • nVec p.1 p.2 + C p.1 p.2 • bVec p.1 p.2) p.2 :=
    fun p ↦ hasDerivAt_pi.mpr fun k ↦ by
      fin_cases k
      · dsimp [x, A, B, C, tVec, nVec, bVec]; exact (hlt p.1 p.2).congr_deriv (by ring)
      · exact ((((hlt p.1 p.2).fun_pow 2).div_const 2).add (hasDerivAt_id' p.2)).congr_deriv
          (by simp [A, B, tVec, nVec, bVec])
      · exact (((((hlt p.1 p.2).fun_pow 3).fun_neg.div_const 6).sub
          ((hasDerivAt_pow 2 p.2).div_const 2)).add (hasDerivAt_id' p.2)).congr_deriv
          (by simp [A, B, C, tVec, nVec, bVec]; ring)
  have hfen : ∀ p : ℝ × ℝ, ∀ a : Fin 3,
      HasDerivAt (fun y ↦ darbouxFrame3 (tVec y p.2) (nVec y p.2) (bVec y p.2) a)
        (∑ c : Fin 3, darbouxLambda3 (κ p.1 p.2) (τ p.1 p.2) a c •
          darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.1 := fun p ↦ by
    rw [hasDerivAt_darbouxFrame3_frenet_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [tVec, nVec, κ]
      refine ((hfd (p.1 + p.2)).scomp p.1 (hls p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp
    · dsimp [tVec, nVec, bVec, κ, τ]
      refine ((hnd (p.1 + p.2)).scomp p.1 (hls p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp
    · refine hasDerivAt_pi.mpr fun k ↦ ?_
      fin_cases k <;> simpa [nVec, bVec, τ] using hasDerivAt_const p.1 _
  have htm : ∀ p : ℝ × ℝ, ∀ a : Fin 3,
      HasDerivAt (fun r ↦ darbouxFrame3 (tVec p.1 r) (nVec p.1 r) (bVec p.1 r) a)
        (∑ c : Fin 3, movingTimeMat (f p.1 p.2) (g p.1 p.2) (h p.1 p.2) a c •
          darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.2 := fun p ↦ by
    rw [hasDerivAt_darbouxFrame3_movingTime_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [tVec, nVec, f, g]
      refine ((hfd (p.1 + p.2)).scomp p.2 (hlt p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp
    · dsimp [tVec, nVec, bVec, g, h]
      refine ((hnd (p.1 + p.2)).scomp p.2 (hlt p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp
    · refine hasDerivAt_pi.mpr fun k ↦ ?_
      fin_cases k <;> simpa [nVec, bVec, f, h] using hasDerivAt_const p.2 _
  have hS_all : ∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
      x tVec nVec bVec κ τ f g h A B C s t := fun s t ↦ by
    rw [isMovingNullSurfaceAt_iff]
    exact ⟨hx_cd.contDiffAt, ht_diff s t, hn_diff s t, contDiffAt_const, contDiffAt_const,
      (contDiff_fst.add contDiff_const).contDiffAt, Filter.Eventually.of_forall hfr,
      Filter.Eventually.of_forall hxs, Filter.Eventually.of_forall hxt,
      Filter.Eventually.of_forall hfen, Filter.Eventually.of_forall htm⟩
  have hdet_all : ∀ s t : ℝ, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1 :=
    fun s t ↦ by
      rw [darbouxFrame3_def]
      change Matrix.det (Matrix.of ![tVec s t, nVec s t, bVec s t]) = 1
      rw [Matrix.det_fin_three]
      dsimp only [tVec, nVec, bVec]; simp
  refine ⟨x, tVec, nVec, bVec, κ, τ, f, g, h, A, B, C, hS_all, hdet_all, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [isZeroCurvatureAt_darboux3_iff (differentiableAt_const _) (differentiableAt_const _)
      (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)]
    simp [κ, τ, f, g, h]
  · intro s t
    rw [isHeisenbergSpinAt_tVec_iff (hfr (s, t)) (hdet_all s t) (differentiableAt_const _)
      (Filter.Eventually.of_forall fun y ↦ (hasDerivAt_darbouxFrame3_frenet_iff.mp (hfen (y, t))).1)
      (hasDerivAt_darbouxFrame3_frenet_iff.mp (hfen (s, t))).2.1
      (hasDerivAt_darbouxFrame3_movingTime_iff.mp (htm (s, t))).1]
    simp [κ, f, g]
  · intro s t hs1
    have hC0 : C s t ≠ 0 := by dsimp [C]; intro hc; exact hs1 (by linarith)
    exact ⟨hC0, (hS_all s t).isBilinSurfaceRegularAt_iff.mpr hC0,
      (hS_all s t).isBilinUnitNormalAt (one_pow 2) hC0⟩
  · intro _ _; exact ⟨rfl, one_ne_zero⟩

end TangentSpin

/-! ### 4. Case 2: Normal Spin Vector `S = nVec` and Causal Character (Lines 528–534, 548) -/

section NormalSpin

/-- **Case 2 pointwise equivalence (line 528)**: `S = nVec` satisfies the Heisenberg spin equation
(504) at `(s, t)` iff `h = -τ_s` and `g = κ_s`. -/
theorem isHeisenbergSpinAt_nVec_iff {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hdet : Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hns_ev : ∀ᶠ y in 𝓝 s, HasDerivAt (fun z ↦ nVec z t)
      (τ y t • tVec y t - κ y t • bVec y t) y)
    (hts : HasDerivAt (fun y ↦ tVec y t) (κ s t • nVec s t) s)
    (hbs : HasDerivAt (fun y ↦ bVec y t) (-(τ s t • nVec s t)) s)
    (hnt : HasDerivAt (fun r ↦ nVec s r) (h s t • tVec s t - g s t • bVec s t) t) :
    IsHeisenbergSpinAt nVec s t ↔
      h s t = -deriv (fun y ↦ τ y t) s ∧ g s t = deriv (fun y ↦ κ y t) s := by
  obtain ⟨_, _, hnb_x, hnt_x, _, _⟩ := darbouxFrame3_cross_rules hframe hdet
  have hnss_drv : HasDerivAt (fun y ↦ τ y t • tVec y t - κ y t • bVec y t)
      (deriv (fun y ↦ τ y t) s • tVec s t + (2 * κ s t * τ s t) • nVec s t -
        deriv (fun y ↦ κ y t) s • bVec s t) s := by
    convert ((hτs.hasDerivAt.smul hts).sub (hκs.hasDerivAt.smul hbs)).congr_deriv ?_ using 1
    module
  have hnss : iteratedDeriv 2 (fun y ↦ nVec y t) s =
      deriv (fun y ↦ τ y t) s • tVec s t + (2 * κ s t * τ s t) • nVec s t -
        deriv (fun y ↦ κ y t) s • bVec s t :=
    iteratedDeriv_two_eq_of_nhds hns_ev hnss_drv
  have hcross : PseudoEuclidean.nullCross3 (nVec s t) (iteratedDeriv 2 (fun y ↦ nVec y t) s) =
      -(deriv (fun y ↦ τ y t) s) • tVec s t - deriv (fun y ↦ κ y t) s • bVec s t := by
    simp only [hnss, sub_eq_add_neg, ← neg_smul, PseudoEuclidean.nullCross3_add_right,
      PseudoEuclidean.nullCross3_smul_right, hnt_x, PseudoEuclidean.nullCross3_self, hnb_x]
    module
  rw [isHeisenbergSpinAt_iff, hnt.deriv, hcross]
  have hlin : h s t • tVec s t + (0 : ℝ) • nVec s t + (-g s t) • bVec s t =
      -(deriv (fun y ↦ τ y t) s) • tVec s t + (0 : ℝ) • nVec s t +
        (-(deriv (fun y ↦ κ y t) s)) • bVec s t ↔
        h s t = -deriv (fun y ↦ τ y t) s ∧ (0 : ℝ) = 0 ∧
          -g s t = -deriv (fun y ↦ κ y t) s :=
    darbouxFrame3_linComb_eq_iff hframe
  have hlin' : h s t • tVec s t - g s t • bVec s t =
      -(deriv (fun y ↦ τ y t) s) • tVec s t - deriv (fun y ↦ κ y t) s • bVec s t ↔
        h s t = -deriv (fun y ↦ τ y t) s ∧ (0 : ℝ) = 0 ∧
          -g s t = -deriv (fun y ↦ κ y t) s := by
    convert hlin using 2 <;> module
  rw [hlin']
  constructor
  · rintro ⟨hh, _, hg⟩; exact ⟨hh, by linarith⟩
  · rintro ⟨hh, hg⟩; exact ⟨hh, rfl, by linarith⟩

/-- **Case 2 integrability (line 528)**: Combining `S = nVec` Heisenberg flow with zero curvature
yields `h = -τ_s`, `g = κ_s`, and `f_s = κ h - τ g = -(κ τ)_s`. -/
theorem heisenbergSpin_nVec_integrability {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ f g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hdet : Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hns_ev : ∀ᶠ y in 𝓝 s, HasDerivAt (fun z ↦ nVec z t)
      (τ y t • tVec y t - κ y t • bVec y t) y)
    (hts : HasDerivAt (fun y ↦ tVec y t) (κ s t • nVec s t) s)
    (hbs : HasDerivAt (fun y ↦ bVec y t) (-(τ s t • nVec s t)) s)
    (hnt : HasDerivAt (fun r ↦ nVec s r) (h s t • tVec s t - g s t • bVec s t) t)
    (hzc : Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t)
    (hspin : IsHeisenbergSpinAt nVec s t) :
    h s t = -deriv (fun y ↦ τ y t) s ∧ g s t = deriv (fun y ↦ κ y t) s ∧
      deriv (fun y ↦ f y t) s = κ s t * h s t - τ s t * g s t ∧
      deriv (fun y ↦ f y t) s = -deriv (fun y ↦ κ y t * τ y t) s := by
  have ⟨hh, hg⟩ := (isHeisenbergSpinAt_nVec_iff hframe hdet hκs hτs hns_ev hts hbs hnt).mp hspin
  have ⟨_, _, hfs⟩ := zeroCurvature_darboux3_eqs hzc
  have hkt_drv : deriv (fun y ↦ κ y t * τ y t) s =
      deriv (fun y ↦ κ y t) s * τ s t + κ s t * deriv (fun y ↦ τ y t) s :=
    (hκs.hasDerivAt.mul hτs.hasDerivAt).deriv
  refine ⟨hh, hg, hfs, ?_⟩
  rw [hfs, hh, hg, hkt_drv]; ring

/-- **Case 2 PDEs with integration function `α₁(t)` (eqs. (531)–(532))**: With `h = -τ_s`,
`g = κ_s`, and `f = -κ τ + α₁(t)`, zero curvature holds iff `κ_t = κ_{ss} - κ² τ + κ α₁(t)` and
`τ_t = -τ_{ss} + κ τ² - τ α₁(t)`. -/
theorem heisenbergSpin_nVec_zeroCurvature_iff {κ τ : ℝ → ℝ → ℝ} (α₁ : ℝ → ℝ) {s t : ℝ}
    (hκt : DifferentiableAt ℝ (fun r ↦ κ s r) t)
    (hτt : DifferentiableAt ℝ (fun r ↦ τ s r) t)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hκss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ κ z t) y) s)
    (hτss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ τ z t) y) s) :
    Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (-(κ y r * τ y r) + α₁ r) (deriv (fun z ↦ κ z r) y)
        (-(deriv (fun z ↦ τ z r) y))) s t ↔
      deriv (fun r ↦ κ s r) t = iteratedDeriv 2 (fun y ↦ κ y t) s -
        κ s t ^ 2 * τ s t + κ s t * α₁ t ∧
      deriv (fun r ↦ τ s r) t = -iteratedDeriv 2 (fun y ↦ τ y t) s +
        κ s t * τ s t ^ 2 - τ s t * α₁ t := by
  have hfd : DifferentiableAt ℝ (fun y ↦ -(κ y t * τ y t) + α₁ t) s :=
    (hκs.mul hτs).neg.add_const (α₁ t)
  rw [isZeroCurvatureAt_darboux3_iff hκt hτt hfd hκss hτss.neg]
  have hfs : deriv (fun y ↦ -(κ y t * τ y t) + α₁ t) s =
      κ s t * -(deriv (fun z ↦ τ z t) s) - τ s t * deriv (fun z ↦ κ z t) s :=
    (((hκs.hasDerivAt.mul hτs.hasDerivAt).neg.add_const (α₁ t)).deriv).trans (by ring)
  have hgs : deriv (fun y ↦ deriv (fun z ↦ κ z t) y) s = iteratedDeriv 2 (fun y ↦ κ y t) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hhs : deriv (fun y ↦ -(deriv (fun z ↦ τ z t) y)) s =
      -iteratedDeriv 2 (fun y ↦ τ y t) s := by
    rw [deriv.fun_neg, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfs, hgs, hhs]
  exact ⟨fun ⟨hk, ht, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hk, ht⟩ ↦ ⟨by linarith, by linarith, rfl⟩⟩

/-- **Case 2 NLS reduction (`α₁ = 0`, line 534)**: When `α₁(t) = 0`, the Case 2 system reduces
directly to the NLS system (eqs. (185)–(186)) via `nlsSpecialization_zeroCurvature_iff`. -/
theorem heisenbergSpin_nVec_nls_iff {κ τ : ℝ → ℝ → ℝ} {α₁ : ℝ → ℝ} {s t : ℝ}
    (hα₁ : α₁ t = 0)
    (hκt : DifferentiableAt ℝ (fun r ↦ κ s r) t)
    (hτt : DifferentiableAt ℝ (fun r ↦ τ s r) t)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hκss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ κ z t) y) s)
    (hτss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ τ z t) y) s) :
    (deriv (fun r ↦ κ s r) t = iteratedDeriv 2 (fun y ↦ κ y t) s -
        κ s t ^ 2 * τ s t + κ s t * α₁ t ∧
      deriv (fun r ↦ τ s r) t = -iteratedDeriv 2 (fun y ↦ τ y t) s +
        κ s t * τ s t ^ 2 - τ s t * α₁ t) ↔
      Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
        (fun y r ↦ movingTimeMat (-(κ y r * τ y r)) (deriv (fun z ↦ κ z r) y)
          (-(deriv (fun z ↦ τ z r) y))) s t := by
  rw [nlsSpecialization_zeroCurvature_iff hκt hτt hκs hτs hκss hτss, hα₁]
  have hk2 : iteratedDeriv 2 (fun y ↦ κ y t) s = deriv (fun y ↦ deriv (fun z ↦ κ z t) y) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have ht2 : iteratedDeriv 2 (fun y ↦ τ y t) s = deriv (fun y ↦ deriv (fun z ↦ τ z t) y) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hk2, ht2]
  simp only [mul_zero, add_zero, sub_zero]
  exact ⟨fun ⟨hk, ht⟩ ↦ ⟨hk, by linarith⟩, fun ⟨hk, ht⟩ ↦ ⟨hk, by linarith⟩⟩

/-- **Causal character of the Darboux spin vectors (Sec. 8, line 548)**: In any anti-diagonal
Darboux frame, `nVec` is unit spacelike (`η nVec nVec = 1`), whereas `tVec` and `bVec` are null
(`η tVec tVec = 0`, `η bVec bVec = 0`). -/
theorem darbouxFrame3_causal_character {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : V →L[ℝ] V →L[ℝ] ℝ} {tVec nVec bVec : V}
    (hf : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 tVec nVec bVec)) :
    η nVec nVec = 1 ∧ η tVec tVec = 0 ∧ η bVec bVec = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [PseudoEuclidean.antiDiagMatrix_three] using hf.apply 1 1
  · simpa [PseudoEuclidean.antiDiagMatrix_three] using hf.apply 0 0
  · simpa [PseudoEuclidean.antiDiagMatrix_three] using hf.apply 2 2

end NormalSpin

/-! ### 5. Case 3: Binormal Spin Vector `S = bVec` (Lines 538–543) -/

section BinormalSpin

/-- **Case 3 pointwise equivalence (line 538)**: `S = bVec` satisfies the Heisenberg spin equation
(504) at `(s, t)` iff `h = τ²` and `f = -τ_s`. -/
theorem isHeisenbergSpinAt_bVec_iff {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ f h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hdet : Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hbs_ev : ∀ᶠ y in 𝓝 s, HasDerivAt (fun z ↦ bVec z t) (-(τ y t • nVec y t)) y)
    (hns : HasDerivAt (fun y ↦ nVec y t) (τ s t • tVec s t - κ s t • bVec s t) s)
    (hbt : HasDerivAt (fun r ↦ bVec s r) (-(h s t • nVec s t) - f s t • bVec s t) t) :
    IsHeisenbergSpinAt bVec s t ↔
      h s t = τ s t ^ 2 ∧ f s t = -deriv (fun y ↦ τ y t) s := by
  obtain ⟨_, _, _, _, hbt_x, hbn_x⟩ := darbouxFrame3_cross_rules hframe hdet
  have hbss_drv : HasDerivAt (fun y ↦ -(τ y t • nVec y t))
      (-(τ s t ^ 2) • tVec s t - deriv (fun y ↦ τ y t) s • nVec s t +
        (κ s t * τ s t) • bVec s t) s := by
    convert (hτs.hasDerivAt.smul hns).neg.congr_deriv ?_ using 1; module
  have hbss : iteratedDeriv 2 (fun y ↦ bVec y t) s =
      -(τ s t ^ 2) • tVec s t - deriv (fun y ↦ τ y t) s • nVec s t +
        (κ s t * τ s t) • bVec s t :=
    iteratedDeriv_two_eq_of_nhds hbs_ev hbss_drv
  have hcross : PseudoEuclidean.nullCross3 (bVec s t) (iteratedDeriv 2 (fun y ↦ bVec y t) s) =
      -(τ s t ^ 2) • nVec s t + deriv (fun y ↦ τ y t) s • bVec s t := by
    simp only [hbss, sub_eq_add_neg, ← neg_smul, PseudoEuclidean.nullCross3_add_right,
      PseudoEuclidean.nullCross3_smul_right, hbt_x, hbn_x, PseudoEuclidean.nullCross3_self]
    module
  rw [isHeisenbergSpinAt_iff, hbt.deriv, hcross]
  have hlin : (0 : ℝ) • tVec s t + (-h s t) • nVec s t + (-f s t) • bVec s t =
      (0 : ℝ) • tVec s t + (-(τ s t ^ 2)) • nVec s t + deriv (fun y ↦ τ y t) s • bVec s t ↔
        (0 : ℝ) = 0 ∧ -h s t = -(τ s t ^ 2) ∧ -f s t = deriv (fun y ↦ τ y t) s :=
    darbouxFrame3_linComb_eq_iff hframe
  have hlin' : -(h s t • nVec s t) - f s t • bVec s t =
      -(τ s t ^ 2) • nVec s t + deriv (fun y ↦ τ y t) s • bVec s t ↔
        (0 : ℝ) = 0 ∧ -h s t = -(τ s t ^ 2) ∧ -f s t = deriv (fun y ↦ τ y t) s := by
    convert hlin using 2 <;> module
  rw [hlin']
  constructor
  · rintro ⟨_, hh, hf⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hh, hf⟩; exact ⟨rfl, by linarith, by linarith⟩

/-- **Case 3 integrability and `τ`-PDE (line 538, eq. (542))**: Along a moving `det = 1`
anti-diagonal Darboux frame satisfying zero curvature and `S = bVec` Heisenberg spin near `s`,
we have `h = τ²`, `f = -τ_s`, `g τ = h κ - f_s`, and `τ_t = 3 τ τ_s`. -/
theorem heisenbergSpin_bVec_integrability {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ f g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : ∀ᶠ y in 𝓝 s, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)))
    (hdet : ∀ᶠ y in 𝓝 s, Matrix.det (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)) = 1)
    (hτs : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ (fun z ↦ τ z t) y)
    (hfrenet : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun z ↦ darbouxFrame3 (tVec z t) (nVec z t) (bVec z t) a)
        (∑ c : Fin 3, darbouxLambda3 (κ y t) (τ y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) y)
    (htime : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun r ↦ darbouxFrame3 (tVec y r) (nVec y r) (bVec y r) a)
        (∑ c : Fin 3, movingTimeMat (f y t) (g y t) (h y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) t)
    (hzc : Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t)
    (hspin : ∀ᶠ y in 𝓝 s, IsHeisenbergSpinAt bVec y t) :
    h s t = τ s t ^ 2 ∧ f s t = -deriv (fun y ↦ τ y t) s ∧
      g s t * τ s t = h s t * κ s t - deriv (fun y ↦ f y t) s ∧
      g s t * τ s t = κ s t * τ s t ^ 2 + iteratedDeriv 2 (fun y ↦ τ y t) s ∧
      deriv (fun r ↦ τ s r) t = 3 * τ s t * deriv (fun y ↦ τ y t) s := by
  have hbs_all : ∀ᶠ y in 𝓝 s, HasDerivAt (fun z ↦ bVec z t) (-(τ y t • nVec y t)) y :=
    hfrenet.mono fun y hy ↦ (hasDerivAt_darbouxFrame3_frenet_iff.mp hy).2.2
  have hhf_ev : ∀ᶠ y in 𝓝 s, h y t = τ y t ^ 2 ∧ f y t = -deriv (fun z ↦ τ z t) y := by
    filter_upwards [hframe, hdet, hτs, hbs_all.eventually_nhds, hfrenet, htime, hspin] with
      y hyf hyd hyt hybs hyfr hytm hysp
    exact (isHeisenbergSpinAt_bVec_iff hyf hyd hyt hybs
      (hasDerivAt_darbouxFrame3_frenet_iff.mp hyfr).2.1
      (hasDerivAt_darbouxFrame3_movingTime_iff.mp hytm).2.2).mp hysp
  have ⟨hh_eq, hf_eq⟩ := hhf_ev.self_of_nhds
  have ⟨_, hτ_zc, hf_zc⟩ := zeroCurvature_darboux3_eqs hzc
  have hfs_eq : deriv (fun y ↦ f y t) s = -iteratedDeriv 2 (fun y ↦ τ y t) s := by
    rw [Filter.EventuallyEq.deriv_eq (hhf_ev.mono fun y hy ↦ hy.2), deriv.fun_neg,
      iteratedDeriv_succ, iteratedDeriv_one]
  have hhs_eq : deriv (fun y ↦ h y t) s = 2 * τ s t * deriv (fun y ↦ τ y t) s := by
    rw [Filter.EventuallyEq.deriv_eq (hhf_ev.mono fun y hy ↦ hy.1)]
    exact ((hτs.self_of_nhds.hasDerivAt.fun_pow 2).congr_deriv (by ring)).deriv
  refine ⟨hh_eq, hf_eq, by linarith, ?_, ?_⟩
  · have hit : iteratedDeriv 2 (fun y ↦ τ y t) s = -deriv (fun y ↦ f y t) s := by linarith [hfs_eq]
    rw [hit, ← hh_eq]; linarith
  · rw [hτ_zc, hhs_eq, hf_eq]; ring

/-- **Case 3 `κ`-PDE (eq. (541))**: When `τ ≠ 0` along the `s`-slice near `s` and `κ(·, t)` is
differentiable at `s`, `S = bVec` Heisenberg flow and zero curvature yield
`κ_t = (τ_{ss} / τ)_s + τ κ_s`. -/
theorem heisenbergSpin_bVec_kappa_pde {tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ}
    {κ τ f g h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : ∀ᶠ y in 𝓝 s, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)))
    (hdet : ∀ᶠ y in 𝓝 s, Matrix.det (darbouxFrame3 (tVec y t) (nVec y t) (bVec y t)) = 1)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hτs : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ (fun z ↦ τ z t) y)
    (hτ_ne : ∀ᶠ y in 𝓝 s, τ y t ≠ 0)
    (hfrenet : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun z ↦ darbouxFrame3 (tVec z t) (nVec z t) (bVec z t) a)
        (∑ c : Fin 3, darbouxLambda3 (κ y t) (τ y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) y)
    (htime : ∀ᶠ y in 𝓝 s, ∀ a : Fin 3,
      HasDerivAt (fun r ↦ darbouxFrame3 (tVec y r) (nVec y r) (bVec y r) a)
        (∑ c : Fin 3, movingTimeMat (f y t) (g y t) (h y t) a c •
          darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) c) t)
    (hzc : ∀ᶠ y in 𝓝 s, Matrix.IsZeroCurvatureAt (fun z r ↦ darbouxLambda3 (κ z r) (τ z r))
      (fun z r ↦ movingTimeMat (f z r) (g z r) (h z r)) y t)
    (hspin : ∀ᶠ y in 𝓝 s, IsHeisenbergSpinAt bVec y t) :
    deriv (fun r ↦ κ s r) t =
      deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ τ z t) y / τ y t) s +
        τ s t * deriv (fun y ↦ κ y t) s := by
  have hbs_all : ∀ᶠ y in 𝓝 s, HasDerivAt (fun z ↦ bVec z t) (-(τ y t • nVec y t)) y :=
    hfrenet.mono fun y hy ↦ (hasDerivAt_darbouxFrame3_frenet_iff.mp hy).2.2
  have hhf_ev : ∀ᶠ y in 𝓝 s, h y t = τ y t ^ 2 ∧ f y t = -deriv (fun z ↦ τ z t) y := by
    filter_upwards [hframe, hdet, hτs, hbs_all.eventually_nhds, hfrenet, htime, hspin] with
      y hyf hyd hyt hybs hyfr hytm hysp
    exact (isHeisenbergSpinAt_bVec_iff hyf hyd hyt hybs
      (hasDerivAt_darbouxFrame3_frenet_iff.mp hyfr).2.1
      (hasDerivAt_darbouxFrame3_movingTime_iff.mp hytm).2.2).mp hysp
  have hg_ev : (fun y ↦ g y t) =ᶠ[𝓝 s]
      fun y ↦ κ y t * τ y t + iteratedDeriv 2 (fun z ↦ τ z t) y / τ y t := by
    filter_upwards [hhf_ev.eventually_nhds, hzc, hτ_ne] with y hyhf hyzc hytne
    have ⟨_, _, hf_zc⟩ := zeroCurvature_darboux3_eqs hyzc
    have hfs_y : deriv (fun z ↦ f z t) y = -iteratedDeriv 2 (fun z ↦ τ z t) y := by
      rw [Filter.EventuallyEq.deriv_eq (hyhf.mono fun z hz ↦ hz.2), deriv.fun_neg,
        iteratedDeriv_succ, iteratedDeriv_one]
    have hit_y : iteratedDeriv 2 (fun z ↦ τ z t) y = -deriv (fun z ↦ f z t) y := by
      linarith [hfs_y]
    have hself := hyhf.self_of_nhds
    have hmul : g y t * τ y t = κ y t * τ y t ^ 2 + iteratedDeriv 2 (fun z ↦ τ z t) y := by
      rw [hit_y, ← hself.1]; linarith
    field_simp [hytne]; linarith
  have hg_diff := (zeroCurvature_darboux3_diff hzc.self_of_nhds).2.2.2.1
  have hkt_diff := hκs.mul hτs.self_of_nhds
  have hq_diff : DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ τ z t) y / τ y t) s :=
    (hg_diff.sub hkt_diff).congr_of_eventuallyEq (hg_ev.mono fun y hy ↦ by
      dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith)
  have hgs_eq : deriv (fun y ↦ g y t) s =
      (deriv (fun y ↦ κ y t) s * τ s t + κ s t * deriv (fun y ↦ τ y t) s) +
        deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ τ z t) y / τ y t) s := by
    rw [hg_ev.deriv_eq]
    exact ((hκs.hasDerivAt.mul hτs.self_of_nhds.hasDerivAt).add hq_diff.hasDerivAt).deriv
  have ⟨hκ_zc, _, _⟩ := zeroCurvature_darboux3_eqs hzc.self_of_nhds
  rw [hgs_eq, hhf_ev.self_of_nhds.2] at hκ_zc
  linarith

end BinormalSpin

/-! ### 6. Joint Regular Non-Vacuity Witnesses (Cases 1–3) -/

section Witnesses

private noncomputable def helixGamma (u : ℝ) : Fin 3 → ℝ :=
  PseudoEuclidean.antiDiag3IsoLorentz.symm ![Real.sin u, Real.cos u, u]

private noncomputable def helixT (u : ℝ) : Fin 3 → ℝ :=
  PseudoEuclidean.antiDiag3IsoLorentz.symm ![Real.cos u, -Real.sin u, 1]

private noncomputable def helixN (u : ℝ) : Fin 3 → ℝ :=
  PseudoEuclidean.antiDiag3IsoLorentz.symm ![-Real.sin u, -Real.cos u, 0]

private noncomputable def helixB (u : ℝ) : Fin 3 → ℝ :=
  PseudoEuclidean.antiDiag3IsoLorentz.symm ![1 / 2 * Real.cos u, -(1 / 2) * Real.sin u, -1 / 2]

private lemma helix_isMovingNullSurface (c : ℝ) :
    let x : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦
      helixGamma (s + c * t) + t • PseudoEuclidean.antiDiag3IsoLorentz.symm ![0, 0, -1]
    let tVec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ helixT (s + c * t)
    let nVec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ helixN (s + c * t)
    let bVec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ helixB (s + c * t)
    let κ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τ : ℝ → ℝ → ℝ := fun _ _ ↦ -1 / 2
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ c
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ -(1 / 2) * c
    let A : ℝ → ℝ → ℝ := fun _ _ ↦ c - 1 / 2
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let C : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    (∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
      x tVec nVec bVec κ τ f g h A B C s t) ∧
    (∀ s t : ℝ, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1) ∧
    (∀ s t : ℝ, Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t) ∧
    (∀ s t : ℝ, HasDerivAt (fun y ↦ tVec y t) (κ s t • nVec s t) s) ∧
    (∀ s t : ℝ, HasDerivAt (fun y ↦ nVec y t) (τ s t • tVec s t - κ s t • bVec s t) s) ∧
    (∀ s t : ℝ, HasDerivAt (fun y ↦ bVec y t) (-(τ s t • nVec s t)) s) ∧
    (∀ s t : ℝ, HasDerivAt (fun r ↦ tVec s r) (f s t • tVec s t + g s t • nVec s t) t) ∧
    (∀ s t : ℝ, HasDerivAt (fun r ↦ bVec s r) (-(h s t • nVec s t) - f s t • bVec s t) t) := by
  intro x tVec nVec bVec κ τ f g h A B C
  have hU : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 + c * p.2) :=
    contDiff_fst.add (contDiff_const.mul contDiff_snd)
  have hx_cd : ContDiff ℝ 2 (Function.uncurry x) :=
    (contDiff_pi.mpr fun k ↦ by
      fin_cases k <;> simp only [helixGamma, PseudoEuclidean.antiDiag3IsoLorentz_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      · exact ((hU.sin.sub hU).div_const (Real.sqrt 2))
      · exact hU.cos
      · exact ((hU.sin.add hU).div_const (Real.sqrt 2))).add
      (contDiff_snd.smul contDiff_const)
  have ht_cd : ContDiff ℝ 2 (Function.uncurry tVec) := contDiff_pi.mpr fun k ↦ by
    fin_cases k <;> simp only [tVec, helixT, PseudoEuclidean.antiDiag3IsoLorentz_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact (hU.cos.sub contDiff_const).div_const (Real.sqrt 2)
    · exact hU.sin.neg
    · exact (hU.cos.add contDiff_const).div_const (Real.sqrt 2)
  have hn_cd : ContDiff ℝ 2 (Function.uncurry nVec) := contDiff_pi.mpr fun k ↦ by
    fin_cases k <;> simp only [nVec, helixN, PseudoEuclidean.antiDiag3IsoLorentz_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact (hU.sin.neg.sub contDiff_const).div_const (Real.sqrt 2)
    · exact hU.cos.neg
    · exact (hU.sin.neg.add contDiff_const).div_const (Real.sqrt 2)
  have hls (s t : ℝ) : HasDerivAt (fun y ↦ y + c * t) 1 s := by
    simpa using (hasDerivAt_id' s).add_const (c * t)
  have hlt (s t : ℝ) : HasDerivAt (fun r ↦ s + c * r) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_add s
  have hγ_d (u : ℝ) : HasDerivAt helixGamma (helixT u) u := hasDerivAt_pi.mpr fun k ↦ by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    all_goals simp only [helixGamma, helixT, PseudoEuclidean.antiDiag3IsoLorentz_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact (((Real.hasDerivAt_sin u).sub (hasDerivAt_id' u)).div_const
        (Real.sqrt 2)).congr_deriv (by ring)
    · exact (Real.hasDerivAt_cos u).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin u).add (hasDerivAt_id' u)).div_const
        (Real.sqrt 2)).congr_deriv (by ring)
  have ht_d (u : ℝ) : HasDerivAt helixT (helixN u) u := hasDerivAt_pi.mpr fun k ↦ by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    all_goals simp only [helixT, helixN, PseudoEuclidean.antiDiag3IsoLorentz_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact (((Real.hasDerivAt_cos u).sub (hasDerivAt_const u 1)).div_const
        (Real.sqrt 2)).congr_deriv (by ring)
    · exact (Real.hasDerivAt_sin u).fun_neg
    · exact (((Real.hasDerivAt_cos u).add (hasDerivAt_const u 1)).div_const
        (Real.sqrt 2)).congr_deriv (by ring)
  have hn_d (u : ℝ) : HasDerivAt helixN ((-1 / 2 : ℝ) • helixT u - helixB u) u :=
    hasDerivAt_pi.mpr fun k ↦ by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      all_goals simp only [helixT, helixN, helixB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        PseudoEuclidean.antiDiag3IsoLorentz_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact (((Real.hasDerivAt_sin u).fun_neg.sub (hasDerivAt_const u 0)).div_const
          (Real.sqrt 2)).congr_deriv (by ring)
      · exact (Real.hasDerivAt_cos u).fun_neg.congr_deriv (by ring)
      · exact (((Real.hasDerivAt_sin u).fun_neg.add (hasDerivAt_const u 0)).div_const
          (Real.sqrt 2)).congr_deriv (by ring)
  have hb_d (u : ℝ) : HasDerivAt helixB ((1 / 2 : ℝ) • helixN u) u :=
    hasDerivAt_pi.mpr fun k ↦ by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      all_goals simp only [helixN, helixB, Pi.smul_apply, smul_eq_mul,
        PseudoEuclidean.antiDiag3IsoLorentz_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact ((((Real.hasDerivAt_cos u).const_mul (1 / 2)).sub
          (hasDerivAt_const u (-1 / 2))).div_const (Real.sqrt 2)).congr_deriv (by ring)
      · exact ((Real.hasDerivAt_sin u).const_mul (-(1 / 2))).congr_deriv (by ring)
      · exact ((((Real.hasDerivAt_cos u).const_mul (1 / 2)).add
          (hasDerivAt_const u (-1 / 2))).div_const (Real.sqrt 2)).congr_deriv (by ring)
  have hfr : ∀ p : ℝ × ℝ, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2)) := fun p ↦ by
    rw [isAntiDiagFrame_darbouxFrame3_iff (fun a b ↦ antiDiagContBilin3_isSymm.eq a b)]
    have hsc := Real.sin_sq_add_cos_sq (p.1 + c * p.2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      dsimp [tVec, nVec, bVec, helixT, helixN, helixB]
      rw [← PseudoEuclidean.antiDiagInner_def,
        PseudoEuclidean.antiDiagInner_antiDiag3IsoLorentz_symm,
        PseudoEuclidean.pseudoEuclideanSign_three_one, PseudoEuclidean.signedInner_apply,
        Fin.sum_univ_three]
      simp; nlinarith)
  have hxs : ∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ x y p.2) (tVec p.1 p.2) p.1 := fun p ↦ by
    simpa [x] using ((hγ_d (p.1 + c * p.2)).scomp p.1 (hls p.1 p.2)).add_const
      (p.2 • PseudoEuclidean.antiDiag3IsoLorentz.symm ![0, 0, -1])
  have hxt : ∀ p : ℝ × ℝ, HasDerivAt (fun r ↦ x p.1 r)
      (A p.1 p.2 • tVec p.1 p.2 + B p.1 p.2 • nVec p.1 p.2 + C p.1 p.2 • bVec p.1 p.2) p.2 :=
    fun p ↦ by
      have hid := ((hasDerivAt_id' p.2).smul_const
        (PseudoEuclidean.antiDiag3IsoLorentz.symm ![0, 0, -1]))
      refine (((hγ_d (p.1 + c * p.2)).scomp p.2 (hlt p.1 p.2)).add hid).congr_deriv ?_
      ext k; fin_cases k <;>
        simp [A, B, C, tVec, nVec, bVec, helixT, helixN, helixB,
          PseudoEuclidean.antiDiag3IsoLorentz_symm_apply] <;> ring
  have hts_eq : ∀ s t : ℝ, HasDerivAt (fun y ↦ tVec y t) (κ s t • nVec s t) s := fun s t ↦ by
    change HasDerivAt (helixT ∘ fun y ↦ y + c * t) (κ s t • nVec s t) s
    exact ((ht_d (s + c * t)).scomp s (hls s t)).congr_deriv (by dsimp only [κ, nVec])
  have hns_eq : ∀ s t : ℝ, HasDerivAt (fun y ↦ nVec y t)
      (τ s t • tVec s t - κ s t • bVec s t) s := fun s t ↦ by
    change HasDerivAt (helixN ∘ fun y ↦ y + c * t) (τ s t • tVec s t - κ s t • bVec s t) s
    exact ((hn_d (s + c * t)).scomp s (hls s t)).congr_deriv (by
      dsimp only [κ, τ, tVec, bVec]; ext k; fin_cases k <;> simp)
  have hbs_eq : ∀ s t : ℝ, HasDerivAt (fun y ↦ bVec y t) (-(τ s t • nVec s t)) s := fun s t ↦ by
    change HasDerivAt (helixB ∘ fun y ↦ y + c * t) (-(τ s t • nVec s t)) s
    exact ((hb_d (s + c * t)).scomp s (hls s t)).congr_deriv (by
      dsimp only [τ, nVec]; ext k; fin_cases k <;> simp <;> ring)
  have htt_eq : ∀ s t : ℝ, HasDerivAt (fun r ↦ tVec s r)
      (f s t • tVec s t + g s t • nVec s t) t := fun s t ↦ by
    change HasDerivAt (helixT ∘ fun r ↦ s + c * r) (f s t • tVec s t + g s t • nVec s t) t
    exact ((ht_d (s + c * t)).scomp t (hlt s t)).congr_deriv (by dsimp only [f, g, nVec]; simp)
  have hnt_eq : ∀ s t : ℝ, HasDerivAt (fun r ↦ nVec s r)
      (h s t • tVec s t - g s t • bVec s t) t := fun s t ↦ by
    change HasDerivAt (helixN ∘ fun r ↦ s + c * r) (h s t • tVec s t - g s t • bVec s t) t
    exact ((hn_d (s + c * t)).scomp t (hlt s t)).congr_deriv (by
      dsimp only [g, h, tVec, bVec]; ext k; fin_cases k <;> simp <;> ring)
  have hbt_eq : ∀ s t : ℝ, HasDerivAt (fun r ↦ bVec s r)
      (-(h s t • nVec s t) - f s t • bVec s t) t := fun s t ↦ by
    change HasDerivAt (helixB ∘ fun r ↦ s + c * r) (-(h s t • nVec s t) - f s t • bVec s t) t
    exact ((hb_d (s + c * t)).scomp t (hlt s t)).congr_deriv (by
      dsimp only [f, h, nVec]; ext k; fin_cases k <;> simp <;> ring)
  have hS : ∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
      x tVec nVec bVec κ τ f g h A B C s t := fun s t ↦ by
    rw [isMovingNullSurfaceAt_iff]
    exact ⟨hx_cd.contDiffAt, ht_cd.differentiable (by norm_num) (s, t),
      hn_cd.differentiable (by norm_num) (s, t), contDiffAt_const, contDiffAt_const,
      contDiffAt_const, Filter.Eventually.of_forall hfr, Filter.Eventually.of_forall hxs,
      Filter.Eventually.of_forall hxt,
      Filter.Eventually.of_forall fun p ↦
        hasDerivAt_darbouxFrame3_frenet_iff.mpr ⟨hts_eq p.1 p.2, hns_eq p.1 p.2, hbs_eq p.1 p.2⟩,
      Filter.Eventually.of_forall fun p ↦
        hasDerivAt_darbouxFrame3_movingTime_iff.mpr
          ⟨htt_eq p.1 p.2, hnt_eq p.1 p.2, hbt_eq p.1 p.2⟩⟩
  have hdet : ∀ s t : ℝ, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1 :=
    fun s t ↦ by
      have hsc := Real.sin_sq_add_cos_sq (s + c * t)
      rw [darbouxFrame3_def]
      change Matrix.det (Matrix.of ![tVec s t, nVec s t, bVec s t]) = 1
      rw [Matrix.det_fin_three]
      dsimp [tVec, nVec, bVec, helixT, helixN, helixB]
      simp only [PseudoEuclidean.antiDiag3IsoLorentz_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp; rw [Real.sq_sqrt (by norm_num)]; nlinarith
  have hzc : ∀ s t : ℝ, Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t := fun s t ↦ by
    rw [isZeroCurvatureAt_darboux3_iff (differentiableAt_const _) (differentiableAt_const _)
      (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)]
    exact ⟨by dsimp only [κ, f, g]; simp, by dsimp only [τ, f, h]; simp,
      by dsimp only [κ, τ, f, g, h]; simp; ring⟩
  exact ⟨hS, hdet, hzc, hts_eq, hns_eq, hbs_eq, htt_eq, hbt_eq⟩

/-- **Joint regular non-vacuity witness for Case 1 (`S = tVec`)**: The moving null-helix surface
with wave speed `c = 1` (`κ = 1 ≠ 0`, `τ = -1 / 2 ≠ 0`, `f = 0`, `g = 1`, `h = -1 / 2`,
`A = 1 / 2`, `B = 0`, `C = 1 ≠ 0`) is a globally `det = 1`, zero-curvature, regular
`IsMovingNullSurfaceAt` solving `IsHeisenbergSpinAt tVec s t` everywhere on `ℝ²` with null
spin vector `tVec`. -/
theorem exists_heisenberg_t_witness :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ),
      (∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
        x tVec nVec bVec κ τ f g h A B C s t) ∧
      (∀ s t : ℝ, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1) ∧
      (∀ s t : ℝ, Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
        (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t) ∧
      (∀ s t : ℝ, IsHeisenbergSpinAt tVec s t) ∧
      (∀ s t : ℝ, C s t ≠ 0 ∧
        PseudoEuclidean.IsBilinSurfaceRegularAt (PseudoEuclidean.antiDiagContBilin 3) x s t ∧
        PseudoEuclidean.IsBilinUnitNormalAt (PseudoEuclidean.antiDiagContBilin 3) x
          (nullSurfaceNormal 1 B C tVec nVec) s t) ∧
      (∀ s t : ℝ, κ s t ≠ 0 ∧ τ s t ≠ 0) ∧
      (∀ s t : ℝ, PseudoEuclidean.antiDiagContBilin 3 (tVec s t) (tVec s t) = 0) := by
  obtain ⟨hS, hdet, hzc, hts, hns, _, htt, _⟩ := helix_isMovingNullSurface 1
  have hfr_st : ∀ s t : ℝ, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (helixT (s + 1 * t)) (helixN (s + 1 * t))
        (helixB (s + 1 * t))) := fun s t ↦
    ((isMovingNullSurfaceAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ s t).mp
      (hS s t)).2.2.2.2.2.2.1.self_of_nhds
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, hS, hdet, hzc, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [isHeisenbergSpinAt_tVec_iff
      (tVec := fun s t ↦ helixT (s + 1 * t))
      (nVec := fun s t ↦ helixN (s + 1 * t))
      (bVec := fun s t ↦ helixB (s + 1 * t))
      (κ := fun _ _ ↦ 1) (τ := fun _ _ ↦ -1 / 2)
      (f := fun _ _ ↦ 0) (g := fun _ _ ↦ 1)
      (hfr_st s t) (hdet s t) (differentiableAt_const _)
      (Filter.Eventually.of_forall fun y ↦ hts y t) (hns s t) (htt s t)]
    norm_num
  · intro s t
    exact ⟨one_ne_zero, (hS s t).isBilinSurfaceRegularAt_iff.mpr one_ne_zero,
      (hS s t).isBilinUnitNormalAt (one_pow 2) one_ne_zero⟩
  · intro _ _; norm_num
  · intro s t; exact (darbouxFrame3_causal_character (hfr_st s t)).2.1

/-- **Joint regular non-vacuity witness for Case 2 (`S = nVec`, `α₁ ≠ 0`)**: An explicit globally
smooth and globally regular moving null surface on `ℝ²` with `κ(s, t) = exp (s + 2 t)`,
`τ(s, t) = -(1 / 2) exp (-(s + 2 t))`, `α₁(t) = 1 / 2 ≠ 0`, `f = 1`, `g = κ`, `h = τ`,
`A = 7 / 2`, `B = -2 κ`, `C = -κ² ≠ 0`, `det = 1`, `IsMovingNullSurfaceAt`,
`IsBilinSurfaceRegularAt`, `IsZeroCurvatureAt`, `IsHeisenbergSpinAt nVec`, and spacelike
normal `antiDiagContBilin 3 (nVec s t) (nVec s t) = 1`. -/
theorem exists_heisenberg_n_witness :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ) (α₁ : ℝ → ℝ),
      (∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
        x tVec nVec bVec κ τ f g h A B C s t) ∧
      (∀ s t : ℝ, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1) ∧
      (∀ s t : ℝ, Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
        (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t) ∧
      (∀ s t : ℝ, IsHeisenbergSpinAt nVec s t) ∧
      (∀ s t : ℝ, C s t ≠ 0 ∧
        PseudoEuclidean.IsBilinSurfaceRegularAt (PseudoEuclidean.antiDiagContBilin 3) x s t ∧
        PseudoEuclidean.IsBilinUnitNormalAt (PseudoEuclidean.antiDiagContBilin 3) x
          (nullSurfaceNormal 1 B C tVec nVec) s t) ∧
      (∀ s t : ℝ, f s t = -(κ s t * τ s t) + α₁ t ∧ α₁ t ≠ 0) ∧
      (κ 0 0 ≠ κ 1 0 ∧ τ 0 0 ≠ τ 1 0) ∧
      (∀ s t : ℝ, PseudoEuclidean.antiDiagContBilin 3 (nVec s t) (nVec s t) = 1) := by
  let e : ℝ → ℝ → ℝ := fun s t ↦ Real.exp (s + 2 * t)
  let ei : ℝ → ℝ → ℝ := fun s t ↦ (e s t)⁻¹
  let tTilde : ℝ → Fin 3 → ℝ := fun w ↦ ![1 - w + w ^ 2 / 4, w - w ^ 2 / 2, -(w ^ 2) / 2]
  let nTilde : ℝ → Fin 3 → ℝ := fun w ↦ ![-w / 2 + w ^ 2 / 4, 1 - w ^ 2 / 2, -w - w ^ 2 / 2]
  let bTilde : ℝ → Fin 3 → ℝ := fun w ↦ ![-(w ^ 2) / 8, w / 2 + w ^ 2 / 4, 1 + w + w ^ 2 / 4]
  let x : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦
    e s t • ![5 / 2 - 3 / 2 * (s + t) + (s + t) ^ 2 / 4,
      -2 + 2 * (s + t) - (s + t) ^ 2 / 2, -1 + (s + t) - (s + t) ^ 2 / 2]
  let tVec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ e s t • tTilde (s + t)
  let nVec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ nTilde (s + t)
  let bVec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ ei s t • bTilde (s + t)
  let κ : ℝ → ℝ → ℝ := e
  let τ : ℝ → ℝ → ℝ := fun s t ↦ -(1 / 2) * ei s t
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let g : ℝ → ℝ → ℝ := e
  let h : ℝ → ℝ → ℝ := τ
  let A : ℝ → ℝ → ℝ := fun _ _ ↦ 7 / 2
  let B : ℝ → ℝ → ℝ := fun s t ↦ -2 * e s t
  let C : ℝ → ℝ → ℝ := fun s t ↦ -(e s t ^ 2)
  let α₁ : ℝ → ℝ := fun _ ↦ 1 / 2
  have he_ne : ∀ s t : ℝ, e s t ≠ 0 := fun s t ↦ Real.exp_ne_zero _
  have hW : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 + p.2) := contDiff_fst.add contDiff_snd
  have he_cd : ContDiff ℝ 2 (Function.uncurry e) :=
    (contDiff_fst.add (contDiff_const.mul contDiff_snd)).exp
  have hx_cd : ContDiff ℝ 2 (Function.uncurry x) :=
    he_cd.smul (contDiff_pi.mpr fun k ↦ by
      fin_cases k
      · exact (contDiff_const.sub (contDiff_const.mul hW)).add ((hW.pow 2).div_const 4)
      · exact (contDiff_const.add (contDiff_const.mul hW)).sub ((hW.pow 2).div_const 2)
      · exact (contDiff_const.add hW).sub ((hW.pow 2).div_const 2))
  have ht_cd : ContDiff ℝ 2 (Function.uncurry tVec) :=
    he_cd.smul (contDiff_pi.mpr fun k ↦ by
      fin_cases k
      · exact (contDiff_const.sub hW).add ((hW.pow 2).div_const 4)
      · exact hW.sub ((hW.pow 2).div_const 2)
      · exact (hW.pow 2).neg.div_const 2)
  have hn_cd : ContDiff ℝ 2 (Function.uncurry nVec) := contDiff_pi.mpr fun k ↦ by
    fin_cases k
    · exact (hW.neg.div_const 2).add ((hW.pow 2).div_const 4)
    · exact contDiff_const.sub ((hW.pow 2).div_const 2)
    · exact hW.neg.sub ((hW.pow 2).div_const 2)
  have hws (s t : ℝ) : HasDerivAt (fun y ↦ y + t) 1 s := by
    simpa using (hasDerivAt_id' s).add_const t
  have hwt (s t : ℝ) : HasDerivAt (fun r ↦ s + r) 1 t := by
    simpa using (hasDerivAt_id' t).const_add s
  have hes (s t : ℝ) : HasDerivAt (fun y ↦ e y t) (e s t) s := by
    simpa [e] using ((hasDerivAt_id' s).add_const (2 * t)).exp
  have het (s t : ℝ) : HasDerivAt (fun r ↦ e s r) (2 * e s t) t := by
    simpa [e, mul_comm] using (((hasDerivAt_id' t).const_mul 2).const_add s).exp
  have heis (s t : ℝ) : HasDerivAt (fun y ↦ ei y t) (-ei s t) s :=
    ((hes s t).inv (he_ne s t)).congr_deriv (by
      have hne := he_ne s t; dsimp [ei]; field_simp [hne])
  have heit (s t : ℝ) : HasDerivAt (fun r ↦ ei s r) (-2 * ei s t) t :=
    ((het s t).inv (he_ne s t)).congr_deriv (by
      have hne := he_ne s t; dsimp [ei]; field_simp [hne])
  have htt_d (w : ℝ) : HasDerivAt tTilde ![-1 + w / 2, 1 - w, -w] w :=
    hasDerivAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact (((hasDerivAt_const w 1).sub (hasDerivAt_id' w)).add
          ((hasDerivAt_pow 2 w).div_const 4)).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_id' w).sub ((hasDerivAt_pow 2 w).div_const 2)).congr_deriv (by simp)
      · exact ((hasDerivAt_pow 2 w).neg.div_const 2).congr_deriv (by simp; ring)
  have hnt_d (w : ℝ) : HasDerivAt nTilde ![-1 / 2 + w / 2, -w, -1 - w] w :=
    hasDerivAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact (((hasDerivAt_id' w).neg.div_const 2).add
          ((hasDerivAt_pow 2 w).div_const 4)).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_const w 1).sub ((hasDerivAt_pow 2 w).div_const 2)).congr_deriv (by simp)
      · exact ((hasDerivAt_id' w).neg.sub ((hasDerivAt_pow 2 w).div_const 2)).congr_deriv (by simp)
  have hbt_d (w : ℝ) : HasDerivAt bTilde ![-w / 4, 1 / 2 + w / 2, 1 + w / 2] w :=
    hasDerivAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact ((hasDerivAt_pow 2 w).neg.div_const 8).congr_deriv (by simp; ring)
      · exact (((hasDerivAt_id' w).div_const 2).add
          ((hasDerivAt_pow 2 w).div_const 4)).congr_deriv (by simp; ring)
      · exact (((hasDerivAt_const w 1).add (hasDerivAt_id' w)).add
          ((hasDerivAt_pow 2 w).div_const 4)).congr_deriv (by simp; ring)
  have hfr : ∀ p : ℝ × ℝ, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2)) := fun p ↦ by
    rw [isAntiDiagFrame_darbouxFrame3_iff (fun a b ↦ antiDiagContBilin3_isSymm.eq a b)]
    have hne := he_ne p.1 p.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      dsimp [tVec, nVec, bVec, ei, tTilde, nTilde, bTilde]
      rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hne]; ring)
  have hxs : ∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ x y p.2) (tVec p.1 p.2) p.1 := fun p ↦ by
    have hP : HasDerivAt (fun y ↦ ![5 / 2 - 3 / 2 * (y + p.2) + (y + p.2) ^ 2 / 4,
        -2 + 2 * (y + p.2) - (y + p.2) ^ 2 / 2, -1 + (y + p.2) - (y + p.2) ^ 2 / 2])
        ![-3 / 2 + (p.1 + p.2) / 2, 2 - (p.1 + p.2), 1 - (p.1 + p.2)] p.1 :=
      hasDerivAt_pi.mpr fun k ↦ by
        fin_cases k
        · exact (((hasDerivAt_const p.1 (5 / 2 : ℝ)).sub
            ((hws p.1 p.2).const_mul (3 / 2 : ℝ))).add
            (((hws p.1 p.2).fun_pow 2).div_const 4)).congr_deriv (by simp; ring)
        · exact (((hasDerivAt_const p.1 (-2 : ℝ)).add
            ((hws p.1 p.2).const_mul (2 : ℝ))).sub
            (((hws p.1 p.2).fun_pow 2).div_const 2)).congr_deriv (by simp)
        · exact (((hasDerivAt_const p.1 (-1 : ℝ)).add (hws p.1 p.2)).sub
            (((hws p.1 p.2).fun_pow 2).div_const 2)).congr_deriv (by simp)
    refine ((hes p.1 p.2).smul hP).congr_deriv ?_
    ext k; fin_cases k <;> simp [tVec, tTilde] <;> ring
  have hxt : ∀ p : ℝ × ℝ, HasDerivAt (fun r ↦ x p.1 r)
      (A p.1 p.2 • tVec p.1 p.2 + B p.1 p.2 • nVec p.1 p.2 + C p.1 p.2 • bVec p.1 p.2) p.2 :=
    fun p ↦ by
      have hP : HasDerivAt (fun r ↦ ![5 / 2 - 3 / 2 * (p.1 + r) + (p.1 + r) ^ 2 / 4,
          -2 + 2 * (p.1 + r) - (p.1 + r) ^ 2 / 2, -1 + (p.1 + r) - (p.1 + r) ^ 2 / 2])
          ![-3 / 2 + (p.1 + p.2) / 2, 2 - (p.1 + p.2), 1 - (p.1 + p.2)] p.2 :=
        hasDerivAt_pi.mpr fun k ↦ by
          fin_cases k
          · exact (((hasDerivAt_const p.2 (5 / 2 : ℝ)).sub
              ((hwt p.1 p.2).const_mul (3 / 2 : ℝ))).add
              (((hwt p.1 p.2).fun_pow 2).div_const 4)).congr_deriv (by simp; ring)
          · exact (((hasDerivAt_const p.2 (-2 : ℝ)).add
              ((hwt p.1 p.2).const_mul (2 : ℝ))).sub
              (((hwt p.1 p.2).fun_pow 2).div_const 2)).congr_deriv (by simp)
          · exact (((hasDerivAt_const p.2 (-1 : ℝ)).add (hwt p.1 p.2)).sub
              (((hwt p.1 p.2).fun_pow 2).div_const 2)).congr_deriv (by simp)
      have hne := he_ne p.1 p.2
      refine ((het p.1 p.2).smul hP).congr_deriv ?_
      ext k; fin_cases k <;> simp [A, B, C, ei, tVec, nVec, bVec, tTilde, nTilde, bTilde] <;>
        field_simp [hne] <;> ring
  have hfen : ∀ p : ℝ × ℝ, ∀ a : Fin 3,
      HasDerivAt (fun y ↦ darbouxFrame3 (tVec y p.2) (nVec y p.2) (bVec y p.2) a)
        (∑ c : Fin 3, darbouxLambda3 (κ p.1 p.2) (τ p.1 p.2) a c •
          darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.1 := fun p ↦ by
    rw [hasDerivAt_darbouxFrame3_frenet_iff]
    have hne := he_ne p.1 p.2
    refine ⟨?_, ?_, ?_⟩
    · refine ((hes p.1 p.2).smul ((htt_d (p.1 + p.2)).scomp p.1 (hws p.1 p.2))).congr_deriv ?_
      ext k; fin_cases k <;> simp [κ, tTilde, nVec, nTilde] <;> ring
    · refine ((hnt_d (p.1 + p.2)).scomp p.1 (hws p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp [κ, τ, ei, tVec, bVec, tTilde, bTilde] <;>
        field_simp [hne] <;> ring
    · refine ((heis p.1 p.2).smul ((hbt_d (p.1 + p.2)).scomp p.1 (hws p.1 p.2))).congr_deriv ?_
      ext k; fin_cases k <;> simp [τ, nVec, nTilde, bTilde] <;> ring
  have htm : ∀ p : ℝ × ℝ, ∀ a : Fin 3,
      HasDerivAt (fun r ↦ darbouxFrame3 (tVec p.1 r) (nVec p.1 r) (bVec p.1 r) a)
        (∑ c : Fin 3, movingTimeMat (f p.1 p.2) (g p.1 p.2) (h p.1 p.2) a c •
          darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.2 := fun p ↦ by
    rw [hasDerivAt_darbouxFrame3_movingTime_iff]
    have hne := he_ne p.1 p.2
    refine ⟨?_, ?_, ?_⟩
    · refine ((het p.1 p.2).smul ((htt_d (p.1 + p.2)).scomp p.2 (hwt p.1 p.2))).congr_deriv ?_
      ext k; fin_cases k <;> simp [f, g, tVec, nVec, tTilde, nTilde] <;> ring
    · refine ((hnt_d (p.1 + p.2)).scomp p.2 (hwt p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp [g, h, τ, ei, tVec, bVec, tTilde, bTilde] <;>
        field_simp [hne] <;> ring
    · refine ((heit p.1 p.2).smul ((hbt_d (p.1 + p.2)).scomp p.2 (hwt p.1 p.2))).congr_deriv ?_
      ext k; fin_cases k <;> simp [f, h, τ, nVec, bVec, nTilde, bTilde] <;> ring
  have hS : ∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
      x tVec nVec bVec κ τ f g h A B C s t := fun s t ↦ by
    rw [isMovingNullSurfaceAt_iff]
    exact ⟨hx_cd.contDiffAt, ht_cd.differentiable (by norm_num) (s, t),
      hn_cd.differentiable (by norm_num) (s, t), contDiffAt_const,
      ((contDiff_const.mul he_cd).of_le (by norm_num)).contDiffAt,
      ((he_cd.pow 2).neg.of_le (by norm_num)).contDiffAt,
      Filter.Eventually.of_forall hfr, Filter.Eventually.of_forall hxs,
      Filter.Eventually.of_forall hxt, Filter.Eventually.of_forall hfen,
      Filter.Eventually.of_forall htm⟩
  have hdet : ∀ s t : ℝ, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1 :=
    fun s t ↦ by
      have hne := he_ne s t
      rw [darbouxFrame3_def]
      change Matrix.det (Matrix.of ![tVec s t, nVec s t, bVec s t]) = 1
      rw [Matrix.det_fin_three]
      dsimp only [tVec, nVec, bVec, ei, tTilde, nTilde, bTilde]
      simp; field_simp [hne]; ring
  refine ⟨x, tVec, nVec, bVec, κ, τ, f, g, h, A, B, C, α₁, hS, hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [isZeroCurvatureAt_darboux3_iff (het s t).differentiableAt
      ((heit s t).const_mul (-(1 / 2 : ℝ))).differentiableAt (differentiableAt_const _)
      (hes s t).differentiableAt ((heis s t).const_mul (-(1 / 2 : ℝ))).differentiableAt,
      (het s t).deriv, ((heit s t).const_mul (-(1 / 2 : ℝ))).deriv, deriv_const,
      (hes s t).deriv, ((heis s t).const_mul (-(1 / 2 : ℝ))).deriv]
    have hne := he_ne s t
    exact ⟨by ring, by dsimp [τ, f, h]; ring,
      by dsimp [κ, τ, g, h, ei]; field_simp [hne]; ring⟩
  · intro s t
    rw [isHeisenbergSpinAt_nVec_iff (hfr (s, t)) (hdet s t) (hes s t).differentiableAt
      ((heis s t).const_mul (-(1 / 2 : ℝ))).differentiableAt
      (Filter.Eventually.of_forall fun y ↦
        (hasDerivAt_darbouxFrame3_frenet_iff.mp (hfen (y, t))).2.1)
      (hasDerivAt_darbouxFrame3_frenet_iff.mp (hfen (s, t))).1
      (hasDerivAt_darbouxFrame3_frenet_iff.mp (hfen (s, t))).2.2
      (hasDerivAt_darbouxFrame3_movingTime_iff.mp (htm (s, t))).2.1,
      (hes s t).deriv, ((heis s t).const_mul (-(1 / 2 : ℝ))).deriv]
    exact ⟨by dsimp [h, τ]; ring, by dsimp [g]⟩
  · intro s t
    have hC0 : C s t ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (he_ne s t))
    exact ⟨hC0, (hS s t).isBilinSurfaceRegularAt_iff.mpr hC0,
      (hS s t).isBilinUnitNormalAt (one_pow 2) hC0⟩
  · intro s t
    have hne := he_ne s t
    exact ⟨by dsimp [f, κ, τ, α₁, ei]; field_simp [hne]; ring, by dsimp [α₁]; norm_num⟩
  · have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    refine ⟨?_, ?_⟩
    · dsimp [κ, e]; simp [h1.ne]
    · dsimp [τ, ei, e]; simp only [mul_zero, Real.exp_zero, inv_one, add_zero]
      intro heq
      have hinv : Real.exp 1 = 1 := by
        have : (Real.exp 1)⁻¹ = 1 := by linarith
        simpa using congrArg Inv.inv this
      exact h1.ne' hinv
  · intro s t; exact (darbouxFrame3_causal_character (hfr (s, t))).1

/-- **Joint regular non-vacuity witness for Case 3 (`S = bVec`, `τ ≠ 0`)**: The moving null-helix
surface with wave speed `c = -1 / 2` (`κ = 1 ≠ 0`, `τ = -1 / 2 ≠ 0`, `f = 0`, `g = -1 / 2`,
`h = 1 / 4`, `A = -1`, `B = 0`, `C = 1 ≠ 0`) is a globally `det = 1`, zero-curvature, regular
`IsMovingNullSurfaceAt` solving `IsHeisenbergSpinAt bVec s t` everywhere on `ℝ²` with null
spin vector `bVec`. -/
theorem exists_heisenberg_b_witness :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ),
      (∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
        x tVec nVec bVec κ τ f g h A B C s t) ∧
      (∀ s t : ℝ, Matrix.det (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)) = 1) ∧
      (∀ s t : ℝ, Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
        (fun y r ↦ movingTimeMat (f y r) (g y r) (h y r)) s t) ∧
      (∀ s t : ℝ, IsHeisenbergSpinAt bVec s t) ∧
      (∀ s t : ℝ, C s t ≠ 0 ∧
        PseudoEuclidean.IsBilinSurfaceRegularAt (PseudoEuclidean.antiDiagContBilin 3) x s t ∧
        PseudoEuclidean.IsBilinUnitNormalAt (PseudoEuclidean.antiDiagContBilin 3) x
          (nullSurfaceNormal 1 B C tVec nVec) s t) ∧
      (∀ s t : ℝ, κ s t ≠ 0 ∧ τ s t ≠ 0) ∧
      (∀ s t : ℝ, PseudoEuclidean.antiDiagContBilin 3 (bVec s t) (bVec s t) = 0) := by
  obtain ⟨hS, hdet, hzc, _, hns, hbs, _, hbt⟩ := helix_isMovingNullSurface (-1 / 2)
  have hfr_st : ∀ s t : ℝ, PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (helixT (s + -1 / 2 * t)) (helixN (s + -1 / 2 * t))
        (helixB (s + -1 / 2 * t))) := fun s t ↦
    ((isMovingNullSurfaceAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ s t).mp
      (hS s t)).2.2.2.2.2.2.1.self_of_nhds
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, hS, hdet, hzc, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [isHeisenbergSpinAt_bVec_iff
      (tVec := fun s t ↦ helixT (s + -1 / 2 * t))
      (nVec := fun s t ↦ helixN (s + -1 / 2 * t))
      (bVec := fun s t ↦ helixB (s + -1 / 2 * t))
      (κ := fun _ _ ↦ 1) (τ := fun _ _ ↦ -1 / 2)
      (f := fun _ _ ↦ 0) (h := fun _ _ ↦ -(1 / 2) * (-1 / 2))
      (hfr_st s t) (hdet s t) (differentiableAt_const _)
      (Filter.Eventually.of_forall fun y ↦ hbs y t) (hns s t) (hbt s t)]
    norm_num
  · intro s t
    exact ⟨one_ne_zero, (hS s t).isBilinSurfaceRegularAt_iff.mpr one_ne_zero,
      (hS s t).isBilinUnitNormalAt (one_pow 2) one_ne_zero⟩
  · intro _ _; norm_num
  · intro s t; exact (darbouxFrame3_causal_character (hfr_st s t)).2.2

end Witnesses

end Papers.arxiv_2401_12841
