module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Ureña, Antonio M. Vargas,
   "Numerical solution to a Parabolic-ODE Solow model with spatial diffusion and
   technology-induced motility", arXiv:2402.02197, https://arxiv.org/abs/2402.02197. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_02197.Convergence
public import Papers.arxiv_2402_02197.GFDMStencil2D
public import Papers.arxiv_2402_02197.Model
public import Papers.arxiv_2402_02197.Scheme

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Convergence from Classical Solutions to Explicit GFDM

Connects `IsSolowClassicalSolution2D` (Section 1) and the local truncation estimates of Section 3
with `solow_gfdm_convergence_margin` (Theorem 3.1), proving concrete `O(Δt + h³)` convergence
bounds for `C²`-in-time, `C³`-in-space classical solutions evaluated on interior 2D point clouds.

## Main declarations

* `Papers.arxiv_2402_02197.solow_gfdm_convergence_of_classical`: end-to-end convergence bound
  for classical solutions of  approximated by `IsGFDMScheme2D`.

## Source correspondence

* `arxivODE.tex` (`arXiv:2402.02197`):
  - Section 1 and Section 3:
    `solow_gfdm_convergence_of_classical`.

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in Section 3.
-/

public section

namespace Papers.arxiv_2402_02197

noncomputable section

private lemma sum_star_abs_cube_le {s : ℕ} (w : Fin s → ℝ) (S : Star2D s)
    {wmax hmax : ℝ} (hh_max : ∀ i : Fin s, ‖S.nodes i - S.center‖ ≤ hmax)
    (hw_max : ∑ i : Fin s, |w i| ≤ wmax) (hh_max_nn : 0 ≤ hmax) :
    ∑ i : Fin s, |w i| * ‖S.nodes i - S.center‖ ^ 3 ≤ wmax * hmax ^ 3 := by
  calc ∑ i : Fin s, |w i| * ‖S.nodes i - S.center‖ ^ 3
      ≤ ∑ i : Fin s, |w i| * hmax ^ 3 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hh_max i) 3) (abs_nonneg _)
    _ = (∑ i : Fin s, |w i|) * hmax ^ 3 := (Finset.sum_mul _ _ _).symm
    _ ≤ wmax * hmax ^ 3 := mul_le_mul_of_nonneg_right hw_max (pow_nonneg hh_max_nn 3)

/-- **End-to-End Classical-to-GFDM Convergence**:
connects `IsSolowClassicalSolution2D` (Section 1) and the 2D local truncation bounds
(Section 3) with `solow_gfdm_convergence_margin` (Theorem 3.1) for `C²`-in-time, `C³`-in-space
classical solutions whose PDE and ODE hold up to `t = 0`. -/
theorem solow_gfdm_convergence_of_classical {N s : ℕ} [NeZero N] {C : Cloud2D N s}
    (hPos : ∀ j : Fin N, (normalMatrix2D (C.star j)).PosDef)
    {L T χ δ : ℝ} {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {k₀ A₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {k A : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hsol : IsSolowClassicalSolution2D L T χ δ f gA k₀ A₀ k A)
    (hj_int : ∀ j : Fin N, C.points j ∈ squareInterior L)
    (hk_t0 : ∀ j : Fin N,
      HasDerivAt (fun s ↦ k (C.points j) s)
        (laplacian2D (fun y ↦ k y 0) (C.points j) -
          div2D (fun y ↦ (χ * k y 0) • grad2D (fun z ↦ A z 0) y) (C.points j) +
          A (C.points j) 0 * f (k (C.points j) 0) - δ * k (C.points j) 0) 0)
    (hA_t0 : ∀ j : Fin N,
      HasDerivAt (fun s ↦ A (C.points j) s)
        (A (C.points j) 0 * gA (C.points j) (A (C.points j) 0)) 0)
    (hk_t : ∀ x, ContDiff ℝ 2 (fun t ↦ k x t))
    (hA_t : ∀ x, ContDiff ℝ 2 (fun t ↦ A x t))
    (hk_x : ∀ t, ContDiff ℝ 3 (fun x ↦ k x t))
    (hA_x : ∀ t, ContDiff ℝ 3 (fun x ↦ A x t))
    {Mkt MAt Mkx MAx hmax wmaxLA wmaxDx wmaxDy : ℝ}
    (hMkt : ∀ x τ, |deriv (deriv (fun s ↦ k x s)) τ| ≤ Mkt)
    (hMAt : ∀ x τ, |deriv (deriv (fun s ↦ A x s)) τ| ≤ MAt)
    (hMkx : ∀ t z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x ↦ k x t))) z‖ ≤ Mkx)
    (hMAx : ∀ t z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x ↦ A x t))) z‖ ≤ MAx)
    (hMkt_nn : 0 ≤ Mkt) (hMAt_nn : 0 ≤ MAt) (hMkx_nn : 0 ≤ Mkx) (hMAx_nn : 0 ≤ MAx)
    (hh_max : ∀ j : Fin N, ∀ i : Fin s, ‖(C.star j).nodes i - (C.star j).center‖ ≤ hmax)
    (hh_max_nn : 0 ≤ hmax)
    (hw_LA : ∀ j : Fin N, ∑ i : Fin s, |gfdmLapWeight2D (C.star j) i| ≤ wmaxLA)
    (hw_Dx : ∀ j : Fin N, ∑ i : Fin s, |gfdmWeights2D (C.star j) i 0| ≤ wmaxDx)
    (hw_Dy : ∀ j : Fin N, ∑ i : Fin s, |gfdmWeights2D (C.star j) i 1| ≤ wmaxDy)
    {Mk0 Mk1 MA1 LA Ψ c : ℝ} {M : ℕ}
    (hk0_bdd : ∀ t, ∀ j : Fin N, |k (C.points j) t| ≤ Mk0)
    (hk1_bdd : ∀ t, ∀ j : Fin N,
      |partialX (fun y ↦ k y t) (C.points j)| ≤ Mk1 ∧
      |partialY (fun y ↦ k y t) (C.points j)| ≤ Mk1)
    (hA1_bdd : ∀ t, ∀ j : Fin N,
      |partialX (fun y ↦ A y t) (C.points j)| ≤ MA1 ∧
      |partialY (fun y ↦ A y t) (C.points j)| ≤ MA1)
    {kbar Abar : ℕ → Fin N → ℝ}
    (hkA_num : IsGFDMScheme2D C Δt χ δ 0 f gA kbar Abar)
    (hg_diff : ∀ n < M, ∀ j : Fin N,
      ∀ x ∈ Set.uIcc (A (C.points j) ((n : ℝ) * Δt)) (Abar n j),
        DifferentiableAt ℝ (gA (C.points j)) x)
    (hLA : ∀ n < M, ∀ j : Fin N,
      ∀ x ∈ Set.uIcc (A (C.points j) ((n : ℝ) * Δt)) (Abar n j),
        |gA (C.points j) x + x * deriv (gA (C.points j)) x| ≤ LA)
    (hLA_nn : 0 ≤ LA)
    (hf_diff : ∀ n < M, ∀ j : Fin N,
      ContinuousOn f (Set.uIcc (k (C.points j) ((n : ℝ) * Δt)) (kbar n j)) ∧
      DifferentiableOn ℝ f (Set.Ioo (min (k (C.points j) ((n : ℝ) * Δt)) (kbar n j))
        (max (k (C.points j) ((n : ℝ) * Δt)) (kbar n j))))
    (hΨ : ∀ n < M, ∀ j : Fin N,
      solowPsi (C.star j) χ f (k (C.points j) ((n : ℝ) * Δt))
        (C.nbrValues (fun p ↦ k (C.points p) ((n : ℝ) * Δt)) j) ≤ Ψ)
    (hΨ_nn : 0 ≤ Ψ) (hc_pos : 0 < c)
    (h_hip1 : ∀ n < M, ∀ j : Fin N,
      ∀ ξ ∈ Set.uIcc (k (C.points j) ((n : ℝ) * Δt)) (kbar n j),
        c ≤ gfdmLapCenterWeight2D (C.star j) +
          solowPhi1 (C.star j) χ δ (deriv f ξ) (Abar n j) (C.nbrValues (Abar n) j) -
          solowPhi2 (C.star j) χ (Abar n j) (C.nbrValues (Abar n) j))
    (h_hip2 : ∀ n < M, ∀ j : Fin N,
      ∀ ξ ∈ Set.uIcc (k (C.points j) ((n : ℝ) * Δt)) (kbar n j),
        Δt * (gfdmLapCenterWeight2D (C.star j) +
          solowPhi1 (C.star j) χ δ (deriv f ξ) (Abar n j) (C.nbrValues (Abar n) j) +
          solowPhi2 (C.star j) χ (Abar n j) (C.nbrValues (Abar n) j) + c) ≤ 2)
    (hMT : ∀ n < M, (n : ℝ) * Δt ≤ T)
    {m : ℕ} (hmM : m ≤ M) (hmT : (m : ℝ) * Δt ≤ T) :
    let kExact : ℕ → Fin N → ℝ := fun n j ↦ k (C.points j) ((n : ℝ) * Δt)
    let AExact : ℕ → Fin N → ℝ := fun n j ↦ A (C.points j) ((n : ℝ) * Δt)
    let RA := (MAt / 2) * Δt
    let ex := (Mkx / 6) * (wmaxDx * hmax ^ 3)
    let ey := (Mkx / 6) * (wmaxDy * hmax ^ 3)
    let fx := (MAx / 6) * (wmaxDx * hmax ^ 3)
    let fy := (MAx / 6) * (wmaxDy * hmax ^ 3)
    let fLap := (MAx / 6) * (wmaxLA * hmax ^ 3)
    let Rk := (Mkt / 2) * Δt + (Mkx / 6) * (wmaxLA * hmax ^ 3) +
      |χ| * (ex * MA1 + (Mk1 + ex) * fx + (ey * MA1 + (Mk1 + ey) * fy) + Mk0 * fLap)
    let E_A0 := maxGridAbs (fun j ↦ AExact 0 j - Abar 0 j)
    let E_k0 := maxGridAbs (fun j ↦ kExact 0 j - kbar 0 j)
    let A_bound := Real.exp (T * LA) * (E_A0 + T * RA)
    maxGridAbs (fun j ↦ AExact m j - Abar m j) ≤ A_bound ∧
      maxGridAbs (fun j ↦ kExact m j - kbar m j) ≤
        (1 - c * Δt) ^ m * E_k0 + (Ψ * A_bound + Rk) / c := by
  intro kExact AExact RA ex ey fx fy fLap Rk E_A0 E_k0 A_bound
  let rA : ℕ → Fin N → ℝ := fun n j ↦
    (AExact (n + 1) j - AExact n j) / Δt - AExact n j * gA (C.points j) (AExact n j)
  let rk : ℕ → Fin N → ℝ := fun n j ↦
    (kExact (n + 1) j - kExact n j) / Δt -
      (gfdmLap2D (C.star j) (kExact n j) (C.nbrValues (kExact n) j) +
        gfdmFlux2D (C.star j) χ (kExact n j) (C.nbrValues (kExact n) j)
          (AExact n j) (C.nbrValues (AExact n) j) +
        AExact n j * f (kExact n j) - δ * kExact n j)
  have hexact_A : ∀ n < M, ∀ j : Fin N,
      (AExact (n + 1) j - AExact n j) / Δt =
        AExact n j * gA (C.points j) (AExact n j) + rA n j := fun n _ j ↦ by
    dsimp only [rA]; ring
  have hexact_k : ∀ n < M, ∀ j : Fin N,
      (kExact (n + 1) j - kExact n j) / Δt =
        gfdmLap2D (C.star j) (kExact n j) (C.nbrValues (kExact n) j) +
          gfdmFlux2D (C.star j) χ (kExact n j) (C.nbrValues (kExact n) j)
            (AExact n j) (C.nbrValues (AExact n) j) +
          AExact n j * f (kExact n j) - δ * kExact n j + rk n j := fun n _ j ↦ by
    dsimp only [rk]; ring
  have hwLA_nn : 0 ≤ wmaxLA := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hw_LA 0)
  have hwDx_nn : 0 ≤ wmaxDx := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hw_Dx 0)
  have hwDy_nn : 0 ≤ wmaxDy := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hw_Dy 0)
  have hMk0_nn : 0 ≤ Mk0 := (abs_nonneg _).trans (hk0_bdd 0 0)
  have hMk1_nn : 0 ≤ Mk1 := (abs_nonneg _).trans (hk1_bdd 0 0).1
  have hMA1_nn : 0 ≤ MA1 := (abs_nonneg _).trans (hA1_bdd 0 0).1
  have hRA_nn : 0 ≤ RA := mul_nonneg (div_nonneg hMAt_nn (by norm_num)) hΔt.le
  have hex_nn : 0 ≤ ex := by dsimp only [ex]; positivity
  have hey_nn : 0 ≤ ey := by dsimp only [ey]; positivity
  have hfx_nn : 0 ≤ fx := by dsimp only [fx]; positivity
  have hfy_nn : 0 ≤ fy := by dsimp only [fy]; positivity
  have hfLap_nn : 0 ≤ fLap := by dsimp only [fLap]; positivity
  have hRk_nn : 0 ≤ Rk := by
    dsimp only [Rk]
    positivity
  have hr_bound : ∀ n < M, ∀ j : Fin N, |rA n j| ≤ RA ∧ |rk n j| ≤ Rk := by
    intro n hn j
    let tn := (n : ℝ) * Δt
    have hsucc : ((n + 1 : ℕ) : ℝ) * Δt = tn + Δt := by push_cast; ring
    have htn_le : tn ≤ T := hMT n hn
    have hj_dom : C.points j ∈ squareDomain L := by
      have hi := hj_int j
      rw [mem_squareInterior_iff] at hi
      rw [mem_squareDomain_iff]
      exact ⟨Set.Ioo_subset_Icc_self hi.1, Set.Ioo_subset_Icc_self hi.2⟩
    have h_sum_LA := sum_star_abs_cube_le (gfdmLapWeight2D (C.star j)) (C.star j)
      (hh_max j) (hw_LA j) hh_max_nn
    have h_sum_Dx := sum_star_abs_cube_le (fun i ↦ gfdmWeights2D (C.star j) i 0) (C.star j)
      (hh_max j) (hw_Dx j) hh_max_nn
    have h_sum_Dy := sum_star_abs_cube_le (fun i ↦ gfdmWeights2D (C.star j) i 1) (C.star j)
      (hh_max j) (hw_Dy j) hh_max_nn
    have hLap := abs_gfdmLap2D_sub_laplacian2D_le (hPos j) (hk_x tn) (hMkx tn)
    have hFlux := abs_gfdmFlux2D_sub_div_le (hPos j) χ (hk_x tn) (hA_x tn) (hMkx tn) (hMAx tn)
    have hkx_err := abs_gfdmDx2D_sub_partialX_le (hPos j) (hk_x tn) (hMkx tn)
    have hky_err := abs_gfdmDy2D_sub_partialY_le (hPos j) (hk_x tn) (hMkx tn)
    simp only [Cloud2D.star_center] at hLap hFlux hkx_err hky_err h_sum_LA h_sum_Dx h_sum_Dy
    have hLap_bound : (Mkx / 6) * ∑ i : Fin s,
        |gfdmLapWeight2D (C.star j) i| * ‖(C.star j).nodes i - C.points j‖ ^ 3 ≤
        (Mkx / 6) * (wmaxLA * hmax ^ 3) :=
      mul_le_mul_of_nonneg_left h_sum_LA (div_nonneg hMkx_nn (by norm_num))
    have hex_bound : (Mkx / 6) * ∑ i : Fin s,
        |gfdmWeights2D (C.star j) i 0| * ‖(C.star j).nodes i - C.points j‖ ^ 3 ≤ ex :=
      mul_le_mul_of_nonneg_left h_sum_Dx (div_nonneg hMkx_nn (by norm_num))
    have hey_bound : (Mkx / 6) * ∑ i : Fin s,
        |gfdmWeights2D (C.star j) i 1| * ‖(C.star j).nodes i - C.points j‖ ^ 3 ≤ ey :=
      mul_le_mul_of_nonneg_left h_sum_Dy (div_nonneg hMkx_nn (by norm_num))
    have hfx_bound : (MAx / 6) * ∑ i : Fin s,
        |gfdmWeights2D (C.star j) i 0| * ‖(C.star j).nodes i - C.points j‖ ^ 3 ≤ fx :=
      mul_le_mul_of_nonneg_left h_sum_Dx (div_nonneg hMAx_nn (by norm_num))
    have hfy_bound : (MAx / 6) * ∑ i : Fin s,
        |gfdmWeights2D (C.star j) i 1| * ‖(C.star j).nodes i - C.points j‖ ^ 3 ≤ fy :=
      mul_le_mul_of_nonneg_left h_sum_Dy (div_nonneg hMAx_nn (by norm_num))
    have hfLap_bound : (MAx / 6) * ∑ i : Fin s,
        |gfdmLapWeight2D (C.star j) i| * ‖(C.star j).nodes i - C.points j‖ ^ 3 ≤ fLap :=
      mul_le_mul_of_nonneg_left h_sum_LA (div_nonneg hMAx_nn (by norm_num))
    have hdx_k_le : |gfdmDx2D (C.star j) (k (C.points j) tn)
          (fun i ↦ k ((C.star j).nodes i) tn)| ≤ Mk1 + ex := by
      have htri := abs_sub_abs_le_abs_sub
        (gfdmDx2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn))
        (partialX (fun y ↦ k y tn) (C.points j))
      linarith [(hk1_bdd tn j).1]
    have hdy_k_le : |gfdmDy2D (C.star j) (k (C.points j) tn)
          (fun i ↦ k ((C.star j).nodes i) tn)| ≤ Mk1 + ey := by
      have htri := abs_sub_abs_le_abs_sub
        (gfdmDy2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn))
        (partialY (fun y ↦ k y tn) (C.points j))
      linarith [(hk1_bdd tn j).2]
    have hnbr_k : C.nbrValues (kExact n) j = fun i ↦ k ((C.star j).nodes i) tn := by
      ext i; simp [kExact, tn]
    have hnbr_A : C.nbrValues (AExact n) j = fun i ↦ A ((C.star j).nodes i) tn := by
      ext i; simp [AExact, tn]
    have hA_at : HasDerivAt (fun s ↦ A (C.points j) s)
        (A (C.points j) tn * gA (C.points j) (A (C.points j) tn)) tn := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simpa [tn] using hA_t0 j
      · have htn_Ioc : tn ∈ Set.Ioc 0 T :=
          ⟨mul_pos (Nat.cast_pos.mpr hn_pos) hΔt, htn_le⟩
        have hsol' := hsol
        rw [isSolowClassicalSolution2D_def] at hsol'
        exact hsol'.2.1 (C.points j) hj_dom tn htn_Ioc
    have hk_at : HasDerivAt (fun s ↦ k (C.points j) s)
        (laplacian2D (fun y ↦ k y tn) (C.points j) -
          div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j) +
          A (C.points j) tn * f (k (C.points j) tn) - δ * k (C.points j) tn) tn := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simpa [tn] using hk_t0 j
      · have htn_Ioc : tn ∈ Set.Ioc 0 T :=
          ⟨mul_pos (Nat.cast_pos.mpr hn_pos) hΔt, htn_le⟩
        have hsol' := hsol
        rw [isSolowClassicalSolution2D_def] at hsol'
        exact (hsol'.1 (C.points j) (hj_int j) tn htn_Ioc).2.2.2
    have htA := abs_forwardDiff_sub_deriv_le (hA_t (C.points j)) (hMAt (C.points j)) tn hΔt.ne'
    rw [hA_at.deriv, abs_of_pos hΔt] at htA
    have hrA_le : |rA n j| ≤ RA := by
      simpa only [rA, AExact, tn, hsucc] using htA
    have htk := abs_forwardDiff_sub_deriv_le (hk_t (C.points j)) (hMkt (C.points j)) tn hΔt.ne'
    rw [hk_at.deriv, abs_of_pos hΔt] at htk
    have hFlux_le : |gfdmFlux2D (C.star j) χ (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)
          (A (C.points j) tn) (fun i ↦ A ((C.star j).nodes i) tn) +
        div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j)| ≤
        |χ| * (ex * MA1 + (Mk1 + ex) * fx + (ey * MA1 + (Mk1 + ey) * fy) + Mk0 * fLap) := by
      have hp1 : ((Mkx / 6) * ∑ i : Fin s,
            |gfdmWeights2D (C.star j) i 0| * ‖(C.star j).nodes i - C.points j‖ ^ 3) *
            |partialX (fun y ↦ A y tn) (C.points j)| ≤ ex * MA1 :=
        mul_le_mul hex_bound (hA1_bdd tn j).1 (abs_nonneg _) hex_nn
      have hp2 : |gfdmDx2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)| *
            ((MAx / 6) * ∑ i : Fin s,
              |gfdmWeights2D (C.star j) i 0| * ‖(C.star j).nodes i - C.points j‖ ^ 3) ≤
            (Mk1 + ex) * fx :=
        mul_le_mul hdx_k_le hfx_bound (by positivity) (by positivity)
      have hp3 : ((Mkx / 6) * ∑ i : Fin s,
            |gfdmWeights2D (C.star j) i 1| * ‖(C.star j).nodes i - C.points j‖ ^ 3) *
            |partialY (fun y ↦ A y tn) (C.points j)| ≤ ey * MA1 :=
        mul_le_mul hey_bound (hA1_bdd tn j).2 (abs_nonneg _) hey_nn
      have hp4 : |gfdmDy2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)| *
            ((MAx / 6) * ∑ i : Fin s,
              |gfdmWeights2D (C.star j) i 1| * ‖(C.star j).nodes i - C.points j‖ ^ 3) ≤
            (Mk1 + ey) * fy :=
        mul_le_mul hdy_k_le hfy_bound (by positivity) (by positivity)
      have hp5 : |k (C.points j) tn| *
            ((MAx / 6) * ∑ i : Fin s,
              |gfdmLapWeight2D (C.star j) i| * ‖(C.star j).nodes i - C.points j‖ ^ 3) ≤
            Mk0 * fLap :=
        mul_le_mul (hk0_bdd tn j) hfLap_bound (by positivity) hMk0_nn
      calc _ ≤ |χ| * (((Mkx / 6) * ∑ i : Fin s,
              |gfdmWeights2D (C.star j) i 0| * ‖(C.star j).nodes i - C.points j‖ ^ 3) *
              |partialX (fun y ↦ A y tn) (C.points j)| +
            |gfdmDx2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)| *
              ((MAx / 6) * ∑ i : Fin s,
                |gfdmWeights2D (C.star j) i 0| * ‖(C.star j).nodes i - C.points j‖ ^ 3) +
            (((Mkx / 6) * ∑ i : Fin s,
              |gfdmWeights2D (C.star j) i 1| * ‖(C.star j).nodes i - C.points j‖ ^ 3) *
              |partialY (fun y ↦ A y tn) (C.points j)| +
             |gfdmDy2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)| *
              ((MAx / 6) * ∑ i : Fin s,
                |gfdmWeights2D (C.star j) i 1| * ‖(C.star j).nodes i - C.points j‖ ^ 3)) +
            |k (C.points j) tn| * ((MAx / 6) * ∑ i : Fin s,
              |gfdmLapWeight2D (C.star j) i| * ‖(C.star j).nodes i - C.points j‖ ^ 3)) :=
          hFlux
        _ ≤ |χ| * (ex * MA1 + (Mk1 + ex) * fx + (ey * MA1 + (Mk1 + ey) * fy) + Mk0 * fLap) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg χ)
    have hdiff_t : |(k (C.points j) (tn + Δt) - k (C.points j) tn) / Δt -
          (laplacian2D (fun y ↦ k y tn) (C.points j) -
            div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j) +
            A (C.points j) tn * f (k (C.points j) tn) - δ * k (C.points j) tn)| ≤
        (Mkt / 2) * Δt := htk
    have htri1 := abs_sub
      (((k (C.points j) (tn + Δt) - k (C.points j) tn) / Δt -
          (laplacian2D (fun y ↦ k y tn) (C.points j) -
            div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j) +
            A (C.points j) tn * f (k (C.points j) tn) - δ * k (C.points j) tn)) -
        (gfdmLap2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn) -
          laplacian2D (fun y ↦ k y tn) (C.points j)))
      (gfdmFlux2D (C.star j) χ (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)
          (A (C.points j) tn) (fun i ↦ A ((C.star j).nodes i) tn) +
        div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j))
    have htri2 := abs_sub
      ((k (C.points j) (tn + Δt) - k (C.points j) tn) / Δt -
        (laplacian2D (fun y ↦ k y tn) (C.points j) -
          div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j) +
          A (C.points j) tn * f (k (C.points j) tn) - δ * k (C.points j) tn))
      (gfdmLap2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn) -
        laplacian2D (fun y ↦ k y tn) (C.points j))
    have hsub_eq :
        ((k (C.points j) (tn + Δt) - k (C.points j) tn) / Δt -
            (laplacian2D (fun y ↦ k y tn) (C.points j) -
              div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j) +
              A (C.points j) tn * f (k (C.points j) tn) - δ * k (C.points j) tn) -
          (gfdmLap2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn) -
            laplacian2D (fun y ↦ k y tn) (C.points j))) -
        (gfdmFlux2D (C.star j) χ (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)
            (A (C.points j) tn) (fun i ↦ A ((C.star j).nodes i) tn) +
          div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j)) =
        rk n j := by
      dsimp only [rk, kExact, AExact]
      rw [hsucc, hnbr_k, hnbr_A]
      dsimp only [tn]
      ring
    rw [← hsub_eq]
    dsimp only [Rk]
    exact ⟨hrA_le, by linarith⟩
  exact solow_gfdm_convergence_margin hkA_num hΔt hexact_A hexact_k
    (fun n hn j ↦ (hr_bound n hn j).1) (fun n hn j ↦ (hr_bound n hn j).2)
    hg_diff hLA hLA_nn hRA_nn hRk_nn hf_diff hΨ hΨ_nn hc_pos h_hip1 h_hip2 hmM hmT

end

end Papers.arxiv_2402_02197
