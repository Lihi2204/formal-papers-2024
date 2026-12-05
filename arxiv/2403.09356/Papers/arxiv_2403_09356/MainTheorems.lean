module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Papers.arxiv_2403_09356.Defs

import PaperLib.Analysis.EllipticPDE.DomainGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2403_09356.CutoffPropTwo
import Papers.arxiv_2403_09356.EllipticSolvers
import Papers.arxiv_2403_09356.Params
import Papers.arxiv_2403_09356.Structural
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.MetricSpace.Holder

/-!
# Main Dirichlet Theorems for Very Weak Solutions of the 2-Hessian Equation

Assembles the stage-zero cut-off approximation, Proposition `\ref{prop2}`, and the parameter
selection theorem into the main Dirichlet existence and non-uniqueness theorems of
`arXiv:2403.09356`.

## Main declarations

* `Papers.«arxiv-2403.09356».mainthm3`: Theorem `\ref{mainthm3}`, producing a
  `C^{1,\alpha}(\overline{\Omega})` very weak Dirichlet solution of `\sigma_2(\nabla^2 v) = f`
  matching `v^b` on `\partial\Omega` and `\varepsilon`-close to `v^b` in `C^0(\overline{\Omega})`
  whenever `v^b \in C^{2,\kappa}(\overline{\Omega})` is harmonic in `\Omega` and strictly
  sub-critical (`\sigma_2(\nabla^2 v^b) < f`).
* `Papers.«arxiv-2403.09356».mainthm`: repaired Theorem `\ref{mainthm}` for `f > 0` and
  `g \in C^{2,\kappa}(\overline{\Omega})`, showing infinitely many
  `C^{1,\alpha}(\overline{\Omega})` very weak Dirichlet solutions for every
  `0 \le \alpha < 1 / (1 + n + n^2)`.
* `Papers.«arxiv-2403.09356».mainthm2`: Theorem `\ref{mainthm2}`, showing that for every
  `f \in C^{0,\kappa}(\overline{\Omega})`, there exists `g \in C^{2,\kappa}(\overline{\Omega})`
  admitting infinitely many `C^{1,\alpha}(\overline{\Omega})` very weak Dirichlet solutions for
  every `0 \le \alpha < 1 / (1 + n + n^2)`.

## Source correspondence

* `main.tex` (`arXiv:2403.09356`):
  - Section 1, Theorem `\label{mainthm2}` (lines 153–159): `Papers.«arxiv-2403.09356».mainthm2`.
  - Section 1, Theorem `\label{mainthm}` (lines 160–166): `Papers.«arxiv-2403.09356».mainthm`.
  - Section 4, Theorem `\label{mainthm3}` and Step 4 (lines 865–905, 1430–1443):
    `Papers.«arxiv-2403.09356».mainthm3`.

## Formalization notes

See `Papers/arxiv-2403.09356/BoundaryObstruction.lean` and `README.md#formalization-notes` for
the counterexample showing that literal `g \in C^{0,\kappa}(\partial\Omega)` in Theorem
`\ref{mainthm}` is insufficient for `\alpha > 0` and documenting the repaired
`g \in C^{2,\kappa}(\overline{\Omega})` hypothesis.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter
open scoped ContDiff Distributions Matrix NNReal Topology

section MainDirichletTheorems

private lemma bound_closure_of_open {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {Ω : Set E} {g : E → F} {M : ℝ} (hg_cont : ContinuousOn g (closure Ω))
    (hg_bnd : ∀ y ∈ Ω, ‖g y‖ ≤ M) : ∀ x ∈ closure Ω, ‖g x‖ ≤ M := fun x hx ↦ by
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht := ((hg_cont.norm.continuousWithinAt hx).mono subset_closure).tendsto
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy ↦ hg_bnd y hy)

private lemma sigma2_bound_and_holder {n : ℕ} (hn : 2 ≤ n) {κ : ℝ≥0} (hκ0 : 0 < κ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC2AlphaDomain (by omega) Ω κ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_hol : ∃ Kf : ℝ≥0, HolderOnWith Kf κ f (closure Ω))
    {vb : EuclideanSpace ℝ (Fin n) → ℝ} (hvb_c2 : IsC2AlphaOn Ω κ vb) :
    ∃ Mh : ℝ, 0 ≤ Mh ∧ (∀ x ∈ Ω, |f x - sigma2 vb x| ≤ Mh) ∧
      HolderOnWith Mh.toNNReal κ (fun x ↦ f x - sigma2 vb x) Ω := by
  rcases hf_hol with ⟨Kf, hf_hol⟩
  obtain ⟨Mf0, hMf0⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn (hf_hol.continuousOn hκ0)
  rw [isC2AlphaOn_iff] at hvb_c2
  rcases hvb_c2 with ⟨_, _, _, ⟨Mvb, hvb_bnd⟩, ⟨Kvb, hvb_hol⟩⟩
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hMf0_nn : 0 ≤ Mf0 := (abs_nonneg (f x₀)).trans (by
    simpa only [Real.norm_eq_abs] using hMf0 x₀ (subset_closure hx₀))
  have hMvb_nn : 0 ≤ Mvb := (norm_nonneg _).trans (hvb_bnd x₀ hx₀).2.2
  have hsp_bnd : ∀ i j : Fin n, ∀ x ∈ Ω, |secondPartialDeriv i j vb x| ≤ Mvb := by
    intro i j x hx
    rw [secondPartialDeriv_apply, ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
      ← Real.norm_eq_abs]
    calc ‖TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
            (iteratedFDeriv ℝ 2 vb x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
        ≤ ‖TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
            (iteratedFDeriv ℝ 2 vb x)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ *
            ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ = ‖iteratedFDeriv ℝ 2 vb x‖ := by
          simp [PiLp.norm_single]
      _ ≤ Mvb := (hvb_bnd x hx).2.2
  have hvb_fd_hol : HolderOnWith Kvb κ (fderiv ℝ (fderiv ℝ vb)) Ω :=
    (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two vb).2 hvb_hol
  have hsp_hol : ∀ i j : Fin n, ∀ x ∈ Ω, ∀ y ∈ Ω,
      |secondPartialDeriv i j vb x - secondPartialDeriv i j vb y| ≤
        (Kvb : ℝ) * dist x y ^ (κ : ℝ) := fun i j x hx y hy ↦ by
    have hdiff := hvb_fd_hol.dist_le hx hy
    rw [dist_eq_norm] at hdiff
    simp only [secondPartialDeriv_apply]
    rw [← sub_apply, ← sub_apply, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ (fderiv ℝ vb) x - fderiv ℝ (fderiv ℝ vb) y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ vb) x - fderiv ℝ (fderiv ℝ vb) y‖ *
            ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ (Kvb : ℝ) * dist x y ^ (κ : ℝ) := by
          simpa [PiLp.norm_single] using hdiff
  let Mh : ℝ := (Mf0 + 2 * (n : ℝ) ^ 2 * Mvb ^ 2) +
    ((Kf : ℝ) + 4 * (n : ℝ) ^ 2 * Mvb * (Kvb : ℝ))
  have hMh_nn : 0 ≤ Mh := by positivity
  refine ⟨Mh, hMh_nn, fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · have hf_x : |f x| ≤ Mf0 := by simpa only [Real.norm_eq_abs] using hMf0 x (subset_closure hx)
    have hsig_x : |sigma2 vb x| ≤ 2 * (n : ℝ) ^ 2 * Mvb ^ 2 := by
      rw [sigma2_apply]
      have hrow : ∀ i : Fin n, |∑ j : Fin n, (secondPartialDeriv i i vb x *
          secondPartialDeriv j j vb x - secondPartialDeriv i j vb x ^ 2)| ≤
          (n : ℝ) * (2 * Mvb ^ 2) := fun i ↦ calc
        |∑ j : Fin n, (secondPartialDeriv i i vb x *
            secondPartialDeriv j j vb x - secondPartialDeriv i j vb x ^ 2)|
          ≤ ∑ j : Fin n, |secondPartialDeriv i i vb x *
              secondPartialDeriv j j vb x - secondPartialDeriv i j vb x ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (2 * Mvb ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc |secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
                    secondPartialDeriv i j vb x ^ 2|
                  ≤ |secondPartialDeriv i i vb x * secondPartialDeriv j j vb x| +
                    |secondPartialDeriv i j vb x ^ 2| := abs_sub _ _
                _ = |secondPartialDeriv i i vb x| * |secondPartialDeriv j j vb x| +
                    |secondPartialDeriv i j vb x| ^ 2 := by rw [abs_mul, abs_pow]
                _ ≤ Mvb * Mvb + Mvb ^ 2 := add_le_add
                    (mul_le_mul (hsp_bnd i i x hx) (hsp_bnd j j x hx) (abs_nonneg _) hMvb_nn)
                    (pow_le_pow_left₀ (abs_nonneg _) (hsp_bnd i j x hx) 2)
                _ = 2 * Mvb ^ 2 := by ring
        _ = (n : ℝ) * (2 * Mvb ^ 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc |∑ i : Fin n, ∑ j : Fin n, (secondPartialDeriv i i vb x *
              secondPartialDeriv j j vb x - secondPartialDeriv i j vb x ^ 2)|
          ≤ ∑ i : Fin n, |∑ j : Fin n, (secondPartialDeriv i i vb x *
              secondPartialDeriv j j vb x - secondPartialDeriv i j vb x ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ((n : ℝ) * (2 * Mvb ^ 2)) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = 2 * (n : ℝ) ^ 2 * Mvb ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnn : 0 ≤ (Kf : ℝ) + 4 * (n : ℝ) ^ 2 * Mvb * (Kvb : ℝ) := by positivity
    exact (abs_sub _ _).trans (by dsimp [Mh]; linarith [hf_x, hsig_x])
  · have hfd := (hf_hol.mono subset_closure).dist_le hx hy
    rw [Real.dist_eq] at hfd ⊢
    have hsig_d : |sigma2 vb x - sigma2 vb y| ≤ 4 * (n : ℝ) ^ 2 * Mvb * (Kvb : ℝ) *
        dist x y ^ (κ : ℝ) := by
      have hterm : ∀ i j : Fin n,
          |(secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
            secondPartialDeriv i j vb x ^ 2) -
           (secondPartialDeriv i i vb y * secondPartialDeriv j j vb y -
            secondPartialDeriv i j vb y ^ 2)| ≤
            4 * Mvb * (Kvb : ℝ) * dist x y ^ (κ : ℝ) := fun i j ↦ by
        have hp1 : |secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
            secondPartialDeriv i i vb y * secondPartialDeriv j j vb y| ≤
            2 * Mvb * (Kvb : ℝ) * dist x y ^ (κ : ℝ) := by
          rw [show secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
              secondPartialDeriv i i vb y * secondPartialDeriv j j vb y =
              (secondPartialDeriv i i vb x - secondPartialDeriv i i vb y) *
                secondPartialDeriv j j vb x +
              secondPartialDeriv i i vb y *
                (secondPartialDeriv j j vb x - secondPartialDeriv j j vb y) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have ha := mul_le_mul (hsp_hol i i x hx y hy) (hsp_bnd j j x hx)
            (abs_nonneg _) (by positivity)
          have hb := mul_le_mul (hsp_bnd i i y hy) (hsp_hol j j x hx y hy)
            (abs_nonneg _) hMvb_nn
          linarith only [ha, hb]
        have hp2 : |secondPartialDeriv i j vb x ^ 2 - secondPartialDeriv i j vb y ^ 2| ≤
            2 * Mvb * (Kvb : ℝ) * dist x y ^ (κ : ℝ) := by
          rw [sq_sub_sq, abs_mul]
          have hsum : |secondPartialDeriv i j vb x + secondPartialDeriv i j vb y| ≤ 2 * Mvb :=
            (abs_add_le _ _).trans (by linarith [hsp_bnd i j x hx, hsp_bnd i j y hy])
          exact (mul_le_mul hsum (hsp_hol i j x hx y hy) (abs_nonneg _) (by positivity)).trans_eq
            (by ring)
        rw [show (secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
              secondPartialDeriv i j vb x ^ 2) -
            (secondPartialDeriv i i vb y * secondPartialDeriv j j vb y -
              secondPartialDeriv i j vb y ^ 2) =
            (secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
              secondPartialDeriv i i vb y * secondPartialDeriv j j vb y) -
            (secondPartialDeriv i j vb x ^ 2 - secondPartialDeriv i j vb y ^ 2) by ring]
        exact (abs_sub _ _).trans (by linarith only [hp1, hp2])
      rw [sigma2_apply, sigma2_apply, ← Finset.sum_sub_distrib]
      have hrow : ∀ i : Fin n,
          |∑ j : Fin n, (secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
              secondPartialDeriv i j vb x ^ 2) -
            ∑ j : Fin n, (secondPartialDeriv i i vb y * secondPartialDeriv j j vb y -
              secondPartialDeriv i j vb y ^ 2)| ≤
            (n : ℝ) * (4 * Mvb * (Kvb : ℝ) * dist x y ^ (κ : ℝ)) := fun i ↦ by
        rw [← Finset.sum_sub_distrib]
        calc |∑ j : Fin n, ((secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
                secondPartialDeriv i j vb x ^ 2) -
              (secondPartialDeriv i i vb y * secondPartialDeriv j j vb y -
                secondPartialDeriv i j vb y ^ 2))|
            ≤ ∑ j : Fin n, |(secondPartialDeriv i i vb x * secondPartialDeriv j j vb x -
                secondPartialDeriv i j vb x ^ 2) -
              (secondPartialDeriv i i vb y * secondPartialDeriv j j vb y -
                secondPartialDeriv i j vb y ^ 2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, (4 * Mvb * (Kvb : ℝ) * dist x y ^ (κ : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = (n : ℝ) * (4 * Mvb * (Kvb : ℝ) * dist x y ^ (κ : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc |∑ i : Fin n, (∑ j : Fin n, (secondPartialDeriv i i vb x *
              secondPartialDeriv j j vb x - secondPartialDeriv i j vb x ^ 2) -
            ∑ j : Fin n, (secondPartialDeriv i i vb y *
              secondPartialDeriv j j vb y - secondPartialDeriv i j vb y ^ 2))|
          ≤ ∑ i : Fin n, |∑ j : Fin n, (secondPartialDeriv i i vb x *
              secondPartialDeriv j j vb x - secondPartialDeriv i j vb x ^ 2) -
            ∑ j : Fin n, (secondPartialDeriv i i vb y *
              secondPartialDeriv j j vb y - secondPartialDeriv i j vb y ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ((n : ℝ) * (4 * Mvb * (Kvb : ℝ) * dist x y ^ (κ : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
        _ = 4 * (n : ℝ) ^ 2 * Mvb * (Kvb : ℝ) * dist x y ^ (κ : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [Real.coe_toNNReal Mh hMh_nn]
    rw [show (f x - sigma2 vb x) - (f y - sigma2 vb y) =
        (f x - f y) - (sigma2 vb x - sigma2 vb y) by ring]
    have hsub := (abs_sub _ _).trans (add_le_add hfd hsig_d)
    have hdrp : 0 ≤ dist x y ^ (κ : ℝ) := Real.rpow_nonneg dist_nonneg _
    have hnn : 0 ≤ Mf0 + 2 * (n : ℝ) ^ 2 * Mvb ^ 2 := by positivity
    exact hsub.trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [Mh]; linarith only [hnn]) hdrp)

private lemma not_forall_eq_of_isVeryWeakSolution_of_sigma2_lt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {f vb v : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hvb_cd2 : ContDiffOn ℝ 2 vb Ω) (hsub : ∀ x ∈ Ω, sigma2 vb x < f x)
    (hv_vw : IsVeryWeakSolution ⟨Ω, hΩ_open⟩ f v) :
    ¬ ∀ x ∈ Ω, v x = vb x := by
  intro heq
  have hv_cd2 : ContDiffOn ℝ 2 v Ω := hvb_cd2.congr fun x hx ↦ heq x hx
  have hv_sig_eq : ∀ x ∈ Ω, sigma2 v x = sigma2 vb x := fun x hx ↦ by
    have hev : v =ᶠ[𝓝 x] vb := Filter.eventually_of_mem (hΩ_open.mem_nhds hx) heq
    simp only [sigma2_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [secondPartialDeriv_congr_nhds i i hev, secondPartialDeriv_congr_nhds j j hev,
      secondPartialDeriv_congr_nhds i j hev]
  have hv_sig_vw := isVeryWeakSolution_of_contDiffOn_two
    (Ω := ⟨Ω, hΩ_open⟩) (f := sigma2 vb) hv_cd2 hv_sig_eq
  have hid_f := (isVeryWeakSolution_iff_of_contDiffOn_one (Ω := ⟨Ω, hΩ_open⟩)
    (hv_cd2.of_le one_le_two)).mp hv_vw
  have hid_s := (isVeryWeakSolution_iff_of_contDiffOn_one (Ω := ⟨Ω, hΩ_open⟩)
    (hv_cd2.of_le one_le_two)).mp hv_sig_vw
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x - sigma2 vb x
  have hsig_cont : ContinuousOn (sigma2 vb) Ω := by
    rw [sigma2_def]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    exact ((continuousOn_secondPartialDeriv hΩ_open hvb_cd2 i i).mul
      (continuousOn_secondPartialDeriv hΩ_open hvb_cd2 j j)).sub
      ((continuousOn_secondPartialDeriv hΩ_open hvb_cd2 i j).pow 2)
  have hg_cont : ContinuousOn g Ω := hf_cont.sub hsig_cont
  have hint0 : ∀ φ : 𝓓(⟨Ω, hΩ_open⟩, ℝ), ∫ x in Ω, g x * φ x = 0 := fun φ ↦ by
    have hf_int' : IntegrableOn (fun x ↦ φ x * f x) Ω volume :=
      ((hf_cont.locallyIntegrableOn hΩ_open.measurableSet).integrable_smul_left_of_hasCompactSupport
        φ.continuous φ.hasCompactSupport φ.tsupport_subset).integrableOn
    have hf_int : IntegrableOn (fun x ↦ f x * φ x) Ω volume := by
      simpa only [mul_comm] using hf_int'
    have hs_int' : IntegrableOn (fun x ↦ φ x * sigma2 vb x) Ω volume :=
      ((hsig_cont.locallyIntegrableOn
        hΩ_open.measurableSet).integrable_smul_left_of_hasCompactSupport
        φ.continuous φ.hasCompactSupport φ.tsupport_subset).integrableOn
    have hs_int : IntegrableOn (fun x ↦ sigma2 vb x * φ x) Ω volume := by
      simpa only [mul_comm] using hs_int'
    have hpt : (fun x ↦ g x * φ x) = fun x ↦ f x * φ x - sigma2 vb x * φ x :=
      funext fun x ↦ by dsimp [g]; ring
    have hf_id : -∑ i : Fin n, ∑ j : Fin n,
          ∫ x in Ω, sigma2Coeff (⇑φ) x i j * partialDeriv i v x * partialDeriv j v x =
        ∫ x in Ω, f x * φ x := hid_f φ
    have hs_id : -∑ i : Fin n, ∑ j : Fin n,
          ∫ x in Ω, sigma2Coeff (⇑φ) x i j * partialDeriv i v x * partialDeriv j v x =
        ∫ x in Ω, sigma2 vb x * φ x := hid_s φ
    rw [hpt, integral_sub hf_int hs_int, ← hf_id, ← hs_id, sub_self]
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hgx₀ : 0 < g x₀ := sub_pos.mpr (hsub x₀ hx₀)
  have hmem1 : g ⁻¹' Ioi (g x₀ / 2) ∈ 𝓝 x₀ :=
    (hg_cont.continuousAt (hΩ_open.mem_nhds hx₀)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (half_lt_self hgx₀))
  have hnhds_ball : {y ∈ Ω | g x₀ / 2 < g y} ∈ 𝓝 x₀ := by
    filter_upwards [hΩ_open.mem_nhds hx₀, hmem1] with y hyΩ hyg
    exact ⟨hyΩ, hyg⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds_ball
  have hrΩ : Metric.ball x₀ r ⊆ Ω := fun y hy ↦ (hr_sub hy).1
  obtain ⟨χ, hχ01, hχ1, hχ_supp⟩ := TestFunction.exists_cutoff_tsupport_subset
    (n := (⊤ : ℕ∞)) (K := {x₀}) (W := Metric.ball x₀ r) (Ω := ⟨Ω, hΩ_open⟩)
    isCompact_singleton Metric.isOpen_ball (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))
    hrΩ
  obtain ⟨U, hU_open, hx₀U, hχU⟩ := mem_nhdsSet_iff_exists.mp hχ1
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp (hU_open.inter Metric.isOpen_ball) x₀
    ⟨hx₀U (Set.mem_singleton x₀), Metric.mem_ball_self hr⟩
  have hρ_meas_pos : 0 < volume.real (Metric.ball x₀ ρ) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ⟩).ne'
      measure_ball_lt_top.ne
  have hgχ_int' : IntegrableOn (fun x ↦ χ x * g x) Ω volume :=
    ((hg_cont.locallyIntegrableOn hΩ_open.measurableSet).integrable_smul_left_of_hasCompactSupport
      χ.continuous χ.hasCompactSupport χ.tsupport_subset).integrableOn
  have hgχ_int : IntegrableOn (fun x ↦ g x * χ x) Ω volume := by
    simpa only [mul_comm] using hgχ_int'
  have hgχ_nn : ∀ x ∈ Ω, 0 ≤ g x * χ x := fun x _ ↦ by
    by_cases hmem : x ∈ Metric.ball x₀ r
    · exact mul_nonneg (by linarith [(hr_sub hmem).2]) (hχ01 x).1
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (hχ_supp hm), mul_zero]
  have hρΩ : Metric.ball x₀ ρ ⊆ Ω := fun y hy ↦ hrΩ (hρ_sub hy).2
  have hlow_int : (g x₀ / 2) * volume.real (Metric.ball x₀ ρ) ≤
      ∫ x in Metric.ball x₀ ρ, g x * χ x := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
      (hgχ_int.mono_set hρΩ) Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
    have hxy := hρ_sub hy
    rw [hχU hxy.1, mul_one]
    exact (hr_sub hxy.2).2.le
  have hmono : ∫ x in Metric.ball x₀ ρ, g x * χ x ≤ ∫ x in Ω, g x * χ x :=
    setIntegral_mono_set hgχ_int (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.zero_apply]
      by_cases hx : x ∈ Ω
      · exact hgχ_nn x hx
      · have hxnot : x ∉ tsupport χ := fun hm ↦ hx (χ.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hxnot, mul_zero])
      (Filter.Eventually.of_forall fun _ h ↦ hρΩ h)
  linarith [mul_pos (half_pos hgx₀) hρ_meas_pos, hint0 χ]

private lemma infinite_veryWeakDirichletSolutions_of_approx {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {f g vb : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ≥0}
    (hf_cont : ContinuousOn f Ω) (hvb_cd2 : ContDiffOn ℝ 2 vb Ω)
    (hsub : ∀ x ∈ Ω, sigma2 vb x < f x)
    (happrox : ∀ {ε : ℝ}, 0 < ε → ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      IsVeryWeakDirichletSolution ⟨Ω, hΩ_open⟩ f g v ∧
      IsC1AlphaOn Ω α v ∧ ∀ x ∈ closure Ω, |v x - vb x| ≤ ε) :
    {v : EuclideanSpace ℝ (Fin n) → ℝ |
      IsVeryWeakDirichletSolution ⟨Ω, hΩ_open⟩ f g v ∧ IsC1AlphaOn Ω α v}.Infinite := by
  classical
  intro hfin
  set T := hfin.toFinset
  by_cases hT : T.Nonempty
  · have hex : ∀ u ∈ T, ∃ x ∈ Ω, u x ≠ vb x := fun u hu ↦ by
      have hu_vw := ((isVeryWeakDirichletSolution_iff _ _ _ _).mp (hfin.mem_toFinset.mp hu).1).1
      have hnot := not_forall_eq_of_isVeryWeakSolution_of_sigma2_lt hΩ_open hΩ_ne hf_cont hvb_cd2
        hsub hu_vw
      push Not at hnot
      exact hnot
    choose x_fn hx_mem hx_ne using hex
    let d : T → ℝ := fun ⟨u, hu⟩ ↦ |u (x_fn u hu) - vb (x_fn u hu)|
    have hd_pos : ∀ a ∈ T.attach, 0 < d a := fun ⟨u, hu⟩ _ ↦
      abs_pos.mpr (sub_ne_zero.mpr (hx_ne u hu))
    obtain ⟨u₀, hu₀⟩ := hT
    let δ_min := T.attach.inf' ⟨⟨u₀, hu₀⟩, Finset.mem_attach _ _⟩ d
    have hδ_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr hd_pos
    obtain ⟨v, hv_sol, hv_c1a, hv_close⟩ := happrox (half_pos hδ_pos)
    have hvT : v ∈ T := hfin.mem_toFinset.mpr ⟨hv_sol, hv_c1a⟩
    have hle : δ_min ≤ |v (x_fn v hvT) - vb (x_fn v hvT)| :=
      Finset.inf'_le d (Finset.mem_attach _ ⟨v, hvT⟩)
    linarith [hv_close (x_fn v hvT) (subset_closure (hx_mem v hvT))]
  · obtain ⟨v, hv_sol, hv_c1a, _⟩ := happrox zero_lt_one
    exact hT ⟨v, hfin.mem_toFinset.mpr ⟨hv_sol, hv_c1a⟩⟩

/-- **Theorem `\ref{mainthm3}` (`arXiv:2403.09356`, Section 4)**: given a bounded `C^{2,\kappa}`
domain `\Omega \subset \mathbb{R}^n` (`n \ge 2`), `f \in C^{0,\kappa}(\overline{\Omega})`, a
harmonic function `v^b \in C^{2,\kappa}(\overline{\Omega})` agreeing with `g` on `\partial\Omega`
such that `\sigma_2(\nabla^2 v^b) < f` in `\Omega`, `\varepsilon > 0`, and
`0 \le \alpha < 1 / (1 + n + n^2)`, there exists a `C^{1,\alpha}(\overline{\Omega})` very weak
solution `v` of the Dirichlet problem `\sigma_2(\nabla^2 v) = f` in `\Omega`, `v = g` on
`\partial\Omega`, satisfying `\|v - v^b\|_{C^0(\overline{\Omega})} \le \varepsilon`. -/
theorem mainthm3 {n : ℕ} (hn : 2 ≤ n) {κ : ℝ≥0} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC2AlphaDomain (by omega) Ω κ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_hol : ∃ Kf : ℝ≥0, HolderOnWith Kf κ f (closure Ω))
    {g vb : EuclideanSpace ℝ (Fin n) → ℝ} (hvb_c2 : IsC2AlphaOn Ω κ vb)
    (hvb_harm : ∀ x ∈ Ω, Δ vb x = 0) (hvb_bdry : Set.EqOn vb g (frontier Ω))
    (hsub : ∀ x ∈ Ω, sigma2 vb x < f x) {ε : ℝ} (hε : 0 < ε)
    {α : ℝ≥0} (hα : (α : ℝ) < 1 / (1 + (n : ℝ) + (n : ℝ) ^ 2)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      IsVeryWeakDirichletSolution ⟨Ω, hΩ.isOpen⟩ f g v ∧
      IsC1AlphaOn Ω α v ∧
      ∀ x ∈ closure Ω, |v x - vb x| ≤ ε := by
  classical
  obtain ⟨Mh, hMh0, hh_bdd, hh_hol⟩ := sigma2_bound_and_holder hn hκ0 hΩ hf_hol hvb_c2
  obtain ⟨ψ, hψ_cont, hψ_cd, ⟨Mψ, hMψ, hψ_bnd⟩, -, hψ_eq, hψ_bdry⟩ :=
    exists_poisson_c2alpha_solution hn hκ0 hκ1 hΩ hMh0 hh_bdd hh_hol
  have hψ_pos : ∀ x ∈ Ω, 0 < ψ x :=
    pos_on_of_neg_laplacian_pos_and_zero_frontier hΩ.isOpen hΩ.isBounded hψ_cont hψ_cd
      (fun x hx ↦ by
        have h2n : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        nlinarith [hψ_eq x hx, hsub x hx]) hψ_bdry
  rcases (isC2AlphaOn_iff Ω κ vb).mp hvb_c2 with ⟨hvb_cont, hvb_cd2, -, ⟨Mvb, hvb_bnd⟩, -⟩
  let Mb := max 1 Mvb
  have hMb1 : 1 ≤ Mb := le_max_left 1 Mvb
  have hvb_harm_nhd : HarmonicOnNhd vb Ω := fun x hx ↦
    ⟨hvb_cd2.contDiffAt (hΩ.isOpen.mem_nhds hx), Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx)
      hvb_harm⟩
  have hd : DomainAssm Ω ψ vb Mψ Mb :=
    { hΩ := hΩ.isOpen
      hψc := hψ_cont
      hψd := hψ_cd.of_le one_le_two
      hbdry := hψ_bdry
      hvbc := hvb_cont
      hvbh := hvb_harm_nhd
      hMψ := hMψ
      hMb := hMb1
      hψb := fun z hz ↦ ⟨(hψ_bnd z hz).1, (hψ_bnd z hz).2.1⟩
      hvbb := fun z hz ↦ ⟨(hvb_bnd z hz).1.trans (le_max_right 1 Mvb),
        (hvb_bnd z hz).2.1.trans (le_max_right 1 Mvb),
        (hvb_bnd z hz).2.2.trans (le_max_right 1 Mvb)⟩ }
  obtain ⟨σ, K₀, C_l, C_cut, C_err, hσ0, hσ6, hK₀, hCl, hCcut, hCerr,
    hcut_b1, hcut_b2, hcut_b3, hprop2⟩ := prop2 (by omega : 0 < n) hMψ hMb1
  obtain ⟨K, hK, hstage0⟩ :=
    exists_cutoff_stage_zero (by omega : 0 < n) hσ0 hσ6 hK₀ hMψ hMb1
  have hK1 : 1 ≤ K := hK₀.le.trans hK
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hn_pos : 0 < n := by omega
  have hN_pos : 0 < symDim n := symDim_pos hn_pos
  have h2N : (2 : ℝ) * (symDim n : ℝ) = (n : ℝ) + (n : ℝ) ^ 2 := by
    have h2 : 2 * symDim n = n * (n + 1) := by
      rw [symDim_def]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have h2r : (2 : ℝ) * (symDim n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h2
    linarith
  have hden_pos : 0 < 1 + (n : ℝ) + (n : ℝ) ^ 2 := by positivity
  let α_def : ℝ≥0 := ⟨1 / (2 * (1 + (n : ℝ) + (n : ℝ) ^ 2)), by positivity⟩
  let α' : ℝ≥0 := if 0 < α then α else α_def
  have hα'0 : 0 < α' := by
    dsimp [α']; split_ifs with h0
    · exact h0
    · exact NNReal.coe_pos.mp (by change 0 < 1 / (2 * (1 + (n : ℝ) + (n : ℝ) ^ 2)); positivity)
  have hα'_lt : (α' : ℝ) < 1 / (1 + 2 * (symDim n : ℝ)) := by
    rw [h2N, ← add_assoc]
    dsimp [α']; split_ifs with h0
    · exact hα
    · exact div_lt_div_of_pos_left zero_lt_one hden_pos (by linarith)
  have hα'1 : α' ≤ 1 := by
    have hlt1 : (α' : ℝ) < 1 := hα'_lt.trans_le ((div_le_one (by positivity)).mpr
      (by linarith [show (0 : ℝ) ≤ symDim n from Nat.cast_nonneg _]))
    exact mod_cast hlt1.le
  obtain ⟨a, b, c, ha1, hb1, -, hc_gt, _, hd1_leσ, hdstep, hinit, hq_prop,
    hsum1, htsum1, hsd1_eps, hsum2⟩ := exists_iteration_params hN_pos (NNReal.coe_pos.mpr hα'0)
    hα'_lt hσ0 hσ6 hK1 hCerr hCl hCcut hε
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hq_all := fun q ↦ hq_prop q
  obtain ⟨V₀, W₀, hV₀_c, hV₀_d, hW₀_c, hW₀_d, hV₀_close_cl, _, hV₀_1, hV₀_2, hV₀_def, hV₀_lo⟩ :=
    hstage0 hd.hΩ hd.hψc hd.hψd hd.hbdry hd.hψb hd.hvbc hd.hvbh hd.hvbb
      (deltaSeq_pos ha0 b 0) (deltaSeq_pos ha0 b 1) hd1_leσ (lambdaSeq_pos ha0 b c 0) hinit
  have hV₀_bd : ∀ z ∈ frontier Ω, V₀ z = vb z ∧ W₀ z = 0 := fun z hz ↦ by
    have hzcl := frontier_subset_closure hz
    have : (𝓝[Ω] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzcl
    have hψ_ev : ∀ᶠ y in 𝓝[Ω] z, y ∈ Ω ∧ ψ y ≤ (3 / 2 : ℝ) * deltaSeq a b 1 := by
      have hlt : ψ z < (3 / 2 : ℝ) * deltaSeq a b 1 := by
        rw [hψ_bdry z hz]; have := deltaSeq_pos ha0 b 1; positivity
      have hψ_lt := nhdsWithin_mono z subset_closure
        ((hψ_cont.continuousWithinAt hzcl).eventually_lt continuousWithinAt_const hlt)
      filter_upwards [self_mem_nhdsWithin, hψ_lt] with y hyΩ hyψ
      exact ⟨hyΩ, hyψ.le⟩
    have hv_lim : Tendsto V₀ (𝓝[Ω] z) (𝓝 (V₀ z)) :=
      ((hV₀_c.continuousWithinAt hzcl).mono subset_closure).tendsto
    have hvb_lim : Tendsto vb (𝓝[Ω] z) (𝓝 (vb z)) :=
      ((hvb_cont.continuousWithinAt hzcl).mono subset_closure).tendsto
    have hw_lim : Tendsto W₀ (𝓝[Ω] z) (𝓝 (W₀ z)) :=
      ((hW₀_c.continuousWithinAt hzcl).mono subset_closure).tendsto
    refine ⟨tendsto_nhds_unique hv_lim (hvb_lim.congr' (hψ_ev.mono fun y hy ↦
        (hV₀_lo y hy.1 hy.2).1.symm)),
      tendsto_nhds_unique hw_lim (tendsto_const_nhds.congr' (hψ_ev.mono fun y hy ↦
        (hV₀_lo y hy.1 hy.2).2.1.symm))⟩
  let sumK : ℕ → ℝ := fun q ↦ ∑ k ∈ Finset.range q, K * (deltaSeq a b (k + 1)) ^ (1 / 2 : ℝ)
  let stageL (q : ℕ) : ℝ := σ / (C_l * (K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) *
    (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q))
  let stageMu (q : ℕ) : ℝ := K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) *
    (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q
  let StageOK (q : ℕ) (p : (EuclideanSpace ℝ (Fin n) → ℝ) ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) : Prop :=
    StageAssm Ω ψ vb p.1 p.2 σ (deltaSeq a b (q + 1)) (deltaSeq a b (q + 2))
      (stageMu q) (stageL q) Mψ Mb K C_cut ∧
    (∀ x ∈ Ω, |p.1 x| ≤ Real.sqrt K / 2 + sumK q ∧
      ‖fderiv ℝ p.1 x‖ ≤ Real.sqrt K / 2 + sumK q ∧
      ‖p.2 x‖ ≤ Real.sqrt K / 2 + sumK q ∧
      ‖fderiv ℝ p.2 x‖ ≤ Real.sqrt K / 2 + sumK q)
  have hsumK_le : ∀ q, sumK q ≤ Real.sqrt K / 2 := fun q ↦
    (hsum1.sum_le_tsum (Finset.range q) fun k _ ↦
      mul_nonneg hK0.le (Real.rpow_nonneg (deltaSeq_pos ha0 b (k + 1)).le _)).trans
      (htsum1.trans (min_le_left _ _))
  have hδ_le_σ : ∀ q : ℕ, deltaSeq a b (q + 1) ≤ σ := by
    intro q; induction q with
    | zero => exact hd1_leσ
    | succ k ih =>
      exact (hdstep k).trans (mul_le_of_le_one_right hσ0.le (ih.trans (hσ6.trans (by norm_num))))
  have hmu_l_le : ∀ q : ℕ, stageMu q * stageL q ≤ 1 := fun q ↦ by
    have hmu1 := (hq_all q).2.2.2.2.2.2.1
    have hmu_pos : 0 < stageMu q := zero_lt_one.trans_le hmu1
    have hCl_pos : 0 < C_l := zero_lt_one.trans_le hCl
    have hmul : stageMu q * stageL q = σ / C_l := by
      change stageMu q * (σ / (C_l * stageMu q)) = σ / C_l
      rw [← mul_div_assoc, mul_comm (stageMu q) σ, mul_div_mul_right _ _ hmu_pos.ne']
    rw [hmul, div_le_one hCl_pos]
    exact hσ6.trans ((by norm_num : (1 / 6 : ℝ) ≤ 1).trans hCl)
  have hs0 : StageOK 0 (V₀, W₀) := by
    rcases hq_all 0 with ⟨_, h_cut, _, _, _, _, hmu1, hl1, h1dmu⟩
    refine ⟨{
      hVq_c := hV₀_c
      hVq_d := hV₀_d.of_le (by norm_num)
      hWq_c := hW₀_c
      hWq_d := hW₀_d
      hbd := hV₀_bd
      hpar := ⟨hσ0, hσ6, deltaSeq_pos ha0 b 1, hd1_leσ, deltaSeq_pos ha0 b 2, hdstep 0,
        zero_lt_one.trans_le hmu1, div_pos hσ0 (mul_pos (zero_lt_one.trans_le hCl)
          (zero_lt_one.trans_le hmu1)), hl1, hmu_l_le 0, h1dmu, hK0⟩
      hVW1 := fun z hz ↦ by
        have h := hV₀_1 z hz; have hrt := Real.sqrt_nonneg K
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      hVW2 := fun z hz ↦ by
        have h2 := hV₀_2 z hz
        have heq : K * deltaSeq a b 0 ^ (1 / 2 : ℝ) * lambdaSeq a b c 0 =
            deltaSeq a b 1 ^ (1 / 2 : ℝ) * stageMu 0 := by
          have hc : deltaSeq a b 1 ^ (1 / 2 : ℝ) * deltaSeq a b 1 ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add (deltaSeq_pos ha0 b 1), add_neg_cancel, Real.rpow_zero]
          rw [show deltaSeq a b 1 ^ (1 / 2 : ℝ) * stageMu 0 =
              K * (deltaSeq a b 1 ^ (1 / 2 : ℝ) * deltaSeq a b 1 ^ (-(1 / 2 : ℝ))) *
                deltaSeq a b 0 ^ (1 / 2 : ℝ) * lambdaSeq a b c 0 by dsimp [stageMu]; ring,
            hc, mul_one]
        exact ⟨(h2.1).trans_eq heq, (h2.2).trans_eq heq⟩
      hDq := fun z hz i j ↦ by rw [cDq_apply, cA_apply, cPsi1_apply]; exact hV₀_def z hz i j
      hlo := fun z hz hle ↦ by
        obtain ⟨h1, h2, h3⟩ := hV₀_lo z hz hle
        exact ⟨h1, h2, by rw [cDq_apply, cA_apply, cPsi1_apply]; exact h3⟩
      hcut := ⟨h_cut, hcut_b1, hcut_b2, hcut_b3⟩ },
      fun x hx ↦ by simp [sumK, hV₀_1 x hx]⟩
  have hstep_ex : ∀ q (p : {p // StageOK q p}),
      ∃ p', StageOK (q + 1) p' ∧
        ∀ x ∈ Ω, |p'.1 x - p.1.1 x| ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) ∧
          ‖fderiv ℝ (fun y ↦ p'.1 y - p.1.1 y) x‖ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) ∧
          ‖p'.2 x - p.1.2 x‖ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) ∧
          ‖fderiv ℝ (fun y ↦ p'.2 y - p.1.2 y) x‖ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) := by
    intro q ⟨⟨Vq, Wq⟩, hsq, hsum_q⟩
    rcases hq_all q with ⟨hl_err, hl_cut, hKl_err, hrat, hstep1, hmu_lam, hmu1, hl1, h1dmu⟩
    rcases hq_all (q + 1) with ⟨_, hl_cut', _, _, _, _, hmu1', hl1', h1dmu'⟩
    obtain ⟨Vq', Wq', hVq'_c, hVq'_d, hWq'_c, hWq'_d, hbd', hdiff, hd2', hDq', hlo'⟩ :=
      hprop2 hd hK (deltaSeq_pos ha0 b q) (deltaSeq_pos ha0 b (q + 1)) (hδ_le_σ q)
        (deltaSeq_pos ha0 b (q + 2)) (hdstep q) (lambdaSeq_pos ha0 b c q)
        (lambdaSeq_pos ha0 b c (q + 1)) hl_err hl_cut hKl_err hrat hstep1 hmu_lam hmu1 hl1 h1dmu
        hsq
    have hsum_succ : ∀ x ∈ Ω,
        |Vq' x| ≤ Real.sqrt K / 2 + sumK (q + 1) ∧
        ‖fderiv ℝ Vq' x‖ ≤ Real.sqrt K / 2 + sumK (q + 1) ∧
        ‖Wq' x‖ ≤ Real.sqrt K / 2 + sumK (q + 1) ∧
        ‖fderiv ℝ Wq' x‖ ≤ Real.sqrt K / 2 + sumK (q + 1) := fun x hx ↦ by
      have hxΩ := hΩ.isOpen.mem_nhds hx
      have hv_d := ((hsq.hVq_d.contDiffAt hxΩ).of_le one_le_two).differentiableAt one_ne_zero
      have hw_d := ((hsq.hWq_d.contDiffAt hxΩ).of_le one_le_two).differentiableAt one_ne_zero
      have hv_d' := ((hVq'_d.contDiffAt hxΩ).of_le one_le_two).differentiableAt one_ne_zero
      have hw_d' := ((hWq'_d.contDiffAt hxΩ).of_le one_le_two).differentiableAt one_ne_zero
      have hfd_v : ‖fderiv ℝ Vq' x‖ ≤
          ‖fderiv ℝ (fun y ↦ Vq' y - Vq y) x‖ + ‖fderiv ℝ Vq x‖ := by
        have hsub : fderiv ℝ (fun y ↦ Vq' y - Vq y) x = fderiv ℝ Vq' x - fderiv ℝ Vq x :=
          fderiv_sub hv_d' hv_d
        rw [show fderiv ℝ Vq' x = fderiv ℝ (fun y ↦ Vq' y - Vq y) x + fderiv ℝ Vq x by
          rw [hsub, sub_add_cancel]]
        exact norm_add_le _ _
      have hfd_w : ‖fderiv ℝ Wq' x‖ ≤
          ‖fderiv ℝ (fun y ↦ Wq' y - Wq y) x‖ + ‖fderiv ℝ Wq x‖ := by
        have hsub : fderiv ℝ (fun y ↦ Wq' y - Wq y) x = fderiv ℝ Wq' x - fderiv ℝ Wq x :=
          fderiv_sub hw_d' hw_d
        rw [show fderiv ℝ Wq' x = fderiv ℝ (fun y ↦ Wq' y - Wq y) x + fderiv ℝ Wq x by
          rw [hsub, sub_add_cancel]]
        exact norm_add_le _ _
      have hsum_eq : K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) + (Real.sqrt K / 2 + sumK q) =
          Real.sqrt K / 2 + sumK (q + 1) := by
        dsimp [sumK]; rw [Finset.sum_range_succ]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show Vq' x = (Vq' x - Vq x) + Vq x by ring]
        exact (abs_add_le _ _).trans (by linarith [(hdiff x hx).1, (hsum_q x hx).1, hsum_eq])
      · linarith [hfd_v, (hdiff x hx).2.1, (hsum_q x hx).2.1, hsum_eq]
      · rw [show Wq' x = (Wq' x - Wq x) + Wq x by abel]
        exact (norm_add_le _ _).trans (by linarith [(hdiff x hx).2.2.1, (hsum_q x hx).2.2.1,
          hsum_eq])
      · linarith [hfd_w, (hdiff x hx).2.2.2, (hsum_q x hx).2.2.2, hsum_eq]
    refine ⟨(Vq', Wq'), ⟨{
      hVq_c := hVq'_c
      hVq_d := hVq'_d
      hWq_c := hWq'_c
      hWq_d := hWq'_d
      hbd := hbd'
      hpar := ⟨hσ0, hσ6, deltaSeq_pos ha0 b (q + 2), hδ_le_σ (q + 1), deltaSeq_pos ha0 b (q + 3),
        hdstep (q + 1), zero_lt_one.trans_le hmu1',
        div_pos hσ0 (mul_pos (zero_lt_one.trans_le hCl) (zero_lt_one.trans_le hmu1')), hl1',
        hmu_l_le (q + 1), h1dmu', hK0⟩
      hVW1 := fun x hx ↦ by
        have h := hsum_succ x hx; have hs := hsumK_le (q + 1)
        exact ⟨h.1.trans (by linarith), h.2.1.trans (by linarith),
          h.2.2.1.trans (by linarith), h.2.2.2.trans (by linarith)⟩
      hVW2 := fun x hx ↦ by
        have h2 := hd2' x hx
        have heq : K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) =
            deltaSeq a b (q + 2) ^ (1 / 2 : ℝ) * stageMu (q + 1) := by
          have hc : deltaSeq a b (q + 2) ^ (1 / 2 : ℝ) *
              deltaSeq a b (q + 2) ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add (deltaSeq_pos ha0 b (q + 2)), add_neg_cancel, Real.rpow_zero]
          rw [show deltaSeq a b (q + 2) ^ (1 / 2 : ℝ) * stageMu (q + 1) =
              K * (deltaSeq a b (q + 2) ^ (1 / 2 : ℝ) * deltaSeq a b (q + 2) ^ (-(1 / 2 : ℝ))) *
                deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) by
              dsimp [stageMu]; ring,
            hc, mul_one]
        exact ⟨h2.1.trans_eq heq, h2.2.trans_eq heq⟩
      hDq := hDq'
      hlo := hlo'
      hcut := ⟨hl_cut', hcut_b1, hcut_b2, hcut_b3⟩ }, hsum_succ⟩, hdiff⟩
  let seq : ∀ q : ℕ, {p // StageOK q p} :=
    Nat.rec ⟨(V₀, W₀), hs0⟩ fun q p ↦ ⟨(hstep_ex q p).choose, (hstep_ex q p).choose_spec.1⟩
  let V : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ (seq q).1.1
  let W : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦ (seq q).1.2
  have hV_ok : ∀ q, StageAssm Ω ψ vb (V q) (W q) σ (deltaSeq a b (q + 1)) (deltaSeq a b (q + 2))
      (stageMu q) (stageL q) Mψ Mb K C_cut := fun q ↦ (seq q).2.1
  have hVW_step : ∀ q, ∀ x ∈ Ω,
      |V (q + 1) x - V q x| ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ V (q + 1) y - V q y) x‖ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) ∧
      ‖W (q + 1) x - W q x‖ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ W (q + 1) y - W q y) x‖ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) :=
    fun q ↦ (hstep_ex q (seq q)).choose_spec.2
  have hVW2_lam : ∀ q, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ 2 (V q) x‖ ≤
        K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) ∧
      ‖iteratedFDeriv ℝ 2 (W q) x‖ ≤
        K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) := fun q x hx ↦ by
    have h2 := (hV_ok q).hVW2 x hx
    have hml := (hq_all q).2.2.2.2.2.1
    have hmu_nn : 0 ≤ stageMu q := zero_le_one.trans (hq_all q).2.2.2.2.2.2.1
    have hsq_nn : 0 ≤ deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _
    have hsc : deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * stageMu q ≤
        K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) := by
      calc deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * stageMu q
          = 1 * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * stageMu q := by ring
        _ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) := by gcongr
    exact ⟨h2.1.trans hsc, h2.2.trans hsc⟩
  have hVW2_next : ∀ q, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ 2 (V (q + 1)) x‖ ≤
        K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) ∧
      ‖iteratedFDeriv ℝ 2 (W (q + 1)) x‖ ≤
        K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) := fun q x hx ↦ by
    have h2 := (hV_ok (q + 1)).hVW2 x hx
    have hc : deltaSeq a b (q + 2) ^ (1 / 2 : ℝ) * deltaSeq a b (q + 2) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (deltaSeq_pos ha0 b (q + 2)), add_neg_cancel, Real.rpow_zero]
    have heq : deltaSeq a b (q + 2) ^ (1 / 2 : ℝ) * stageMu (q + 1) =
        K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) := by
      rw [show deltaSeq a b (q + 2) ^ (1 / 2 : ℝ) * stageMu (q + 1) =
          K * (deltaSeq a b (q + 2) ^ (1 / 2 : ℝ) * deltaSeq a b (q + 2) ^ (-(1 / 2 : ℝ))) *
            deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) by dsimp [stageMu]; ring,
        hc, mul_one]
    exact ⟨h2.1.trans_eq heq, h2.2.trans_eq heq⟩
  obtain ⟨C_lip, hClip_pos, hlip⟩ := TauCeti.PDE.exists_lipschitzOnWith_of_contDiffOn_one hΩ
  let A_seq : ℕ → ℝ := fun q ↦ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ)
  let H_seq : ℕ → ℝ := fun q ↦ (2 * C_lip ^ (α' : ℝ)) *
    (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) ^ (α' : ℝ))
  have hHsum : Summable H_seq := hsum2.mul_left _
  have hV_cl : ∀ q, ∀ x ∈ closure Ω, ‖V (q + 1) x - V q x‖ ≤ A_seq q := fun q ↦
    bound_closure_of_open ((hV_ok (q + 1)).hVq_c.sub (hV_ok q).hVq_c) fun x hx ↦
      (hVW_step q x hx).1
  have hW_cl : ∀ q, ∀ x ∈ closure Ω, ‖W (q + 1) x - W q x‖ ≤ A_seq q := fun q ↦
    bound_closure_of_open ((hV_ok (q + 1)).hWq_c.sub (hV_ok q).hWq_c) fun x hx ↦
      (hVW_step q x hx).2.2.1
  have hholder_base : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (u : EuclideanSpace ℝ (Fin n) → F),
      ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ Real.sqrt K) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ K * deltaSeq a b 1 ^ (1 / 2 : ℝ) * lambdaSeq a b c 1) →
      ∃ H₀ : ℝ≥0, HolderOnWith H₀ α' (fderiv ℝ u) Ω := fun {F} _ _ u hu2 hu1 hu2b ↦ by
    let M₀ := max (Real.sqrt K) (K * deltaSeq a b 1 ^ (1 / 2 : ℝ) * lambdaSeq a b c 1)
    have hM₀_nn : 0 ≤ M₀ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu2.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl
    have hl := hlip hM₀_nn hfd_cd (fun x hx ↦ (hu1 x hx).trans (le_max_left _ _))
      fun x hx ↦ by
        rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
          LinearIsometryEquiv.norm_map]
        exact (hu2b x hx).trans (le_max_right _ _)
    exact ⟨_, holderOnWith_interpolate_of_lipschitzOnWith hM₀_nn (mul_nonneg hClip_pos.le hM₀_nn)
      hα'1 (fun x hx ↦ (hu1 x hx).trans (le_max_left _ _)) hl⟩
  have hholder_diff : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (u₁ u₀ : EuclideanSpace ℝ (Fin n) → F) (q : ℕ),
      ContDiffOn ℝ 2 u₁ Ω → ContDiffOn ℝ 2 u₀ Ω →
      (∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ u₁ y - u₀ y) x‖ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ)) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x‖ ≤
        K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1)) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₀ x‖ ≤
        K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1)) →
      HolderOnWith (H_seq q).toNNReal α' (fun x ↦ fderiv ℝ u₁ x - fderiv ℝ u₀ x) Ω :=
    fun {F} _ _ u₁ u₀ q hu₁ hu₀ hfd_diff hu₁_2 hu₀_2 ↦ by
      let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F :=
        fun x ↦ fderiv ℝ u₁ x - fderiv ℝ u₀ x
      have hg_cd : ContDiffOn ℝ 1 g Ω :=
        (hu₁.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl).sub
          (hu₀.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl)
      have hM₀_nn : 0 ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) :=
        mul_nonneg hK0.le (Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _)
      have hlam_ge : 1 ≤ lambdaSeq a b c (q + 1) := by
        rw [lambdaSeq_apply]
        have hc0 : 0 ≤ c := by
          linarith [hc_gt, show (0 : ℝ) ≤ symDim n from Nat.cast_nonneg _]
        exact Real.one_le_rpow ha1.le (mul_nonneg hc0 (pow_nonneg (zero_lt_one.trans hb1).le _))
      have hg_eq : ∀ x ∈ Ω, g x = fderiv ℝ (fun y ↦ u₁ y - u₀ y) x := fun x hx ↦ by
        have h1 := ((hu₁.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le one_le_two).differentiableAt
          one_ne_zero
        have h0 := ((hu₀.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le one_le_two).differentiableAt
          one_ne_zero
        exact (fderiv_sub h1 h0).symm
      have hg_b0 : ∀ x ∈ Ω, ‖g x‖ ≤ K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) := fun x hx ↦ by
        rw [hg_eq x hx]; exact hfd_diff x hx
      let L_b := 2 * K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1)
      have hLb_nn : 0 ≤ L_b := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK0.le)
        (Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _)) (lambdaSeq_pos ha0 b c (q + 1)).le
      have hg_b1 : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ L_b := fun x hx ↦ by
        have h1 : DifferentiableAt ℝ (fderiv ℝ u₁) x :=
          ((hu₁.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl).contDiffAt
            (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
        have h0 : DifferentiableAt ℝ (fderiv ℝ u₀) x :=
          ((hu₀.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl).contDiffAt
            (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
        rw [show fderiv ℝ g x = fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₀) x from
          fderiv_sub h1 h0]
        refine (norm_sub_le _ _).trans ?_
        rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
          ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
          LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        dsimp only [L_b]
        linarith [hu₁_2 x hx, hu₀_2 x hx]
      have hg_b0' : ∀ x ∈ Ω, ‖g x‖ ≤ L_b := fun x hx ↦
        (hg_b0 x hx).trans (by
          calc K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ)
              ≤ 2 * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ)) * lambdaSeq a b c (q + 1) := by
                have := mul_le_mul_of_nonneg_left hlam_ge hM₀_nn; linarith
            _ = L_b := by dsimp [L_b]; ring)
      have hl := hlip hLb_nn hg_cd hg_b0' hg_b1
      have hinterp := holderOnWith_interpolate_of_lipschitzOnWith hM₀_nn
        (mul_nonneg hClip_pos.le hLb_nn) hα'1 hg_b0 hl
      refine hinterp.mono_const ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg
        (by positivity) _) (Real.rpow_nonneg (mul_nonneg hClip_pos.le hLb_nn) _)),
        Real.coe_toNNReal _ (by positivity)]
      have hα_pos : 0 ≤ (α' : ℝ) := α'.coe_nonneg
      have h1mα : 0 ≤ 1 - (α' : ℝ) := sub_nonneg.mpr hα'1
      have hKδ_pos : 0 < K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) :=
        mul_pos hK0 (Real.rpow_pos_of_pos (deltaSeq_pos ha0 b (q + 1)) _)
      have hlam_pos : 0 < lambdaSeq a b c (q + 1) := lambdaSeq_pos ha0 b c (q + 1)
      have heq_const : (2 * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ))) ^ (1 - (α' : ℝ)) *
          (C_lip * L_b) ^ (α' : ℝ) = H_seq q := by
        dsimp [L_b, H_seq]
        rw [show C_lip * (2 * K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1)) =
            (C_lip * (2 * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ)))) * lambdaSeq a b c (q + 1) by
          ring,
          Real.mul_rpow (by positivity) hlam_pos.le,
          Real.mul_rpow hClip_pos.le (by positivity)]
        calc (2 * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ))) ^ (1 - (α' : ℝ)) *
              (C_lip ^ (α' : ℝ) * (2 * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ))) ^ (α' : ℝ) *
                lambdaSeq a b c (q + 1) ^ (α' : ℝ))
            = C_lip ^ (α' : ℝ) *
                ((2 * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ))) ^ (1 - (α' : ℝ)) *
                  (2 * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ))) ^ (α' : ℝ)) *
                lambdaSeq a b c (q + 1) ^ (α' : ℝ) := by ring
          _ = C_lip ^ (α' : ℝ) * (2 * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ))) *
                lambdaSeq a b c (q + 1) ^ (α' : ℝ) := by
              rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
          _ = 2 * C_lip ^ (α' : ℝ) * (K * deltaSeq a b (q + 1) ^ (1 / 2 : ℝ) *
                lambdaSeq a b c (q + 1) ^ (α' : ℝ)) := by ring
      exact heq_const.le
  have hB_eq : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (u₁ u₀ : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ Ω → ContDiffOn ℝ 2 u₁ Ω → ContDiffOn ℝ 2 u₀ Ω →
      fderiv ℝ u₁ x - fderiv ℝ u₀ x = fderiv ℝ (fun y ↦ u₁ y - u₀ y) x := fun u₁ u₀ x hx h₁ h₀ ↦
    (fderiv_sub (((h₁.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le one_le_two).differentiableAt
      one_ne_zero) (((h₀.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le one_le_two).differentiableAt
      one_ne_zero)).symm
  obtain ⟨v_lim, hv_cont, hv_cd, _, hdv_unif, hv_dist, hv_bdd, hv_hol, hv_bdry⟩ :=
    exists_c1alpha_limit hΩ.isOpen (α := α') (u := V) (A := A_seq) (B := A_seq) (H := H_seq)
      (fun q ↦ (hV_ok q).hVq_c) (fun q ↦ (hV_ok q).hVq_d.of_le one_le_two)
      ⟨Real.sqrt K, fun x hx ↦ by simpa [Real.norm_eq_abs] using
        ⟨((hV_ok 0).hVW1 x hx).1, ((hV_ok 0).hVW1 x hx).2.1⟩⟩
      (hholder_base (V 0) (hV_ok 0).hVq_d (fun x hx ↦ ((hV_ok 0).hVW1 x hx).2.1)
        (fun x hx ↦ (hVW2_lam 0 x hx).1))
      (fun q ↦ ⟨mul_nonneg hK0.le (Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _), hV_cl q⟩)
      hsum1
      (fun q ↦ ⟨mul_nonneg hK0.le (Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _),
        fun x hx ↦ by
          rw [hB_eq (V (q + 1)) (V q) x hx (hV_ok (q + 1)).hVq_d (hV_ok q).hVq_d]
          exact (hVW_step q x hx).2.1⟩)
      hsum1
      (fun q ↦ ⟨mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hK0.le
        (Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _))
        (Real.rpow_nonneg (lambdaSeq_pos ha0 b c (q + 1)).le _)),
        hholder_diff (V (q + 1)) (V q) q (hV_ok (q + 1)).hVq_d (hV_ok q).hVq_d
          (fun x hx ↦ (hVW_step q x hx).2.1) (fun x hx ↦ (hVW2_next q x hx).1)
          (fun x hx ↦ (hVW2_lam q x hx).1)⟩)
      hHsum
  obtain ⟨w_lim, _, hw_cd, _, hdw_unif, _, _, _, _⟩ :=
    exists_c1alpha_limit hΩ.isOpen (α := α') (u := W) (A := A_seq) (B := A_seq) (H := H_seq)
      (fun q ↦ (hV_ok q).hWq_c) (fun q ↦ (hV_ok q).hWq_d.of_le one_le_two)
      ⟨Real.sqrt K, fun x hx ↦ ⟨((hV_ok 0).hVW1 x hx).2.2.1, ((hV_ok 0).hVW1 x hx).2.2.2⟩⟩
      (hholder_base (W 0) (hV_ok 0).hWq_d (fun x hx ↦ ((hV_ok 0).hVW1 x hx).2.2.2)
        (fun x hx ↦ (hVW2_lam 0 x hx).2))
      (fun q ↦ ⟨mul_nonneg hK0.le (Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _), hW_cl q⟩)
      hsum1
      (fun q ↦ ⟨mul_nonneg hK0.le (Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _),
        fun x hx ↦ by
          rw [hB_eq (W (q + 1)) (W q) x hx (hV_ok (q + 1)).hWq_d (hV_ok q).hWq_d]
          exact (hVW_step q x hx).2.2.2⟩)
      hsum1
      (fun q ↦ ⟨mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hK0.le
        (Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le _))
        (Real.rpow_nonneg (lambdaSeq_pos ha0 b c (q + 1)).le _)),
        hholder_diff (W (q + 1)) (W q) q (hV_ok (q + 1)).hWq_d (hV_ok q).hWq_d
          (fun x hx ↦ (hVW_step q x hx).2.2.2) (fun x hx ↦ (hVW2_next q x hx).2)
          (fun x hx ↦ (hVW2_lam q x hx).2)⟩)
      hHsum
  have hdecomp : ∀ x ∈ Ω, cA ψ vb x = (1 / 2 : ℝ) • gradOuter v_lim x + symGrad w_lim x := by
    intro x hx
    have hfdv_lim := hdv_unif.tendsto_at hx
    have hfdw_lim := hdw_unif.tendsto_at hx
    have hpv : ∀ k, Tendsto (fun q ↦ partialDeriv k (V q) x) atTop (𝓝 (partialDeriv k v_lim x)) :=
      fun k ↦ by
        simpa only [partialDeriv_apply, Function.comp_def, ContinuousLinearMap.apply_apply] using
          ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt.tendsto).comp hfdv_lim
    have hpw : ∀ k l, Tendsto (fun q ↦ fderiv ℝ (fun y ↦ W q y k) x (EuclideanSpace.single l 1))
        atTop (𝓝 (fderiv ℝ (fun y ↦ w_lim y k) x (EuclideanSpace.single l 1))) := fun k l ↦ by
      have heq : ∀ q, fderiv ℝ (fun y ↦ W q y k) x (EuclideanSpace.single l 1) =
          (fderiv ℝ (W q) x (EuclideanSpace.single l 1)) k := fun q ↦ by
        change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ W q) x _ = _
        rw [((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
          (((hV_ok q).hWq_d.differentiableOn two_ne_zero).differentiableAt
            (hΩ.isOpen.mem_nhds hx)).hasFDerivAt).fderiv]; rfl
      have heq_l : fderiv ℝ (fun y ↦ w_lim y k) x (EuclideanSpace.single l 1) =
          (fderiv ℝ w_lim x (EuclideanSpace.single l 1)) k := by
        change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ w_lim) x _ = _
        rw [((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
          ((hw_cd.differentiableOn one_ne_zero x hx).differentiableAt
            (hΩ.isOpen.mem_nhds hx)).hasFDerivAt).fderiv]; rfl
      simp_rw [heq, heq_l]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace.single l (1 : ℝ))).continuous).continuousAt.tendsto.comp hfdw_lim
    have hd_lim : Tendsto (fun q ↦ deltaSeq a b (q + 1)) atTop (𝓝 0) :=
      (deltaSeq_tendsto_zero ha1 hb1).comp (tendsto_add_atTop_nat 1)
    have hpsi1_lim : Tendsto (fun q ↦ cPsi1 Ω ψ (deltaSeq a b (q + 1)) Mψ x) atTop (𝓝 0) := by
      have hev : ∀ᶠ q in atTop,
          cPsi1 Ω ψ (deltaSeq a b (q + 1)) Mψ x = deltaSeq a b (q + 1) := by
        filter_upwards [(hd_lim.const_mul 2).eventually (eventually_le_nhds (by
          simpa [mul_zero] using hψ_pos x hx))] with q hq
        rw [cPsi1_apply]
        exact smoothTrunc_eq_delta_of_one (levelSetCutoff_eq_one_of_ge hΩ.isOpen hψ_cont
          (hψ_cd.of_le one_le_two) hψ_bdry (zero_lt_one.trans_le hMψ)
          (fun z hz ↦ (hψ_bnd z hz).2.1) (by have := deltaSeq_pos ha0 b (q + 1); positivity)
          (by have := deltaSeq_pos ha0 b (q + 1); linarith) hx hq)
      exact hd_lim.congr' (hev.mono fun _ h ↦ h.symm)
    ext i j
    have hmat_lim : Tendsto (fun q ↦ cDq Ω ψ vb (V q) (W q) (deltaSeq a b (q + 1)) Mψ x i j)
        atTop (𝓝 (cA ψ vb x i j -
          (1 / 2 : ℝ) * (partialDeriv i v_lim x * partialDeriv j v_lim x) -
            symGrad w_lim x i j - 0 * (1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
      have hsym : Tendsto (fun q ↦ symGrad (W q) x i j) atTop (𝓝 (symGrad w_lim x i j)) := by
        simp_rw [symGrad_apply]
        exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((hpw j i).add (hpw i j))
      simp_rw [cDq_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply]
      exact (((tendsto_const_nhds (x := cA ψ vb x i j)).sub
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((hpv i).mul (hpv j)))).sub hsym).sub
        (hpsi1_lim.mul (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ) i j)))
    have hzero : |cA ψ vb x i j - (1 / 2 : ℝ) * (partialDeriv i v_lim x *
        partialDeriv j v_lim x) - symGrad w_lim x i j -
        0 * (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 0 :=
      le_of_tendsto_of_tendsto hmat_lim.abs
        (by simpa using (tendsto_const_nhds (x := σ)).mul hd_lim)
        (Eventually.of_forall fun q ↦ (hV_ok q).hDq x hx i j)
    have := abs_nonpos_iff.mp hzero
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply]; linarith
  have hA_weak : SolvesLinearOpLWeak ⟨Ω, hΩ.isOpen⟩ f (cA ψ vb) := by
    rw [show cA ψ vb = fun y ↦ ψ y • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 / 2 : ℝ) • gradOuter vb y from funext (cA_apply ψ vb)]
    exact solvesLinearOpLWeak_smul_one_add_half_gradOuter hψ_cd hvb_cd2 hψ_eq
  have hv_vw : IsVeryWeakSolution ⟨Ω, hΩ.isOpen⟩ f v_lim :=
    isVeryWeakSolution_of_solvesLinearOpLWeak_and_decomp hA_weak hv_cd hw_cd hdecomp
  have hv_bdry_g : Set.EqOn v_lim g (frontier Ω) :=
    (hv_bdry vb (fun q z hz ↦ ((hV_ok q).hbd z hz).1)).trans hvb_bdry
  have hv_c1a : IsC1AlphaOn Ω α v_lim := by
    rw [isC1AlphaOn_iff]
    rcases hv_bdd with ⟨M, hMb⟩; rcases hv_hol with ⟨Kh, hKh⟩
    refine ⟨hv_cont, hv_cd, hKh.uniformContinuousOn hα'0, ⟨M, fun x hx ↦ ?_⟩, ?_⟩
    · simpa only [Real.norm_eq_abs] using hMb x hx
    · by_cases h0 : α = 0
      · subst h0; refine ⟨(2 * max 0 M).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
        rw [NNReal.coe_zero, Real.rpow_zero, mul_one, Real.coe_toNNReal _ (by positivity),
          dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [(hMb x hx).2, (hMb y hy).2, le_max_right 0 M])
      · exact ⟨Kh, (by simp [α', pos_iff_ne_zero.mpr h0] : α = α') ▸ hKh⟩
  refine ⟨v_lim, (isVeryWeakDirichletSolution_iff _ _ _ _).mpr ⟨hv_vw, hv_cont, hv_bdry_g⟩,
    hv_c1a, fun x hx ↦ ?_⟩
  have h1 : |v_lim x - V₀ x| ≤ ε / 3 := by
    have hvd : |v_lim x - V 0 x| ≤ ∑' q, A_seq q := by
      simpa only [Real.norm_eq_abs] using hv_dist x hx
    exact hvd.trans (htsum1.trans (min_le_right _ _))
  have h2 : |V₀ x - vb x| ≤ ε / 3 := (hV₀_close_cl x hx).1.trans hsd1_eps
  rw [show v_lim x - vb x = (v_lim x - V₀ x) + (V₀ x - vb x) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Theorem `\ref{mainthm}` (`arXiv:2403.09356`, Section 1, repaired)**: on a bounded
`C^{2,\kappa}` domain `\Omega \subset \mathbb{R}^n` (`n \ge 2`, `\kappa \in (0, 1)`), for any
`f \in C^{0,\kappa}(\overline{\Omega})` with `f > 0` in `\Omega`, any Dirichlet datum
`g \in C^{2,\kappa}(\overline{\Omega})`, and any `0 \le \alpha < 1 / (1 + n + n^2)`, there exist
infinitely many very weak solutions `v \in C^{1,\alpha}(\overline{\Omega})` to the Dirichlet
problem `\sigma_2(\nabla^2 v) = f` in `\Omega`, `v = g` on `\partial\Omega`. -/
theorem mainthm {n : ℕ} (hn : 2 ≤ n) {κ : ℝ≥0} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC2AlphaDomain (by omega) Ω κ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_hol : ∃ Kf : ℝ≥0, HolderOnWith Kf κ f (closure Ω))
    (hf_pos : ∀ x ∈ Ω, 0 < f x) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsC2AlphaOn Ω κ g) {α : ℝ≥0} (hα : (α : ℝ) < 1 / (1 + (n : ℝ) + (n : ℝ) ^ 2)) :
    {v : EuclideanSpace ℝ (Fin n) → ℝ |
      IsVeryWeakDirichletSolution ⟨Ω, hΩ.isOpen⟩ f g v ∧ IsC1AlphaOn Ω α v}.Infinite := by
  rcases (isC2AlphaOn_iff Ω κ g).mp hg with ⟨hg_cont, hg_cd2, -, ⟨Mg, hg_bnd⟩, ⟨Kg, hg_hol⟩⟩
  let Mg' := max (max 0 Mg) (Kg : ℝ)
  have hMg'0 : 0 ≤ Mg' := le_trans (le_max_left 0 Mg) (le_max_left _ _)
  have hg_bnd' : ∀ x ∈ Ω, |g x| ≤ Mg' ∧ ‖fderiv ℝ g x‖ ≤ Mg' ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ Mg' :=
    fun x hx ↦
      ⟨(hg_bnd x hx).1.trans ((le_max_right 0 Mg).trans (le_max_left _ _)),
       (hg_bnd x hx).2.1.trans ((le_max_right 0 Mg).trans (le_max_left _ _)),
       (hg_bnd x hx).2.2.trans ((le_max_right 0 Mg).trans (le_max_left _ _))⟩
  have hg_hol' : HolderOnWith Mg'.toNNReal κ (iteratedFDeriv ℝ 2 g) Ω :=
    hg_hol.mono_const (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMg'0]
      exact le_max_right _ _)
  obtain ⟨vb, hvb_cont, hvb_cd2, _, hvb_bdd, hvb_hol, hvb_harm, hvb_bdry⟩ :=
    exists_harmonic_c2alpha_dirichlet_solution (by omega : 0 < n) hκ0 hκ1 hΩ hMg'0
      hg_cont hg_cd2 hg_bnd' hg_hol'
  have hvb_c2 : IsC2AlphaOn Ω κ vb := by
    rw [isC2AlphaOn_iff]
    rcases hvb_bdd with ⟨M, _, hM⟩
    exact ⟨hvb_cont, hvb_cd2, hvb_hol.choose_spec.uniformContinuousOn hκ0, ⟨M, hM⟩, hvb_hol⟩
  have hsub : ∀ x ∈ Ω, sigma2 vb x < f x := fun x hx ↦
    lt_of_le_of_lt (sigma2_nonpos_of_laplacian_eq_zero (by omega) (hvb_harm x hx)) (hf_pos x hx)
  obtain ⟨Kf, hKf⟩ := hf_hol
  exact infinite_veryWeakDirichletSolutions_of_approx hΩ.isOpen hΩ.nonempty
    ((hKf.continuousOn hκ0).mono subset_closure) hvb_cd2 hsub fun hε ↦
    mainthm3 hn hκ0 hκ1 hΩ ⟨Kf, hKf⟩ hvb_c2 hvb_harm hvb_bdry hsub hε hα

private lemma laplacian_quad_diff {n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦
      c * (y ⟨0, by omega⟩ ^ 2 - y ⟨1, by omega⟩ ^ 2)) x = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hcoord : ∀ k : Fin n, ∀ i : Fin n,
      secondPartialDeriv i i (fun y : EuclideanSpace ℝ (Fin n) ↦ y k ^ 2) x =
        if i = k then 2 else 0 := fun k i ↦ by
    let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hfd1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k ^ 2) =
        fun y ↦ (2 * p y) • p := funext fun y ↦ by
      have h1 : HasFDerivAt (fun z ↦ p z * p z) (p y • p + p y • p) y :=
        p.hasFDerivAt.mul p.hasFDerivAt
      rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ z k ^ 2) = fun z ↦ p z * p z from
          funext fun z ↦ sq (p z), h1.fderiv]
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have h2p : HasFDerivAt (fun y ↦ 2 * p y) ((2 : ℝ) • p) x := by
      simpa using p.hasFDerivAt.const_mul (2 : ℝ)
    rw [secondPartialDeriv_apply, hfd1, (h2p.smul_const p).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, p]
    have hpi : EuclideanSpace.proj (𝕜 := ℝ) k (EuclideanSpace.single i (1 : ℝ)) =
        if i = k then 1 else 0 := by simp [EuclideanSpace.proj, PiLp.single_apply, eq_comm]
    rw [hpi]; split_ifs <;> norm_num
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y i₀ ^ 2
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y i₁ ^ 2
  have hf₀ : ContDiffAt ℝ 2 f₀ x := ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.pow 2).contDiffAt
  have hf₁ : ContDiffAt ℝ 2 f₁ x := ((EuclideanSpace.proj (𝕜 := ℝ) i₁).contDiff.pow 2).contDiffAt
  have hf₁_neg : ContDiffAt ℝ 2 (-f₁) x := hf₁.neg
  rw [laplacian_eq_sum_secondPartialDeriv]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
      c * (y ⟨0, by omega⟩ ^ 2 - y ⟨1, by omega⟩ ^ 2)) = c • (f₀ + (-f₁)) :=
    funext fun y ↦ by simp [f₀, f₁, i₀, i₁, sub_eq_add_neg]
  have hsp : ∀ i : Fin n,
      secondPartialDeriv i i (fun y : EuclideanSpace ℝ (Fin n) ↦
        c * (y ⟨0, by omega⟩ ^ 2 - y ⟨1, by omega⟩ ^ 2)) x =
        c * ((if i = i₀ then 2 else 0) - (if i = i₁ then 2 else 0)) := fun i ↦ by
    rw [hfun, secondPartialDeriv_smul, secondPartialDeriv_add i i hf₀ hf₁_neg,
      secondPartialDeriv_neg, hcoord i₀ i, hcoord i₁ i]; ring
  simp_rw [hsp, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

/-- **Theorem `\ref{mainthm2}` (`arXiv:2403.09356`, Section 1)**: on a bounded `C^{2,\kappa}`
domain `\Omega \subset \mathbb{R}^n` (`n \ge 2`, `\kappa \in (0, 1)`), for any
`f \in C^{0,\kappa}(\overline{\Omega})` (without sign restriction), there exists a smooth
boundary datum `g \in C^{2,\kappa}(\overline{\Omega})` such that for every
`0 \le \alpha < 1 / (1 + n + n^2)`, there exist infinitely many very weak solutions
`v \in C^{1,\alpha}(\overline{\Omega})` to the Dirichlet problem `\sigma_2(\nabla^2 v) = f` in
`\Omega`, `v = g` on `\partial\Omega`. -/
theorem mainthm2 {n : ℕ} (hn : 2 ≤ n) {κ : ℝ≥0} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC2AlphaDomain (by omega) Ω κ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_hol : ∃ Kf : ℝ≥0, HolderOnWith Kf κ f (closure Ω)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, IsC2AlphaOn Ω κ g ∧
      ∀ {α : ℝ≥0}, (α : ℝ) < 1 / (1 + (n : ℝ) + (n : ℝ) ^ 2) →
        {v : EuclideanSpace ℝ (Fin n) → ℝ |
          IsVeryWeakDirichletSolution ⟨Ω, hΩ.isOpen⟩ f g v ∧ IsC1AlphaOn Ω α v}.Infinite := by
  rcases hf_hol with ⟨Kf, hKf⟩
  obtain ⟨Mf, hMf⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn (hKf.continuousOn hκ0)
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hMf_nn : 0 ≤ Mf := (abs_nonneg (f x₀)).trans (by
    simpa only [Real.norm_eq_abs] using hMf x₀ (subset_closure hx₀))
  let C : ℝ := max 2 (Mf + 1)
  have hC_ge2 : 2 ≤ C := le_max_left _ _
  have hC_geM : Mf + 1 ≤ C := le_max_right _ _
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ C * (x i₀ ^ 2 - x i₁ ^ 2)
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_quad_diff C i₀ i₁
  obtain ⟨M₀, hM₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hg_smooth.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (hg_smooth.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (hg_smooth.continuous_iteratedFDeriv (by simp) :
      Continuous (iteratedFDeriv ℝ 2 g)).continuousOn
  have hg2_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 g) :=
    (hg_smooth.iteratedFDeriv_right (m := (1 : ℕ)) (by simp))
  obtain ⟨M₃, hM₃⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (hg2_cd.continuous_fderiv one_ne_zero).continuousOn
  let Mg := max (max (max 0 M₀) (max M₁ M₂)) M₃
  have hMg_nn : 0 ≤ Mg := le_trans (le_max_left 0 M₀) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨C_h, hCh_pos, hholder_of⟩ := TauCeti.PDE.exists_holderOnWith_of_contDiffOn_one hκ1.le hΩ
  have hg_hol := hholder_of hMg_nn (hg2_cd.contDiffOn)
    (fun x hx ↦ (hM₂ x (subset_closure hx)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
    (fun x hx ↦ (hM₃ x (subset_closure hx)).trans (le_max_right _ _))
  have hg_c2 : IsC2AlphaOn Ω κ g := by
    rw [isC2AlphaOn_iff]
    refine ⟨hg_smooth.continuous.continuousOn, hg_smooth.contDiffOn.of_le (by simp),
      hg_hol.uniformContinuousOn hκ0, ⟨Mg, fun x hx ↦ ⟨?_, ?_, ?_⟩⟩, ⟨_, hg_hol⟩⟩
    · have h0 : |g x| ≤ M₀ := by
        simpa only [Real.norm_eq_abs] using hM₀ x (subset_closure hx)
      exact h0.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (hM₁ x (subset_closure hx)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · exact (hM₂ x (subset_closure hx)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hg_harm : ∀ x ∈ Ω, Δ g x = 0 := fun x _ ↦ laplacian_quad_diff hn C x
  have hsub : ∀ x ∈ Ω, sigma2 g x < f x := fun x hx ↦ by
    have hf_x : |f x| ≤ Mf := by simpa only [Real.norm_eq_abs] using hMf x (subset_closure hx)
    have hsig : sigma2 g x = -8 * C ^ 2 := sigma2_quad_diff hne C x
    have hC_sq : C ^ 2 ≥ 2 * (Mf + 1) := by nlinarith only [hC_ge2, hC_geM, hMf_nn]
    linarith [(abs_le.mp hf_x).1, hsig, hC_sq]
  refine ⟨g, hg_c2, fun {α} hα ↦ infinite_veryWeakDirichletSolutions_of_approx
    hΩ.isOpen hΩ.nonempty ((hKf.continuousOn hκ0).mono subset_closure)
    (hg_smooth.contDiffOn.of_le (by simp)) hsub fun hε ↦ ?_⟩
  exact mainthm3 hn hκ0 hκ1 hΩ ⟨Kf, hKf⟩ hg_c2 hg_harm (Set.eqOn_refl g _) hsub hε hα

end MainDirichletTheorems

end Papers.arxiv_2403_09356

end
end
