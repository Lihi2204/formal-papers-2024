module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Etelvina
   Javierre, Fred J. Vermolen, "Convergence of the Immersed Interface Method in Linear
   Elasticity", arXiv:2410.10436, https://arxiv.org/abs/2410.10436, DOI:
   https://doi.org/10.1007/s44007-026-00211-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10436.Defs
public import TauCeti.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Off-Diagonal Regularity and Free-Space Potentials Away from the Interface

Off-diagonal analyticity and separated-compact derivative bounds for the Kelvin and literal
Green's tensors, together with the continuous single-layer potential `uStar`, the discrete
quadrature potential `uStarH`, and the separated subdomain `omegaDelta`
(`sn-article.tex`).

## Main declarations

* Off-diagonal analyticity & separated-compact bounds:
  `Papers.arxiv_2410_10436.contDiffOn_kelvinGreenTensor_offDiag`,
  `Papers.arxiv_2410_10436.contDiffOn_paperGreenTensor_offDiag`,
  `Papers.arxiv_2410_10436.exists_uniform_iteratedFDeriv_kelvinGreenTensor_le`,
  `Papers.arxiv_2410_10436.exists_uniform_iteratedFDeriv_paperGreenTensor_le`.
* Free-space potentials & separated subdomain: `Papers.arxiv_2410_10436.uStar`,
  `Papers.arxiv_2410_10436.uStarH`, `Papers.arxiv_2410_10436.omegaDelta`,
  `Papers.arxiv_2410_10436.isOpen_omegaDelta`,
  `Papers.arxiv_2410_10436.measurableSet_omegaDelta`,
  `Papers.arxiv_2410_10436.mem_omegaDelta_iff_forall_lt_dist`,
  `Papers.arxiv_2410_10436.disjoint_omegaDelta_of_nonneg`,
  `Papers.arxiv_2410_10436.integrableOn_smul_of_continuousOn`,
  `Papers.arxiv_2410_10436.contDiffOn_uStarH_kelvinGreenTensor`,
  `Papers.arxiv_2410_10436.contDiffOn_uStarH_paperGreenTensor`,
  `Papers.arxiv_2410_10436.fderiv_uStarH_kelvinGreenTensor`,
  `Papers.arxiv_2410_10436.fderiv_uStarH_paperGreenTensor`,
  `Papers.arxiv_2410_10436.contDiffOn_uStar_kelvinGreenTensor`,
  `Papers.arxiv_2410_10436.contDiffOn_uStar_paperGreenTensor`,
  `Papers.arxiv_2410_10436.fderiv_uStar_kelvinGreenTensor`,
  `Papers.arxiv_2410_10436.fderiv_uStar_paperGreenTensor`.

## Source correspondence

Cites `sn-article.tex`:
* `\label{10}` — Off-diagonal smoothness and separated-compact $C^k$ bounds for the fundamental
  tensors: `contDiffOn_kelvinGreenTensor_offDiag`, `contDiffOn_paperGreenTensor_offDiag`,
  `exists_uniform_iteratedFDeriv_kelvinGreenTensor_le`,
  `exists_uniform_iteratedFDeriv_paperGreenTensor_le`.
* `\label{eq:u_star}`, `\label{eq:u_h_star}`, `\label{eq:u_splitting}` — Free-space integral and
  quadrature potentials, separated subdomain $\Omega_\delta$, and off-interface regularity:
  `uStar`, `uStarH`, `omegaDelta`, `mem_omegaDelta_iff_forall_lt_dist`,
  `contDiffOn_uStarH_kelvinGreenTensor`, `contDiffOn_uStarH_paperGreenTensor`,
  `fderiv_uStarH_kelvinGreenTensor`, `fderiv_uStarH_paperGreenTensor`,
  `contDiffOn_uStar_kelvinGreenTensor`, `contDiffOn_uStar_paperGreenTensor`,
  `fderiv_uStar_kelvinGreenTensor`, `fderiv_uStar_paperGreenTensor`.

## Formalization notes

None (see `Papers/arxiv_2410_10436/Defs.lean` and `README.md#formalization-notes` for the 3D
Kelvin prefactor discrepancy in `\label{10}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-! ### 1. Off-Diagonal Analyticity and Separated-Compact Derivative Bounds -/

section OffDiagonalRegularity

/-- Off-diagonal real-analyticity (`ContDiffOn ℝ ⊤`) of `kelvinGreenTensor` on
$\{(x, y) \in \mathbb{R}^d \times \mathbb{R}^d \mid x \ne y\}$. -/
theorem contDiffOn_kelvinGreenTensor_offDiag (d : ℕ) (E ν : ℝ) :
    ContDiffOn ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        kelvinGreenTensor d E ν p.1 p.2)
      {p | p.1 ≠ p.2} := by
  let V := EuclideanSpace ℝ (Fin d)
  intro p hp
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hnorm : ‖p.1 - p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
  have hnorm_sq : ‖p.1 - p.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm
  have h_diff : ContDiffAt ℝ ⊤ (fun q : V × V ↦ q.1 - q.2) p := contDiffAt_fst.sub contDiffAt_snd
  have h_norm : ContDiffAt ℝ ⊤ (fun q : V × V ↦ ‖q.1 - q.2‖) p := h_diff.norm ℝ hsub
  have h_inv_sq : ContDiffAt ℝ ⊤ (fun q : V × V ↦ (‖q.1 - q.2‖ ^ 2)⁻¹) p :=
    (h_diff.norm_sq ℝ).inv hnorm_sq
  have h_outer : ContDiffAt ℝ ⊤ (fun q : V × V ↦ outerSelfCLM (q.1 - q.2)) p :=
    contDiff_outerSelfCLM.contDiffAt.comp p h_diff
  have hc_id : ContDiffAt ℝ ⊤ (fun _ : V × V ↦ ContinuousLinearMap.id ℝ V) p := contDiffAt_const
  refine ContDiffAt.contDiffWithinAt ?_
  simp only [kelvinGreenTensor_def]; split_ifs
  · have h_log : ContDiffAt ℝ ⊤ (fun q : V × V ↦ Real.log ‖q.1 - q.2‖) p := by
      change ContDiffAt ℝ ⊤ (Real.log ∘ fun q : V × V ↦ ‖q.1 - q.2‖) p
      exact (Real.contDiffAt_log.mpr hnorm).comp p h_norm
    have hc1 : ContDiffAt ℝ ⊤ (fun _ : V × V ↦ (1 + ν) / (4 * Real.pi * E * (1 - ν))) p :=
      contDiffAt_const
    have hc2 : ContDiffAt ℝ ⊤ (fun _ : V × V ↦ -(3 - 4 * ν)) p := contDiffAt_const
    exact hc1.smul (((hc2.mul h_log).smul hc_id).add (h_inv_sq.smul h_outer))
  · have hrew : ∀ q : V × V,
        (1 + ν) / (8 * Real.pi * E * (1 - ν) * ‖q.1 - q.2‖) =
          ((1 + ν) / (8 * Real.pi * E * (1 - ν))) * ‖q.1 - q.2‖⁻¹ := fun q ↦ by
      rw [div_mul_eq_div_div, div_eq_mul_inv]
    simp only [hrew]
    have hc1 : ContDiffAt ℝ ⊤ (fun _ : V × V ↦ (1 + ν) / (8 * Real.pi * E * (1 - ν))) p :=
      contDiffAt_const
    have hc2 : ContDiffAt ℝ ⊤ (fun _ : V × V ↦ (3 - 4 * ν) • ContinuousLinearMap.id ℝ V) p :=
      contDiffAt_const
    exact (hc1.mul (h_norm.inv hnorm)).smul (hc2.add (h_inv_sq.smul h_outer))
  · exact contDiffAt_const

/-- Off-diagonal real-analyticity (`ContDiffOn ℝ ⊤`) of `paperGreenTensor` on
$\{(x, y) \in \mathbb{R}^d \times \mathbb{R}^d \mid x \ne y\}$. -/
theorem contDiffOn_paperGreenTensor_offDiag (d : ℕ) (E ν : ℝ) :
    ContDiffOn ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        paperGreenTensor d E ν p.1 p.2)
      {p | p.1 ≠ p.2} := by
  by_cases hd3 : d = 3
  · subst hd3; simp_rw [paperGreenTensor_three_eq_half_kelvin]
    have hc : ContDiffOn ℝ ⊤
        (fun _ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ))
        {p | p.1 ≠ p.2} := contDiffOn_const
    exact hc.smul (contDiffOn_kelvinGreenTensor_offDiag 3 E ν)
  · simp_rw [paperGreenTensor_eq_kelvin_of_ne_three hd3]
    exact contDiffOn_kelvinGreenTensor_offDiag d E ν

private lemma contDiffOn_iteratedFDeriv_right_of_isOpen
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {H : E₁ → E₂ → F}
    (hH : ContDiffOn ℝ ⊤ H.uncurry (U₁ ×ˢ U₂)) (m : ℕ) :
    ContDiffOn ℝ ⊤ (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ m (H p.1) p.2) (U₁ ×ˢ U₂) := by
  induction m with
  | zero =>
    have heq : (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ 0 (H p.1) p.2) =
        (continuousMultilinearCurryFin0 ℝ E₂ F).symm ∘ H.uncurry := by
      ext p; rw [iteratedFDeriv_zero_eq_comp]; rfl
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ E₂ F).symm.contDiff.comp_contDiffOn hH
  | succ m ih =>
    let Hm : E₁ → E₂ → (E₂ [×m]→L[ℝ] F) := fun x y ↦ iteratedFDeriv ℝ m (H x) y
    have hf : ContDiffOn ℝ ⊤ (fun p : E₁ × E₂ ↦ fderiv ℝ (Hm p.1) p.2) (U₁ ×ˢ U₂) :=
      ih.fderiv_right hU₂ (n := ⊤)
    have heq : (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ (m + 1) (H p.1) p.2) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E₂) F).symm ∘
          fun p : E₁ × E₂ ↦ fderiv ℝ (Hm p.1) p.2 := by
      ext p; rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    rw [heq]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E₂)
      F).symm.contDiff.comp_contDiffOn hf

private lemma exists_uniform_iteratedFDeriv_kernel_le {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2}) (k : ℕ)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) :
    ∃ U₂ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₂ ∧ K₂ ⊆ U₂ ∧ (∀ x ∈ K₁, ∀ y ∈ U₂, x ≠ y) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K₁,
        ContDiffOn ℝ ⊤ (fun y ↦ G x y) U₂ ∧
        ContDiffOn ℝ ⊤ (fun y ↦ fderiv ℝ (fun z ↦ G z y) x) U₂ ∧
        ∀ m ≤ k, ∀ y ∈ K₂,
          ‖iteratedFDeriv ℝ m (fun z ↦ G x z) y‖ ≤ M ∧
          ‖iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ (fun w ↦ G w z) x) y‖ ≤ M := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hK₁U₁, hK₂U₂, hdisjU⟩ :=
    normal_separation hK₁.isClosed hK₂.isClosed hdisj
  have hG_U : ContDiffOn ℝ ⊤ G.uncurry (U₁ ×ˢ U₂) :=
    hG.mono fun p hp ↦ hdisjU.ne_of_mem hp.1 hp.2
  let D₁G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :=
    fun x y ↦ fderiv ℝ (fun z ↦ G z y) x
  have hD₁G_U : ContDiffOn ℝ ⊤ D₁G.uncurry (U₁ ×ˢ U₂) := hG_U.fderiv_left hU₁ (n := ⊤)
  let Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ∑ m ∈ Finset.range (k + 1),
      (‖iteratedFDeriv ℝ m (G p.1) p.2‖ + ‖iteratedFDeriv ℝ m (D₁G p.1) p.2‖)
  have hΦ_cont : ContinuousOn Φ (K₁ ×ˢ K₂) := by
    refine ContinuousOn.mono ?_ (prod_mono hK₁U₁ hK₂U₂)
    exact continuousOn_finsetSum (Finset.range (k + 1)) fun m _ ↦
      ((contDiffOn_iteratedFDeriv_right_of_isOpen hU₂ hG_U m).continuousOn.norm).add
        ((contDiffOn_iteratedFDeriv_right_of_isOpen hU₂ hD₁G_U m).continuousOn.norm)
  obtain ⟨C, hC⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn hΦ_cont
  refine ⟨U₂, hU₂, hK₂U₂, fun x hx y hy ↦ hdisjU.ne_of_mem (hK₁U₁ hx) hy,
    max C 0, le_max_right C 0, fun x hx ↦ ?_⟩
  have hslice : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ (x, y)) :=
    contDiff_const.prodMk contDiff_id
  have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin d) ↦ (x, y)) U₂ (U₁ ×ˢ U₂) :=
    fun y hy ↦ ⟨hK₁U₁ hx, hy⟩
  refine ⟨hG_U.comp hslice.contDiffOn hmaps, hD₁G_U.comp hslice.contDiffOn hmaps,
    fun m hm y hy ↦ ?_⟩
  have hm_mem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have hsum_le : ‖iteratedFDeriv ℝ m (G x) y‖ + ‖iteratedFDeriv ℝ m (D₁G x) y‖ ≤ Φ (x, y) :=
    Finset.single_le_sum
      (f := fun j ↦ ‖iteratedFDeriv ℝ j (G x) y‖ + ‖iteratedFDeriv ℝ j (D₁G x) y‖)
      (fun j _ ↦ by positivity) hm_mem
  have hΦ_le : Φ (x, y) ≤ C :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC (x, y) ⟨hx, hy⟩)
  have hterm_le : ‖iteratedFDeriv ℝ m (G x) y‖ + ‖iteratedFDeriv ℝ m (D₁G x) y‖ ≤ max C 0 :=
    hsum_le.trans (hΦ_le.trans (le_max_left C 0))
  have h1_nn : 0 ≤ ‖iteratedFDeriv ℝ m (G x) y‖ := norm_nonneg _
  have h2_nn : 0 ≤ ‖iteratedFDeriv ℝ m (D₁G x) y‖ := norm_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Uniform $C^k$ derivative bounds for `kelvinGreenTensor` on separated compact sets $K_1, K_2$:
there exist an open neighborhood $U_2 \supseteq K_2$ separated from $K_1$ and a uniform constant
$M \ge 0$ bounding all $y$-derivatives up to order $k$ of both $y \mapsto G(x, y)$ and
$y \mapsto D_x G(x, y)$ across $x \in K_1$ and $y \in K_2$. -/
theorem exists_uniform_iteratedFDeriv_kelvinGreenTensor_le {d : ℕ} (E ν : ℝ) (k : ℕ)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) :
    ∃ U₂ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₂ ∧ K₂ ⊆ U₂ ∧ (∀ x ∈ K₁, ∀ y ∈ U₂, x ≠ y) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K₁,
        ContDiffOn ℝ ⊤ (fun y ↦ kelvinGreenTensor d E ν x y) U₂ ∧
        ContDiffOn ℝ ⊤ (fun y ↦ fderiv ℝ (fun z ↦ kelvinGreenTensor d E ν z y) x) U₂ ∧
        ∀ m ≤ k, ∀ y ∈ K₂,
          ‖iteratedFDeriv ℝ m (fun z ↦ kelvinGreenTensor d E ν x z) y‖ ≤ M ∧
          ‖iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ (fun w ↦ kelvinGreenTensor d E ν w z) x) y‖ ≤ M :=
  exists_uniform_iteratedFDeriv_kernel_le (contDiffOn_kelvinGreenTensor_offDiag d E ν)
    k hK₁ hK₂ hdisj

/-- Uniform $C^k$ derivative bounds for `paperGreenTensor` on separated compact sets $K_1, K_2$. -/
theorem exists_uniform_iteratedFDeriv_paperGreenTensor_le {d : ℕ} (E ν : ℝ) (k : ℕ)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) :
    ∃ U₂ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₂ ∧ K₂ ⊆ U₂ ∧ (∀ x ∈ K₁, ∀ y ∈ U₂, x ≠ y) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K₁,
        ContDiffOn ℝ ⊤ (fun y ↦ paperGreenTensor d E ν x y) U₂ ∧
        ContDiffOn ℝ ⊤ (fun y ↦ fderiv ℝ (fun z ↦ paperGreenTensor d E ν z y) x) U₂ ∧
        ∀ m ≤ k, ∀ y ∈ K₂,
          ‖iteratedFDeriv ℝ m (fun z ↦ paperGreenTensor d E ν x z) y‖ ≤ M ∧
          ‖iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ (fun w ↦ paperGreenTensor d E ν w z) x) y‖ ≤ M :=
  exists_uniform_iteratedFDeriv_kernel_le (contDiffOn_paperGreenTensor_offDiag d E ν)
    k hK₁ hK₂ hdisj

end OffDiagonalRegularity

/-! ### 2. Free-Space Potentials `uStar` & `uStarH`, `omegaDelta`, and Off-Interface Smoothness -/

section FreeSpacePotentials

/-- Continuous free-space single-layer potential
$u^*(x) = \int_\Gamma G(x, y) (Q(y) n(y))\, d\mathcal{H}^{d-1}_{\mathrm{Euc}}(y)$ generated by a
normal force density $Q \, n$ along an interface $\Gamma \subseteq \mathbb{R}^d$. -/
def uStar {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y in Γ, G x y (Q y • n y) ∂μHE[d - 1]

/-- Definitional unfolding of `uStar`. -/
theorem uStar_def {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    uStar G Γ Q n = fun x ↦ ∫ y in Γ, G x y (Q y • n y) ∂μHE[d - 1] := by rfl

@[simp]
theorem uStar_apply {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    uStar G Γ Q n x = ∫ y in Γ, G x y (Q y • n y) ∂μHE[d - 1] := by rfl

/-- Discrete free-space quadrature potential
$u_h^*(x) = \sum_{j \in s} w_j \, G(x, x_j) (Q(x_j) n(x_j))$ generated by quadrature weights $w_j$
and nodes $x_j$ on the discretized interface. -/
def uStarH {d : ℕ} {ι : Type*}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (s : Finset ι) (w : ι → ℝ) (node : ι → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ s, w j • G x (node j) (Q (node j) • n (node j))

/-- Definitional unfolding of `uStarH`. -/
theorem uStarH_def {d : ℕ} {ι : Type*}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (s : Finset ι) (w : ι → ℝ) (node : ι → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    uStarH G s w node Q n = fun x ↦ ∑ j ∈ s, w j • G x (node j) (Q (node j) • n (node j)) := by
  rfl

@[simp]
theorem uStarH_apply {d : ℕ} {ι : Type*}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (s : Finset ι) (w : ι → ℝ) (node : ι → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    uStarH G s w node Q n x = ∑ j ∈ s, w j • G x (node j) (Q (node j) • n (node j)) := by rfl

/-- Subdomain $\Omega_\delta = \{x \in \Omega \mid \mathrm{dist}(x, \Gamma) > \delta\}$ of points in
$\Omega$ strictly separated from the interface $\Gamma$ by a margin $\delta$. -/
def omegaDelta {d : ℕ} (Ω Γ : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x ∈ Ω | δ < Metric.infDist x Γ}

/-- Definitional unfolding of `omegaDelta`. -/
theorem omegaDelta_def {d : ℕ} (Ω Γ : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    omegaDelta Ω Γ δ = {x ∈ Ω | δ < Metric.infDist x Γ} := by rfl

@[simp]
theorem mem_omegaDelta_iff {d : ℕ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ omegaDelta Ω Γ δ ↔ x ∈ Ω ∧ δ < Metric.infDist x Γ := by rfl

/-- `omegaDelta Ω Γ δ` is always contained in `Ω`. -/
theorem omegaDelta_subset {d : ℕ} (Ω Γ : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    omegaDelta Ω Γ δ ⊆ Ω := fun _ hx ↦ hx.1

/-- Whenever `Ω` is open, `omegaDelta Ω Γ δ` is an open subset of $\mathbb{R}^d$. -/
theorem isOpen_omegaDelta {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) : IsOpen (omegaDelta Ω Γ δ) :=
  hΩ.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Γ))

/-- Whenever `Ω` is measurable, `omegaDelta Ω Γ δ` is a measurable subset of $\mathbb{R}^d$. -/
theorem measurableSet_omegaDelta {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (Γ : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    MeasurableSet (omegaDelta Ω Γ δ) :=
  hΩ.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Γ)).measurableSet

/-- For a nonempty compact interface $\Gamma$, a point $x$ belongs to `omegaDelta Ω Γ δ` if and only
if $x \in \Omega$ and $\delta < \mathrm{dist}(x, y)$ for every $y \in \Gamma$. -/
theorem mem_omegaDelta_iff_forall_lt_dist {d : ℕ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ_cpt : IsCompact Γ) (hΓ_ne : Γ.Nonempty) {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ omegaDelta Ω Γ δ ↔ x ∈ Ω ∧ ∀ y ∈ Γ, δ < dist x y := by
  rw [mem_omegaDelta_iff]
  refine and_congr_right fun _ ↦ ⟨fun hlt y hy ↦ hlt.trans_le (Metric.infDist_le_dist_of_mem hy),
    fun hall ↦ ?_⟩
  obtain ⟨y, hy, heq⟩ := hΓ_cpt.exists_infDist_eq_dist hΓ_ne x
  rw [heq]; exact hall y hy

/-- For any $\delta \ge 0$, `omegaDelta Ω Γ δ` is disjoint from $\Gamma$. -/
theorem disjoint_omegaDelta_of_nonneg {d : ℕ} (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    {δ : ℝ} (hδ : 0 ≤ δ) : Disjoint (omegaDelta Ω Γ δ) Γ := by
  rw [Set.disjoint_left]; intro x hx hxΓ
  have h0 : Metric.infDist x Γ = 0 := Metric.infDist_zero_of_mem hxΓ
  linarith [hx.2]

/-- Continuous force magnitude `Q` and normal field `n` on a compact interface $\Gamma$ of finite
$(d - 1)$-dimensional Euclidean Hausdorff measure yield an integrable force density $Q \, n$. -/
theorem integrableOn_smul_of_continuousOn {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΓ_cpt : IsCompact Γ) (hΓ_fin : μHE[d - 1] Γ < ⊤)
    (hQ : ContinuousOn Q Γ) (hn : ContinuousOn n Γ) :
    IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1] :=
  (hQ.smul hn).integrableOn_of_subset_isCompact hΓ_cpt hΓ_cpt.measurableSet Subset.rfl hΓ_fin.ne

private lemma contDiffAt_kernel_apply_left {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2})
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) (v : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ ⊤ (fun z ↦ G z y v) x := by
  let V := EuclideanSpace ℝ (Fin d)
  have h_pair : ContDiffAt ℝ ⊤ (fun z : V ↦ (z, y)) x := contDiffAt_id.prodMk contDiffAt_const
  have h_open : IsOpen {p : V × V | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hG_at : ContDiffAt ℝ ⊤ G.uncurry (x, y) := (hG (x, y) hxy).contDiffAt (h_open.mem_nhds hxy)
  have hGy : ContDiffAt ℝ ⊤ (fun z : V ↦ G z y) x :=
    ContDiffAt.comp (g := G.uncurry) x hG_at h_pair
  have happ : ContDiffAt ℝ ⊤ (ContinuousLinearMap.apply ℝ V v) (G x y) :=
    (ContinuousLinearMap.apply ℝ V v).contDiff.contDiffAt
  exact ContDiffAt.comp (g := ContinuousLinearMap.apply ℝ V v) x happ hGy

private lemma contDiffOn_uStarH_kernel {d : ℕ} {ι : Type*}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2})
    {s : Finset ι} (w : ι → ℝ) {node : ι → EuclideanSpace ℝ (Fin d)}
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hnode : ∀ j ∈ s, node j ∈ Γ) (hdisj : Disjoint U Γ) :
    ContDiffOn ℝ ⊤ (uStarH G s w node Q n) U := by
  rw [uStarH_def]
  refine ContDiffOn.sum fun j hj x hx ↦ ?_
  have hxy : x ≠ node j := hdisj.ne_of_mem hx (hnode j hj)
  have hc : ContDiffAt ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin d) ↦ w j) x := contDiffAt_const
  exact (hc.smul (contDiffAt_kernel_apply_left hG hxy (Q (node j) • n (node j)))).contDiffWithinAt

private lemma fderiv_uStarH_kernel {d : ℕ} {ι : Type*}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2})
    {s : Finset ι} (w : ι → ℝ) {node : ι → EuclideanSpace ℝ (Fin d)}
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hnode : ∀ j ∈ s, node j ∈ Γ) (hdisj : Disjoint U Γ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    fderiv ℝ (uStarH G s w node Q n) x =
      ∑ j ∈ s, w j • fderiv ℝ (fun z ↦ G z (node j) (Q (node j) • n (node j))) x := by
  have hhas : ∀ j ∈ s,
      HasFDerivAt (fun z ↦ w j • G z (node j) (Q (node j) • n (node j)))
        (w j • fderiv ℝ (fun z ↦ G z (node j) (Q (node j) • n (node j))) x) x :=
    fun j hj ↦
      ((contDiffAt_kernel_apply_left hG (hdisj.ne_of_mem hx (hnode j hj)) _).differentiableAt
        (by simp)).hasFDerivAt.const_smul (w j)
  rw [uStarH_def]; exact (HasFDerivAt.fun_sum hhas).fderiv

/-- Off-interface real-analyticity (`ContDiffOn ℝ ⊤`) of `uStarH (kelvinGreenTensor d E ν)` on any
set `U` disjoint from $\Gamma$ containing the quadrature nodes. -/
theorem contDiffOn_uStarH_kelvinGreenTensor {d : ℕ} {ι : Type*} (E ν : ℝ)
    {s : Finset ι} (w : ι → ℝ) {node : ι → EuclideanSpace ℝ (Fin d)}
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hnode : ∀ j ∈ s, node j ∈ Γ) (hdisj : Disjoint U Γ) :
    ContDiffOn ℝ ⊤ (uStarH (kelvinGreenTensor d E ν) s w node Q n) U :=
  contDiffOn_uStarH_kernel (contDiffOn_kelvinGreenTensor_offDiag d E ν) w Q n hnode hdisj

/-- Off-interface real-analyticity (`ContDiffOn ℝ ⊤`) of `uStarH (paperGreenTensor d E ν)` on any
set `U` disjoint from $\Gamma$ containing the quadrature nodes. -/
theorem contDiffOn_uStarH_paperGreenTensor {d : ℕ} {ι : Type*} (E ν : ℝ)
    {s : Finset ι} (w : ι → ℝ) {node : ι → EuclideanSpace ℝ (Fin d)}
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hnode : ∀ j ∈ s, node j ∈ Γ) (hdisj : Disjoint U Γ) :
    ContDiffOn ℝ ⊤ (uStarH (paperGreenTensor d E ν) s w node Q n) U :=
  contDiffOn_uStarH_kernel (contDiffOn_paperGreenTensor_offDiag d E ν) w Q n hnode hdisj

/-- Explicit Fréchet derivative of `uStarH (kelvinGreenTensor d E ν)` at any $x \in U$ when $U$ is
disjoint from $\Gamma$ and all quadrature nodes lie in $\Gamma$. -/
theorem fderiv_uStarH_kelvinGreenTensor {d : ℕ} {ι : Type*} (E ν : ℝ)
    {s : Finset ι} (w : ι → ℝ) {node : ι → EuclideanSpace ℝ (Fin d)}
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hnode : ∀ j ∈ s, node j ∈ Γ) (hdisj : Disjoint U Γ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    fderiv ℝ (uStarH (kelvinGreenTensor d E ν) s w node Q n) x = ∑ j ∈ s, w j • fderiv ℝ
      (fun z ↦ kelvinGreenTensor d E ν z (node j) (Q (node j) • n (node j))) x :=
  fderiv_uStarH_kernel (contDiffOn_kelvinGreenTensor_offDiag d E ν) w Q n hnode hdisj hx

/-- Explicit Fréchet derivative of `uStarH (paperGreenTensor d E ν)` at any $x \in U$ when $U$ is
disjoint from $\Gamma$ and all quadrature nodes lie in $\Gamma$. -/
theorem fderiv_uStarH_paperGreenTensor {d : ℕ} {ι : Type*} (E ν : ℝ)
    {s : Finset ι} (w : ι → ℝ) {node : ι → EuclideanSpace ℝ (Fin d)}
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hnode : ∀ j ∈ s, node j ∈ Γ) (hdisj : Disjoint U Γ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    fderiv ℝ (uStarH (paperGreenTensor d E ν) s w node Q n) x = ∑ j ∈ s, w j • fderiv ℝ
      (fun z ↦ paperGreenTensor d E ν z (node j) (Q (node j) • n (node j))) x :=
  fderiv_uStarH_kernel (contDiffOn_paperGreenTensor_offDiag d E ν) w Q n hnode hdisj hx

private lemma hasFDerivAt_and_contDiffOn_uStar_kernel {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2})
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_cpt : IsCompact Γ)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1]) :
    (∀ x ∈ Γᶜ, HasFDerivAt (uStar G Γ Q n)
      (∫ y in Γ, fderiv ℝ (fun z ↦ G z y (Q y • n y)) x ∂μHE[d - 1]) x) ∧
    ContDiffOn ℝ 1 (uStar G Γ Q n) Γᶜ := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ : Measure V := (μHE[d - 1] : Measure V).restrict Γ
  have hΓ_meas : MeasurableSet Γ := hΓ_cpt.measurableSet
  have hΓc_open : IsOpen Γᶜ := hΓ_cpt.isClosed.isOpen_compl
  have h_open_ne : IsOpen {p : V × V | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  let F : V → V → V := fun x y ↦ G x y (Q y • n y)
  let dF : V → V → (V →L[ℝ] V) := fun x y ↦ fderiv ℝ (fun z ↦ G z y (Q y • n y)) x
  have hdF_eq : ∀ x y : V, x ≠ y →
      dF x y = (ContinuousLinearMap.apply ℝ V (Q y • n y)).comp (fderiv ℝ (fun z ↦ G z y) x) :=
    fun x y hxy ↦ by
      have h_pair : ContDiffAt ℝ ⊤ (fun z : V ↦ (z, y)) x := contDiffAt_id.prodMk contDiffAt_const
      have hG_at : ContDiffAt ℝ ⊤ G.uncurry (x, y) :=
        (hG (x, y) hxy).contDiffAt (h_open_ne.mem_nhds hxy)
      have hG_diff : DifferentiableAt ℝ (fun z ↦ G z y) x :=
        (ContDiffAt.comp (g := G.uncurry) x hG_at h_pair).differentiableAt (by simp)
      exact ((ContinuousLinearMap.apply ℝ V (Q y • n y)).hasFDerivAt.comp x
        hG_diff.hasFDerivAt).fderiv
  have hF_meas : ∀ z ∈ Γᶜ, AEStronglyMeasurable (F z) μ := fun z hz ↦ by
    have hGz_cont : ContinuousOn (fun y ↦ G z y) Γ := by
      refine hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro y hy; simp only [mem_ofPred_eq, id_eq]; exact fun heq ↦ hz (heq ▸ hy)
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hGz_cont.aestronglyMeasurable hΓ_meas).prodMk hQn.aestronglyMeasurable)
  have hdF_meas : ∀ z ∈ Γᶜ, AEStronglyMeasurable (dF z) μ := fun z hz ↦ by
    obtain ⟨_, _, hΓU₂, _, _, _, hball⟩ := exists_uniform_iteratedFDeriv_kernel_le hG 0
      (isCompact_singleton (x := z)) hΓ_cpt (Set.disjoint_singleton_left.mpr hz)
    have hDz_cont : ContinuousOn (fun y ↦ fderiv ℝ (fun w ↦ G w y) z) Γ :=
      (hball z (mem_singleton z)).2.1.continuousOn.mono hΓU₂
    have hDz_flip_meas : AEStronglyMeasurable
        (fun y ↦ ContinuousLinearMap.flipₗᵢ ℝ V V V (fderiv ℝ (fun w ↦ G w y) z)) μ :=
      (ContinuousLinearMap.flipₗᵢ ℝ V V V).continuous.comp_aestronglyMeasurable
        (hDz_cont.aestronglyMeasurable hΓ_meas)
    have hae : (fun y ↦ (ContinuousLinearMap.flipₗᵢ ℝ V V V (fderiv ℝ (fun w ↦ G w y) z))
        (Q y • n y)) =ᵐ[μ] dF z := by
      filter_upwards [ae_restrict_mem hΓ_meas] with y hy
      rw [hdF_eq z y fun h ↦ hz (h ▸ hy)]; ext u; rfl
    exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hDz_flip_meas.prodMk hQn.aestronglyMeasurable)).congr hae
  have hloc : ∀ x₀ ∈ Γᶜ, HasFDerivAt (uStar G Γ Q n) (∫ y, dF x₀ y ∂μ) x₀ ∧
      ContinuousAt (fun x ↦ ∫ y, dF x y ∂μ) x₀ := fun x₀ hx₀ ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΓc_open.mem_nhds hx₀)
    have hdisj_ball : Disjoint (closedBall x₀ r) Γ := disjoint_compl_left.mono_left hr_sub
    obtain ⟨_, _, _, _, M, _, hbound⟩ :=
      exists_uniform_iteratedFDeriv_kernel_le hG 0 (isCompact_closedBall x₀ r) hΓ_cpt hdisj_ball
    have hF_norm_le : ∀ z ∈ closedBall x₀ r, ∀ y ∈ Γ, ‖F z y‖ ≤ M * ‖Q y • n y‖ :=
      fun z hz y hy ↦ by
        have h0 := (hbound z hz).2.2 0 (Nat.le_refl 0) y hy
        have hGnorm : ‖G z y‖ ≤ M := by simpa [iteratedFDeriv_zero_eq_comp] using h0.1
        calc ‖G z y (Q y • n y)‖ ≤ ‖G z y‖ * ‖Q y • n y‖ := (G z y).le_opNorm _
          _ ≤ M * ‖Q y • n y‖ := mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)
    have hdF_norm_le : ∀ z ∈ closedBall x₀ r, ∀ y ∈ Γ, ‖dF z y‖ ≤ M * ‖Q y • n y‖ :=
      fun z hz y hy ↦ by
        have hzy : z ≠ y := hdisj_ball.ne_of_mem hz hy
        have h0 := (hbound z hz).2.2 0 (Nat.le_refl 0) y hy
        have hDnorm : ‖fderiv ℝ (fun w ↦ G w y) z‖ ≤ M := by
          simpa [iteratedFDeriv_zero_eq_comp] using h0.2
        rw [hdF_eq z y hzy]
        calc ‖(ContinuousLinearMap.apply ℝ V (Q y • n y)).comp (fderiv ℝ (fun w ↦ G w y) z)‖
            ≤ ‖ContinuousLinearMap.apply ℝ V (Q y • n y)‖ *
                ‖fderiv ℝ (fun w ↦ G w y) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖Q y • n y‖ * M := by
                gcongr
                exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦ by
                  rw [ContinuousLinearMap.apply_apply, mul_comm]; exact T.le_opNorm _
          _ = M * ‖Q y • n y‖ := mul_comm _ _
    have hbound_int : Integrable (fun y ↦ M * ‖Q y • n y‖) μ := hQn.norm.const_mul M
    have hx₀_cb : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr_pos.le
    have hF_int : Integrable (F x₀) μ := by
      refine hbound_int.mono' (hF_meas x₀ hx₀) ?_
      filter_upwards [ae_restrict_mem hΓ_meas] with y hy using hF_norm_le x₀ hx₀_cb y hy
    have hhas : HasFDerivAt (uStar G Γ Q n) (∫ y, dF x₀ y ∂μ) x₀ := by
      rw [uStar_def]
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (s := ball x₀ r) (bound := fun y ↦ M * ‖Q y • n y‖) (ball_mem_nhds x₀ hr_pos) ?_
        hF_int (hdF_meas x₀ hx₀) ?_ hbound_int ?_
      · filter_upwards [ball_mem_nhds x₀ hr_pos] with z hz
        exact hF_meas z (hr_sub (ball_subset_closedBall hz))
      · filter_upwards [ae_restrict_mem hΓ_meas] with y hy z hz
        exact hdF_norm_le z (ball_subset_closedBall hz) y hy
      · filter_upwards [ae_restrict_mem hΓ_meas] with y hy z hz
        have hzy : z ≠ y := hdisj_ball.ne_of_mem (ball_subset_closedBall hz) hy
        exact ((contDiffAt_kernel_apply_left hG hzy (Q y • n y)).differentiableAt
          (by simp)).hasFDerivAt
    have hcont : ContinuousAt (fun x ↦ ∫ y, dF x y ∂μ) x₀ := by
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun y ↦ M * ‖Q y • n y‖) ?_ ?_ hbound_int ?_
      · filter_upwards [ball_mem_nhds x₀ hr_pos] with z hz
        exact hdF_meas z (hr_sub (ball_subset_closedBall hz))
      · filter_upwards [ball_mem_nhds x₀ hr_pos] with z hz
        filter_upwards [ae_restrict_mem hΓ_meas] with y hy
        exact hdF_norm_le z (ball_subset_closedBall hz) y hy
      · filter_upwards [ae_restrict_mem hΓ_meas] with y hy
        have hx₀y : x₀ ≠ y := hdisj_ball.ne_of_mem hx₀_cb hy
        have hc1 : ContDiffAt ℝ 1 (fderiv ℝ (fun z ↦ G z y (Q y • n y))) x₀ :=
          (contDiffAt_kernel_apply_left hG hx₀y (Q y • n y)).fderiv_right (m := 1) (by simp)
        exact hc1.continuousAt
    exact ⟨hhas, hcont⟩
  refine ⟨fun x hx ↦ (hloc x hx).1, ?_⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hΓc_open,
    contDiffOn_zero]
  refine ⟨fun x hx ↦ ((hloc x hx).1.differentiableAt).differentiableWithinAt,
    ⟨fun h ↦ absurd h WithTop.zero_ne_top, fun x hx ↦ ?_⟩⟩
  have hfderiv_eq : ∀ z ∈ Γᶜ, fderiv ℝ (uStar G Γ Q n) z = ∫ y, dF z y ∂μ :=
    fun z hz ↦ (hloc z hz).1.fderiv
  refine ContinuousAt.continuousWithinAt ?_
  exact ((hloc x hx).2).congr (Filter.eventuallyEq_of_mem (hΓc_open.mem_nhds hx)
    fun z hz ↦ (hfderiv_eq z hz).symm)

/-- Off-interface $C^1$ regularity (`ContDiffOn ℝ 1`) of `uStar (kelvinGreenTensor d E ν)` on any
set `U` disjoint from a compact interface $\Gamma$ supporting an integrable force density $Q \, n$.
-/
theorem contDiffOn_uStar_kelvinGreenTensor {d : ℕ} (E ν : ℝ)
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hdisj : Disjoint U Γ) :
    ContDiffOn ℝ 1 (uStar (kelvinGreenTensor d E ν) Γ Q n) U :=
  (hasFDerivAt_and_contDiffOn_uStar_kernel (contDiffOn_kelvinGreenTensor_offDiag d E ν)
    hΓ_cpt hQn).2.mono hdisj.subset_compl_right

/-- Off-interface $C^1$ regularity (`ContDiffOn ℝ 1`) of `uStar (paperGreenTensor d E ν)` on any
set `U` disjoint from a compact interface $\Gamma$ supporting an integrable force density $Q \, n$.
-/
theorem contDiffOn_uStar_paperGreenTensor {d : ℕ} (E ν : ℝ)
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hdisj : Disjoint U Γ) :
    ContDiffOn ℝ 1 (uStar (paperGreenTensor d E ν) Γ Q n) U :=
  (hasFDerivAt_and_contDiffOn_uStar_kernel (contDiffOn_paperGreenTensor_offDiag d E ν)
    hΓ_cpt hQn).2.mono hdisj.subset_compl_right

/-- Differentiation under the surface integral sign for `uStar (kelvinGreenTensor d E ν)` at any
$x \in U$ when $U$ is disjoint from a compact interface $\Gamma$ with integrable force density
$Q \, n$. -/
theorem fderiv_uStar_kelvinGreenTensor {d : ℕ} (E ν : ℝ)
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hdisj : Disjoint U Γ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    fderiv ℝ (uStar (kelvinGreenTensor d E ν) Γ Q n) x =
      ∫ y in Γ, fderiv ℝ (fun z ↦ kelvinGreenTensor d E ν z y (Q y • n y)) x ∂μHE[d - 1] :=
  ((hasFDerivAt_and_contDiffOn_uStar_kernel (contDiffOn_kelvinGreenTensor_offDiag d E ν)
    hΓ_cpt hQn).1 x (hdisj.subset_compl_right hx)).fderiv

/-- Differentiation under the surface integral sign for `uStar (paperGreenTensor d E ν)` at any
$x \in U$ when $U$ is disjoint from a compact interface $\Gamma$ with integrable force density
$Q \, n$. -/
theorem fderiv_uStar_paperGreenTensor {d : ℕ} (E ν : ℝ)
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hdisj : Disjoint U Γ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    fderiv ℝ (uStar (paperGreenTensor d E ν) Γ Q n) x =
      ∫ y in Γ, fderiv ℝ (fun z ↦ paperGreenTensor d E ν z y (Q y • n y)) x ∂μHE[d - 1] :=
  ((hasFDerivAt_and_contDiffOn_uStar_kernel (contDiffOn_paperGreenTensor_offDiag d E ν)
    hΓ_cpt hQn).1 x (hdisj.subset_compl_right hx)).fderiv

end FreeSpacePotentials

end Papers.arxiv_2410_10436
