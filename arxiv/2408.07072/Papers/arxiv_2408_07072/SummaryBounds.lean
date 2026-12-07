module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, P.-A. Absil, Nina Miolane,
   "Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian
   metrics", arXiv:2408.07072, https://arxiv.org/abs/2408.07072, DOI:
   https://doi.org/10.1016/j.laa.2025.10.003. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import PaperLib.Geometry.Riemannian.StiefelRowAugmentation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_07072.Defs
public import Papers.arxiv_2408_07072.EuclideanGeodesics
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2408_07072.Equivalence
import Papers.arxiv_2408_07072.LowerBounds
import Papers.arxiv_2408_07072.MatrixExpIdentities
import Papers.arxiv_2408_07072.UpperBounds
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

/-!
# Corollaries 6.12–6.13, General $\beta$-Bounds (Section 7), and Appendix B

Formalizes Corollaries 6.12–6.13, Section 7, and Appendix B of
`Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian metrics`
(`arXiv:2408.07072v1`), including:

* **Corollaries 6.12 & 6.13 (`cor_reachedforallp`, `erratum_cor_reachedforallp_fin33`,
  `erratum_cor_reachedforallp_fin11`, `cor_reach_first_upper_bound`)**: attainment of
  $\widehat{m}_{\mathrm{E}} = m_{\mathrm{E}}$ (with boundary counterexamples when $n = p$ is odd)
  and $\widehat{M}_{\mathrm{E}}(\delta) = M_{\mathrm{E}}(\delta)$ for $\delta \in [0, 2]$.
* **Section 7 (`thm_generalizedbounds_sharp`, `thm_generalizedbounds`, `cor_Frob_equi_geo`,
  `slope_beta_tendsto`, `slope_beta_attainment`, `slope_beta_bounds`)**: two-sided bounds on
  $d_\beta$ by Frobenius distance, bilipschitz equivalence constants, and initial slope bounds
  (including attainment by vertical and horizontal tangent directions) as $t, \delta \to 0^+$.
* **Appendix B (`app_branches_shorter_curve`, `app_branches_row_augmentation_fails`)**:
  explicit shorter smooth curve $\gamma_2$ showing $d_\beta(U, -U) < \pi\sqrt{2\beta}$ on
  $\mathrm{St}(n, 2)$ for $\beta > 1$ and $n \ge 3$, and the concluding refutation of Lemma 6.1
  for $n < 2p, \beta > 1$ via $\mathrm{St}(2, 2) \hookrightarrow \mathrm{St}(3, 2)$.

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v1`):
  Section 6.5 (`\label{cor:reachedforallp}`, `\label{cor:reach_first_upper_bound}`), Section 7
  (`\label{thm:generalizedbounds}`, `\label{cor:Frob_equi_geo}`, `\label{eq:slope_beta}`), and
  Appendix B (`\label{app:branches}`).

## Formalization notes

* `\label{cor:reachedforallp}` fails when $n = p$ is odd (`erratum_cor_reachedforallp_fin33`,
  `erratum_cor_reachedforallp_fin11`) and holds sharply under $p < n \vee \mathrm{Even}\, p$;
  see `Papers/arxiv-2408.07072/README.md`.
-/

public section

namespace Papers.arxiv_2408_07072

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

private lemma exp_stiefelTop_eq {m : Type*} [Fintype m] [DecidableEq m]
    {ht : @IsTopologicalRing (Matrix m m ℝ)
      (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) _} (M : Matrix m m ℝ) :
    @NormedSpace.exp (Matrix m m ℝ) _
      (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) ht M = NormedSpace.exp M := by
  convert rfl; rfl

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [sq]

/-! ### 1. Corollaries 6.12 & 6.13 and boundary counterexamples -/

/-- **Corollary 6.12 (`\label{cor:reachedforallp}`), sharp repair under
$p < n \vee \mathrm{Even}\, p$:** for every $U \in \mathrm{St}(n, p)$ and
$\delta \in [0, 2\sqrt{p}]$, there exists $\tilde{U} \in \mathrm{St}(n, p)$ with
$\|U - \tilde{U}\|_{\mathrm{F}} = \delta$ and
$d_{\mathrm{E}}(U, \tilde{U}) = 2\sqrt{p}\arcsin(\delta / (2\sqrt{p}))$; moreover, when
$p < n$, $\widehat{m}_{\mathrm{E}}(\delta) = m_{\mathrm{E}}(\delta)$. -/
theorem cor_reachedforallp {n p : ℕ} (hp : p < n ∨ Even p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (2 * Real.sqrt (p : ℝ))) :
    (∃ Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ ∧
      euclideanDist n p U Ũ =
        2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))) ∧
    (p < n → mHatBeta p 1 δ = mBeta n p 1 zero_lt_one δ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have hδ0 : δ = 0 := by have h2 := hδ.2; simp at h2; linarith [hδ.1]
    refine ⟨⟨U, by simp [hδ0], by simp [euclideanDist_def, hδ0]⟩, fun _ ↦ ?_⟩
    subst hδ0
    refine le_antisymm ?_ ?_
    · rw [mBeta_def]
      refine le_csInf ⟨0, ⟨U, U, by simp, by simp⟩⟩ ?_
      rintro d ⟨U', Ũ', _, rfl⟩
      simpa [mHatBeta_def] using Stiefel.betaDist_nonneg zero_lt_one U' Ũ'
    · simpa [mHatBeta_def] using
        mBeta_le_of_dist_eq (δ := 0) zero_lt_one (U := U) (Ũ := U) (by simp)
  · obtain ⟨u_perp, hu_orth, hQU⟩ :
        ∃ u_perp : Matrix (Fin n) (Fin 1) ℝ,
          (Odd p → u_perpᵀ * u_perp = 1) ∧ (Odd p → u_perpᵀ * Stiefel.toMatrix U = 0) := by
      by_cases hpeven : Even p
      · exact ⟨0, fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hpeven),
          fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hpeven)⟩
      · have hpn : p < n := hp.resolve_right hpeven
        obtain ⟨hcard, Q, hQ, hQU', _⟩ :=
          Stiefel.exists_orthogonal_completion (Stiefel.transpose_toMatrix_mul_self U)
        have hsub : 1 ≤ Fintype.card (Fin n) - p := by simp at hcard ⊢; omega
        refine ⟨Q * rectId (Fintype.card (Fin n) - p) 1, fun _ ↦ ?_, fun _ ↦ ?_⟩
        · calc (Q * rectId (Fintype.card (Fin n) - p) 1)ᵀ *
                (Q * rectId (Fintype.card (Fin n) - p) 1)
              = (rectId (Fintype.card (Fin n) - p) 1)ᵀ * (Qᵀ * Q) *
                  rectId (Fintype.card (Fin n) - p) 1 := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hQ, Matrix.mul_one, transpose_rectId_mul_self hsub]
        · rw [Matrix.transpose_mul, Matrix.mul_assoc, hQU', Matrix.mul_zero]
    let γ := gammaHk p U u_perp hu_orth hQU
    have hγ_cont := (contMDiff_gammaHk p U u_perp hu_orth hQU (r := 1)).continuous
    have hflip_neg : flipFirstColsStiefel p U = negStiefel U := Stiefel.toMatrix_injective <| by
      ext i j
      rw [toMatrix_flipFirstColsStiefel, toMatrix_negStiefel, flipFirstCols_apply,
        Matrix.neg_apply, ite_eq_left_iff.mpr fun h ↦ absurd j.2 h]
    let f : ℝ → ℝ := fun t ↦ ‖Stiefel.toMatrix U - Stiefel.toMatrix (γ t)‖
    have hf_cont : ContinuousOn f (Icc 0 1) := by
      have hcd := (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).continuous
      exact (continuous_const.sub (hcd.comp hγ_cont)).norm.continuousOn
    have hf0 : f 0 = 0 := by simp [f, γ, gammaHk_zero]
    have hf1 : f 1 = 2 * Real.sqrt (p : ℝ) := by
      simp only [f, γ, gammaHk_one hp_pos (le_refl p), hflip_neg, toMatrix_negStiefel]
      rw [show Stiefel.toMatrix U - -Stiefel.toMatrix U = (2 : ℝ) • Stiefel.toMatrix U by
        ext i j; simp; ring, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos,
        norm_toMatrix_eq_sqrt]
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont (by rwa [hf0, hf1])
    have hfull : euclideanDist n p U (flipFirstColsStiefel p U) = Real.pi * Real.sqrt (p : ℝ) := by
      have hle := euclideanDist_gammaHk_segment_le hp_pos (le_refl p) U u_perp hu_orth hQU
        zero_le_one
      rw [sub_zero, one_mul, gammaHk_zero, gammaHk_one hp_pos (le_refl p)] at hle
      have hJ : Joined U (flipFirstColsStiefel p U) :=
        ⟨{ toFun := fun s ↦ γ s.1
           continuous_toFun := hγ_cont.comp continuous_subtype_val
           source' := gammaHk_zero p U u_perp hu_orth hQU
           target' := gammaHk_one hp_pos (le_refl p) U u_perp hu_orth hQU }⟩
      have hge := thm_Euclideanlowerbound_of_joined hJ
      rw [hflip_neg, toMatrix_negStiefel,
        show Stiefel.toMatrix U - -Stiefel.toMatrix U = (2 : ℝ) • Stiefel.toMatrix U by
          ext i j; simp; ring,
        norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, norm_toMatrix_eq_sqrt,
        div_self (by positivity), Real.arcsin_one] at hge
      rw [hflip_neg] at hle ⊢
      linarith
    have hdist := euclideanDist_gammaHk_eq_of_antipode_attained hp_pos (le_refl p)
      U u_perp hu_orth hQU hfull ht
    dsimp only [f, γ] at hft
    rw [hft] at hdist
    refine ⟨⟨γ t, hft, hdist⟩, fun hpn ↦ ?_⟩
    refine le_antisymm ?_ ?_
    · rw [mBeta_def]
      refine le_csInf ⟨euclideanDist n p U (γ t), ⟨U, γ t, by rw [norm_sub_rev]; exact hft,
        euclideanDist_def _ _ _ _⟩⟩ ?_
      rintro d ⟨U', Ũ', hδ', rfl⟩
      have hlb := thm_Euclideanlowerbound hpn U' Ũ'
      rw [norm_sub_rev, hδ', euclideanDist_def] at hlb
      simpa [mHatBeta_def] using hlb
    · have hm := mBeta_le_of_dist_eq (δ := δ) zero_lt_one (by rw [norm_sub_rev]; exact hft)
      simpa [mHatBeta_def, ← hdist, euclideanDist_def] using hm

/-- **Boundary counterexample 1 for `\label{cor:reachedforallp}`:** for $(n, p) = (3, 3)$,
$U = I_3$, and $\delta = 2\sqrt{3} \in [0, 2\sqrt{3}]$, the unique $\tilde{U} \in \mathrm{St}(3, 3)$
at Frobenius distance $\delta$ is $-I_3$, which lies in the opposite connected component of
$\mathrm{O}(3)$, so $d_{\mathrm{E}}(U, -U) = 0 \ne \pi\sqrt{3}$. -/
theorem erratum_cor_reachedforallp_fin33 :
    let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 3 := rectIdStiefel (le_refl 3)
    2 * Real.sqrt 3 ∈ Icc (0 : ℝ) (2 * Real.sqrt (3 : ℕ)) ∧
      ∀ Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 3,
        ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = 2 * Real.sqrt 3 →
          euclideanDist 3 3 U Ũ ≠
            2 * Real.sqrt (3 : ℕ) * Real.arcsin ((2 * Real.sqrt 3) / (2 * Real.sqrt (3 : ℕ))) := by
  intro U
  refine ⟨⟨by positivity, by simp⟩, fun Ũ hnorm ↦ ?_⟩
  have hŨ_neg : Ũ = negStiefel U := by
    have hpar := norm_add_sq_real (Stiefel.toMatrix U) (Stiefel.toMatrix Ũ)
    have hsub := norm_sub_sq_real (Stiefel.toMatrix U) (Stiefel.toMatrix Ũ)
    have hsq : ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ ^ 2 = 12 := by
      rw [hnorm, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hU : ‖Stiefel.toMatrix U‖ ^ 2 = 3 := by simp
    have hŨ : ‖Stiefel.toMatrix Ũ‖ ^ 2 = 3 := by simp
    have hsum0 : Stiefel.toMatrix U + Stiefel.toMatrix Ũ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    apply Stiefel.toMatrix_injective
    rw [toMatrix_negStiefel]
    exact eq_neg_of_add_eq_zero_right hsum0
  have hnot_joined : ¬ Joined U (negStiefel U) := by
    rintro ⟨γ⟩
    let f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 3 → ℝ := fun X ↦ (Stiefel.toMatrix X).det
    have hf_cont : Continuous f :=
      (Stiefel.contMDiff_toMatrix (ι := Fin 3) (p := 3) (r := 1)).continuous.matrix_det
    have hfU : f U = 1 := by simp [f, U, rectId_self]
    have hfneg : f (negStiefel U) = -1 := by
      simp [f, U, toMatrix_negStiefel, rectId_self, Matrix.det_neg, Fintype.card_fin]
      norm_num
    let g : ℝ → ℝ := fun t ↦ f (γ (projIcc 0 1 zero_le_one t))
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      (hf_cont.comp (γ.continuous.comp continuous_projIcc)).continuousOn
    have hg0 : g 0 = 1 := by simpa [g, projIcc_left] using hfU
    have hg1 : g 1 = -1 := by simpa [g, projIcc_right] using hfneg
    obtain ⟨t, _, ht⟩ : ∃ t ∈ Icc (0 : ℝ) 1, g t = 0 :=
      intermediate_value_Icc' zero_le_one hg_cont
        (by rw [hg0, hg1]; exact ⟨by norm_num, by norm_num⟩)
    have hdet_sq : g t ^ 2 = 1 := by
      have horth := Stiefel.transpose_toMatrix_mul_self (γ (projIcc 0 1 zero_le_one t))
      have hdet := congr_arg Matrix.det horth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
      simpa [g, f, sq] using hdet
    rw [ht, zero_pow two_ne_zero] at hdet_sq; norm_num at hdet_sq
  have htop : euclideanEDist 3 3 U (negStiefel U) = ⊤ := by
    by_contra hne
    rw [euclideanEDist_def] at hne
    exact hnot_joined (Stiefel.joined_of_betaEDist_lt_top (lt_top_iff_ne_top.mpr hne))
  rw [hŨ_neg, euclideanDist_def, Stiefel.betaDist_def, ← euclideanEDist_def, htop,
    ENNReal.toReal_top]
  simp only [Nat.cast_ofNat]
  rw [div_self (by positivity), Real.arcsin_one]
  linarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) Real.pi_pos]

/-- **Boundary counterexample 2 for `\label{cor:reachedforallp}`:** for $(n, p) = (1, 1)$
and $\delta = 1 \in [0, 2\sqrt{1}]$, no $\tilde{U} \in \mathrm{St}(1, 1) = \{\pm 1\}$ satisfies
$\|1 - \tilde{U}\|_{\mathrm{F}} = 1$. -/
theorem erratum_cor_reachedforallp_fin11 :
    let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 1)) 1 := rectIdStiefel (le_refl 1)
    (1 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.sqrt (1 : ℕ)) ∧
      ¬ ∃ Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 1)) 1,
        ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = 1 := by
  intro U
  refine ⟨⟨zero_le_one, by simp⟩, fun ⟨Ũ, hnorm⟩ ↦ ?_⟩
  have hŨ0 : Stiefel.toMatrix Ũ 0 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using
      congr_fun (congr_fun (Stiefel.transpose_toMatrix_mul_self Ũ) 0) 0
  have hnorm_eq : ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = |1 - Stiefel.toMatrix Ũ 0 0| := by
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one, sq_abs]
    simp [U, rectId_self]
  rw [hnorm_eq] at hnorm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hŨ0.trans (one_pow 2).symm) with h1 | hm1
  · rw [h1, sub_self, abs_zero] at hnorm; norm_num at hnorm
  · rw [hm1] at hnorm; norm_num at hnorm

/-- **Corollary 6.13 (`\label{cor:reach_first_upper_bound}`):** when $2p \le n$ and $1 \le p$,
for every $U \in \mathrm{St}(n, p)$ and $\delta \in [0, 2]$, there exists $\tilde{U} \in
\mathrm{St}(n, p)$ with $\|U - \tilde{U}\|_{\mathrm{F}} = \delta$ and
$d_{\mathrm{E}}(U, \tilde{U}) = 2 \arcsin(\delta / 2)$; hence
$\widehat{M}_{\mathrm{E}}(\delta) = M_{\mathrm{E}}(\delta)$ for all $\delta \in [0, 2]$. -/
theorem cor_reach_first_upper_bound {n p : ℕ} (h2p : 2 * p ≤ n) (hp : 1 ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 2) :
    (∃ Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ ∧
      euclideanDist n p U Ũ = 2 * Real.arcsin (δ / 2)) ∧
    MHatE δ = MBeta n p 1 zero_lt_one δ := by
  obtain ⟨hcard, Q, hQ, hQU', _⟩ :=
    Stiefel.exists_orthogonal_completion (Stiefel.transpose_toMatrix_mul_self U)
  have hsub : 1 ≤ Fintype.card (Fin n) - p := by simp at hcard ⊢; omega
  let u_perp : Matrix (Fin n) (Fin 1) ℝ := Q * rectId (Fintype.card (Fin n) - p) 1
  have hu_orth : Odd 1 → u_perpᵀ * u_perp = 1 := fun _ ↦ by
    calc (Q * rectId (Fintype.card (Fin n) - p) 1)ᵀ *
          (Q * rectId (Fintype.card (Fin n) - p) 1)
        = (rectId (Fintype.card (Fin n) - p) 1)ᵀ * (Qᵀ * Q) *
            rectId (Fintype.card (Fin n) - p) 1 := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, transpose_rectId_mul_self hsub]
  have hQU : Odd 1 → u_perpᵀ * Stiefel.toMatrix U = 0 := fun _ ↦ by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, hQU', Matrix.mul_zero]
  let γ := gammaHk 1 U u_perp hu_orth hQU
  have hγ_cont := (contMDiff_gammaHk 1 U u_perp hu_orth hQU (r := 1)).continuous
  let f : ℝ → ℝ := fun t ↦ ‖Stiefel.toMatrix U - Stiefel.toMatrix (γ t)‖
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have hcd := (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).continuous
    exact (continuous_const.sub (hcd.comp hγ_cont)).norm.continuousOn
  have hf0 : f 0 = 0 := by simp [f, γ, gammaHk_zero]
  have hf1 : f 1 = 2 := by
    have h1 := norm_sub_gammaHk (le_refl 1) hp U u_perp hu_orth hQU (right_mem_Icc.mpr zero_le_one)
    simpa [f, γ] using h1
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont (by rwa [hf0, hf1])
  have hdist := thm_Euclidean_geodesics_dist h2p (le_refl 1) hp U u_perp hu_orth hQU ht
  dsimp only [f, γ] at hft
  rw [hft] at hdist
  simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hdist
  refine ⟨⟨γ t, hft, hdist⟩, ?_⟩
  have hM_le : MBeta n p 1 zero_lt_one δ ≤ 2 * Real.arcsin (δ / 2) := by
    rw [MBeta_def]
    refine csSup_le ⟨euclideanDist n p U (γ t),
        ⟨U, γ t, by rw [norm_sub_rev]; exact hft, euclideanDist_def _ _ _ _⟩⟩ ?_
    rintro d ⟨U', Ũ', hδ', rfl⟩
    have hbd := thm_first_upper_bound h2p (hδ'.le.trans hδ.2)
    rw [euclideanDist_def, hδ'] at hbd
    exact hbd
  have hM_eq : MBeta n p 1 zero_lt_one δ = 2 * Real.arcsin (δ / 2) :=
    le_antisymm hM_le <| by
      rw [← hdist, euclideanDist_def]
      exact le_MBeta_of_dist_eq (by omega) zero_lt_one (by rw [norm_sub_rev]; exact hft)
  rw [hM_eq, MHatE_def, ite_eq_left_iff.mpr fun h ↦ absurd hδ.2 h]

/-! ### 2. Summary bounds on $d_\beta$, bilipschitz constants, and small distances (Section 7) -/

/-- **Theorem 7.1 (Sharp variant):** for $2p \le n$, $\beta > 0$, and $U, \tilde{U} \in
\mathrm{St}(n, p)$,
$\widehat{m}_\beta(\|\tilde{U} - U\|_{\mathrm{F}}) \le d_\beta(\tilde{U}, U) \le
\max\{1, \sqrt{\beta}\} \widehat{M}_{\mathrm{E}}(\|\tilde{U} - U\|_{\mathrm{F}})$. -/
theorem thm_generalizedbounds_sharp {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    mHatBeta p β ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤
        Stiefel.betaDist (Fin n) p β hβ U Ũ ∧
      Stiefel.betaDist (Fin n) p β hβ U Ũ ≤
        MHatBetaSharp β ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa [mHatBeta_def] using Stiefel.betaDist_nonneg hβ U Ũ
    · rw [norm_sub_rev]
      have hlb := thm_Euclideanlowerbound (by omega : p < n) U Ũ
      have hc := (cor_allbounds hβ zero_lt_one U Ũ).1
      rw [div_one, ← euclideanDist_def] at hc
      have hmin0 : 0 ≤ min 1 (Real.sqrt β) := le_min zero_le_one (Real.sqrt_nonneg β)
      rw [mHatBeta_def]
      exact (mul_le_mul_of_nonneg_left hlb hmin0).trans hc
  · have hc := (cor_allbounds hβ zero_lt_one U Ũ).2
    rw [div_one, ← euclideanDist_def] at hc
    have hE : euclideanDist n p U Ũ ≤ MHatE ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ := by
      rw [MHatE_def]
      split_ifs with hle2
      · exact thm_first_upper_bound h2p hle2
      · exact thm_linearbound h2p U Ũ
    rw [MHatBetaSharp_def]
    exact hc.trans (mul_le_mul_of_nonneg_left hE (le_max_of_le_left zero_le_one))

/-- **Theorem 7.1 (`\label{thm:generalizedbounds}`):** for $2p \le n$, $\beta > 0$, and
$U, \tilde{U} \in \mathrm{St}(n, p)$,
$\widehat{m}_\beta(\|\tilde{U} - U\|_{\mathrm{F}}) \le d_\beta(\tilde{U}, U) \le
\widehat{M}_\beta(\|\tilde{U} - U\|_{\mathrm{F}})$. -/
theorem thm_generalizedbounds {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    mHatBeta p β ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤
        Stiefel.betaDist (Fin n) p β hβ U Ũ ∧
      Stiefel.betaDist (Fin n) p β hβ U Ũ ≤
        MHatBeta β ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ := by
  obtain ⟨hlb, hub⟩ := thm_generalizedbounds_sharp h2p hβ U Ũ
  refine ⟨hlb, hub.trans ?_⟩
  rw [MHatBetaSharp_def, MHatBeta_def]
  have hmax : max 1 (Real.sqrt β) ≤ max 1 β := by
    refine max_le (le_max_left 1 β) ?_
    rcases le_total β 1 with hle1 | hge1
    · exact (Real.sqrt_le_one.mpr hle1).trans (le_max_left 1 β)
    · exact ((Real.sqrt_le_sqrt (by nlinarith : β ≤ β ^ 2)).trans_eq
        (Real.sqrt_sq hβ.le)).trans (le_max_right 1 β)
  have hE0 : 0 ≤ MHatE ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ := by
    rw [MHatE_def]
    split_ifs
    · exact mul_nonneg two_pos.le (Real.arcsin_nonneg.mpr (by positivity))
    · positivity
  exact mul_le_mul_of_nonneg_right hmax hE0

/-- **Corollary 7.2 (`\label{cor:Frob_equi_geo}`):** for $2p \le n$, $\beta > 0$, and
$U, \tilde{U} \in \mathrm{St}(n, p)$,
$\min\{1, \sqrt{\beta}\} \|\tilde{U} - U\|_{\mathrm{F}} \le d_\beta(\tilde{U}, U) \le
\max\{1, \sqrt{\beta}\} \frac{\pi}{2} \|\tilde{U} - U\|_{\mathrm{F}}$. -/
theorem cor_Frob_equi_geo {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    min 1 (Real.sqrt β) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤
        Stiefel.betaDist (Fin n) p β hβ U Ũ ∧
      Stiefel.betaDist (Fin n) p β hβ U Ũ ≤
        max 1 (Real.sqrt β) * ((Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖) := by
  obtain ⟨hlb, hub⟩ := thm_generalizedbounds_sharp h2p hβ U Ũ
  set δ := ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖
  refine ⟨?_, hub.trans ?_⟩
  · refine le_trans ?_ hlb
    rw [mHatBeta_def]
    refine mul_le_mul_of_nonneg_left ?_ (le_min zero_le_one (Real.sqrt_nonneg β))
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hδ0 : δ = 0 := le_antisymm (by simpa [δ] using norm_sub_toMatrix_le U Ũ) (norm_nonneg _)
      simp [hδ0]
    · have hpos : 0 < 2 * Real.sqrt (p : ℝ) := by positivity
      set x := δ / (2 * Real.sqrt (p : ℝ))
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := (div_le_one hpos).mpr (norm_sub_toMatrix_le U Ũ)
      have hsin_le : x ≤ Real.arcsin x := by
        simpa [Real.sin_arcsin (by linarith) hx1] using Real.sin_le (Real.arcsin_nonneg.mpr hx0)
      calc δ = (2 * Real.sqrt (p : ℝ)) * x := by dsimp [x]; field_simp
        _ ≤ 2 * Real.sqrt (p : ℝ) * Real.arcsin x := mul_le_mul_of_nonneg_left hsin_le hpos.le
  · rw [MHatBetaSharp_def]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left zero_le_one)
    rw [MHatE_def]
    split_ifs with hle2
    · set y := δ / 2
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 := by dsimp only [y]; linarith
      have hsin_ge : y ≤ Real.sin ((Real.pi / 2) * y) := by
        have h := Real.mul_le_sin (x :=
          Real.pi / 2 * y) (by positivity) (by nlinarith [Real.pi_pos])
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        calc y = 2 / Real.pi * ((Real.pi / 2) * y) := by field_simp
          _ ≤ Real.sin ((Real.pi / 2) * y) := h
      have harc := Real.arcsin_le_arcsin hsin_ge
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])] at harc
      dsimp only [y] at harc
      linarith
    · exact le_rfl

private lemma tendsto_norm_sub_riemannianExp_div {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U)) :
    let x := Stiefel.toWithBeta hβ U
    let expT : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := fun t ↦
      (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β hβ) x (t • Δ)).ofWithMetric
    Tendsto (fun t : ℝ ↦ ‖Stiefel.toMatrix U - Stiefel.toMatrix (expT t)‖ / t)
      (𝓝[>] 0) (𝓝 ‖Stiefel.withBetaTangentToMatrix x Δ‖) := by
  intro x expT
  let Δ_mat := Stiefel.withBetaTangentToMatrix x Δ
  obtain ⟨Q, B, hQ, hQU', hQB'⟩ :=
    Stiefel.exists_orth_decomp_compl (Stiefel.transpose_toMatrix_mul_self U) Δ_mat
  let A : Matrix (Fin p) (Fin p) ℝ := (Stiefel.toMatrix U)ᵀ * Δ_mat
  have hU_eq : Stiefel.toMatrix x.ofWithMetric = Stiefel.toMatrix U :=
    congrArg Stiefel.toMatrix (Stiefel.ofWithMetric_toWithBeta hβ U)
  have hA_def : A = (Stiefel.toMatrix x.ofWithMetric)ᵀ * Stiefel.withBetaTangentToMatrix x Δ := by
    rw [hU_eq]
  have hQB : Q * B = (1 - Stiefel.toMatrix x.ofWithMetric * (Stiefel.toMatrix x.ofWithMetric)ᵀ) *
      Stiefel.withBetaTangentToMatrix x Δ := by
    rw [hU_eq]; exact hQB'
  have hexp_mat : ∀ t : ℝ, Stiefel.toMatrix (expT t) =
      Stiefel.betaGeodesicMatrix (Stiefel.toMatrix U) Q A B β t := fun t ↦ by
    simpa only [expT, hU_eq] using
      Stiefel.toMatrix_riemannianExp_smul_withBetaMetric hβ x Δ hQ
        (by simpa [hU_eq] using hQU') hA_def hQB t
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ Stiefel.toMatrix (expT t) - Stiefel.toMatrix U)
      Δ_mat 0 := by
    have hfun : (fun t : ℝ ↦ Stiefel.toMatrix (expT t) - Stiefel.toMatrix U) =
        fun t : ℝ ↦ Stiefel.betaGeodesicMatrix (Stiefel.toMatrix U) Q A B β t -
          Stiefel.toMatrix U := funext fun t ↦ by rw [hexp_mat t]
    rw [hfun]
    have hd := (Stiefel.hasDerivAt_betaGeodesicMatrix (Stiefel.toMatrix U) Q A B β 0).sub_const
      (Stiefel.toMatrix U)
    refine hd.congr_deriv ?_
    rw [zero_smul, mul_zero, zero_smul, NormedSpace.exp_zero, NormedSpace.exp_zero,
      Matrix.mul_one, Matrix.mul_one, Matrix.fromCols_mul_fromRows, hA_def, hQB, hU_eq]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
  have hexp0 : Stiefel.toMatrix (expT 0) = Stiefel.toMatrix U := by
    rw [hexp_mat 0, Stiefel.betaGeodesicMatrix_zero]
  have h2 : Tendsto (fun t : ℝ ↦ t⁻¹ • (Stiefel.toMatrix (expT t) - Stiefel.toMatrix U))
      (𝓝[>] 0) (𝓝 Δ_mat) :=
    (hderiv0.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr fun t ↦ by
      simp only [zero_add, hexp0, sub_self, sub_zero]
  refine (continuous_norm.tendsto Δ_mat |>.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
    norm_sub_rev, div_eq_inv_mul]

private lemma eventually_betaDist_riemannianExp {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U)) :
    let x := Stiefel.toWithBeta hβ U
    let expT : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := fun t ↦
      (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β hβ) x (t • Δ)).ofWithMetric
    ∀ᶠ t : ℝ in 𝓝[>] 0, Stiefel.betaDist (Fin n) p β hβ U (expT t) = t * ‖Δ‖ := by
  intro x expT
  let _ : EMetricSpace (Stiefel.WithBetaMetric (Fin n) p β hβ) :=
    EMetricSpace.ofRiemannianMetric (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.WithBetaMetric (Fin n) p β hβ)
  obtain ⟨R, hR, hnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball
    (I := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) x
  filter_upwards [Ioo_mem_nhdsGT (div_pos hR (by positivity : 0 < ‖Δ‖ + 1))] with t ht
  have hmem : t • Δ ∈ ball (0 : TangentSpace
      (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) x) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
    calc t * ‖Δ‖ ≤ t * (‖Δ‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
      _ < R := (lt_div_iff₀ (by positivity)).mp ht.2
  have hed := (IsRiemannianManifold.out
    (I := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) x _).symm.trans
    (hnorm.edist_riemannianExp_eq_of_mem_ball subset_rfl hmem)
  rw [Stiefel.betaDist_def, Stiefel.betaEDist_def,
    Stiefel.toWithBeta_ofWithMetric (TauCeti.Manifold.riemannianExp _ _ _ _),
    hed, toReal_eNorm, norm_smul, Real.norm_of_nonneg ht.1.le]

/-- **Eq. (7.3) (`\label{eq:slope_beta}`), ray parameterization:** along any non-zero
$\beta$-geodesic $\gamma(t) = \mathrm{Exp}_{\beta, U}(t\Delta)$,
$\lim_{t \to 0^+} \frac{d_\beta(U, \mathrm{Exp}_{\beta, U}(t\Delta))}{\|U - \mathrm{Exp}_{\beta,
U}(t\Delta)\|_{\mathrm{F}}} =
\frac{\|\Delta\|_\beta}{\|\mathrm{withBetaTangentToMatrix}(U, \Delta)\|_{\mathrm{F}}} \in
[\min\{1, \sqrt{\beta}\}, \max\{1, \sqrt{\beta}\}]$. -/
theorem slope_beta_tendsto {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U))
    (hΔ : Δ ≠ 0) :
    let Δ_mat := Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ
    Tendsto
        (fun t : ℝ ↦
          Stiefel.betaDist (Fin n) p β hβ U
              (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric /
            ‖Stiefel.toMatrix U -
              Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric‖)
        (𝓝[>] 0) (𝓝 (‖Δ‖ / ‖Δ_mat‖)) ∧
      min 1 (Real.sqrt β) ≤ ‖Δ‖ / ‖Δ_mat‖ ∧
      ‖Δ‖ / ‖Δ_mat‖ ≤ max 1 (Real.sqrt β) := by
  intro Δ_mat
  let x := Stiefel.toWithBeta hβ U
  let expT : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := fun t ↦
    (TauCeti.Manifold.riemannianExp
      (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.WithBetaMetric (Fin n) p β hβ) x (t • Δ)).ofWithMetric
  have hΔ_mat_ne : Δ_mat ≠ 0 := fun h0 ↦
    hΔ (Stiefel.withBetaTangentToMatrix_injective x
      (h0.trans (by rw [Stiefel.withBetaTangentToMatrix_def, map_zero,
        Stiefel.tangentToMatrix_zero])))
  have hΔ_mat_pos : 0 < ‖Δ_mat‖ := norm_pos_iff.mpr hΔ_mat_ne
  have hslope_tendsto := tendsto_norm_sub_riemannianExp_div hβ U Δ
  have hev_dist := eventually_betaDist_riemannianExp hβ U Δ
  have hlim_ratio :
      Tendsto (fun t : ℝ ↦
        Stiefel.betaDist (Fin n) p β hβ U (expT t) /
          ‖Stiefel.toMatrix U - Stiefel.toMatrix (expT t)‖)
        (𝓝[>] 0) (𝓝 (‖Δ‖ / ‖Δ_mat‖)) := by
    have hdiv := tendsto_const_nhds (x := ‖Δ‖) |>.div hslope_tendsto hΔ_mat_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [hev_dist, self_mem_nhdsWithin] with t hdt (ht : 0 < t)
    dsimp only [Pi.div_apply, expT, x]
    rw [hdt]
    field_simp [ht.ne']
  have hU_eq : Stiefel.toMatrix x.ofWithMetric = Stiefel.toMatrix U :=
    congrArg Stiefel.toMatrix (Stiefel.ofWithMetric_toWithBeta hβ U)
  have hbilin := Stiefel.betaAmbientBilin_self_bounds β
    (Stiefel.transpose_toMatrix_mul_self U) Δ_mat
  have hΔ_sq : ‖Δ‖ ^ 2 = Stiefel.betaAmbientBilin (Fin n) p β (Stiefel.toMatrix U) Δ_mat Δ_mat := by
    rw [← real_inner_self_eq_norm_sq, Stiefel.inner_withBetaMetric, hU_eq]
  have hlow_sq : (min 1 (Real.sqrt β) * ‖Δ_mat‖) ^ 2 ≤ ‖Δ‖ ^ 2 := by
    have hmin_sq : min 1 (Real.sqrt β) ^ 2 = min 1 β := by
      rcases le_total β 1 with hle1 | hge1
      · rw [min_eq_right (Real.sqrt_le_one.mpr hle1), min_eq_right hle1, Real.sq_sqrt hβ.le]
      · rw [min_eq_left (Real.one_le_sqrt.mpr hge1), min_eq_left hge1, one_pow]
    rw [mul_pow, hmin_sq, hΔ_sq]; exact hbilin.1
  have hhigh_sq : ‖Δ‖ ^ 2 ≤ (max 1 (Real.sqrt β) * ‖Δ_mat‖) ^ 2 := by
    have hmax_sq : max 1 (Real.sqrt β) ^ 2 = max 1 β := by
      rcases le_total β 1 with hle1 | hge1
      · rw [max_eq_left (Real.sqrt_le_one.mpr hle1), max_eq_left hle1, one_pow]
      · rw [max_eq_right (Real.one_le_sqrt.mpr hge1), max_eq_right hge1, Real.sq_sqrt hβ.le]
    rw [mul_pow, hmax_sq, hΔ_sq]; exact hbilin.2
  have hlow : min 1 (Real.sqrt β) * ‖Δ_mat‖ ≤ ‖Δ‖ :=
    (sq_le_sq₀ (mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg β)) hΔ_mat_pos.le)
      (norm_nonneg _)).mp hlow_sq
  have hhigh : ‖Δ‖ ≤ max 1 (Real.sqrt β) * ‖Δ_mat‖ :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left zero_le_one) hΔ_mat_pos.le)).mp hhigh_sq
  exact ⟨hlim_ratio, (le_div_iff₀ hΔ_mat_pos).mpr hlow, (div_le_iff₀ hΔ_mat_pos).mpr hhigh⟩

/-- **Eq. (7.3) (`\label{eq:slope_beta}`), attainment by vertical and horizontal directions:**
for any $U \in \mathrm{St}(n, p)$ and $\beta > 0$:
1. Along any non-zero vertical tangent vector $\Delta = U A$ ($A^\top = -A$, $A \ne 0$), the
   initial growth factor equals $\sqrt{\beta}$, attaining $\min\{1, \sqrt{\beta}\}$ when
   $\beta \le 1$ and $\max\{1, \sqrt{\beta}\}$ when $\beta \ge 1$.
2. Along any non-zero horizontal tangent vector $\Delta = Q B$ ($Q^\top U = 0$, $Q B \ne 0$),
   the initial growth factor equals $1$, attaining $\max\{1, \sqrt{\beta}\}$ when $\beta \le 1$
   and $\min\{1, \sqrt{\beta}\}$ when $\beta \ge 1$.
3. Whenever $2 \le p < n$, non-zero vertical and horizontal tangent vectors attaining
   $\min\{1, \sqrt{\beta}\}$ and $\max\{1, \sqrt{\beta}\}$ both exist at $U$. -/
theorem slope_beta_attainment {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    (∀ (A : Matrix (Fin p) (Fin p) ℝ)
      (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.toWithBeta hβ U)),
      A ≠ 0 →
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ = Stiefel.toMatrix U * A →
      Tendsto
        (fun t : ℝ ↦
          Stiefel.betaDist (Fin n) p β hβ U
              (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric /
            ‖Stiefel.toMatrix U -
              Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric‖)
        (𝓝[>] 0) (𝓝 (Real.sqrt β)) ∧
      (β ≤ 1 → Real.sqrt β = min 1 (Real.sqrt β)) ∧
      (1 ≤ β → Real.sqrt β = max 1 (Real.sqrt β))) ∧
    (∀ (m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
      (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.toWithBeta hβ U)),
      Qᵀ * Stiefel.toMatrix U = 0 → Q * B ≠ 0 →
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ = Q * B →
      Tendsto
        (fun t : ℝ ↦
          Stiefel.betaDist (Fin n) p β hβ U
              (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric /
            ‖Stiefel.toMatrix U -
              Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric‖)
        (𝓝[>] 0) (𝓝 1) ∧
      (β ≤ 1 → (1 : ℝ) = max 1 (Real.sqrt β)) ∧
      (1 ≤ β → (1 : ℝ) = min 1 (Real.sqrt β))) ∧
    (2 ≤ p → p < n →
      (∃ Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
          (Stiefel.toWithBeta hβ U),
        Δ ≠ 0 ∧
        Tendsto
          (fun t : ℝ ↦
            Stiefel.betaDist (Fin n) p β hβ U
                (TauCeti.Manifold.riemannianExp
                  (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                  (Stiefel.WithBetaMetric (Fin n) p β hβ)
                  (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric /
              ‖Stiefel.toMatrix U -
                Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
                  (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                  (Stiefel.WithBetaMetric (Fin n) p β hβ)
                  (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric‖)
          (𝓝[>] 0) (𝓝 (min 1 (Real.sqrt β)))) ∧
      (∃ Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
          (Stiefel.toWithBeta hβ U),
        Δ ≠ 0 ∧
        Tendsto
          (fun t : ℝ ↦
            Stiefel.betaDist (Fin n) p β hβ U
                (TauCeti.Manifold.riemannianExp
                  (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                  (Stiefel.WithBetaMetric (Fin n) p β hβ)
                  (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric /
              ‖Stiefel.toMatrix U -
                Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
                  (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                  (Stiefel.WithBetaMetric (Fin n) p β hβ)
                  (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric‖)
          (𝓝[>] 0) (𝓝 (max 1 (Real.sqrt β))))) := by
  have hU_orth := Stiefel.transpose_toMatrix_mul_self U
  have hU_eq : Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric = Stiefel.toMatrix U :=
    congrArg Stiefel.toMatrix (Stiefel.ofWithMetric_toWithBeta hβ U)
  have hvert : ∀ (A : Matrix (Fin p) (Fin p) ℝ)
      (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.toWithBeta hβ U)),
      A ≠ 0 →
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ = Stiefel.toMatrix U * A →
      Tendsto
        (fun t : ℝ ↦
          Stiefel.betaDist (Fin n) p β hβ U
              (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric /
            ‖Stiefel.toMatrix U -
              Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric‖)
        (𝓝[>] 0) (𝓝 (Real.sqrt β)) ∧
      (β ≤ 1 → Real.sqrt β = min 1 (Real.sqrt β)) ∧
      (1 ≤ β → Real.sqrt β = max 1 (Real.sqrt β)) := by
    intro A Δ hA0 hΔ_mat
    have hUA_ne : Stiefel.toMatrix U * A ≠ 0 := fun h0 ↦ hA0 <| by
      have h := congrArg (fun M ↦ (Stiefel.toMatrix U)ᵀ * M) h0
      simpa [← Matrix.mul_assoc, hU_orth] using h
    have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hUA_ne <| by
      rw [← hΔ_mat, h0, Stiefel.withBetaTangentToMatrix_def, map_zero, Stiefel.tangentToMatrix_zero]
    have hnorm_UA : ‖Stiefel.toMatrix U * A‖ = ‖A‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ (Stiefel.toMatrix U)ᵀ,
        hU_orth, Matrix.mul_one]
    have hhoriz0 : (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) * (Stiefel.toMatrix U * A) =
        0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Stiefel.toMatrix U)ᵀ,
        hU_orth, Matrix.one_mul, sub_self]
    have hnorm_Δ : ‖Δ‖ = Real.sqrt β * ‖Stiefel.toMatrix U * A‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg β) (norm_nonneg _))).mp ?_
      rw [Stiefel.norm_sq_withBetaMetric, hU_eq, hΔ_mat, hhoriz0, norm_zero, zero_pow two_ne_zero,
        add_zero, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul, hnorm_UA, mul_pow,
        Real.sq_sqrt hβ.le]
    have hlim := (slope_beta_tendsto hβ U Δ hΔ_ne).1
    have hratio : ‖Δ‖ / ‖Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ‖ =
        Real.sqrt β := by
      rw [hΔ_mat, hnorm_Δ, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hUA_ne)]
    rw [hratio] at hlim
    exact ⟨hlim, fun hle ↦ (min_eq_right (Real.sqrt_le_one.mpr hle)).symm,
      fun hge ↦ (max_eq_right (Real.one_le_sqrt.mpr hge)).symm⟩
  have hhoriz : ∀ (m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
      (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.toWithBeta hβ U)),
      Qᵀ * Stiefel.toMatrix U = 0 → Q * B ≠ 0 →
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ = Q * B →
      Tendsto
        (fun t : ℝ ↦
          Stiefel.betaDist (Fin n) p β hβ U
              (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric /
            ‖Stiefel.toMatrix U -
              Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
                (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
                (Stiefel.WithBetaMetric (Fin n) p β hβ)
                (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric‖)
        (𝓝[>] 0) (𝓝 1) ∧
      (β ≤ 1 → (1 : ℝ) = max 1 (Real.sqrt β)) ∧
      (1 ≤ β → (1 : ℝ) = min 1 (Real.sqrt β)) := by
    intro m Q B Δ hQU hQB0 hΔ_mat
    have hUQ : (Stiefel.toMatrix U)ᵀ * Q = 0 := by simpa using congrArg Matrix.transpose hQU
    have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hQB0 <| by
      rw [← hΔ_mat, h0, Stiefel.withBetaTangentToMatrix_def, map_zero, Stiefel.tangentToMatrix_zero]
    have hUtQB : (Stiefel.toMatrix U)ᵀ * (Q * B) = 0 := by
      rw [← Matrix.mul_assoc, hUQ, Matrix.zero_mul]
    have hhoriz_eq : (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) * (Q * B) = Q * B := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUtQB, Matrix.mul_zero, sub_zero]
    have hnorm_Δ : ‖Δ‖ = ‖Q * B‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [Stiefel.norm_sq_withBetaMetric, hU_eq, hΔ_mat, hUtQB, hhoriz_eq, norm_zero,
        zero_pow two_ne_zero, mul_zero, zero_add]
    have hlim := (slope_beta_tendsto hβ U Δ hΔ_ne).1
    have hratio : ‖Δ‖ / ‖Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ‖ = 1 := by
      rw [hΔ_mat, hnorm_Δ, div_self (norm_ne_zero_iff.mpr hQB0)]
    rw [hratio] at hlim
    exact ⟨hlim, fun hle ↦ (max_eq_left (Real.sqrt_le_one.mpr hle)).symm,
      fun hge ↦ (min_eq_left (Real.one_le_sqrt.mpr hge)).symm⟩
  refine ⟨hvert, hhoriz, fun hp2 hpn ↦ ?_⟩
  let A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j ↦
      if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ then 1
      else if i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩ then -1
      else 0
  have hA_skew : Aᵀ = -A := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, A, Matrix.of_apply]
    split_ifs <;> first | (exfalso; simp only [Fin.ext_iff] at *; omega) | norm_num
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [A, Fin.ext_iff] at h
  obtain ⟨Δ_v, hΔ_v⟩ : ∃ v, Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) v =
      Stiefel.toMatrix U * A := by
    rw [Stiefel.mem_range_withBetaTangentToMatrix_iff, hU_eq, Matrix.transpose_mul,
      ← Matrix.mul_assoc, hU_orth, Matrix.one_mul, Matrix.mul_assoc Aᵀ, hU_orth, Matrix.mul_one,
      hA_skew, add_neg_cancel]
  have hΔ_v_ne : Δ_v ≠ 0 := fun h0 ↦ hA_ne <| by
    have h := congrArg (fun M ↦ (Stiefel.toMatrix U)ᵀ * M) hΔ_v
    rw [h0, Stiefel.withBetaTangentToMatrix_def, map_zero, Stiefel.tangentToMatrix_zero,
      Matrix.mul_zero, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul] at h
    exact h.symm
  obtain ⟨hcard, Q, hQ, hQU', _⟩ :=
    Stiefel.exists_orthogonal_completion (Stiefel.transpose_toMatrix_mul_self U)
  have hsub : 1 ≤ Fintype.card (Fin n) - p := by simp at hcard ⊢; omega
  let B : Matrix (Fin (Fintype.card (Fin n) - p)) (Fin p) ℝ :=
    Matrix.of fun i j ↦ if i = ⟨0, hsub⟩ ∧ j = ⟨0, by omega⟩ then 1 else 0
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_fun h0 ⟨0, hsub⟩) ⟨0, by omega⟩
    simp [B] at h
  have hQB_ne : Q * B ≠ 0 := fun h0 ↦ hB_ne <| by
    have h := congrArg (fun M ↦ Qᵀ * M) h0
    simpa [← Matrix.mul_assoc, hQ] using h
  obtain ⟨Δ_h, hΔ_h⟩ : ∃ v, Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) v =
      Q * B := by
    have hUQ : (Stiefel.toMatrix U)ᵀ * Q = 0 := by simpa using congrArg Matrix.transpose hQU'
    rw [Stiefel.mem_range_withBetaTangentToMatrix_iff, hU_eq, ← Matrix.mul_assoc, hUQ,
      Matrix.zero_mul, zero_add, Matrix.transpose_mul, Matrix.mul_assoc, hQU', Matrix.mul_zero]
  have hΔ_h_ne : Δ_h ≠ 0 := fun h0 ↦ hQB_ne <| by
    rw [← hΔ_h, h0, Stiefel.withBetaTangentToMatrix_def, map_zero, Stiefel.tangentToMatrix_zero]
  obtain ⟨hv_lim, hv_le, hv_ge⟩ := hvert A Δ_v hA_ne hΔ_v
  obtain ⟨hh_lim, hh_le, hh_ge⟩ := hhoriz _ Q B Δ_h hQU' hQB_ne hΔ_h
  rcases le_total β 1 with hle1 | hge1
  · exact ⟨⟨Δ_v, hΔ_v_ne, hv_le hle1 ▸ hv_lim⟩, ⟨Δ_h, hΔ_h_ne, hh_le hle1 ▸ hh_lim⟩⟩
  · exact ⟨⟨Δ_h, hΔ_h_ne, hh_ge hge1 ▸ hh_lim⟩, ⟨Δ_v, hΔ_v_ne, hv_ge hge1 ▸ hv_lim⟩⟩

/-- **Eq. (7.3) (`\label{eq:slope_beta}`), chord-length asymptotic bounds:** for $2p \le n$ and
$\beta > 0$, the bounding quotients satisfy
$\lim_{\delta \to 0^+} \frac{\widehat{m}_\beta(\delta)}{\delta} = \min\{1, \sqrt{\beta}\}$ (when
$1 \le p$) and $\lim_{\delta \to 0^+} \frac{\widehat{M}_\beta^{\mathrm{sharp}}(\delta)}{\delta} =
\max\{1, \sqrt{\beta}\}$, sandwiching $\frac{d_\beta(U, \tilde{U}(\delta))}{\delta}$ for any
family with $\|\tilde{U}(\delta) - U\|_{\mathrm{F}} = \delta$. -/
theorem slope_beta_bounds {n p : ℕ} (h2p : 2 * p ≤ n) (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun δ : ℝ ↦ mHatBeta p β δ / δ) (𝓝[>] 0) (𝓝 (min 1 (Real.sqrt β))) ∧
      Tendsto (fun δ : ℝ ↦ MHatBetaSharp β δ / δ) (𝓝[>] 0) (𝓝 (max 1 (Real.sqrt β))) ∧
      ∀ (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
        (Ũ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p),
        (∀ᶠ δ : ℝ in 𝓝[>] 0, ‖Stiefel.toMatrix (Ũ δ) - Stiefel.toMatrix U‖ = δ) →
        ∀ᶠ δ : ℝ in 𝓝[>] 0,
          mHatBeta p β δ / δ ≤ Stiefel.betaDist (Fin n) p β hβ U (Ũ δ) / δ ∧
          Stiefel.betaDist (Fin n) p β hβ U (Ũ δ) / δ ≤ MHatBetaSharp β δ / δ := by
  have harc_lim : Tendsto (fun x : ℝ ↦ Real.arcsin x / x) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt Real.arcsin 1 0 := by
      simpa using Real.hasDerivAt_arcsin (show (0 : ℝ) ≠ -1 by norm_num)
        (show (0 : ℝ) ≠ 1 by norm_num)
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.arcsin t) (𝓝[>] 0) (𝓝 1) := by
      simpa [Real.arcsin_zero] using
        hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    refine h1.congr fun x ↦ ?_
    rw [div_eq_inv_mul]
  have hm_lim : Tendsto (fun δ : ℝ ↦ mHatBeta p β δ / δ) (𝓝[>] 0) (𝓝 (min 1 (Real.sqrt β))) := by
    let c : ℝ := 2 * Real.sqrt (p : ℝ)
    have hc : 0 < c := by positivity
    have h0 : Tendsto (fun δ : ℝ ↦ δ / c) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const c).continuousAt (x := (0 : ℝ))).tendsto
    have hscale : Tendsto (fun δ : ℝ ↦ δ / c) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨h0.mono_left nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ div_pos hδ hc⟩
    have hcomp := (tendsto_const_nhds (x := min 1 (Real.sqrt β))).mul (harc_lim.comp hscale)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    simp only [Function.comp_apply, mHatBeta_def, c]
    field_simp [hδ.ne', hc.ne']
  have hM_lim : Tendsto (fun δ : ℝ ↦ MHatBetaSharp β δ / δ) (𝓝[>] 0)
      (𝓝 (max 1 (Real.sqrt β))) := by
    have h0 : Tendsto (fun δ : ℝ ↦ δ / 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto
    have hscale : Tendsto (fun δ : ℝ ↦ δ / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨h0.mono_left nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ half_pos hδ⟩
    have hcomp := (tendsto_const_nhds (x := max 1 (Real.sqrt β))).mul (harc_lim.comp hscale)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (two_pos : (0 : ℝ) < 2)] with δ hδ
    simp only [Function.comp_apply, MHatBetaSharp_def, MHatE_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hδ.2.le h]
    field_simp [hδ.1.ne']
  refine ⟨hm_lim, hM_lim, fun U Ũ hev ↦ ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  obtain ⟨hlb, hub⟩ := thm_generalizedbounds_sharp h2p hβ U (Ũ δ)
  rw [hδ] at hlb hub
  exact ⟨div_le_div_of_nonneg_right hlb hδ0.le, div_le_div_of_nonneg_right hub hδ0.le⟩

/-! ### 3. Appendix B: Shorter curve on $\mathrm{St}(n,
  2)$ for $\beta > 1$ (`\label{app:branches}`) -/

/-- **Appendix B (`\label{app:branches}`):** when $\beta > 1$ and $n \ge 3$, for every
$U \in \mathrm{St}(n, 2)$ the explicit smooth curve $\gamma_2(t)$ generated by $A(\beta), B(\beta)$
connects $U$ to $-U$ with $\beta$-length strictly smaller than $\pi\sqrt{2\beta}$, proving
$d_\beta(U, -U) < \pi\sqrt{2\beta}$. -/
theorem app_branches_shorter_curve {n : ℕ} (hn : 3 ≤ n) {β : ℝ} (hβ1 : 1 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 2) :
    let hβ : 0 < β := zero_lt_one.trans hβ1
    Stiefel.betaDist (Fin n) 2 β hβ U (negStiefel U) < Real.pi * Real.sqrt (2 * β) := by
  intro hβ
  obtain ⟨hcard, Q, hQ, hQU', _⟩ :=
    Stiefel.exists_orthogonal_completion (Stiefel.transpose_toMatrix_mul_self U)
  have hsub : 1 ≤ Fintype.card (Fin n) - 2 := by simp at hcard ⊢; omega
  let u_perp : Matrix (Fin n) (Fin 1) ℝ := Q * rectId (Fintype.card (Fin n) - 2) 1
  have hu_orth : u_perpᵀ * u_perp = 1 := by
    calc (Q * rectId (Fintype.card (Fin n) - 2) 1)ᵀ *
          (Q * rectId (Fintype.card (Fin n) - 2) 1)
        = (rectId (Fintype.card (Fin n) - 2) 1)ᵀ * (Qᵀ * Q) *
            rectId (Fintype.card (Fin n) - 2) 1 := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, transpose_rectId_mul_self hsub]
  have hQU : u_perpᵀ * Stiefel.toMatrix U = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, hQU', Matrix.mul_zero]
  let γ₂ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 2 := fun t ↦
    (Stiefel.betaGeodesic hβ (branchB β) (Stiefel.transpose_toMatrix_mul_self U)
      hu_orth hQU (transpose_branchA β) t).ofWithMetric
  have hγ₂_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) 2) 1
      γ₂ (Icc 0 1) :=
    (TauCeti.WithMetric.contMDiff_ofWithMetric.comp
      (Stiefel.contMDiff_betaGeodesic hβ (branchB β) (Stiefel.transpose_toMatrix_mul_self U)
        hu_orth hQU (transpose_branchA β) (r := 1))).contMDiffOn
  have hγ₂_0 : γ₂ 0 = U := Stiefel.toMatrix_injective <| by
    simp [γ₂, Stiefel.toMatrix_ofWithMetric_betaGeodesic, Stiefel.betaGeodesicMatrix_zero]
  have hγ₂_1 : γ₂ 1 = negStiefel U := Stiefel.toMatrix_injective <| by
    simp only [γ₂, Stiefel.toMatrix_ofWithMetric_betaGeodesic,
      Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def, exp_stiefelTop_eq,
      toMatrix_negStiefel, one_smul, mul_one, ← branchM_def]
    exact fromCols_mul_exp_branchM_endpoint hβ1 (Stiefel.toMatrix U) u_perp
  let γ₂W := Stiefel.betaGeodesic hβ (branchB β) (Stiefel.transpose_toMatrix_mul_self U)
    hu_orth hQU (transpose_branchA β)
  have hlen_el : Manifold.pathELength (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) 2)
      γ₂W 0 1 = ENNReal.ofReal (Real.sqrt (β * ‖branchA β‖ ^ 2 + ‖branchB β‖ ^ 2)) := by
    rw [TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq fun t _ ↦
      norm_curveVelocity_betaGeodesic hβ (branchB β) (Stiefel.transpose_toMatrix_mul_self U)
        hu_orth hQU (transpose_branchA β) t]
    simp
  have hlen_curve : Stiefel.betaCurveLength (Fin n) 2 β (Stiefel.toMatrix ∘ γ₂) =
      Real.sqrt (β * ‖branchA β‖ ^ 2 + ‖branchB β‖ ^ 2) := by
    rw [← Stiefel.toReal_betaPathELength_eq_betaCurveLength hβ hγ₂_smooth,
      Stiefel.betaPathELength_def,
      show (fun t ↦ Stiefel.toWithBeta hβ (γ₂ t)) = γ₂W from
        funext fun t ↦ Stiefel.toWithBeta_ofWithMetric (γ₂W t),
      hlen_el, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  calc Stiefel.betaDist (Fin n) 2 β hβ U (negStiefel U)
      ≤ Stiefel.betaCurveLength (Fin n) 2 β (Stiefel.toMatrix ∘ γ₂) :=
        Stiefel.betaDist_le_betaCurveLength hβ hγ₂_smooth hγ₂_0 hγ₂_1
    _ = Real.sqrt (β * ‖branchA β‖ ^ 2 + ‖branchB β‖ ^ 2) := hlen_curve
    _ < Real.pi * Real.sqrt (2 * β) := sqrt_branch_weighted_norm_sq_lt hβ1

/-- **Appendix B (`\label{app:branches}`, concluding refutation of Lemma 6.1 for $n < 2p$ and
$\beta > 1$):** on $\mathrm{St}(2, 2) = \mathrm{O}(2)$ with $\beta > 1$, every $U$ is joined to
$-U$ (since $\det(-U) = (-1)^2 \det U = \det U$) with $d_\beta(U, -U) = \pi\sqrt{2\beta}$, whereas
appending one zero row into $\mathrm{St}(3, 2)$ strictly decreases the $\beta$-distance:
$d_\beta(\iota_1(U), \iota_1(-U)) < d_\beta(U, -U)$. -/
theorem app_branches_row_augmentation_fails {β : ℝ} (hβ1 : 1 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2) :
    let hβ : 0 < β := zero_lt_one.trans hβ1
    Joined U (negStiefel U) ∧
      Stiefel.betaDist (Fin 2) 2 β hβ U (negStiefel U) = Real.pi * Real.sqrt (2 * β) ∧
      Stiefel.betaDist (Fin (2 + 1)) 2 β hβ (Stiefel.zeroPadRows 1 U)
          (Stiefel.zeroPadRows 1 (negStiefel U)) <
        Stiefel.betaDist (Fin 2) 2 β hβ U (negStiefel U) := by
  intro hβ
  let u₀ : Matrix (Fin 2) (Fin 1) ℝ := 0
  have hu_orth : Odd 2 → u₀ᵀ * u₀ = 1 := fun h ↦ absurd h (by decide)
  have hQU : Odd 2 → u₀ᵀ * Stiefel.toMatrix U = 0 := fun h ↦ absurd h (by decide)
  let γ := gammaHk 2 U u₀ hu_orth hQU
  have hγ_cont : Continuous γ := (contMDiff_gammaHk 2 U u₀ hu_orth hQU (r := 1)).continuous
  have hflip_neg : flipFirstColsStiefel 2 U = negStiefel U := Stiefel.toMatrix_injective <| by
    ext i j
    rw [toMatrix_flipFirstColsStiefel, toMatrix_negStiefel, flipFirstCols_apply,
      Matrix.neg_apply, ite_eq_left_iff.mpr fun h ↦ absurd j.2 h]
  have hJ : Joined U (negStiefel U) :=
    ⟨{ toFun := fun s ↦ γ s.1
       continuous_toFun := hγ_cont.comp continuous_subtype_val
       source' := gammaHk_zero 2 U u₀ hu_orth hQU
       target' := (gammaHk_one (by norm_num : 1 ≤ 2) le_rfl U u₀ hu_orth hQU).trans hflip_neg }⟩
  have hdist1 : euclideanDist 2 2 U (negStiefel U) = Real.pi * Real.sqrt 2 := by
    have hle := euclideanDist_gammaHk_segment_le (by norm_num : 1 ≤ 2) le_rfl U u₀ hu_orth hQU
      zero_le_one
    rw [sub_zero, one_mul, gammaHk_zero, gammaHk_one (by norm_num : 1 ≤ 2) le_rfl,
      hflip_neg] at hle
    have hge := thm_Euclideanlowerbound_of_joined hJ
    rw [toMatrix_negStiefel,
      show Stiefel.toMatrix U - -Stiefel.toMatrix U = (2 : ℝ) • Stiefel.toMatrix U by
        ext i j; simp; ring,
      norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, norm_toMatrix_eq_sqrt,
      div_self (by positivity), Real.arcsin_one] at hge
    norm_num at hle hge
    linarith
  have hdist_eq : Stiefel.betaDist (Fin 2) 2 β hβ U (negStiefel U) =
      Real.pi * Real.sqrt (2 * β) := by
    rw [betaDist_n_eq_p 2 hβ zero_lt_one U (negStiefel U), ← euclideanDist_def, hdist1,
      div_one, Real.sqrt_mul zero_le_two]
    ring
  have hpad_neg : Stiefel.zeroPadRows 1 (negStiefel U) =
      negStiefel (Stiefel.zeroPadRows 1 U) := by
    apply Stiefel.toMatrix_injective
    rw [Stiefel.toMatrix_zeroPadRows, toMatrix_negStiefel,
      toMatrix_negStiefel, Stiefel.toMatrix_zeroPadRows]
    ext i j
    rw [Matrix.neg_apply]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · rw [Stiefel.zeroPadMatrix_castAdd, Stiefel.zeroPadMatrix_castAdd, Matrix.neg_apply]
    · rw [Stiefel.zeroPadMatrix_natAdd, Stiefel.zeroPadMatrix_natAdd, neg_zero]
  have hlt : Stiefel.betaDist (Fin (2 + 1)) 2 β hβ (Stiefel.zeroPadRows 1 U)
      (Stiefel.zeroPadRows 1 (negStiefel U)) < Real.pi * Real.sqrt (2 * β) := by
    rw [hpad_neg]
    exact app_branches_shorter_curve (by omega : 3 ≤ 2 + 1) hβ1 (Stiefel.zeroPadRows 1 U)
  exact ⟨hJ, hdist_eq, hlt.trans_eq hdist_eq.symm⟩

end

end Papers.arxiv_2408_07072
